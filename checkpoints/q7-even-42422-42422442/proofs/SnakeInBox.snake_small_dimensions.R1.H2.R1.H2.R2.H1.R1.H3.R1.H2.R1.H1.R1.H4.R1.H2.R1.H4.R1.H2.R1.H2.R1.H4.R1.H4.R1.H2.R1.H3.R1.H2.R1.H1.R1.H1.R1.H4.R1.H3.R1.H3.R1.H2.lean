import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s27950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033983004) (lf 57349) (lf 57349)) (node (lf 88521357598865) (lf 7600959361861928157208) (lf 88521357598865) (lf 88521357598865)) (node (lf 105565600006302) (lf 123159530078254) (lf 105565600006302) (lf 105565600006302)) (node (lf 136354878750920) (lf 846773496364531724) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 79791760605869320014209030) (lf 116561320345684) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10920724719606218145800) (lf 136351656099868) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15906611409) (lf 954876383585796174) (lf 15906611409) (lf 15906611409)) (node (lf 1117027414004498612) (lf 801722101290909716) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 26939175854093) (lf 1116985076228620304) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189316623) (lf 1144014371513876510) (lf 26941189316623) (lf 26941189316623)) (node (lf 729111) (lf 122606956314666) (lf 729111) (lf 729111)) (node (lf 3375389) (lf 846774597486788644) (lf 3375389) (lf 3375389))) (node (node (lf 954862087250813060) (lf 6641539518842936737816) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702859460757) (lf 105564659367980) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827023) (lf 8707529810309797806088) (lf 1827023) (lf 1827023)) (node (lf 3408207) (lf 1071960077353467954) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597579) (lf 107213658374184) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 86864505847836) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 900825490670551092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023324234301610) (lf 720657313769357326) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379454317793767399556) (lf 17047486659) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90068884478223274941366282) (lf 954876376337989660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465358) (lf 139654621364296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905708437720) (lf 792723705108496420) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88520417992841) (lf 123154966364176) (lf 88520417992841) (lf 88520417992841)) (node (lf 3288703017) (lf 1144030864188538910) (lf 3288703017) (lf 3288703017)) (node (lf 2023623) (lf 1062972118612672548) (lf 2023623) (lf 2023623)) (node (lf 3309861) (lf 846773498109362214) (lf 3309861) (lf 3309861))) (node (node (lf 31337759285257) (lf 7600815246673852039192) (lf 31337759285257) (lf 31337759285257)) (node (lf 12282388631) (lf 864793394579718188) (lf 12282388631) (lf 12282388631)) (node (lf 1925349) (lf 846773496096096264) (lf 1925349) (lf 1925349)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 15033983022) (lf 11074084997) (lf 11074084997)) (node (lf 125905692598437) (lf 123156576927772) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 1008908583326662710) (lf 44535120437257) (lf 44535120437257)) (node (lf 139654017663206) (lf 936852086116188174) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 15944059559947) (lf 711647907975233552) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055082509) (lf 7822176178857304195102) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206735) (lf 116011094310920) (lf 15101206735) (lf 15101206735)) (node (lf 3162371) (lf 1062942981286101034) (lf 3162371) (lf 3162371))) (node (node (lf 6493974569610265067656) (lf 7822257235954015617040) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 63225878470707) (lf 927833887449923624) (lf 63225878470707) (lf 63225878470707)) (node (lf 14564270233) (lf 950373881993625642) (lf 14564270233) (lf 14564270233)) (node (lf 3211569) (lf 846774597889441834) (lf 3211569) (lf 3211569))) (node (node (lf 972861642219094152) (lf 810731499300438040) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1414197357163397146) (lf 1008919577772015660) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 7852630117) (lf 9002947931467330224136) (lf 7852630117) (lf 7852630117)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 927848737836482614) (lf 13355786375) (lf 13355786375)) (node (lf 819747502366670982) (lf 113254932529180) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7969930299079227113608) (lf 123158188736570) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577896691) (lf 8707601874500905631764) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863667727) (lf 6641539514444890226704) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511117) (lf 105563719843870) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 1071979316256817164) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 130854501482606) (lf 3293453) (lf 3293453))) (node (node (lf 46731190542357) (lf 139653010292752) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 7822257249148155150376) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826971) (lf 130856045215854) (lf 1826971) (lf 1826971)) (node (lf 3473723) (lf 103365904629808) (lf 3473723) (lf 3473723))) (node (node (lf 10478164980977407000588) (lf 1008906382290108440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399665325) (lf 123157516566574) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 6272631652368769122316) (lf 1892455) (lf 1892455)) (lf 105564056256536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620801241118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954577) (lf 1144024266716020760) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953559217) (lf 17047683118) (lf 12953559217) (lf 12953559217)) (node (lf 136354744303784) (lf 846774595876175884) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 110511187370119) (lf 17047224483) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879653543) (lf 136351924568092) (lf 11879653543) (lf 11879653543)) (node (lf 14832672909) (lf 123159530963028) (lf 14832672909) (lf 14832672909)) (node (lf 1117027413064843444) (lf 9002812830075578630164) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 44533509398543) (lf 6715389541134645952528) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026049810471) (lf 1144016570537164830) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038938879508502) (lf 14161510560) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3490077) (lf 103365099323428) (lf 3490077) (lf 3490077))) (node (node (lf 3691241495) (lf 7379409281792660979736) (lf 3691241495) (lf 3691241495)) (node (lf 1098981675319574676) (lf 136350984945708) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8302034753247350751392) (lf 103364831543304) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375445) (lf 129754989428792) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 139649252352040) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 105563719712796) (lf 1368227) (lf 1368227)) (node (lf 15369674949) (lf 136352328220724) (lf 15369674949) (lf 15369674949)) (node (lf 892973) (lf 87970460139534) (lf 892973) (lf 892973))) (node (node (lf 2885787659) (lf 6198790635077291409424) (lf 2885787659) (lf 2885787659)) (node (lf 837764100167843978) (lf 123159530078236) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131405666967695) (lf 139654621413454) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114816747) (lf 936838893184614436) (lf 17114816747) (lf 17114816747))) (node (node (lf 114909770817679) (lf 6862999522521609830416) (lf 114909770817679) (lf 114909770817679)) (node (lf 106114751766697) (lf 774711497971826728) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777753) (lf 950356289538883622) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 103365233541158) (lf 3227943) (lf 3227943))) (node (node (lf 10330573028832560988180) (lf 1144006674529714200) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16577388711) (lf 1116994973712465964) (lf 16577388711) (lf 16577388711)) (node (lf 1925351) (lf 846774595607740424) (lf 1925351) (lf 1925351)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 105565197197364) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 105564659351580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12101460473106039095304) (lf 123158188703798) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1144045712696983758) (lf 792721505279934484) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9887652990688889487364) (lf 810727101253779472) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068532859376786292748) (lf 774706000413687838) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709085573265) (lf 1062972116733624328) (lf 123709085573265) (lf 123709085573265)) (node (lf 3227907) (lf 103365905481776) (lf 3227907) (lf 3227907))) (node (node (lf 7674638256168252850312) (lf 927847086018904080) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 102816619602099) (lf 6862999535715749363752) (lf 102816619602099) (lf 102816619602099)) (node (lf 761883) (lf 1071979318270083114) (lf 761883) (lf 761883)) (node (lf 3227955) (lf 1062942977796014122) (lf 3227955) (lf 3227955))) (node (node (lf 2080612379) (lf 123155503235096) (lf 2080612379) (lf 2080612379)) (node (lf 12685107355) (lf 1117009267363840044) (lf 12685107355) (lf 12685107355)) (node (lf 7852564517) (lf 6493920523659648335884) (lf 7852564517) (lf 7852564517)) (lf 107212047613968))) (node (node (node (lf 11208417415) (lf 105565599850554) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981061849222) (lf 819754091852234780) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1925323) (lf 1117002671233499194) (lf 1925323) (lf 1925323)) (node (lf 9224480056519836713138) (lf 6494019607249497178132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113809185431691) (lf 1008893187613507600) (lf 113809185431691) (lf 113809185431691)) (node (lf 130304812884133) (lf 139648580304926) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632900) (lf 950352989393338382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3408145) (lf 6494019616045590200356) (lf 3408145) (lf 3408145))) (node (node (lf 83418980840614172431630340) (lf 83565970948120) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 123158188589096) (lf 64325255864357) (lf 64325255864357)) (node (lf 1663131) (lf 1071986468652433516) (lf 1663131) (lf 1663131)) (node (lf 3178821) (lf 936852088397889584) (lf 3178821) (lf 3178821))) (node (node (lf 1279072873654419468) (lf 7379535382582227583000) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 103916332548268) (lf 123157785034798) (lf 103916332548268) (lf 103916332548268)) (node (lf 2023655) (lf 846766899294666764) (lf 2023655) (lf 2023655)) (lf 123156242300952)))) (node (node (node (node (lf 1335429) (lf 878304192522305566) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 1008922874964770840) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115489988768) (lf 1116992775226048564) (lf 106115489988768) (lf 106115489988768)) (node (lf 16846266603) (lf 1062926485121597452) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001391241) (lf 136353267867726) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749833) (lf 116561118134300) (lf 11342749833) (lf 11342749833)) (node (lf 990906280788394124) (lf 17047486656) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16712130791) (lf 1098959680723943444) (lf 16712130791) (lf 16712130791))) (node (node (lf 44533509398537) (lf 1008900884195016720) (lf 44533509398537) (lf 44533509398537)) (node (lf 11142328842871013425166) (lf 136352328040478) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 2023641) (lf 950352990869733412) (lf 2023641) (lf 2023641)) (node (lf 3440927) (lf 882808892064038948) (lf 3440927) (lf 3440927))) (node (node (lf 12282175639) (lf 1144001176971493400) (lf 12282175639) (lf 12282175639)) (node (lf 65424767508531) (lf 1008905284120641580) (lf 65424767508531) (lf 65424767508531)) (node (lf 843877) (lf 846766899026231304) (lf 843877) (lf 843877)) (node (lf 3490133) (lf 936856487249707076) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409392645) (lf 123156846370860) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 139648580173852) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302198343) (lf 1117002670830846004) (lf 5302198343) (lf 5302198343)) (node (lf 1957999) (lf 6494001589552452780046) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 6862873421732043227152) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 17047683100) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125297806) (lf 17047683296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144052310303654074) (lf 801732003874881574) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 114908697043081) (lf 1116991673298485264) (lf 114908697043081) (lf 114908697043081)) (node (lf 864788446778294416) (lf 864785697729773608) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15101272277) (lf 122608164323366) (lf 15101272277) (lf 15101272277)) (node (lf 3162411) (lf 1071960076548161574) (lf 3162411) (lf 3162411))) (node (node (lf 88520954929301) (lf 6862963498122637312024) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772715033) (lf 123158188621868) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990891) (lf 882808890184990728) (lf 1990891) (lf 1990891)) (lf 3178869))) (node (node (node (lf 7231862348606289805445) (lf 927848737702264884) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 123156845395996) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 1008919578443104310) (lf 13490512009) (lf 13490512009)) (node (lf 909361) (lf 1062937482922655764) (lf 909361) (lf 909361))) (node (node (lf 95117487743109) (lf 927820693310242832) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577771) (lf 7379472335485979164702) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085524113) (lf 1004392886252634124) (lf 123709085524113) (lf 123709085524113)) (node (lf 3547567) (lf 103366039699506) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 139650862809104) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273753084066) (lf 1116991674909098024) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 614427) (lf 116011094638640) (lf 614427) (lf 614427)) (node (lf 3408183) (lf 1062952877561839658) (lf 3408183) (lf 3408183))) (node (node (lf 3959644179) (lf 864790094702608408) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393259) (lf 139654621134892) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876165) (lf 8707529812508821061644) (lf 1876165) (lf 1876165)) (lf 107215269789712))) (node (node (node (lf 40133315338247) (lf 123158390063162) (lf 40133315338247) (lf 40133315338247)) (node (lf 22542605918217) (lf 123157382332444) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027415749) (lf 136354475753530) (lf 14027415749) (lf 14027415749)) (node (lf 13724904574675183108148) (lf 8707628896098669903892) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 711647915559436422) (lf 756683905322778640) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709976289488486564) (lf 1008905283181117470) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134704470204565) (lf 116011094360078) (lf 134704470204565) (lf 134704470204565)) (node (lf 3178773) (lf 8707628904894762926116) (lf 3178773) (lf 3178773))) (node (node (lf 117108257235077) (lf 105563317043224) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996995749) (lf 1008922876038512680) (lf 103915996995749) (lf 103915996995749)) (node (lf 6241820701) (lf 846753704886501384) (lf 6241820701) (lf 6241820701)) (node (lf 3342661) (lf 9003074054247129382960) (lf 3342661) (lf 3342661))) (node (node (lf 1288081172555055118) (lf 1116994972370288664) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 17114341563) (lf 15033958446) (lf 17114341563) (lf 17114341563)) (node (lf 16040911015) (lf 6494019602851450667020) (lf 16040911015) (lf 16040911015)) (lf 98966985670684)))) (node (node (node (node (lf 1335431) (lf 123156242350110) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079192) (lf 139653010358296) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630403) (lf 7600896326860307644468) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 1062952875548573708) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379382255801213173892) (lf 136353670520916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32438747504683) (lf 954873077803057180) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970472298741900) (lf 1008922878185996360) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 17114783975) (lf 1098981673104474132) (lf 17114783975) (lf 17114783975))) (node (node (lf 10035389090457605734408) (lf 819734300642885648) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 26941189333009) (lf 1117005967889383454) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728663) (lf 122606552809508) (lf 1728663) (lf 1728663)) (node (lf 3178789) (lf 1098981674178215972) (lf 3178789) (lf 3178789))) (node (node (lf 12282159239) (lf 6715371531134182948888) (lf 12282159239) (lf 12282159239)) (node (lf 11437512781245968695334) (lf 7822239236948668891180) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 942183) (lf 7674593206973476683784) (lf 942183) (lf 942183)) (node (lf 3473751) (lf 1071971073140834384) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630683653) (lf 100066497314862) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 819747494782369820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165191) (lf 136354475704372) (lf 13893165191) (lf 13893165191)) (node (lf 13503516619794991923246) (lf 792711603501269006) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11476885643) (lf 7822104113566684741648) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 6715371534432717832222) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523123217) (lf 1004392885984198664) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114816759) (lf 792727003643379754) (lf 17114816759) (lf 17114816759))) (node (node (lf 97317584773257) (lf 1008906381753237520) (lf 97317584773257) (lf 97317584773257)) (node (lf 105564995911824) (lf 1144008874626744360) (lf 105564995911824) (lf 105564995911824)) (node (lf 15101272265) (lf 950357389318963242) (lf 15101272265) (lf 15101272265)) (node (lf 3457325) (lf 846773498377797674) (lf 3457325) (lf 3457325))) (node (node (lf 119307280490633) (lf 7822194189957278826520) (lf 119307280490633) (lf 119307280490633)) (node (lf 11511025036863824265240) (lf 1008916279237083180) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1990819) (lf 1098981672299167752) (lf 1990819) (lf 1990819)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 136351522775092) (lf 2617368583) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 100059182383132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 139654621216822) (lf 13490495625) (lf 13490495625)) (node (lf 663601) (lf 6567779561946705330196) (lf 663601) (lf 663601))) (node (node (lf 1171471) (lf 139647640633360) (lf 1171471) (lf 1171471)) (node (lf 130303739125901) (lf 1116987276191432734) (lf 130303739125901) (lf 130303739125901)) (node (lf 1745107) (lf 116011094343692) (lf 1745107) (lf 1745107)) (node (lf 3293449) (lf 129753110380600) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 1008922874427899920) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 7822239234749645635624) (lf 1482805) (lf 1482805)) (node (lf 1810635) (lf 14966816824) (lf 1810635) (lf 1810635)) (node (lf 3277113) (lf 801737494453698608) (lf 3277113) (lf 3277113))) (node (node (lf 12550627475) (lf 1144013271599579160) (lf 12550627475) (lf 12550627475)) (node (lf 16845856939) (lf 123157382332462) (lf 16845856939) (lf 16845856939)) (node (lf 15906676901) (lf 792721504743063564) (lf 15906676901) (lf 15906676901)) (lf 139651064135696))) (node (node (node (lf 40134926082057) (lf 109964250579016) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 105565330522140) (lf 31339370061861) (lf 31339370061861)) (node (lf 13624713357) (lf 954873085050912840) (lf 13624713357) (lf 13624713357)) (node (lf 136905641205941) (lf 846773496901402644) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 927828394321764486) (lf 7379454313390888255504) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8707709976289488437388) (lf 864791194616905758) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9002984002601856041108) (lf 1062972117538930708) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3424537) (lf 846773497975144484) (lf 3424537) (lf 3424537))) (node (node (lf 954846693886673028) (lf 139648177504280) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322573477) (lf 139654621102120) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810645) (lf 846754804398145544) (lf 1810645) (lf 1810645)) (node (lf 3457353) (lf 1071954575231483954) (lf 3457353) (lf 3457353))) (node (node (lf 10805829775) (lf 954868684320047128) (lf 10805829775) (lf 10805829775)) (node (lf 12550856863) (lf 123158724673582) (lf 12550856863) (lf 12550856863)) (node (lf 16711999657) (lf 8707628891700623392780) (lf 16711999657) (lf 16711999657)) (lf 12886237212))))) (node (node (node (node (node (lf 90119) (lf 16644595740) (lf 90119) (lf 90119)) (node (lf 106113677910169) (lf 7822320290746845429784) (lf 106113677910169) (lf 106113677910169)) (node (lf 139650863153310) (lf 136353669611566) (lf 139650863153310) (lf 139650863153310)) (node (lf 136354878750888) (lf 8707655913298387664908) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 79791760605869320014209028) (lf 15033958563) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 97318121824421) (lf 105565598990364) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832771213) (lf 123159128309838) (lf 14832771213) (lf 14832771213)) (node (lf 1117027414004367540) (lf 846774596413046804) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 44531361898509) (lf 1144006673992843280) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026184060967) (lf 864793393640194078) (lf 61026184060967) (lf 61026184060967)) (node (lf 974919) (lf 122607493185586) (lf 974919) (lf 974919)) (node (lf 3391773) (lf 7674647265562168016932) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 6715326495137909162008) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 900814488306303020) (lf 134702322458773) (lf 134702322458773)) (node (lf 2089183) (lf 8781316786604770230280) (lf 2089183) (lf 2089183)) (node (lf 3440975) (lf 1098981675117740082) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1335443) (lf 837761900606865448) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 810734797835190300) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 927847088434823220) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 846758103335731214) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 17047683267) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 123159127375900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644900102929432590) (lf 1008922878588649550) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056315) (lf 801730904363253796) (lf 2056315) (lf 2056315))) (node (node (lf 97316511015049) (lf 136349105897488) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288702993) (lf 136354475524126) (lf 3288702993) (lf 3288702993)) (node (lf 1630359) (lf 1071979317867429924) (lf 1630359) (lf 1630359)) (node (lf 3326245) (lf 8707655927592038826022) (lf 3326245) (lf 3326245))) (node (node (lf 48932092846101) (lf 7822176175558769311768) (lf 48932092846101) (lf 48932092846101)) (node (lf 16577388723) (lf 7379535393577343860780) (lf 16577388723) (lf 16577388723)) (node (lf 1990885) (lf 7674638242969750470664) (lf 1990885) (lf 1990885)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 17047248942) (lf 13221568645) (lf 13221568645)) (node (lf 99517145063557) (lf 139649251344412) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166948361) (lf 1116994974383554614) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407344877774) (lf 1062952875682791438) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 15944059559941) (lf 756683904920027152) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926672416805) (lf 1008898686111252510) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448465) (lf 122608164077576) (lf 14027448465) (lf 14027448465)) (node (lf 3187075) (lf 1071950180540858410) (lf 3187075) (lf 3187075))) (node (node (lf 7674566190327676371080) (lf 1008908580776525840) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 92484965266054652776169490) (lf 123156576976936) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16711884953) (lf 1062965521945559082) (lf 16711884953) (lf 16711884953)) (node (lf 3244337) (lf 8707664936990316838954) (lf 3244337) (lf 3244337))) (node (node (lf 972865490711134344) (lf 819738698689396760) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11585104749883086422042) (lf 1117005968828907564) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7315693637) (lf 720654015100207116) (lf 7315693637) (lf 7315693637)) (lf 3539325))) (node (node (node (lf 10134610055) (lf 954863187500105782) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981128999074) (lf 15032762396) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1663051) (lf 136352328269882) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 9002749779680795328532) (lf 16846332147) (lf 16846332147))) (node (node (lf 81605370651179753903570950) (lf 6715326490739862650896) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812916909) (lf 954849988058660894) (lf 130304812916909) (lf 130304812916909)) (node (lf 64327672045637) (lf 1099000914021089292) (lf 64327672045637) (lf 64327672045637)) (node (lf 3162383) (lf 134153036365940) (lf 3162383) (lf 3162383))) (node (node (lf 46732801155093) (lf 139654620905488) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 1008908582387138600) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728715) (lf 130856850522222) (lf 1728715) (lf 1728715)) (node (lf 3506491) (lf 1062946276330897456) (lf 3506491) (lf 3506491))) (node (node (lf 1279072873654468628) (lf 1116992773347000344) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115557138605) (lf 136351656099886) (lf 106115557138605) (lf 106115557138605)) (node (lf 7449927719) (lf 6493992581253686394892) (lf 7449927719) (lf 7449927719)) (lf 107215269855256)))) (node (node (node (node (lf 1106053) (lf 810737553727979550) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 7822347312344609701912) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953559201) (lf 6863008549512073887796) (lf 12953559201) (lf 12953559201)) (node (lf 7315742763) (lf 8707664920497642422284) (lf 7315742763) (lf 7315742763))) (node (node (lf 84122371432581) (lf 17047249088) (lf 84122371432581) (lf 84122371432581)) (node (lf 11342766217) (lf 139650459451420) (lf 11342766217) (lf 11342766217)) (node (lf 15906414733) (lf 136353670496340) (lf 15906414733) (lf 15906414733)) (node (lf 2023543) (lf 103364025581588) (lf 2023543) (lf 2023543))) (node (node (lf 26939175837705) (lf 6862963493724590800912) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026049810447) (lf 900825489194156062) (lf 61026049810447) (lf 61026049810447)) (node (lf 1777875) (lf 14966816928) (lf 1777875) (lf 1777875)) (node (lf 3522845) (lf 936838887815708708) (lf 3522845) (lf 3522845))) (node (node (lf 10268893331) (lf 7822131139562495524888) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675319459988) (lf 864790096044785708) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1013431976714764448) (lf 936836692550746120) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391829) (lf 130854501072952) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 105564660326444) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 954849988058529820) (lf 1400995) (lf 1400995)) (node (lf 14295801989) (lf 139650863104052) (lf 14295801989) (lf 14295801989)) (node (lf 15906726061) (lf 103364831592462) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885804043) (lf 6346364587667236257808) (lf 2885804043) (lf 2885804043)) (node (lf 1053944578930204834) (lf 136353669611548) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131405532684431) (lf 136354475966548) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114816699) (lf 1062939682751217700) (lf 17114816699) (lf 17114816699))) (node (node (lf 114910844559503) (lf 864790094165737488) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318390276241) (lf 6641602578033813061672) (lf 97318390276241) (lf 97318390276241)) (node (lf 5973385289) (lf 1004399485067329574) (lf 5973385289) (lf 5973385289)) (node (lf 3326247) (lf 882808892198256678) (lf 3326247) (lf 3326247))) (node (node (lf 84628054252196339615170568) (lf 774702701878804504) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1107986125593821334) (lf 900825490133680172) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990887) (lf 7674647250169005228040) (lf 1990887) (lf 1990887)) (lf 3342703))) (node (node (node (lf 11074183301) (lf 105565196410932) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 900814488306286620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614661) (lf 136352328237110) (lf 114912455614661) (lf 114912455614661)) (node (lf 909421) (lf 801728704534691860) (lf 909421) (lf 909421))) (node (node (lf 9887652997286160605188) (lf 819734300642738192) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 97318390292645) (lf 6641602572536254922782) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206729) (lf 1071979315988381704) (lf 15101206729) (lf 15101206729)) (node (lf 3252619) (lf 1062946279820984368) (lf 3252619) (lf 3252619))) (node (node (lf 7674638256168252833928) (lf 954868683783176208) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 133602945179827) (lf 7379508369780556333096) (lf 133602945179827) (lf 133602945179827)) (node (lf 680011) (lf 1098994318964588586) (lf 680011) (lf 680011)) (node (lf 3424565) (lf 1098971775351849002) (lf 3424565) (lf 3424565))) (node (node (lf 1946378259) (lf 136349642768408) (lf 1946378259) (lf 1946378259)) (node (lf 16845873339) (lf 1144030865128063020) (lf 16845873339) (lf 16845873339)) (node (lf 6778560549) (lf 6567707499954620760076) (lf 6778560549) (lf 6778560549)) (lf 810737552788455440))) (node (node (node (lf 13356032135) (lf 107215270133818) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 837768490630152220) (lf 1384489) (lf 1384489)) (node (lf 1663115) (lf 1117005969768431674) (lf 1663115) (lf 1663115)) (node (lf 2007157) (lf 6567806583544469602324) (lf 2007157) (lf 2007157))) (node (node (lf 113809185431687) (lf 1116979578670399504) (lf 113809185431687) (lf 113809185431687)) (node (lf 130303739076749) (lf 6715425577628246376478) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632852) (lf 1004396184921784334) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3440913) (lf 6567806592340562624548) (lf 3440913) (lf 3440913))) (node (node (lf 99516071190675) (lf 810731499300290584) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 139650863005736) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056347) (lf 1099008066416705644) (lf 2056347) (lf 2056347)) (node (lf 3227973) (lf 1062952877964492848) (lf 3227973) (lf 3227973))) (node (node (lf 1302559) (lf 7600896311467144855576) (lf 1302559) (lf 1302559)) (node (lf 105565801316524) (lf 109964048269358) (lf 105565801316524) (lf 105565801316524)) (node (lf 1892551) (lf 8707601870102859120652) (lf 1892551) (lf 1892551)) (lf 123158389784600)))) (node (node (node (node (lf 1597573) (lf 105564056305694) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 1117009266021662744) (lf 123708011454609) (lf 123708011454609)) (node (lf 565315) (lf 1144014372990271540) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 1098955282677432332) (lf 15906726091) (lf 15906726091))) (node (node (lf 110511187435657) (lf 139651802751054) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653513) (lf 15033958428) (lf 11879653513) (lf 11879653513)) (node (lf 1062963874826322060) (lf 17047683264) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16712130743) (lf 936852086518841364) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035389073414974177288) (lf 1116987275251908624) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1450033) (lf 139650862923806) (lf 1450033) (lf 1450033)) (node (lf 1777815) (lf 1004396186398179364) (lf 1777815) (lf 1777815)) (node (lf 3473695) (lf 936852087592583204) (lf 3473695) (lf 3473695))) (node (node (lf 10671546515) (lf 6346436649659320827928) (lf 10671546515) (lf 10671546515)) (node (lf 30239992635415) (lf 1144013272941756460) (lf 30239992635415) (lf 30239992635415)) (node (lf 876645) (lf 7674584199774221926408) (lf 876645) (lf 876645)) (node (lf 3539285) (lf 1062957276816310340) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483134469) (lf 123158389948460) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 774711497837576220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893181639) (lf 1008919578308886580) (lf 13893181639) (lf 13893181639)) (node (lf 7449960527) (lf 747675607227482126) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624254603) (lf 864774701002719248) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 6346436652957855711262) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 116009886015530) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958573) (lf 91270202982438) (lf 958573) (lf 958573))) (node (node (lf 97317584773261) (lf 1144013271062708240) (lf 97317584773261) (lf 97317584773261)) (node (lf 105564995944616) (lf 7822194198753371848744) (lf 105564995944616) (lf 105564995944616)) (node (lf 14564368585) (lf 1071979318001647654) (lf 14564368585) (lf 14564368585)) (node (lf 3195179) (lf 1098981674312433702) (lf 3195179) (lf 3195179))) (node (node (lf 84122774184073) (lf 864785696656031768) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638497305) (lf 136352328155180) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925315) (lf 936852085713534984) (lf 1925315) (lf 1925315)) (lf 3277173))) (node (node (node (lf 1105927) (lf 954862087988478004) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 136350984929308) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399365) (lf 1008922876978036790) (lf 14027399365) (lf 14027399365)) (node (lf 893009) (lf 1098966279941685268) (lf 893009) (lf 893009))) (node (node (lf 11611021453) (lf 954842291477118992) (lf 11611021453) (lf 11611021453)) (node (lf 103915460059301) (lf 7600833264370896437278) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322158224) (lf 1004393985764278284) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178761) (lf 936846589766008882) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 1144024266179149840) (lf 10403094675) (lf 10403094675)) (node (lf 8929043885775664726162) (lf 1144013272673321000) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1007643) (lf 122608164405296) (lf 1007643) (lf 1007643)) (node (lf 3424567) (lf 1071960076816597034) (lf 3424567) (lf 3424567))) (node (node (lf 10671579283) (lf 7822230218754297856024) (lf 10671579283) (lf 10671579283)) (node (lf 12550824107) (lf 819754091852234798) (lf 12550824107) (lf 12550824107)) (node (lf 1876133) (lf 9002677717688710758412) (lf 1876133) (lf 1876133)) (lf 927848735286345744))) (node (node (node (lf 22541666230281) (lf 136352529596474) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061863) (lf 136351521865756) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906513099) (lf 139653010636858) (lf 15906513099) (lf 15906513099)) (node (lf 136905641320661) (lf 9002776801278559600660) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7600770206283894702214) (lf 6641584550441164013584) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707655931444491223180) (lf 1116991674238009374) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834406084) (lf 1062972117136277518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227925) (lf 9002776810074652622884) (lf 3227925) (lf 3227925))) (node (node (lf 117110136316053) (lf 954846689523630104) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996995733) (lf 1117009267095404584) (lf 103915996995733) (lf 103915996995733)) (node (lf 761885) (lf 7674476113383164837896) (lf 761885) (lf 761885)) (node (lf 3375433) (lf 103366038847538) (lf 3375433) (lf 3375433))) (node (node (lf 1288081172555022350) (lf 1144016570134511640) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953510047) (lf 16644571182) (lf 12953510047) (lf 12953510047)) (node (lf 16577781927) (lf 6567806579146423091212) (lf 16577781927) (lf 16577781927)) (lf 107214463729692)))) (node (node (node (node (lf 1597575) (lf 123158389833758) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079184) (lf 139654620971032) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663171) (lf 1008908583192444980) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 1071960074803331084) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454313395251101828) (lf 139652205404244) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831861259) (lf 123158724673564) (lf 58827831861259) (lf 58827831861259)) (node (lf 1695823) (lf 1117009269242888264) (lf 1695823) (lf 1695823)) (node (lf 17114783927) (lf 9003074038853966594068) (lf 17114783927) (lf 17114783927))) (node (node (lf 79724190736521) (lf 837748699420803088) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288719401) (lf 1144027565653606430) (lf 3288719401) (lf 3288719401)) (node (lf 1827015) (lf 116011094540324) (lf 1827015) (lf 1827015)) (node (lf 3195173) (lf 765703199876530214) (lf 3195173) (lf 3195173))) (node (node (lf 6715326495144419672198) (lf 6862945483724127797272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512781245968695318) (lf 1008906383632285740) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 942187) (lf 846770197561163784) (lf 942187) (lf 942187)) (node (lf 3490135) (lf 1071986466303623276) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 102265520603182) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 837761893560287260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486430125394151096454) (lf 139653010587700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485263) (lf 846773496498749454) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13624500363) (lf 1008889889078575120) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 6862945487022662680606) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465169) (lf 950352988990685192) (lf 5436465169) (lf 5436465169)) (node (lf 17114816751) (lf 801734202898137130) (lf 17114816751) (lf 17114816751))) (node (node (lf 114909770817673) (lf 1116992772810129424) (lf 114909770817673) (lf 114909770817673)) (node (lf 864788446778294416) (lf 810740295393460264) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711950553) (lf 116009885696042) (lf 16711950553) (lf 16711950553)) (node (lf 3457327) (lf 8707655929791062081578) (lf 3457327) (lf 3457327))) (node (node (lf 119307817394313) (lf 1008900884731887640) (lf 119307817394313) (lf 119307817394313)) (node (lf 1405154423310975000) (lf 1117002670293975084) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1597603) (lf 7674728314962298044424) (lf 1597603) (lf 1597603)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 139651064430644) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 102258474074140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 900825491073204282) (lf 14564335817) (lf 14564335817)) (node (lf 1657385143260282928) (lf 738671706507608084) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 25840603766799) (lf 6198817656675055681552) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915728511141) (lf 1144008873955655710) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728707) (lf 122608164110348) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 107764757299268) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 1117009265484791824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 1008906383363850280) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056413) (lf 116011631607876) (lf 2056413) (lf 2056413)) (node (lf 3359035) (lf 846774598292095024) (lf 3359035) (lf 3359035))) (node (node (lf 12550627467) (lf 6863008534118911098904) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 136351521865774) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16443547845) (lf 103364831576076) (lf 16443547845) (lf 16443547845)) (lf 734173610880778264))) (node (node (node (lf 79790579942186610048679940) (lf 113262583898190) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 900819985864507420) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906463885) (lf 123158725656648) (lf 15906463885) (lf 15906463885)) (node (lf 136905641074869) (lf 8707655917696434176020) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 927828394254614662) (lf 7600815242275805528080) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 26941189349415) (lf 7822239229252087496734) (lf 26941189349415) (lf 26941189349415)) (node (lf 9003002017000365523092) (lf 122606553661476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3473689) (lf 8707655926492527198244) (lf 3473689) (lf 3473689))) (node (node (lf 954862087250813074) (lf 6198817661073102192664) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573461) (lf 810742494416715820) (lf 134702322573461) (lf 134702322573461)) (node (lf 778319) (lf 7674485120582419595272) (lf 778319) (lf 778319)) (node (lf 3490121) (lf 1098976173398360114) (lf 3490121) (lf 3490121))) (node (node (lf 10671579279) (lf 123158188458008) (lf 10671579279) (lf 10671579279)) (node (lf 17114292407) (lf 954876376337989678) (lf 17114292407) (lf 17114292407)) (node (lf 16711983305) (lf 9002776796880513089548) (lf 16711983305) (lf 16711983305)) (lf 13087801372))))) (node (node (node (node (node (lf 155655) (lf 17047248924) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 1008916277894905880) (lf 123705863954585) (lf 123705863954585)) (node (lf 139650863120542) (lf 16644833326) (lf 139650863120542) (lf 139650863120542)) (node (lf 126459139653800) (lf 9002803818478277361676) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 84122371432583) (lf 15033983168) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342766245) (lf 900822184887795740) (lf 11342766245) (lf 11342766245)) (node (lf 15906513037) (lf 136353267843150) (lf 15906513037) (lf 15906513037)) (node (lf 9150688575524852891828) (lf 7674647256766074994708) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 26939175854089) (lf 774698303832293392) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026184060943) (lf 1008908581716049950) (lf 61026184060943) (lf 61026184060943)) (node (lf 581655) (lf 14161281080) (lf 581655) (lf 581655)) (node (lf 3440925) (lf 8707664933691781955620) (lf 3440925) (lf 3440925))) (node (node (lf 2080579607) (lf 6862900447727854010392) (lf 2080579607) (lf 2080579607)) (node (lf 846776247694688404) (lf 927836086473179180) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826975) (lf 792721504474628104) (lf 1826975) (lf 1826975)) (node (lf 3457359) (lf 9003074055346641010738) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 107215269986344) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 819741997224149020) (lf 417827) (lf 417827)) (node (lf 14295834821) (lf 954868686199095348) (lf 14295834821) (lf 14295834821)) (node (lf 893029) (lf 792721504877281294) (lf 893029) (lf 893029))) (node (node (lf 1006739467) (lf 684626310076760080) (lf 1006739467) (lf 1006739467)) (node (lf 129205167038635) (lf 136353266909212) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405666967755) (lf 1144030867409764430) (lf 131405666967755) (lf 131405666967755)) (node (lf 1007675) (lf 90170691354660) (lf 1007675) (lf 1007675))) (node (node (lf 114908697059465) (lf 139647640780816) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288670225) (lf 139653010407454) (lf 3288670225) (lf 3288670225)) (node (lf 2023575) (lf 950352991003951142) (lf 2023575) (lf 2023575)) (node (lf 3162407) (lf 801731996895559718) (lf 3162407) (lf 3162407))) (node (node (lf 10330428896601853558792) (lf 1008898685708599320) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968418983) (lf 7822257251347178405932) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 8707655911099364409352) (lf 1876163) (lf 1876163)) (lf 3195235))) (node (node (node (lf 10000375941) (lf 837768497676632116) (lf 10000375941) (lf 10000375941)) (node (lf 125906229469349) (lf 819749693805658140) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135164195684672269221896) (lf 1144016572147777590) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139654017663182) (lf 1071960074937548814) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 24740957921293) (lf 774698303697944592) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 1116985077168144414) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573321) (lf 950373879711924232) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 801737501433020464) (lf 3195139) (lf 3195139))) (node (node (lf 7674638247921714299016) (lf 1116994971833417744) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 92487031319406406334308386) (lf 136350716510248) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 761931) (lf 1062972119015325738) (lf 761931) (lf 761931)) (node (lf 3162419) (lf 9002812842170206535722) (lf 3162419) (lf 3162419))) (node (node (lf 972865490711117960) (lf 837753097467314200) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12685107379) (lf 1144027566593130540) (lf 12685107379) (lf 12685107379)) (node (lf 7315693605) (lf 846754804666581004) (lf 7315693605) (lf 7315693605)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 123157517459510) (lf 11208351879) (lf 11208351879)) (node (lf 1035920284480454790) (lf 16643375132) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214667) (lf 139650863153210) (lf 5302214667) (lf 5302214667)) (node (lf 16443662515) (lf 6494001592850987663380) (lf 16443662515) (lf 16443662515))) (node (node (lf 81605370723237347941498886) (lf 864777999537651728) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304007577741) (lf 123155905888286) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132995510293) (lf 1004392886386851854) (lf 51132995510293) (lf 51132995510293)) (node (lf 3293455) (lf 6272640672762163413028) (lf 3293455) (lf 3293455))) (node (node (lf 46732801187861) (lf 711652306021744664) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 1116994973444030504) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056403) (lf 1062972120760156228) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 1098975073886732336) (lf 3350935) (lf 3350935))) (node (node (lf 1279072873654468620) (lf 1144014371111223320) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105565801365684) (lf 139650190983214) (lf 105565801365684) (lf 105565801365684)) (node (lf 7986798631) (lf 6567779557548658819084) (lf 7986798631) (lf 7986798631)) (lf 927848735823216664)))) (node (node (node (node (lf 1138821) (lf 878300893987373086) (lf 1138821) (lf 1138821)) (node (lf 106113677861009) (lf 1008919576429838360) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953460897) (lf 864791196093300788) (lf 12953460897) (lf 12953460897)) (node (lf 7449960491) (lf 9002812825677532119052) (lf 7449960491) (lf 7449960491))) (node (node (lf 92918464454789) (lf 954876383787122766) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121808009) (lf 109964048269340) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906611341) (lf 139652205379668) (lf 15906611341) (lf 15906611341)) (node (lf 16712130803) (lf 936830091722686484) (lf 16712130803) (lf 16712130803))) (node (node (lf 44531361882121) (lf 864785696119160848) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026049777679) (lf 927847086958428190) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827033) (lf 130856850292846) (lf 1827033) (lf 1827033)) (node (lf 3359007) (lf 1062939679261130788) (lf 3359007) (lf 3359007))) (node (node (lf 10671562903) (lf 1008893188150378520) (lf 10671562903) (lf 10671562903)) (node (lf 1499191) (lf 7379508371979579588652) (lf 1499191) (lf 1499191)) (node (lf 1013431976714698912) (lf 1062937482117349384) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424597) (lf 134153036005432) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 107215270019116) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 123155905757212) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 7822320306140008218676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676909) (lf 1071944681774759950) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 684626311284719632) (lf 9597722763) (lf 9597722763)) (node (lf 1053936882281627786) (lf 16644833308) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297862) (lf 139653010849876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315707) (lf 765703206855852070) (lf 16846315707) (lf 16846315707))) (node (node (lf 88520417976457) (lf 7822230214356251344912) (lf 88520417976457) (lf 88520417976457)) (node (lf 106114751766673) (lf 6715389554328785485864) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973385241) (lf 122606687027238) (lf 5973385241) (lf 5973385241)) (node (lf 3375401) (lf 936852087726800934) (lf 3375401) (lf 3375401))) (node (node (lf 10330573028832560988168) (lf 6641602569237720039448) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813353) (lf 927847087897952300) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892547) (lf 103363220275208) (lf 1892547) (lf 1892547)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 107215270084660) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 927836086473162780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 139650863120438) (lf 13490512069) (lf 13490512069)) (node (lf 7449976881) (lf 87970862792724) (lf 7449976881) (lf 7449976881))) (node (node (lf 95117487743115) (lf 837748699420655632) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511147) (lf 6862963501421172195358) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399313) (lf 1004380791624548364) (lf 14027399313) (lf 14027399313)) (node (lf 3285391) (lf 1071953479075741744) (lf 3285391) (lf 3285391))) (node (node (lf 1204243) (lf 123158188392464) (lf 1204243) (lf 1204243)) (node (lf 133603213615283) (lf 7822230227550390878248) (lf 133603213615283) (lf 133603213615283)) (node (lf 679963) (lf 116010288349232) (lf 679963) (lf 679963)) (node (lf 3506485) (lf 882808892466692138) (lf 3506485) (lf 3506485))) (node (node (lf 3959660571) (lf 139648177651736) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 136354475638828) (lf 103916399648939) (lf 103916399648939)) (node (lf 1941733) (lf 666609714423037964) (lf 1941733) (lf 1941733)) (lf 819744752043212816))) (node (node (node (lf 7305658333200028598407) (lf 927848738104918074) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 105565196288028) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772278987) (lf 1008922877246472250) (lf 15772278987) (lf 15772278987)) (node (lf 7852564565) (lf 765693304271880212) (lf 7852564565) (lf 7852564565))) (node (node (lf 113810124972175) (lf 1144001176434622480) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884109) (lf 6862999530218191224862) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771093) (lf 950356287928270862) (lf 134704738771093) (lf 134704738771093)) (node (lf 3457297) (lf 765702100364902436) (lf 3457297) (lf 3457297))) (node (node (lf 117108257235091) (lf 819738698689249304) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 1117002670025539624) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956932425629850) (lf 720652915320127496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260741) (lf 1071960077219250224) (lf 3260741) (lf 3260741))) (node (node (lf 10551960965571011592206) (lf 7822257240352062128152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953542839) (lf 113262583201838) (lf 12953542839) (lf 12953542839)) (node (lf 1892519) (lf 9002749775282748817420) (lf 1892519) (lf 1892519)) (lf 136352529317912)))) (node (node (node (node (lf 1138823) (lf 107215269904414) (lf 1138823) (lf 1138823)) (node (lf 864779649745617040) (lf 1144030863785885720) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 614467) (lf 864793395116589108) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 882808890453426188) (lf 15906726059) (lf 15906726059))) (node (node (lf 110512261177481) (lf 123159530725460) (lf 110512261177481) (lf 110512261177481)) (node (lf 792726454291169416) (lf 16644571164) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062970472298791052) (lf 7822347338732888768584) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 17114783987) (lf 1062952876085444628) (lf 17114783987) (lf 17114783987))) (node (node (lf 10035389090457605750796) (lf 1144008873016131600) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 26941189365801) (lf 1117002669354450974) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728711) (lf 1004399484933111844) (lf 1728711) (lf 1728711)) (node (lf 3490079) (lf 1062952877159186468) (lf 3490079) (lf 3490079))) (node (node (lf 12282159251) (lf 756688303369289752) (lf 12282159251) (lf 12282159251)) (node (lf 65424633258023) (lf 6863008545114027376684) (lf 65424633258023) (lf 65424633258023)) (node (lf 827459) (lf 747672308692598792) (lf 827459) (lf 827459)) (node (lf 3359063) (lf 1071964476071067716) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 139651064365100) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 92362064068636) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490512007) (lf 1117005969365778484) (lf 13490512007) (lf 13490512007)) (node (lf 7449927759) (lf 846767998940528654) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403045515) (lf 7379382255796850196496) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131685) (lf 756691601904173086) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1004379691844468744) (lf 1712209) (lf 1712209)) (node (lf 893021) (lf 103365234393126) (lf 893021) (lf 893021))) (node (node (lf 114909770817677) (lf 864791193677381648) (lf 114909770817677) (lf 114909770817677)) (node (lf 97318323159184) (lf 1008900885805629480) (lf 97318323159184) (lf 97318323159184)) (node (lf 16711885013) (lf 950356289807319082) (lf 16711885013) (lf 16711885013)) (node (lf 3244331) (lf 6567833617236861780010) (lf 3244331) (lf 3244331))) (node (node (lf 88520954929289) (lf 7379472332187444281368) (lf 88520954929289) (lf 88520954929289)) (node (lf 11511025036863824265240) (lf 139650863038508) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1925283) (lf 1062952875280138248) (lf 1925283) (lf 1925283)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 123157383241780) (lf 1006706695) (lf 1006706695)) (node (lf 88858040197222780681601030) (lf 139649519812636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455598217) (lf 136354475720758) (lf 114912455598217) (lf 114912455598217)) (node (lf 892977) (lf 6272631656766815633428) (lf 892977) (lf 892977))) (node (node (lf 11610988677) (lf 123154966216720) (lf 11610988677) (lf 11610988677)) (node (lf 95119232770189) (lf 7822194193255813709854) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 950352989259120652) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 12617777208) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 1117005966949859344) (lf 12013707411) (lf 12013707411)) (node (lf 8929061900174174208146) (lf 6863008542915004121128) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608356753915930) (lf 1071979318672736304) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178809) (lf 1098981674580869162) (lf 3178809) (lf 3178809))) (node (node (lf 10671579275) (lf 1008905282778464280) (lf 10671579275) (lf 10671579275)) (node (lf 12550824091) (lf 105565196288046) (lf 12550824091) (lf 12550824091)) (node (lf 16443613413) (lf 738678309214519308) (lf 16443613413) (lf 16443613413)) (lf 123158389719056))) (node (node (node (lf 40133852274697) (lf 139651064479802) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663433) (lf 139650056749084) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027415693) (lf 139654621249594) (lf 14027415693) (lf 14027415693)) (node (lf 136905641320629) (lf 6567833605142233874452) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 927820697673220230) (lf 6715371526736136437776) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8707709976289488486540) (lf 1144013272002232350) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117540287063797563540) (lf 1071979316391034894) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3375385) (lf 6567833613938326896676) (lf 3375385) (lf 3375385))) (node (node (lf 117110136283269) (lf 123155503087640) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460787) (lf 136354475606056) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101305045) (lf 720654014831771656) (lf 15101305045) (lf 15101305045)) (node (lf 3408201) (lf 936846584397103154) (lf 3408201) (lf 3408201))) (node (node (lf 10805829787) (lf 900825488791502872) (lf 10805829787) (lf 10805829787)) (node (lf 17114341559) (lf 17047224366) (lf 17114341559) (lf 17114341559)) (node (lf 15503777959) (lf 765688906225369100) (lf 15503777959) (lf 15503777959)) (lf 100066497314844)))) (node (node (node (node (lf 1204363) (lf 136352529367070) (lf 1204363) (lf 1204363)) (node (lf 1008911880453030032) (lf 756691601501437980) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1613893) (lf 1116994974249336884) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 1098981672567603212) (lf 16846250155) (lf 16846250155))) (node (node (lf 7379454317793297612932) (lf 16644833475) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 90067113590792198824411146) (lf 136352864206876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 61028331806735) (lf 1144030867007111240) (lf 61028331806735) (lf 61028331806735)) (node (lf 16712130805) (lf 747687708834709540) (lf 16712130805) (lf 16712130805))) (node (node (lf 88520417992845) (lf 105562780319760) (lf 88520417992845) (lf 88520417992845)) (node (lf 3288719377) (lf 1008922875367424030) (lf 3288719377) (lf 3288719377)) (node (lf 2023647) (lf 122608164306980) (lf 2023647) (lf 2023647)) (node (lf 3227941) (lf 846770199574429734) (lf 3227941) (lf 3227941))) (node (node (lf 1253401) (lf 864783497632743448) (lf 1253401) (lf 1253401)) (node (lf 11437512781245968597014) (lf 1116992774689177644) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 106994141370981130044981282) (lf 7674611221371986198536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3539287) (lf 1099008064067895404) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9463472261) (lf 12886237230) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 105564390883356) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 139654621200436) (lf 1646665) (lf 1646665)) (node (lf 140203773452495) (lf 846774596010393614) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7453250302387237781643) (lf 1116976280135467024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 864783498035396638) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416017) (lf 1004399483054063624) (lf 5436416017) (lf 5436416017)) (node (lf 17114783983) (lf 93469226237994) (lf 17114783983) (lf 17114783983))) (node (node (lf 114910844559497) (lf 1144014370574352400) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 837761893560336424) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 116011094589482) (lf 15101272217) (lf 15101272217)) (node (lf 3522863) (lf 9002803834970951778346) (lf 3522863) (lf 3522863))) (node (node (lf 720660063086346376) (lf 1116987275788779544) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1531963) (lf 1144024268058198060) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 8707800026287440527368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375485))) (node (node (node (lf 10134560903) (lf 105565331415094) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 12885278748) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399305) (lf 927847088837476410) (lf 14027399305) (lf 14027399305)) (node (lf 1990771) (lf 846766899831537684) (lf 1990771) (lf 1990771))) (node (node (lf 43432789811215) (lf 6346391609265000529936) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318390243469) (lf 810734797835321374) (lf 97318390243469) (lf 97318390243469)) (node (lf 1990867) (lf 1004410478438940684) (lf 1990867) (lf 1990867)) (node (lf 3195149) (lf 114361827065936) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 1144030863249014800) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 1116992774420742184) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810587) (lf 129756533588076) (lf 1810587) (lf 1810587)) (node (lf 3391803) (lf 8707664940288851722288) (lf 3391803) (lf 3391803))) (node (node (lf 837756402512576650) (lf 864791194214252568) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115557187765) (lf 139650056749102) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443547813) (lf 1062937482385784844) (lf 16443547813) (lf 16443547813)) (lf 810737553325326360))) (node (node (node (lf 79791760605864921497911300) (lf 113262785462350) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 927841584031383580) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906513093) (lf 136352865189960) (lf 15906513093) (lf 15906513093)) (node (lf 134705544077493) (lf 8781442893991406600212) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1187857) (lf 7822176171160722800656) (lf 1187857) (lf 1187857)) (node (lf 26941189349391) (lf 1008906382692761630) (lf 26941189349391) (lf 26941189349391)) (node (lf 729159) (lf 122606687879206) (lf 729159) (lf 729159)) (node (lf 3490073) (lf 9002803831672416895012) (lf 3490073) (lf 3490073))) (node (node (lf 7822230218758660702340) (lf 6346391613663047041048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 819749693805674540) (lf 103915996881045) (lf 103915996881045)) (node (lf 778271) (lf 846758102933078024) (lf 778271) (lf 778271)) (node (lf 3539273) (lf 936852088532107314) (lf 3539273) (lf 3539273))) (node (node (lf 10671546511) (lf 136352327991320) (lf 10671546511) (lf 10671546511)) (node (lf 17114292383) (lf 136353266909230) (lf 17114292383) (lf 17114292383)) (node (lf 16711983273) (lf 6567833600744187363340) (lf 16711983273) (lf 16711983273)) (lf 113262784528412))))) (node (node (node (node (node (lf 155659) (lf 756694358199435294) (lf 155659) (lf 155659)) (node (lf 106113677910161) (lf 1117002668951797784) (lf 106113677910161) (lf 106113677910161)) (node (lf 139650460467358) (lf 17047486510) (lf 139650460467358) (lf 139650460467358)) (node (lf 136354878521512) (lf 801717703244398604) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 92919001325703) (lf 16644595904) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121824393) (lf 123157785034780) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906611397) (lf 139651802726478) (lf 15906611397) (lf 15906611397)) (node (lf 1103514964915290292) (lf 8707664924895688933396) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 44531361898505) (lf 6641602564839673528336) (lf 44531361898505) (lf 44531361898505)) (node (lf 25841409253391) (lf 1116994972772941854) (lf 25841409253391) (lf 25841409253391)) (node (lf 974871) (lf 14966587448) (lf 974871) (lf 974871)) (node (lf 3473693) (lf 9002812838871671652388) (lf 3473693) (lf 3473693))) (node (node (lf 3691192343) (lf 864778000074522648) (lf 3691192343) (lf 3691192343)) (node (lf 1098981675319574692) (lf 123156845412396) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1013431976714764496) (lf 87970057486344) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3539279) (lf 114361826410552) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7158066364012550996100) (lf 123158389915688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 837756396002066460) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 123158188687412) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693613) (lf 801728704132038670) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812045835) (lf 5829855753602429288464) (lf 1812045835) (lf 1812045835)) (node (lf 129204227498123) (lf 139651801792540) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405666967751) (lf 136354475917390) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114816755) (lf 103365100175396) (lf 17114816755) (lf 17114816755))) (node (node (lf 97317584773263) (lf 6715425569931664982032) (lf 97317584773263) (lf 97317584773263)) (node (lf 11215841098488869093392) (lf 139654621020190) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002143725928598) (lf 1004396186532397094) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3211559) (lf 846774597621006374) (lf 3211559) (lf 3211559))) (node (node (lf 10330573011789929414664) (lf 1116985076765491224) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282290327) (lf 1008908582655574060) (lf 12282290327) (lf 12282290327)) (node (lf 1876131) (lf 8781442887394336833544) (lf 1876131) (lf 1876131)) (lf 3228003))) (node (node (node (lf 11074117765) (lf 105565196288035) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 837764092583575580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12101460469257547055112) (lf 927847088569040950) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139654017630414) (lf 738678309751390228) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 9887580933094851559428) (lf 79167924437008) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 1144006674932367390) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858284177) (lf 1004417075240370184) (lf 114912858284177) (lf 114912858284177)) (node (lf 3219847) (lf 96767761121328) (lf 3219847) (lf 3219847))) (node (node (lf 7674638256168252850316) (lf 900825488254631952) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 92487031301390908245950482) (lf 139649251393576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1007709) (lf 1071972721200316458) (lf 1007709) (lf 1007709)) (node (lf 3195187) (lf 103365501976618) (lf 3195187) (lf 3195187))) (node (node (lf 1269787) (lf 105563317190680) (lf 1269787) (lf 1269787)) (node (lf 12685107371) (lf 1008922876306948140) (lf 12685107371) (lf 12685107371)) (node (lf 7852564549) (lf 6272559594774731063308) (lf 7852564549) (lf 7852564549)) (lf 878285499884830736))) (node (node (node (lf 13355835527) (lf 123158390030390) (lf 13355835527) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 17046028316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695947) (lf 1008916280176607290) (lf 1695947) (lf 1695947)) (node (lf 16577880243) (lf 846767999343181844) (lf 16577880243) (lf 16577880243))) (node (node (lf 87420906365067) (lf 7822131135164449013776) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915460010125) (lf 136350045421598) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 1004393985898496014) (lf 64327135043605) (lf 64327135043605)) (node (lf 3375377) (lf 846768000416923684) (lf 3375377) (lf 3375377))) (node (node (lf 83417800140907063963435012) (lf 774702701744455704) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 927847087629516840) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056395) (lf 1071979320820219984) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 882808892869345328) (lf 3547567) (lf 3547567))) (node (node (lf 10478164980977407000588) (lf 864793393237540888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565801365676) (lf 105565598990382) (lf 105565801365676) (lf 105565801365676)) (node (lf 1958119) (lf 738667308461096972) (lf 1958119) (lf 1958119)) (lf 954852741401444376)))) (node (node (node (node (lf 1204357) (lf 819744752982736926) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 1117005967486730264) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557105825) (lf 1008906384169156660) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040960235) (lf 103363488710668) (lf 16040960235) (lf 16040960235))) (node (node (lf 92919001325701) (lf 123159128334414) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879653541) (lf 113262583201820) (lf 11879653541) (lf 11879653541)) (node (lf 1062970472298791108) (lf 16644833472) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 17114800375) (lf 1062930883168108564) (lf 17114800375) (lf 17114800375))) (node (node (lf 44533509398541) (lf 7822194185559232315408) (lf 44533509398541) (lf 44533509398541)) (node (lf 11142328842871013457958) (lf 123158188507166) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1777863) (lf 1004393987374891044) (lf 1777863) (lf 1777863)) (node (lf 3408159) (lf 1098968476816965668) (lf 3408159) (lf 3408159))) (node (node (lf 10268893319) (lf 1116979579207270424) (lf 10268893319) (lf 10268893319)) (node (lf 31339772796967) (lf 7600869300864496861228) (lf 31339772796967) (lf 31339772796967)) (node (lf 1013431976446263456) (lf 738665109437841416) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473749) (lf 1099008059235991608) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630585349) (lf 927848737165393964) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 136350045290524) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1008916279773954100) (lf 1630279) (lf 1630279)) (node (lf 130307833233580) (lf 846766899428884494) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10403029131) (lf 6715299469142098378768) (lf 10403029131) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 17047486492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8191291231262545068174) (lf 139654621462612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250171) (lf 792724804620124198) (lf 16846250171) (lf 16846250171))) (node (node (lf 97316510998665) (lf 1008905282241593360) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751733905) (lf 6862963506918730334248) (lf 106114751733905) (lf 106114751733905)) (node (lf 5973286937) (lf 116011094556710) (lf 5973286937) (lf 5973286937)) (node (lf 3506473) (lf 1062952877293404198) (lf 3506473) (lf 3506473))) (node (node (lf 10330573028832560971784) (lf 6715389545532692463640) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813337) (lf 954868685662224428) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892515) (lf 936823494652919816) (lf 1892515) (lf 1892515)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 900818892459933748) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 954857684640038940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 1008916279908171830) (lf 14027399367) (lf 14027399367)) (node (lf 909393) (lf 103364831641620) (lf 909393) (lf 909393))) (node (node (lf 11610988683) (lf 105562780172304) (lf 11610988683) (lf 11610988683)) (node (lf 97318390292621) (lf 864785697058684958) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 1004384090159480844) (lf 15101206673) (lf 15101206673)) (node (lf 3293443) (lf 97867272749106) (lf 3293443) (lf 3293443))) (node (node (lf 3422724115) (lf 136352327925776) (lf 3422724115) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 1008905283852206120) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1007691) (lf 122607358115888) (lf 1007691) (lf 1007691)) (node (lf 3359031) (lf 936852087995236394) (lf 3359031) (lf 3359031))) (node (node (lf 3959676955) (lf 6862999526919656341528) (lf 3959676955) (lf 3959676955)) (node (lf 103916399583387) (lf 139653010522156) (lf 103916399583387) (lf 103916399583387)) (node (lf 2007269) (lf 846758103201513484) (lf 2007269) (lf 2007269)) (lf 105564056190992))) (node (node (node (lf 1122313) (lf 123157785894970) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 900818886352863260) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197963) (lf 1117009268303364154) (lf 13893197963) (lf 13893197963)) (node (lf 7852433461) (lf 846770198366470164) (lf 7852433461) (lf 7852433461))) (node (node (lf 113810124955783) (lf 6346436645261274316816) (lf 113810124955783) (lf 113810124955783)) (node (lf 6936768500368374268044) (lf 864790095105261598) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134705007206549) (lf 1004399483456716814) (lf 134705007206549) (lf 134705007206549)) (node (lf 3522833) (lf 846770199440212004) (lf 3522833) (lf 3522833))) (node (node (lf 99516071190661) (lf 837753097467166744) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363716797751741530132) (lf 1144024267789762600) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 761941) (lf 6051162634893771505672) (lf 761941) (lf 761941)) (node (lf 3293509) (lf 1098981674983522352) (lf 3293509) (lf 3293509))) (node (node (lf 1288081172555055126) (lf 1008908581313396760) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 12953542815) (lf 116561118134318) (lf 12953542815) (lf 12953542815)) (node (lf 16040911047) (lf 846767998806310924) (lf 16040911047) (lf 16040911047)) (lf 139651064201240)))) (node (node (node (node (lf 1204359) (lf 927848736225869854) (lf 1204359) (lf 1204359)) (node (lf 1008894837821472912) (lf 136354475474968) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1614019) (lf 7379535397975390371892) (lf 1614019) (lf 1614019)) (node (lf 16846282987) (lf 936852085981970444) (lf 16846282987) (lf 16846282987))) (node (node (lf 6198790635083801870468) (lf 123159530987604) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 17047224348) (lf 1400875) (lf 1400875)) (node (lf 1062970471896088716) (lf 1117005970707955784) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880247) (lf 1071960075340202004) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389090457605750792) (lf 810727101253926928) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288719405) (lf 7822347315643144585246) (lf 3288719405) (lf 3288719405)) (node (lf 2023635) (lf 116009483042852) (lf 2023635) (lf 2023635)) (node (lf 3522847) (lf 1071960076413943844) (lf 3522847) (lf 3522847))) (node (node (lf 12282224791) (lf 6641584554839210524696) (lf 12282224791) (lf 12282224791)) (node (lf 11437233557518980268054) (lf 7379517379178834346028) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 876647) (lf 846767998537875464) (lf 876647) (lf 876647)) (node (lf 3424599) (lf 1062963873886077008) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483200005) (lf 98966985670702) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 810740295393411100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 1008922876843819060) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 846770197963816974) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 7600743184681767469072) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 6641584558137745408030) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465225) (lf 122606285029384) (lf 5436465225) (lf 5436465225)) (node (lf 1711434936395595868) (lf 1071947981517602854) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 114910844559501) (lf 7822239221555506102288) (lf 114910844559501) (lf 114910844559501)) (node (lf 105564995944592) (lf 1116987276862521384) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564368537) (lf 1004399485335765034) (lf 14564368537) (lf 14564368537)) (node (lf 3309867) (lf 792726996664057898) (lf 3309867) (lf 3309867))) (node (node (lf 88520954912905) (lf 7600833261072361553944) (lf 88520954912905) (lf 88520954912905)) (node (lf 1405154423445291048) (lf 7822320301741961707564) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1990851) (lf 1071960074534895624) (lf 1990851) (lf 1990851)) (lf 3449251))) (node (node (node (lf 2617319431) (lf 123158390014004) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 98959536537628) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14564270277) (lf 139653010604086) (lf 14564270277) (lf 14564270277)) (node (lf 7315529777) (lf 6493992585651732906004) (lf 7315529777) (lf 7315529777))) (node (node (lf 774698310208405636) (lf 136349105750032) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125925) (lf 1008900885134540830) (lf 130303739125925) (lf 130303739125925)) (node (lf 696403) (lf 1004396184787566604) (lf 696403) (lf 696403)) (node (lf 3227913) (lf 114359947362360) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 1144027564714082320) (lf 10403111059) (lf 10403111059)) (node (lf 8929061901273685835922) (lf 864791195287994408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810643) (lf 14161510456) (lf 1810643) (lf 1810643)) (node (lf 3211577) (lf 9003074050948594499626) (lf 3211577) (lf 3211577))) (node (node (lf 12550660251) (lf 1116991673835356184) (lf 12550660251) (lf 12550660251)) (node (lf 12550758555) (lf 954862082686615598) (lf 12550758555) (lf 12550758555)) (node (lf 15906676933) (lf 765699906978791436) (lf 15906676933) (lf 15906676933)) (lf 136352529252368))) (node (node (node (lf 40134926016521) (lf 109964049014856) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174537) (lf 837769590141796380) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906463941) (lf 927851487286640712) (lf 15906463941) (lf 15906463941)) (node (lf 136905641205973) (lf 792714902036152340) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 927828394321764490) (lf 6862945479326081286160) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8707709974640019669132) (lf 6863008537417445982238) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406036) (lf 950352989795991572) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3408153) (lf 792723698129174564) (lf 3408153) (lf 3408153))) (node (node (lf 810731505810817156) (lf 136349642620952) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 139653010489384) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843421) (lf 6493893499862860808200) (lf 1843421) (lf 1843421)) (node (lf 3424585) (lf 1062947375842525234) (lf 3424585) (lf 3424585))) (node (node (lf 10805829783) (lf 927847086555775000) (lf 10805829783) (lf 10805829783)) (node (lf 17114341535) (lf 954873077803057198) (lf 17114341535) (lf 17114341535)) (node (lf 16711999689) (lf 846770197829599244) (lf 16711999689) (lf 16711999689)) (lf 107214597963804)))) (node (node (node (node (lf 1335435) (lf 139651064250398) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 774706000279355420) (lf 303139) (lf 303139)) (node (lf 11953940559313576148996) (lf 1144016572013559860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772246187) (lf 9003074034455920082956) (lf 15772246187) (lf 15772246187))) (node (node (lf 7379454317793767399558) (lf 17047486627) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884532267570048622626) (lf 139651399090204) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100948774286038799349235726) (lf 139653010751560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712114393) (lf 765702107344224292) (lf 16712114393) (lf 16712114393))) (node (node (lf 114908697059469) (lf 954842291477266448) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941055115281) (lf 1117009266424315934) (lf 26941055115281) (lf 26941055115281)) (node (lf 1826967) (lf 1004417077119418404) (lf 1826967) (lf 1826967)) (node (lf 3260709) (lf 792724797640802342) (lf 3260709) (lf 3260709))) (node (node (lf 31337759301641) (lf 7379454317788934766616) (lf 31337759301641) (lf 31337759301641)) (node (lf 12282388647) (lf 1144014372453400620) (lf 12282388647) (lf 12282388647)) (node (lf 1892581) (lf 792708304966385672) (lf 1892581) (lf 1892581)) (node (lf 3391835) (lf 1099009163579523182) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 13087801390) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552453) (lf 900812289282998300) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 864793395250806838) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696983758) (lf 103363622928398) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1155085) (lf 1143997877899690000) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 7379454321087469649950) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448521) (lf 122604673761288) (lf 14027448521) (lf 14027448521)) (node (lf 1148555360443678942) (lf 103365502828586) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 114910844690577) (lf 864793392700669968) (lf 114910844690577) (lf 114910844690577)) (node (lf 32439284441139) (lf 105564390932520) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711885001) (lf 950367284923760682) (lf 16711885001) (lf 16711885001)) (node (lf 3178801) (lf 801734195918815274) (lf 3178801) (lf 3178801))) (node (node (lf 972865490711134356) (lf 1144008873553002520) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1414197357163462682) (lf 7822347323339725979692) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1876069) (lf 8781587002582412951560) (lf 1876069) (lf 1876069)) (lf 3391869))) (node (node (node (lf 11208302727) (lf 107215270101046) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 109955994992668) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270217) (lf 954868686601748538) (lf 14564270217) (lf 14564270217)) (node (lf 7852679219) (lf 7674584206371291693076) (lf 7852679219) (lf 7852679219))) (node (node (lf 43433863553039) (lf 711647909048991760) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304007577765) (lf 837756396002197534) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 1062972117002059788) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 129754989854828) (lf 3244301) (lf 3244301))) (node (node (lf 29139004497941) (lf 136354475409424) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 864793394311282728) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056415) (lf 129757338894444) (lf 2056415) (lf 2056415)) (node (lf 3440955) (lf 9002812845468741419056) (lf 3440955) (lf 3440955))) (node (node (lf 1279038238836817932) (lf 7822239225953552613400) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557187757) (lf 105565330522158) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369543845) (lf 6125057699778824273932) (lf 15369543845) (lf 15369543845)) (lf 819744752580083736))) (node (node (node (lf 79791760605869319544422404) (lf 116561118781524) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 123157516566556) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027366541) (lf 139651400073288) (lf 14027366541) (lf 14027366541)) (node (lf 1117027414004498644) (lf 9002803822876323872788) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9346855575561) (lf 1008898685171728400) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060971) (lf 1116992773749653534) (lf 61026184060971) (lf 61026184060971)) (node (lf 974937) (lf 116009886548010) (lf 974937) (lf 974937)) (node (lf 3522841) (lf 801730897383931940) (lf 3522841) (lf 3522841))) (node (node (lf 954862087049461892) (lf 711652307095502872) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702859460773) (lf 837764092583591980) (lf 134702859460773) (lf 134702859460773)) (node (lf 1843423) (lf 7674512142180183867400) (lf 1843423) (lf 1843423)) (node (lf 3359055) (lf 1062952878098710578) (lf 3359055) (lf 3359055))) (node (node (lf 8191075032088930599054) (lf 139650862874648) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114259615) (lf 139651801792558) (lf 17114259615) (lf 17114259615)) (node (lf 16711753897) (lf 792710503989641228) (lf 16711753897) (lf 16711753897)) (lf 15033720860))))))
set_option maxRecDepth 524288 in
private def p27950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e048178db30b7e08f4051801d16fa0edc3048d991b3a088c018826b044e0ba46de860b05421ccc363872704ae0e341e2834ea05f16fc5c0823d16fa0edc3048d990bc2178c6df801d1fe6089c5ea902f069e40ce1aa85b120630fd4320502f803a0fb4814c3f106a640362d8864097030edc5be860917011b063608008970300c45c08db30816362a5becb7d204e36625bed00d1b5e089c5be838f1b560f4c1548daf16fa0e3c6d583d3071a4034113801d06ae16c41554b7da01a00c41db8da316fa02c405b8d73028a35ec080830112092df68068031076e368c11382a9055a186c6df830317020fb45be5027850a16fa805c615055940260808326868b08841c783448e8b1cfc19346c58d8a00222e0c5d90c5d12266b98ff3076e368c6bd814502020c0448b447983f2362a0e2c1fd01e100c61db8da3006217646de8db3057236742d082b3044e0b146b980b1078e0aba018cdb305660edc6d1876d1afe11e401880391ae636ec2458dbd057236741db8227198a331c058848b038911e6159876d1afe0edc6d182270e8a36f416282b91ae63674023824f06e236ac1bf8dc101620edc1138cc5198e12242738478891336f42e080b11fe60edc1138cc5198e1b3480184799b7607162448479038a186c7d3474585661db46bf8ff3044e1d146b98047049e0dfc1b88dc11b5640242458dbb0b8e1b34801500989ce122c6dd50038826171c27384228edb089c025837d049d1d1615983b71b460adc8014477890e11dc2b645bf9fe60edc6d1822720120acc7f68dbb082616fc12582490052011c0258d731afe0adc6ce8db320160dfc6d590291b8116fe80482b31fda36ec2098ff3076e368c2df85d90bba36f46e082c51ae636cc813837d06e235fc6d584e700721db237fc7b90e891b4636886fea05b159c24a5009a01236ca033c0670a4d40ae0358526a04b179c302501d8bce180a3d9c7a90f6540261139009008e0b9c2e9824aa01340941b88dab06fa35fc8048dc11fe635cc018901d1fda36ec20990298b8e139c3b6c4230d9b197c3b686cd0f6619c280ed02506fa35fc01883711b5608941db82d305d20f8c6ce901d1b7a182c05482a10e621b0c36d8da301920c9459f50258ba64092813c227008e0b9c1235025a012370480a8dbb0b8e104c1138249049a0b4c17382e90052012c6ce901d1ae636f46bf82230152182c27382a108461cc43dc8768a047019413250218f761d0280fc26104c600542d482b0a0131774113900904920dfc6d9501d9b3a0edc6d1860905fa40740328d7aa03b36741db8da3044e182417f82650be236fa7f2c2271fc9406680c8dbca0371ee4392501985d236ca80ac227009e177c1264ff39fe636ac6d7900920291ca63658728a02f011c127501586b2089c1ae835f1afe370402585dd049d404e20c8067095617bc21d4ff39fe640461e28db28c271844309856ca01f19546de429f85660edc14f8da29fe73fcc6bf83591b660554113834f009605dc0bf81910a6e070c20583e4a01b0b4c6d9500b808e35cc00683b71b46089c1628db31b7a3fee1e68ffa9feb089c2ee8665049e003c1a94ff3a0123fca14fcff5053e35cc30582eb1b7940261db8db305d236f432a8da29fe736bc1b58db31fe637027fac0a9056e0a727f9c359044e40221dbc2271fe636bc7fa8d7f076e0d641ae836b1b5636cc6e090098bba093c00783c51fdd401e39390058f761cca1dbcff3044e0edc14185d30496002c2f682649fef0a0c11390050496167c2d08ff6a00b002c00682650b520ab21a1c14f06850ede1db8dc10bba3fcc1138db306fe0a3c12450039b3a400630a862e9fff16c43174ffd882e013c2ef842c9ff7185415743b79b320a3c7f983b71b56089c2e9824906e236ca3d8c7b90e610ede1108ff51afe3fcc6d7814f0cbe0e3c1a387450d861ec41db8fed1b76171c2738670876f36bc1c782210cbe3fd46bf814f068e1d14361875504d60eda7fac04b1fe6089c7fa85d3049d3fe600283469fef099400a82ac9feb0df46d94499878a0d52249c4990ab2124a7f9c2db1b653fc60fc82148dc31e84370476b8dbe1ed43b54fef8cca0d527f6c227009e177c1254feb881a362a7f4c7b50e391e9e36587a70b393f9e30d82ac9fcb0d3c1a8800f0b46093a7f1c5750a6216227f0c22300b20c1c12c4fdf8dce3f763e2870c9fb7179c30040f98ba2180207bc0f7002a03e27ecc9310cde256a7ebc2950ba618027eac6650b9e19fa7e9c0b70c2a0ac27e8c5f11f9f183c32447798f5e1de2304cd991b460bec6ce46078c12167c3034fcd8afe136429885269f9715fc29d858a9f9315fc2608fc788ce12ba772c221043e088c772445781620b3c06b444d88ae11342934fc58c36190a7e1c58308091abe1ed86ad8d5e1ab42de4fc18c32185c2b6446d88da15b430b84b28a8315040e04fbf8a82070a7dec7c10f153eee2c185270d7215b27dcc5390afe13147da85590b0d3ede2c0843308ce12fc2574fb5886615fc26284ae9f6715fc26585770b0d191e30d82b08c8b191c2d486449f6306b47d7c70d0f8a1bd21e8c54303850f3e0e683be838b0f3c15783d10ad906f60e2851303790f3e1e780b9055d3eb62e786009f5715f40e48fa9831207ba7d3cdbf1b7a19346d14fa5815e02cc2b64fa382aa0d4a7d0c21f046d) (q (ReplayFast.packedGroup 6 0xcfc1df4fa78a863e9a808c7b70f193f9e27581a91fc71e2c3e086f69f8f13ac3c687b70e0a078a7d3c203031a06fa6dfc5e70d7d36f60c881be9b5f037408b4d9d89b219dc7e085bc9b331e8c38a47038f821c0a6c9c1e31af71c343e287009ae715fc7f14cc78d1e2cfe33d8b298a6a1a82410c431088908de01d82368e6315e421284f48beb02c47f345f38bea17cc29347258c3619020edc2290bea076a0acc5b10b6a05641aa46fd8b6a16a402f82648c131e8c37e45e18162035a2dfc5cd0c05166e2e7860289330b448004479856618ba14fc5d50c5d08ee3988d990b7e404424c859b0e321ee46d780311b2608ec6d182791ae6367414f8dbf052a18244108b290e4a08b410f8b3f05e2183c23c82590bc2190435e85cd0b7a180c30286650a7e1a8223cccc71af636bc0188d930476368c13c8731052a16fc6b986091652404424c859b167e0bbc056871b0f761d0419380fd00a611e26b9ccc71f4e35ea663c7311b32404424c85bf0b361c643dc87251b5e00c46c9823b1b4609e4116821f0602164402c8d9d04b2178c6df8647016236f46b94731a02212642df859b0e321ee4398822d0062364c10f8cc7073e1b1c3618dbb056235ec6ce85931b7e17c4134806b1f8e190a2dfc23b1b4616fc6d94dbda02212646d780311b2608ec6d182791b792cfe5948b3b07c62cfa6dec2c10202166c6de83269f4f404411d822d016e3f4c3238fa69b7b408438d4dbb8bda36ea2cdcdb31b5e00c46c9823b1b4609e46de859aa01f1d1c1774fff8b9a18ba11dd011047636ca7fcc0b90ad93fc630a82aa9fd702c415446c3845a1b0a6e0c5a90c5d362e29f8526998b150c0e0459b8062364c10f8235046617242cd8dc0847708ec6628d8a9b7b00c46c9821f06ea0dcc6e08d7f0b9200dc11c4dbb80ca09a2662c40f07cd2f4e2d18ffe8edf17342f682890c0512666d780311b260d9c1b48d7f16fa370211dc4991b660b346ce82e11ae600c46c9803305c636f42e2823b056636bc10f8cc5198e0f142048feb1b3209bc11b87190e421ee43d0829f0ede36fc2f38bd31fe236ec1f2837506e637048018d7e9fe31744226860107ca150c1b981c09fd708b41cf85ed0512098a24ccdb3047608b428885250cce07040aa837309312f4e0c683a108012df6116900e8e67176c340429f8c1a0a7a38ec60f05ed164e306830b01560a8214ec5ed0512408a11dc29d1b3208ec032822d073e0a24130423b853a36645e98d9d1af608ec1858dbf0be20a247fc423b97a636740558db3053a36645e98d9d056636bc0188d93043e0b8c1708dbd1ae60e7c20485c50c1600cc15087350f6a1c7411d8237075a2f7a14ecbd31b3a0acc6d780311b2609bc7f58d7b01560c1c02c859106b20d9c1b48d7f1b8236cc332829c8b230164183821f0b2609642c88597046a2df47fd4593843e1c9439387b90f761c6439982350b263fea7f5cfeb1fe2362a80bc5e70c81403e0aa837b1fdd1d5e38d87bb0ead3fee055830705410a7e18485e3053d3fe6116839f04c53fc60938ff09fe707e42004dab8aea13da5e9c2cd1b652e0605b82ac8847104c211447988f203c25bec7b10e312dee3d0876e8e93406c38c474788f612342b6473f82aa1b2e02281768d8f08b42d485b104d2005c1ab46c3802a007413485ab06ad0a760aa822d0062364c10f8fa306aa0e341de83cd04aa36743939005053916fe11680311b260acc16082b5058635cc6ce8dbd01623fea2cdc0311b2600a401d80371b7635fc278815502fd12262998526876f173c302429b809a13c40bf41db80d6099a0ecc60f0c5d00c681380308147076c0ec802680632df41db86091b32367411185bf04d636bc2e98b81014636ac1c782570e4e1b1c39987471b660a6c5be8d9d044600c47f982270eda35fc0a783470b36197c1508dc101520dfc80b8d7285372df46ce900f0e91028e0518b7d076e18240188ff3053636ca14fc2230e4a1cc412c800305410a6e1b88b7a8147028c6df83b70ca2368a051c5bf047a2e041db8b7d0c1236646ce8223006209ac2f380a3071a095c39287270d861b1c39f8733053e0ef414d8d7b01560a843058dbd05d6122214dc38d0b7e08f45be83b70c123fcc1138bd317aa005c81940a3876e2df43048d9d0446028c14f86cb053640a2365cb7d076e18246ce822301461b2a36ec7bb0db9028e2df83b70bce08f45c080a316fa18246cc8d9d006209ac7f98da3044e1cc439986c30d8e1cfc3938fe11af60c9c07e901897030edc5be86090b2e2e0481487310d861cfc7fc502996fa367411180310542403e0548d7305ce36ca7fccdaf1b323fe41c78dab071a16fc5c0823d0bc636fc2f080a316fa0edc304803104d63fcc6d18227064e03f480c8d7b0202403a80ccbd52032005c07883f707de19042d88350a03340a41a74ff997020edc5be8d9d1b463fe4054900f9ae60bac8074ff98b7e2e0411e8d990b2e2df41db86091b3a088c018826b05421cc439986c30d8e1cfc393825500a601646bd8bd381462df41db8609006216fc1358ff31b462f4c1938bd501fa0fcc078474996fa367411186cb80620a843059018814736bc2df8b8101462df41db86091b323674111803104d63fcc8178dab071e36cc1748dbd0c160a8439987350d8e1b2c393874904ae09542cc8ff8a05f) (ReplayFast.packedGroup 6 0x10cc23047c194921c345d9853517621eee2ba8586832b065401347b98ce636723dbc57b21511ed629b90988f5f15f459847ab8ae22cb2366c35f0d991ea62b9904888db160423647a58b0a3f0a11bc5cb046d1e8e115901e8f430b3c7f5479f84563fc23cec2211ff51e662e18422868708941a141f18afa07c212ac22104a90d1e112834684b3088412c42578442095a150c22305410a8e11182a2883f104c20f44218826108211ac21f0469127e2bd849e89d7135c27544e989ae13a20f6c57d03d907ce2be81f2894715ec25144a18af6128211cc21f047108ce10f82328d931e8c36447098f461c223bdc7a30ef500263da80088de71ed437946d78f6a1b5a2cec7bb0b391b163dd86c48e371eec38d47398f5e1ce2376c7af0dd91e5e3db87968e971edc3a545558f8215523adc7c50eb51d963b287aa8ee31d943b846e58f421b9236cc7a10db11d663d487588d831ee436046e38f721b8a2cec7a50b3915563cf85548a131e64284479b8f3a14223cbc7970a111b263cd850880131b24004425b8442096a0f7c57d03dd410e00e835489e714cc2bc84f29b7f160c6df50038afe410a7e3c22d1f8d00e601c90029b7708a46dd45938446164a5c0c22b1701408e11490228beb08ac2fa4fd384563f4a7f7c22d1fdd3fd61bc8ff4a15b17c47e246478456191a127c227049d0936113824c885b105c216466989ba19a20adc4df02b5092611382488497089c1254247844e091a133c22904cd09a61148268855308ac154458d8afe16322c5c57f0b1516262bf85888b0f15fc2c3426584520992131c22904c50986114826089f7136427d44f589b213d227cc4d909f112be2c084ae8b1f15fc2c7443b883210ea158c22b05610aae11582aa855f08ac15742ad84560ab2258c581096112b62c084ac8967160425946bf8b061afa1aac22d06a90d5e116835686a708b41a9434f845a0d3a1a8c22d06a13e8e1168fa2a15706441e841ff8b0a07fa84bc539212d40fe34a903e853b08a414e4ff785963fda7d9c5391f6542a60f68551093d429e2338494a14b04ec04f50a3899a11826dfc6991b7d42863868bb30a6a3eca84fc5810866149a84ec36b06da3c2284dc75d0e1d42660df81c302da41720eac58503a940be22885268f1714b40e481850afa058426b857309d640bc3c5470d97661c345d8853f1f65425e2bf857709961622386cbb30e1a14ec5d8506f8ae607340f1470d975e2eac5d9871517621c3484b89b28def1dd437b81a70a0a06142248acf097a41ba84bc07902c215fc29584d70ae615dc2c384b509822eb45da84310d1e11243ba87c10f16424427550818cde2caa386c71517562ebc5d8857f0a564084102820f159e24342be81c9064a12f403b90810f8a15dc386858709822eb406e81f0a04315fc81050958ba61812849c1910381424633586a09ae7132c6b94b2b8ae62caa847cfaf03494236233908b8aee13042474b398afa06140f74777844e2ce23b3c7b70eed1c2e3b3870aa1130ecc5c550378c4640da843c31904a63aba842c7770f6e1baa841c43108911cee3d7873b062142063b986e70892045c217843101b23f245d6507f8efe1b9a83ec5430d4141ee2f585269657059459550798d1e1a8283bc16503c541d61b281e28d9f00243d086cea0e717342de507189ae05742754fa9812606f23bcc57d1f511ba638186e88df71de437d47918f461e42377c7670ddd1dfe3e2877ea01700f406b41af8456402a0d2c1af0a020692837c2091219416e2bf820520b5154e2a9854703c513ce26c84f28e63136439847ad8f5e1eb2836c5130a4a1a8259bc52d166d039e0c68585040207fc0e181bf01ce05ac82e473d8ece1cf2835c7af0e7541a60b081e289ef136427b41a98ae6057c8248b330351419e0e69048a0cb119c2b650638afe416a830c4a901ed417e0498fbea0bb022c042802687370e6c3a8c3bf0ea21d763e0875c8e9f1f143a7505b8a7a162a82cc4310f2b1f143ca8508a0af1a5434c85bc8f0b1ebc3c2505580ea06b259bc16103511c5638a8b36a0a70cfc1e744f782e613da828c4dd0ad9413e2f68604a09b3e94013504b8d261a82824c15f03c5411e03a81a69673174c12447158e2a2ce26d5c4d91b551c5e3b38716a08b3b5477183691d4d410e2bb84cf0b111d4e3db87528df31edc37c4b358d221a342de47158e2a1a3c350853b1669410635486a70b7940fe26e86a70cd140f61858f6ca07713642bc84f6a073136427b44f3884a13ca81bc463092d40a626c84f29f8f05541a74faf83c62cce38186f6966307240c28d9303dd2cbe7d781a881430614814409f813e002c0504ab38bce28ce2e686048e2b1c54598478d8cea19e42de4715a06e1c54559820b16691c56519878d166619ec38a478d8afa40dc335878d16692cb60b08b2b89ae3f1a38acb3907e22cbc3528b2b039e15f41fa8b2d1f520cfc38a83cf0f461d8a81bcb390b062cd429d9020a04f150c0df4fe7875e0e6a4c9c5431b7907560ea80e703fd23be29684d71fcd1e360e4857109ae15fc1099027042223bc4c9852d030a13ac3c5878d0f821edc38786f70e0a07b40d3903581fe0782819c1cf0d4a15f40c4833f077e1d74817c7c10e1e07ba3dfc7c10f7d40a62be81cf03dd0dbe19f836ea04f14ec0b08993042240862bb858aa033))) (q (q (ReplayFast.packedGroup 6 0x1c3a398c5310aea40a43989038a2732ccc8374731809a05da299c5330e6144de17e83051d8544d6022804909e92ede0238bb6a26702b407a51318ace123a897ced11c9e0d84753512d867e2c1a391c723083d064e0e981929733061c5cc51258aee4492895c189224710c48915129830e061451250598af64162893c53909a2163a892c4cf0b1923be0b188eea2470384887d10f03d9448603a8d889aeb10c46ba4fe99fd21b7a3a6c74d06dd441e883912322423ce2891c2b5058237da890c2bb1c01441e77c91071ddd447e15a82c31ea1447615e8f6aa20f0adc6f450cb82a2066a81ac04b1b8717741274b2f830a2cbc59c4d7580ea432a227c45b089e149a5e5c5eb0bd2149a5dfc33f12712ede2ec82eb049d2e962c28583080d2e660c28afe91df15bc47741af85b206ba56ac32905f11e4615285bc8e9b1e443a649b9a00a1d024dac1cd0ae60792384cdc31aea042c71241a9875e06a20c0c7090ec505ee0c0800f02f523be0c3866f11dd259e2f68268918b1c0c8374771918a06943b88967179626e41058ad50426243c5e485730a760fc41fa868f174a2e6435290d50e1e1c4c3df86ed0d4215dc7d9866b0b0e2edc35b84b5098201d432a8daf177d259e0d288c50ee2259c4da83f5137d26d60d288c50ee2259c105821313692dfe29d904a936f06140e4852d02c215c46d384eb0f121e4c7ee870b206a07b24dac1a5136a0fd456d49b5834a0fb44db81850a5a05844da8ba920de3ecc3828bbb0df2411a4dbc913136b072429681610ae214ec34986a10cd613ac3c48fdd1671259e2b8820b04262dfc455897d137a26fc29d83f1220e26c438787130d4a1efc3c290790aee3ecc3358587136a1adc25a84c10c96259c4db4b7f8416084c29681610ae2444456d8ad907e21a3c29d8b7ea23719ac83c50cd80ea3ebe7d781a6972b1c0c0f14b7f96fe43343504b7f8f121e4c7ee870b20de2b345ca890b030a2dfa88cc431219544268848700a22f011c06b47718ee22f3288ac31d022d1dc65e389bb222a06943b883f315ad444e25484d28ee344543b888c5034a2b5c5cd82071222445c8898ba6a22f061c0b0906f0e0a1be459b81a7076201d438a85ff1771170630a85c0a22b2f1c46291111375444e1f88bcea22305842b887aea21f430425148ef875e23ba886c0b10559293e20d856c9497177433f4a4781c207b2522c077022d259e21880dd094523160d28a51149e082c10988c5148a0fd452a48c5834a294c4b3852d143e231452a8fb3149612f403a853b07e2291c86a87110ece11242bb84310b0e1304526510b863a036c08b4b7f976a43545bf51099fba4352883c3f1136243541fa89aea1a7179c2e785bc976b036c0f94bb3a0821afa5d8c1cf03e12eb6023824e97571754567c60f0b7929264158bc0921b037486984a0905b03740f64771978e14b44dd47238ee21c8a0d2cbb1034a14f43869020905718f431d85bc8e1b06945d88205159e083c486853d0aee161c2608bad01ba3ecc5d58431096a29240e4882b105a2ecc5da90790d1e173c38b90410d5617e42f583e70e2a1c3419d8fcd064a01dc0da8da08e2f1afc3188717094544160e481eea20710ec29347178f0e1c5c0f851018d0619bc0b28e98a1ff173c7d690fd8b561a02235c46b092d43ee3318680a1f3063c04d50f7815a035a87ac5eb1f5943ce0c881c2a1e310cc25650ef810e063c66250ed8a4a06fa875c569092943a62ed842ca1cf03ac01345d7885a175c24a50e580ca09a2871c0910379438634786bea1bf02440e150dd8a1e148c0e050db8bfa16f27eac3851faa0e2a86cc5250385435e0c681c2a1ab073c3bc50d38aa207b27f8c5311fe1434638181e0834b2ecc0d28bb1219f15dc7e550cd8cd613aa865c18501ba069c864c6f90f6d42f621880dd21621eda6d3cda709d542c63b384489743058c6d387c0936714e42c547c18ade058c33784ea8efb159c24b46f7808602620d2cbb3216242f452489b30efa24340d28bab00ea1f045da86f707fa2e82863c099218b005c0bb46f78a5e41bc38186f6a1871afc31881f3094243063c28712a0e319ac83850bf808600f424950bd8efa085285dc04501ad42e634b834b0cd142de01f8098a16b00740bb50b38efe128a3dbc7110f061eda858c77d043942be21984aea15310c424f50a188d215b20d2c1a50bfe2eca0cac1990329426629d8586975f06140e481ec8f8305845d785790f81422633586230d6d412623384ac8d1318dc25146838d12168c341501f8a76163a7fdc551093d064e0c9815a9fd717c41344fe39f82190a11dc23b00620e1a6d3cfe3034d1df63be8bb29b4b15d429885869ae7013c2ef824e86ef0ddc14283aa9717119c25747c18a6a05740af8b8b20711eee0e48b388efb3fac5d8853b0da315dc2c341a5834a1c544d987c1121a01cc524870d06760c946c2809f1ae62ec20d2c7c114921c345d98535043a069425a87ba834b1f0410e89b314921f048508bab0a5e027c7fd870d0aea1c54486807317660cec19284c1175a10c4224877d0da2069423e84291b4a181432585e71b4d3fee524870d176614d43dd4ff18aea162a3e0c7c11fd7133c5d841a58a6a40a40d284f4971719ec5c54fc3807e010c27a4d9d83322cc60308526965b10a481441a582ba19ec84481a48f8b) (ReplayFast.packedGroup 6 0x18842de4d0d8b520ab2680c047229133f605882a899f3174c67ac047049533ce09380f699d7174c14880410495339e1458cc899cb34741638d5e99c71c8436c807a99c316042bf845d024a134a66fc45d2049337622e809a96832d046a78d1504de34aa5a0cb411a1e09e46964b4184e609b468c40538b06161402983e3168132fe3b39082997b17c41314cb780ca09823a0c5ed2045141e5f680dd1239014e3a08d590f4a141c0294349807e026a029c7a500a616142c1840508060d2465e851f0a3a0eac1358d1d04fa32da65ec053199a141c65c8139198609f468e4cb9997232fc6a7826f04fa32f265cc26b1a2a3464139827f1a1e1ca465c4cbf84d609b413c827b1a5a1ca465f4cb78e5232da65ec26b1a561ca465e4cd180be0992667c5ed04c5332602f82608c931924664474180a635643a18d530e8209cc6984743881a342a283c0530596141c698874184d6354c6ac827f19861ca602f855f8bda0992283cd5304e63562029d17b19a2157c02980bf05660d6411e8ad506520bbc4dc85070e5233d43288cee8e531ca48b587210dc200cc0528741020203223a0c0a50e5245ac39086e10e32406c0198d55196a34ac1458cbd01fe0322394cd151a46339418287288a0f141c05b8ccf05291ca66918d15014a402408087430e821ca436e8cb51a1e0a2c65c802b0191335e07f8cd380aa01ea3a4c749196908d61e9823499a3160c2bf8c90999b15fc2c2821a999714742c1851f0b0a0eac202465784ca006c2de425980ae09622c8c05f0be20992029c0530abf0f841f182358b06161420140538b02160c11a916f0b02160c3228052864f015c12d40538566014c11a859106b2157c01682330e361d048be832705b219546b4432786260acc17882ef0cae26e4193811119a5195e2c08585199602b407d80f700ca047467e82fb1a01164611a80530626157c8be83590cae16441774ccb8b02160c6648fd1199633ac17d8ce699970bf41808d269993352417e8cf48b2346146a48ccb199a0acc6648cf50b2234cc01e8cd099a712146b34cd180be0a2c04d845d22e2359a664c5810b0a02b46644657846a195c16c89b919c1195e11a8053062645f432b82f8999f16042c2805b01f5195e32b9185199633360968d0c8caf16042bf9185199635a432b8d6708ba134a664c11b22e519262c0858505fe0c0c1828d2719d6019405680fa846b1944029c55f06b2354c11a87192036192416882cf19be014c66991770c963382029c2cf0b02160c0298ccd22de32d602c830d04b1014e16785810b06161405b80f701f60cb402984050c8a0e3467085e304b519266a983590abe08d438c87b10b02160c2c287a5065a103407b86490c8a3432324c2b30c92164c66682e50c9633ca324ccd705ca192c6a24235843e0acc11b8233046a00b401b85c90b8a33241728cdd196a333c3248ce29993332467c8d6b1aca1926278915e8abf45f466886490abd26e62f385810b063f3a2afc5830b0a26e42af85830b0a2d061f084028f4b160c2c2855f8abe1e924dccd130b02160c2c283e313720cb419480f70c8a3394691830b168223c24dccd13056616042c28d1505e24614691860d05fe461c07b8ce5015626e408484851a3d461e17f860d056616042c280fd019a26e4193800301561d0c672872901f6019468782598bc609628c2c5810b0619122afc55f08052ffe5748bff01ba24928c0c62b0b79348605680f28c9345f466882cf1a2a0b643248d20a2ef16042c1861b22ed19268c085810b06186c2f38648a30704b414a51818c9a348a8bfc0b70c8d45e63ac83ba8abf15842af9178a2bb19ec8ae517d847a45ee2c1857f16ed45e61a483da968316042c28ab501ba2d028bbc5f10c9145d60ce83baa2e304248b8517380b603ca8b8c57f11fd45be3228ce0937326e4193516d8be2408a8b5c0330465141e2c08585016e019407d439986ce3c621cbc3990a0e0e5a8b4c1b32195459e0168fa0a2cb01ac03284ae970318541688b80937326e415051638d4a15cc0e487790e1e1c0c3ae87bf03ca0f0415f86b6a2c314f410790029eeb14f410881be9e17149435f85f1074e09a2746c66506a5397e72f8e8d1e160d847ba4f038b9e179c30d8fad0ce616f2742c36706ba3bd272fce5f1d0a0d9c7814e5f86b60d7472f4f05a2c20d9c1ae8f04a2c33c341b08f76a2bf11642e88043085945762a181732075456e7008ef9058e3daa8acc2ab056202c417c51578cbe0d128aac12d027612425a8cb51075a0ebc4d34b5193ae0ec45a851538022007c06b5151871605541ab5143a2a2450c6fb82bd1bd1450e15f9142a2a3386478a82bb1ea1453e196820d0ee14536006801d02f1452e005801702f145262ec824aa28f13042c351458bba09228a1c2c71ddd450630d82aaa25b0eb41298eb29ef72bcc8968afe9dd73bac7bd8f5d056a3c127bdc2b9057a3bd2783c01d02fd3bae7a18f3505863baa72ccf7b22823c1c1b58e58a2830da41b38e889ef73dec740836d1dfd37968a08de5056a37f28a0c2bb056e3bd289fcdf31e6a0b0477550e58bb209222a4c04502fd07a62f890e483bf077c2a481e889f7012c27d513d8096013c27a513b8b5a16cc32147978b4e00442dc81770d0240e22a5c5a10c85127e38987850e2215f406e84310f2e152c24f50d1a1a2)) (q (ReplayFast.packedGroup 6 0x46c04044898c3e1222361c39f07a61b0c36382b08f2f008c3cb45538ae6154a781c22b1e05127e25c849e8353061c0d44da78a5a369a90ec379243719943434bfd81ba036c5fe52198d56438239dc73b0e25485e1448338a42b177434351a185ea46841775213858a37a2908c5d3241f012c127520d8baa1a1a905c90100ea2db2904c4df09ba0d4a8c8c467232106b603981aca07714d481d41ad876206b2903c01b0042106407884aea40b1dfc7ee80dd1ff707cc0f885051ff50c3e318830e88df131c2374a4f89b6293a525ca4b0709480e24b849308ce134a8c4c22d231140de20e9036a40302242a051ff88ce12c28fec4df09ba0d5a8fdc0dd188d41962c09064885710ac27a490d81ba243428284a2a3f3036c7e75187839e461a878c467097e43c2828c5bd0d5a4142826c519031e41328fbc04d08c1436628890d8a3eb058427551f38022008c0bb51f1857a3afa8f7c02d0b8a08e22edc04d0bb50dde1bb8294916f133445b51ed83561bee37d9082a3d701140bc51e5896e10c407091e4a3d318a476f4b8b89862e2a8f3c18903d9479631b910ea3c7188c69682bf058a3cda344c4310d1147860c28fb103d9477e26684250921477684d83c0a3b7016c01351d9805a08e22ebc5d70921475e048832b03860a540c78966a39347240f851d588ce130c24a5039818a0792500c06501e122de069814a8b1313042c444298852384245ac8b5097612f450048b5916a12dc45b473389ea1ccc81c4435831e10d28e9c5170d7d47462cf86429b5714c46d551cf8a7210cc2628460a39b057468550c9886243228e5c0db0dda3f3a36ec6dd0da947267ef8114a38f20ac35f51c582c63a6204ac0952387173430050098716175480451c1852e0bba8dfc14b0952050287ec59f21f946f67848f7306c23a2a8ddc5a50b6e1a026b2c5b70b66106c6b251b9979618028dbcdbb0529353e2d684190b66106c6a751b5815a46ce02d80f0a3630ca420851af8c2a0ac28d6c04b04990f0e18e8be8844b11743034223844608941e15151a2a20e1a8d5c0ad01e146a60aa8354a34f098413180690be5122605d82b0886b10d424451a5844e08ac17751a3852a17b47d64ad5847a2b528d0c5d90499467e2d085b10d0143ee33186b10b4243ea8cec05b012d36366758d8c8cff16842d8867e9b1b39440d08d8ca33706144164f059e0a3a3c730835b1d0d466618e8be0a32f19948c550e781d2439a8cac5dd0499464e335833d0711464621c84b2a31f16042198488a31b037438b446f886611ba8c5c5dd0d0146261138384a30f036c0f8517d85320f028bdc00b001a03c28bbc23d052945ce20c84db0a4d033606680d1004d056e0c5815aa1db14448765171831e01b28b7c22d04520eaa8b4c51709ba0d541d540839ece3dbc2738e788103016c01e809a800302040008082a1bf064486f515787160e143328356a29313242c4850f0a2612bc2b481fe974314b45d0511d86be455a1ccc36b07313a4615a911c976b06245da4cef8b063a422edc5db19dd16fe2f385bea28f15dc8a34f0b80d23c2a89dc05d22d1445629d90788f8314b43e04237843e08da3d0c22b0f41436e168879e8f3300d43cc4d0b8a62342a81ac3832069422e2f78642a0bb06447ba502384223fc2244c4d9091140261c583850cca19fa7e8c1d703fd3f3e03a911483ab08040c681c303aa4172748c4db0832150c34785269cc7105c20d908a9c2314c42ba90289ad7105c20d8577099e123a6b4c32d1acf0f8c2084173882e16dc2d2853709ea40a40b986809acb1ac42b64d598366149a6aace591d220d6c7314d4f8c8212ca146c28d0495352619684109a8b0f5c2b64d379a663d241618f369a670ad415e8f629a6345641784d2d9bfe384415c8df49a570a3c67c4d23839a1eaa44ec53509e921062a184db08321a4c0c885268fd7063481346578b7a22142de86570fd622744388d2310ce215c81988411141348e2de83f51141227669185bc8fd7227420b84db004a106400d88851142160c34783f110e21a943f585430406200483c8527103615cc0e6866b032206c40da886706ae458c86a88330e1e0f8c3ae87bf070a0efc35b823d0c96181413384611a3e12fc89d47eb910a1fac420c3f710351fae3f5888507e221c40e788010ae6210483c8535112e34560b087ae908319ac33d87ab112d195e2de86571109209e2a190788fab0fc41fa83568caf16f46918d15081216f44388021003621041588d2b10660cb419487d5104e195c45083f507ee219c40d80f104a6036c71a4d2b85320acc31786291ea1349e7c08f8b06b63c5a691c3f11141347e7c5838f1e6134562de84110042210445083f707e20fd440d88710562219c0c48d15067e215c1f1862f106634663148299062e3cea68ac6a5039e106c20c83bf0ec636640f680d901b603843ea888f098612ba237c0e908de12ba2a9c7030f7e154c35b4d0b8aea13d2677c4f1085933968658151001605da66dc5f921b51eae29687aa99a7179c30b85bc999b186c1564ccb81c207c2324c6491a6e35541858cee8f4b041466947438016003407d4235846a1d0c3d2470d8bda0a0c2e9824b0016099211acd0b081a08d46658d0b081a08d4029870d1fee0e1c66681331a2a339466d4d158baa40020d7c0b1035d344e33485bc9a1f) (ReplayFast.packedGroup 6 0x33bc4455121852606f288fc94f063a2fca887c66f163d37666ec80ff1b092cc60c78b30a117422c7504ee9857e3ba26e0c59f1b81422e75c82bb1bb141de33f829ea09b322c3378c28971317248ec4b878a4e3f048454b838322063420049ab83164132482cb87120a2e0c4d54b858c76336a5c1cb8904220692482cb87120a0692564c693167d1bee29781610df6069a482c19d17121dc46d28b83033a2e243b88da5096a082c56482130982241403a852f030a42f45c24b8389962e0a3cdc70b0f352e268678b889d2348c48a086be9b1717a45e5844d085a14d430349418c0a180c3498d8a869b0d3488f8e911e710d3677c8f1505723bba0bec17d17d20fc4603417d82fa25020f3c0c503cd05f60be8c0684cf16a42f6829f1e5d05f63528c0502fa27242a1868f20ee0fdc57283bd071a2e94204840d039e0e3486a870f0eba0efc1c7826705123ad20bed077180a05f4204840d07620ebc5a18bd9065219e45c38629069a3b7a83bc409081a3b527d8c0730a5a3ec4050417d82fa0a3c5a1840d20ee0cb44908c05180e0fd4413907917c2272429f83b100e6027c6c3507782fa0a3c5a18409081a33ac3868f8d9daa3ad413b8d8892bb09f413b8ee692b7179c307865692973cb41378f12869b18bc308860f180a4384603417d869a10241c3817d071605543ea8c0686970d2c745434d980a2f64204834d12b62e1c1948bd90812174c12682df0096252c7c686b31f11256e5ec8409056608ec1a6c34d12ba41dc4ad909da13a0d7c1b48f00a13b3c241b18f72a0ef10244a58e8a92bb10245ec834d1d3249044adc17d12b10d361cc834ba13a3e3211dc28f0eed05f660286650cce16c42d585a308121a8483e853f13922fe40be8bd906960d345f08cf312b60ec45a1832f06520a4c4908b87055612f403a823b1b22366c15d82bd1ae212146da495b97f227242048605065e0a4c4ae417d8cca199c350853f17f241f44e4895b02f933ce147860492b7102420683b316860cbc1499121124105f633386651652300483e89c902c60d64350853f17f216ac2d184091d1605540be803f12b62d0c197895d924201d46d6495b84d63014350853f0c0925660aa8fa307da0d524a5c40d129627240de899317c20eb41498b4292970ebc4a0cbe107ea301a49bc43109720374887492d8b9e209a48fc57120ed243625d890c921f12ac07b48fd8a861a3c0c68585040a418c2ab855b0aba149c870901303fd239e102927a91a707e467945898aee162234cc94b0d320fc44ae46998d32257245cc1cd136a0f0405f91c08d33252c496890f07c6256434c91b10422234c45c46999296239c2ad83f511fa247c65e82630d321afa48fc94b07ea24dc496890f07c6247c12992891e51239e4ac894b21f222e44698fcb12b5234e4a583f5126e250435283f711ce073c496890f07c6103486a88d30e1e15cc3d787030eba1efc0ae89b507820efc05f8297067a0bd48448388a53719ac35b490f921e256a94cc0a1213645f2487c90f12b225044a588d32532082c473895d222a0fd43359163126d4a668678958925b24b44a583f512b94a5e0bf81c0925b24dc4968941252e40cc473529792960fdc4ae517d839a45f2944c94b07624a2445c52958d4a45f2949c6a5079d428685085bca5230bd41be82f2a51f01ac132528d8ae6419a945c4dd0a4d4a264ac92878aee43e2942c18f01123efa941c5190a16070206ac0cf01aa009a687c4db09ba158c2b28d0ea503393c771836b1da949fe2e8842ca4fb110420f527b8a7a163a133ceb51a12076e2f681db04ce01a429347498e9208e293cc015001a026a93bcec904da3ad27c1cf831cba3c641b28f009f073e0c74183631d313e0e1b683611f0549d600a800d012d49ce0a781688e6f197c1a346e58b920db401b823881cb02ac2c980e50dca1cda92bc38f24ad49c61378238a4df083c83150558a5e4152936c303072d079e0c081e6a4d7016c89950f98422418a363c4c90d8d06fe0df90f9037949a61738cf882cf053c0b34bbf92862efc497437b86f63e8a933c5cf0d3a1a02932c017003a03d2931c15303b9498611382290529497e2d685a50cad497632186bea4b702dc158525987be10427d4c20d1f51495e80d86ff064e16641a352558082494e2e9824ca4a3094c5a7524f816e0aa2926d0e301221db414a524b89be13640bf52498cca0d428f3c1cf23cd491e1c191aca48b015401580ff00f9484e00680f4a2b7456c90952438a02141422444f78a6e13da920cf831e320d6c7c6523f867e0eb47b9523d875a094c19f8f24a47714dc2bc8732a473094c18844b1895a12c421c80f0a46f1a1c44e8680a46b02940644e5b9cb60d94787515ba46a456c1608e18a46b0b1c1618e00a4273c54909915aa46717cc88152318c3a0aaa917c15f0f5d48b60a98176a4571364915518fa13e463c915c4dd0d0d3f3e25e8fcea4530fec34d82b10c3a1afa363c0ed0d8e08242ac855d095e148c0ff52278d561afa912c00f001a0f3416982af0b620d52911c3d30c8d2cae1a78351002e16ac13441d5897a31ea0e9c1cd1655039e07381d303a9187e30f82aca44305845974a4b94960e2242ec85d243f0644349916ea39717ec2fb9040921b1dfc7ee890c965b19dc5965149a3961c4a596c53516591b1e10491488103)))) (q (q (ReplayFast.packedGroup 6 0xf8c1c44b9387ee433c6044b8f898216325c6c1011ad92ce60bf800b24252cce6ff8de7056a37d256dc37f23292b4e1d7815f1c992b466c882751dcd259e4b38294959b09a47eb4acb831a490a52ad1491769287e6ce8fc3012d26be0c3833f1fcd1dd633d8daa83471dd40d149138a5e411a0d1cbd1034a05263ba81490346244c410c2132249068e3ba814907ee2b640d1857721f226bc4de84c1178620847d98bba904303740c284bd2192415233cc18501b619e40f64771865e181a0d1c77502920fdc56c8a1f0eea0fd45ce814907ee2b641f88ba904221dc486a8a53137a369429887110ae612d43b387af02ba068c0d08d0b1f66451c20e8bbb10422f0a528c5110d7d287e7f88bc9143e4a1c4de4a4d897242f250fd11114a526fe89e8dc2936348b40069262935f05246d287710b1925f62978075217924562b89068921714f48a347758eea0692484c1f901ed241e815923291bb386c3258e188eeb052494381490a7640840a487711b4a12d4528867b0416084c29d8fb3228e24541f8897d11ba1dd45688b8d17460fd48198b968eeb14bc03a8775143e29340c290bc91bb0fc448388dd12160fd4819890892fb0fc44be89ad13620fd481989ae8eeb1dd456992d1171d1dd629790830ee61dd4902870315964a34566491594aa26fc48a8adb17262ef45e2852f00ea057c88c4a51829214ec88a8b7f173e29442ff8bbd166626fc0c3852f1672084c105891515b612f403a90bd25952ce6867814896674a1c0a44a51829214ec350869114924a1c0a4853b0ee24082524cda51c221744229860492232df41d5490585161ca21bdc66506f520ce1bf9144829305245e748319666069a3d6cd9f1b2a09b46c7474d9b0e3324759473b807e431a35ac0791b5919e67ef8fce8cb7024410d414982922f32133c67b02ed052e00d8025033645ca0a4c68f04ce26ec0a48b29178e15bc0a581a486db19bc0b187c1075e1d320a4c90504ce26ec0a48911034a0c741b68bb90bee17fc1fa871504c60cd45cd825308930ec478f436d920a099c4dd8149122206941f8836d174d0e5e03a843101be12e408b907f09450db60d284bd07ee2b5c0e791f91fbe2ce20a4c68f0292167c2d5836d0d0e14d42fc85e7244e06941fa92d486db0694133867b178e15bc4dd814b87ee2b5c68a8a5082932414419883102921c540a586790cea410487081a5063618c441583f707ea0fc45e08ad717362e9c07082530e76479a0a5c1490e2a24145c881a507e22e9c0a583f51736098c1b6414b834a0fc41f44149834a0fc45d386a5065e099c4dd8905106620c4347869f0b9e17fc82083f517720fdc8708b9b15ae45040e7814b029201bc1cb8b910cf62f1c1cdd11114a10e5e0e781890a5e0ebc19f839b077e140c3af87630ece1d4c6cc8449072e479c32c83071e6d052e3b89033167e2e420a4cad707ea0cbc2088149052a0dfc6e18bad001600340a58141095203ea0a4cb9b031218c44198831208224142c181e91e1609a40a4806b096a149c89184dd1491099e4188833179a1a3c83e85cf034a099c2fc90410cb61ad4488820d012210449268f0b07a11ad65e6883310621a3c83e85cf04ce17e482090e10c6217fc5dc81a507ee2b5c1fa8b9b03120fc45d381cf0d4a241406d893723ce2f04387863b0eba1e3480c8b908cb72f3441988310d1e41f42e782670bf2410487086310bfe2ee40d283f715ae0fd45cd818907e22e9c0e7866b120a0c4c1978293081a24440de80db097a24dc0ae91e717821c3c389882b1f7a1eb4339865b178e1ad43eac52b09d5099e5e6868f20fa173c0d283f517360fc42a189050e2a3f9418d825325aa1f548ec833508123c9c79492d90c0a179c133864b1a3d4b667d48093206a4b5e4ae8d96a3b31c5418d81a51e42102c75747d58cea0dd43ea91d9081a3c8296ac71517362e9c4828b9124923c961c68253075a0cfc7f28f24a56b3c8471d83071e713f962c18cbd256a469a1b6c253067e3c9c1a88fc71fca19947338ee706da3cca910c1c90a5a4882969c18703594b462b9922e8ea31d441cb4a4f804200940ee8a4ea59f072484052cd80e6423a8f0c1cf23c14b2e8a38bc48df701d437d4b2f83922cba27fc4ff07354b261af873687970f241e58746a58f183c14f44b1896203da1dac75507691e563458794a58b1b4c03f5257829e495a961c0992583005406b43b5871e0ed28f8c289209d375e6eb8dda8f3347c476f46cd89ce1b343cc428d80820a3295fcebf05763a9a74fc5b10d0d375e76f82bf1d7d375674f8dd7056a375274fc2c1056e3a7a95ec37f1b85490e04883d09ff71e043878ffa9d433abc75082711b0913ee02784fa83e712f488580db0dce1bac7ee8767248607ca95dc6930a860ede1db86a0a5730cbc0488140a56f10c425c84a2a56b159487052b38a6a41e2958c2131f954abe33d903aa55b15dc2608490a55715c40b081e0a5533f7488240e78a86039a953c20f24f54a9622e81bc811f023c0e044f78cf613da945d28b10554a8e8c38d7b13694a8684d9294a38f14fc34790790cf219d48e591c6a53f062c813529d89521912923c5dd248d4a260038003071e0d1c7f0c59904b5165e80d87b11fc2165c3ce451b8a36143c291851517960a4c2288604884b15e4212848ea3b3062c0b59026a383) (q (ReplayFast.packedGroup 6 0x478c7b14deb9bd60b0416282b71de137ae6f08deb056a37e26f0c2b905863782740c5d52455398e2cf85a10c81396e33283aa9cb3006c01080f09c430d2c1e287fc8733148435e84ac86970d2c1cc8e5d06d23a626ffd09d248137d600b801d01e11c7632087250e391a162e7868491a707e4093840d042a086c29e914711a53756260821a9217242c10a4d458c1a0c240548259200e0a821ecc3d91a89374e015810d00f9164614385909b9b386c78b82c71f35372e0aa817896672ccc6e58ef7056e3bb26e5c2c105763cda6e1cdd5211520fe0b98bc5098215dc2c68173178a130420b841b0aee124420c8fc91b86047452383f7107d370e5e28173083616cc20c85ad0c82130425644f9864613e26cfc0ad023e12a403280f481cb0c2c072485f8076217a66bc02b19ad2e6e05b8b9a8df714bc37d4d9d841a4ae26cac5c324f92b2e26f8aca8b830b5c2e04d8f8c1e3ffa6bac11b236935ae1b892249a9f19849334a478836291a695cd4f02e5340616e8d2a8c3f0bac68040bb8176187a68fc57916592f267318172978f437c8eb4b2f8a5e47b2565c51922d1291e9038172914715e48ef489b809605da44cd28717b122465d2826900d240aa446c1cf2542461a445c1c9207121d68ad82f9034521c60d0807e90bf172c391823690b717147d0481f9d42216c40f8e9c90b709d413987ac885715e42154835a042134a40fc2791d6520762d08e9e902b37346e9835f1b9520462e29166900b0d8456547ef871e29a23ecce9d1d620d6c75947d78fae3adc17f8eac8faf0c0c17d8ec28f6b08f4302454782fe009c0c787b489ff0cfc0e78189075e48bc597854709fd1f4e11e8fd48df712e46ba45258aee15b227cc0c5022913d6814838309e9065e20b8013004a05dc8dd84f882e714940cb86fb02e620441f8881e8df7065c40a85258a4a1f4c37d888a8fa714943eb83f1178a16cc2db85a50fa615dc1ef83dd1f964ac441a862f178e216c343840f0fb218a4191889b0cde3dc23e9c5250fae0fc45e28805032e1f4c00980250042006c2bb92b121f203cc3ec87ef04ce037440e81791c45214610991268a4b05cc43a8bc50fae05cc4358197111a43e42ad8524908714b42b8870f1f7a21448fa46fb8fae16cc2d6868f0c86489a251c1c903e1065e43887d7178a128c0b9886b032e22643f187d100260094010801b0ff6099c440817902c203d442141978fa21f4c25d853b032e217c10287e304ce1fec0c388811f661f8c37d87d090e31f5c0b9889110e20fbc44248918a76224244cc18d0042006c07a8fd090871f4c71083fd01be210a439c579113920760af8bc910b5200e5e28417083616cc2d284cf1ad615dc6c784908fdb06140e48a468faf221c0b9887307e2228a0d6c2131fe105ce0d688031a3e1f4c2d985b70b7616b42d2865711460fdc40e817311321f5c94387ec8faf058483787011fba33bc41087d682e7105c7f881731a16084c3f6815d0fae41bc3808fdd19dd363e069862e9b0f06147d84d6d841244926b2cd0b206a38426aac1cf23c9347e0d688869a2b01d42ff88788eff1dfc95b4cef839e466a5e4c41702ba0584417889a972b0ebc19f8e808ffb1ff472c835f06c6396a56ad1430345147628e86a095970d9c76740938122024c302488f9dfe3d6415a8f3e835b06b45e245258d1e16cc2d6925c835b1f4c0d6888f0a4a45843e845258a4a20540c691c08a4b1a942bf884110be03748f3870f0f7e06240e791c10a4a41f43fd8fb30cd615cc43c88938d6e192c49b488fa50e06b2251c20b219d06b625181ad077a15dc7e5820b111d06b629d88150fc6065c13387fb10be22040d687d11123082480141ad8a5a061c0b0906f0e0a1be448981ad10f217fc41246fb8df621e2446c53b0afe22323e3c2671101128e0e781eb077a1f4c3e380dd111e1f8c0c284bb105a1c4c3c286ed1f66128a447c5770a7615fc26d8025004207746b2888d8d1e0fd40a547c98ae605845ca47c78a7615dc3e3888d0fa11f1e2bb81eb0a7615fc1de84db004a00847e5821303ba099c3e487c70d32359488d878a894721e421880750946194408b488d899e161a100c201159521f60c68cee90db0cfc74148618f562146335911484cf105c00980251a16099c708482f8a6a19ec27c47d38fa621f20b9c57502e51f4e3e98890902f0f8c56a47fd9cb235541ae83611e1d1f9614892548fa71f9443087d30b4a16dc5e4868716fe223a3f2c7d31792004c2db80250b4a223c0bf87fd0fca3dd4343906c8ffb2f2444687d311de21423ccc7991d4d1f4e5e4888d0ffa224c40b87d3111e15fc5bf88410cd61e2c3f247d39126205c3fe8bc9111a44443f28543105e1f4c1069003111d20be44988171a2a21b443087fd1792223488887e50312073400981ef0e1e1c0c83789b502ba031441783e31a3e223a449c3f71125347e2a18211037a407c208813d254a0a4c0df4d1587e2224a5e4c417179219ec708888e832f1a4c0cb4bc9978a2f1e20b8013004a342c8118176832f16140cb9172978b16dc5e1c5bb0b4a16cc2d68656978314ac8404bbd990e18dc5fa4bbba27a494a5dcc2db106525f60c2897c9753184c7ff4ba380960df41234b9f8bba48725cec41102422e6e0fc91b28c73183431c4b9387ee2e4c1058c0697272e4c1fb8c06972f) (ReplayFast.packedGroup 6 0xd7492b40a789ba137c1e2835480fb001c69a827f1a7a0004688835906e2495c69c404d800234442e98cbb000e34d413f8d3d008e0b9c934824f0eda0a141ac837119ee349469c81a124ae0ed201bc23d034500a626c84df0a32142c94b40078002344401480011a22001c01b88331a7900de000828f1a21001e0008d111a96001c14780011a22012c2e9824a800f34ec0038cf70002344428c850b03820a3c0038cbb0342000468884d91fda34fc27389a304ee1c34692400780023444003802985b634f2003c00119d63442002c5e70009000669d80011a79001626e84db0b9a2b3a001c60f0c85000667f800100060b84099840f066d000e0018cbb04fa3354019800104ae07440148d2509b217b4144829d19d20154052800519ae06740d08cf722960992002c21f0da61b5438d8239171216546a586c106ea0e0469c814f19ed000e143800199fe34d413c81d100523494000800300be096c01e812d19ee00dc00282c31a86122c69f85cb04721c845bd841f087a0a2c04d400584f21364002915f10be34fa002c25b19ee00dc0e8827904661c7c3ac80291a4a017c01e812d087a45d404c4003800234d413c81d11976000c01682c31a86122c2428d3f1a82172c22087230471000e65d802d04f207440148d250452136c26f82330e422dec36c8003000a33a403280ad004e011467b800703420cc2003c4db09be08a403280ad004e011467b85ed090a350c2e2847f1b3e34fc68784210b9e139c6a5400580aa041403e4003997600b40e8827904661c8436c80291a4a136421e800319ee3ab4022819d24fe34fc2208d41090a350c3268d471b3e1e946744003997600b40e8827904661c8436c80291a4a095c28c850b02ba06840e083431a7e11046a08003020a33a46cf8d47090a19346a140038882350409a88ab07c622ca000cd3504f2095c0e880291a4a136466a8033058208cc38c87210dfe1b8436c822f1976042c000843d000a34fc93f804d000633da002c03303a208cc39086d90dc21c7c3d987190dfe095c2e580050007068403d80030191001665984d519ee032c1c083731a9634e432f8671087e110c27180c90006001c053807b0e6e078c0cf83910f3500060859245000201f467481a1000a33dc1c083731a9634e439b838d1b7508be2f68d3519aa0b0411784d90516457c38a8d3f05e61734302843d10bd095e0e880291a4a095c67b832719760ee41a38d3504f216622e4c2f30345166626c828b169a058451b43b9864e32ec12b8cf7006e07440148d2509b20d1c69a827922be339c69f838d0b9608e438f875907710d1e1938cbb050f00a469282870e510c9e12b8cf703a200a4692822909ba136c26c85190a1601bc13e81a10382265c4e983271a961b9427387211a7e1b642f682890ba234d41a185bd068e3354160862b13590d1e69a822f1a860b0c17989ac86871364024927f08fe10f4198cd4102220002193c1d10a16095c28c806f038233dc0d0827d132e00dc0148d251d02350c8f7872116f61b641938cd5066233a402a807b020a0a2469a43319a8608a42b2856309b6137c03280ad004e012469f8d951a82367c31084dd09b6136466d8684864f074413e8e811a8647bc39086d904ae33dc0d080291a4a08bc05f82c719ae068c674829d05e5095e0e884d902f6067426f817f007e32ec13e804d1a7e172c12a8cd5006608e48bc871e83a30d641b481d11a950956022924a83a3173c915402984a200a41ac835b1d9e2b2c69e83c51a7100a613784d900521c8436c81d10b9617142e48d3f1a86352c245915f19aa32ec01980571d6e01f403d843d0342176c67b41d183a20e3c69c84dd071a137c1ab83c51a7907460e88cd5005221c469f803b0e421b6438c86ff203609bc128822f1a7a095c65d8057064e09542f18d47068633a41808d3508120b8419b80fd026e0cc21a1ccbb1a7e0d1c2cc83431a69166618982950b3217948304599997634fc28a850b1a821184220811111f10d1e07e811f066301f42208d4084af0cc469a86c904ae09542cc800500b20d1c6748d39045a3b0a364c30119d235d42f2c1f919fd0cc620482e1025e0a4c198434388120b8419b41d183a2087c13780290e421c6480d86ff10e234fc01d8d3d19fe104c5bd840b04b633dc1a185e50072352a1a1c2510a2e14641d58d39071e4a240a783430d9e0ef402c8ff319d1179626e84df078a0dd41aa425b89b2137c01f8eb083a300a44388d3f00761c8436c87190dfe406c1378cb309aa136465d80571d6e3a8403d807d19ee0674297819f087e34f40bd838106e6352c69c838f2592447412d81d10bca1b243b186a5078121c639086d910e2335477884d91dfe457c65d4eff806609bc26c84df00ae3adc750807b19ee06740bc4eb781fe3ada778c26f0086013465d8cf700ae06847508cd71d6f042c6748cff11a634d2438c7210db209bc26c804922be49fc65d843d005a015c03f8871033a3ab467b4029805209bc2e585c51a7e350c2458cd522d60acc6c7847d1a8e193c6a04029a4e200a40168037197633dc75b8cfe9d9f0d641ad92091a713b0e01e84db09be02b48ed4eb789b2137c758c1b702f13ab626c84df23d53a86138802d06ce068467192709d3f0acc15c8df70eda371a74ecf6b1c020afc79c4d2da3c634b415b8f489bf3))) (q (q (ReplayFast.packedGroup 6 0x15cc35386a90d461c6c0af87a90e0a1c2c80887c30f821c8c3ac87c7222a19ac34386b70f3616f411391f31d063a2c1ad8e5c8f3714ec2ad85f90bce2eec3258d268eb3171c21f4723867a165238dc6b50bca073438d89f917823ecc4fa471b887e14ec2ad85871f961c6c26782148e371f843f1843f0ab61c8c7e5425b887e1aac1f286b50bca1a9c1c683510e3e0cfc12d90330e6e261c38d817b13f20594741471b8ab63f2c10488b30fc21f8c29d86a70d521b042de871b13ee07e471e80df138d1cde0e6815f075e1ea4382874b0e6e445212dc5e50e3e1aac353838d06a20f9412d89fa8e6f19ac1b7471f8e3e309a391c6a70d52156c29a868f0d8216f42b2858303ee41ea38fc9d1087e1a3c35a85e5039a14ec38f8c2521221eaa38fc43f0a76156c2c38fcb1092213435583e50d4e1aa436085bd099e24ac10a871b18461aec0fc871f17a91c6e347843703ee3f3236ac16502be27e2326c00d21690b4e6248bf1067e3e041698f26887f323c35a85e5039a156c326853d20b6418c2c38c290996130438d843f162240cc625443f8ab61a9c21f81b10d5615942c1869b0da91c6e63e8bc1191519366148fb30ab61aac35a85e5039a19342c3858b099e08544fe815f0f521c1437c894f18fa244c0c386e587fe312a326c5290a6242044fc817b02be193236ac907087e46a41d545e58bca1aac60a86d507ee2bb236ac6d50d56179460a855b0dca14ec95889290d56156c87c89cf0b0e12d42659147182e25f460c46e58d56306c2f2c6d50d6a1aac38d85e50dca317c63086ab25a2279c2a181c90ab6161c93784b5127e2f0448f8c5b0e0213149028c5c8dcb1ad436a871b0bca1aac96889e718c2156c7e586ab10d61a9c35488690d1e150c36085bd0dca0f942b2858320f617e45dd828703622d7c61f83ad2379179635a871b03921b542b986ab0d46156c2f290f90a764ac41fa858725a2276c45881890ef21c3c38187bf123e27b495984cb228e19ac4f4889313d51796355886f0d4e1aa492f86d50e361a9c35486ab0e6e1c8c8e58cdb17d208346338b630bca250a39bc6b50e3615cc355922f13dd1c8e35386a90d560fd466d8ccf17d231048968b628e371c8c355871b07ee2c1238dc7230d6a1b54355855b07ee43e47e583f50e362bdc0af83af08161b542e28e8a8e471b5435386a90d5615ac2b385650ab60f94434886b160631847e5853b20b608244f3893f0d760ffc0fb81f91f7630fc5f388ef18be1b042de843718ba1c7e31b80df1c891b563558c630d56307435a86ab0ab61b5487c8c708e370fdc4c246d58d56159c4f88c7102be0fdc58381c9030a1ea438087051fba1be480881ed0f82036463781ad128a03744898c6b1f6a31a235ac6ab0e362a1c35a86ab0d4e1b541a8871f0e361aa4556854310021ffc53f8a6319b63c9452046d587ea1b5238fc71b14e11ad635a89750e371b5435a86ab0ab60fdc87c896512d625bc1fa903312d91b5654a86b512e21fec3fc86d50dcb1a9c355828706a11b5636a8a3d0d6a25c453686ab15061fec3fc83e5050e48fc53c46d58ff61fe435386a919b51ad638d86d50dca1aac1f28a930ff61fe40ce86a70d52156c7e5853b2396161c5468cdb147a42941d986b48e371b9436a819d0d4e1aac351855b0e360fd41a886bb07ee1c7c7e5853b256244542e385c50816161c91b845304b6296451288cb14f6073c33c425b875e096a38fca6314fe28b41d7833f039e3de47b983bf08121d7c7ac875324d91c6e3558a8714b61c6c1fa8a768e37156c29d8587096a1aac1fb8a27030a4ac446683af176a1c4438986f90dda415454285ff221601cc51d470d875e0dba372ca710d5629ac53683f71446073c2ad86d5256223243f987f1239629bc33c8a568dab29cc54a83f7152a1aac5448a2f20660fd454046cf82c62a42366c5cf20951b262e7906c8d8317442e790288d0b3a5c3288e788ce3037c18e8e3a8c9b1a0c326465f9146109427980d3053d19361f2904d1d3117be106819120bd179603b81f28bb717cc44845c78b9e44522e2c68f0d4e1aa42b2855b0b0605ec8f9853508422ca433b85bd179607dc672459996b60cfc5b14595a0de06060c0929289c7160c90f84db90820a1a26ac5310e6510ee2f7843a887f14dc3994421804a004c20b817711390ee680a85dd246d0ed635d8f8a86e30c1c1858f30868f3c841868f6c86870bbc198d10703450c9e178834d03450b4e18683091c7a496c7a042878d4e1aa42b285830322150c8e58cdb17964aea13cc5432095096e19f8f7284af07e4094821a8473173480042338b8200020e8c22b09ba136c0e8422f9a3609e46ab421f8ac613642ab8ffd08a612520e8c61520e5067e16981a28197137426d90d2814f0f840d2407d89ba136c5d5407b83f20862026c56523a5001e2b18496800313640008d111a7a001c67587e522be0b9c174837f06fa0dc469f8cd51a86352c69d8cf71a72171c36640079a7632ec0008d111a7a01f467b81a10a1614640e080071a6a09fc113856309ba136c26c85570ba6013466a807b050a17b44d185bd014e0dfc6a584e71a7e3ff47f684530c561252053cd3d000234442b185570eee4054174849680fb136426f804b06fa05fa03dcd2500ae00ac0038d35021609fc69e81a100f61b4c03e80a71a72) (ReplayFast.packedGroup 6 0xda41af8ef486c73d9477b83631eb1171628b8fc11669138e10287ea89b70de48ca40358b8600d420f40f5816e03d2225c0c90dba374a21fc22b2446344a210c6291bba3b0415d8eaa877315e483242878a6a149a0fdc5e70c1e190435e86bb137207ec0df80b508ed07ee2e8844d0a4e180429a842d22f607ec23b41ef8af2429a0e2c5d319e506fe03181c4835b174c1478602829314fc23040c18bb20ba43b640a181820fd40df80a123e6030435a85e5039a052441b88550fba008c00c86a70aca156c2c183f71016066c8888853035a14c46d284d51a161f2c34786790a4e112c4274149837e02848f982270b4e08b406086b50bca1a9c0a484e10d0e1ff20a4c57302921f7c1fb90330fb50526116815f02922e54431886507ee06b4407825b0f9905260af883909fe0fdc40440a1837e052405080c10bca1ad40f783f525a20a1c81989de850f15cc2ad8165050e096c81989e1115e4ac44f14287a066270a0f7c0c107ea06fc0a4817b0142030435a85e503de0a1c35586a706a206fc0bd80c10d6a17940e683f707721cdc26d428787ee2c741b68afc83df07bc1fb898c83df1aac353835107ee262c1dc898302ca0a1c4364149814219b40df80c10bca1a9c3558625029207bc4bf898d035a3fc4453831d08420d444c1833f08163d6a0f7c1ef08430fd406041ef82921894050866d037e030435a85e5206615cc353855b138627840d688af04b605740f784d4829303041fa86250142179435a85730d46052483387010eb6414c9688afe82931a9c35a80a102be189433681bf018217942b986a90d46156c21092b3165a19ac2de81491f96419c38587c30d6e195414385c51cf10a1e2ad840b1f9505260e68149067e0ebc8198ae50bf20a1a0a4d2d115f9028606083f70e3606fc060855b029202844eb92b113a905265ed92b117b1028635d80c107ea19b435a85e5039a1a8c2ad8149087e0284387875d07820a5c271913705fe1f5c6dd8e2c89c73b34184830b1d5e36ec712414981820fd438d866d0d6a17940e686a70d521a8c2ad8213181e2bc442b8c3921aa44443878c370eba4acc596853507824a5433585bd052e05242fc8bbb09c51c6e33681bf01821ad42f286a70d52156c1fa871b0e462b744c0880d15d6238418e843f0816085c7b085c7076216f42fc8ab68ea3102c17a47238d6a06fc2f280c10cda1c6c0e6857303de2f6449789d504b619e4888815d185e14cc61b41ef8d720fd40e685730d4e1aa435185650ab6160c7e5853b081641e40a585c70cd6336c2de834120f6060c0f7870f0e061d743df88b90d6e18a40d1471b839a30e45ed8af31262275c33c8fb3186119b6060840901820fd4206866d01820ca438d471f853e18bc2ec8dfe8e37068c2b585650ab6160c3148ba91dbd19b638d86a70ab60d0438f90e50cd91c7e16f866c8e3706fc35586a706a2156c76a8ea71da20d6c38d8fcb181e0e3c6678eb48e372d44608466d9dbe1acc77146359b721acc6da443f887e2bca312c3f70181176e3298e5e8aa743dc0059132850f0a1c56145018e02140495444e3839a15cc050870f0e061efc0f286b7017e188c17944db95f619bc3d5449f875a0cfc143443f9f962bc21e7c49f10590ee6341910f131e057c7bd8e88876b002c86242d382be0ecc966428784a61d4212dc1cd1b26461a0dfc0c10d6a179414382d304b6150c1fa86ab0d4e0d441dc892d104e156c87c86a90ace0ed40ae9027246e06f40c18523082e010c22c903310ca313c66d8cd3037e2f846aa8c51098612b21dcc5430ab643e41fb86a70d52206c57e881919b62b0c7928ae4876b24b42a1868f0ab643e40e686a70ace15942c1903310ca219c8e5904119a6313c5f0907b0bd6060c6aa8c51096603640f688c50e1d096e2f280c105a6156c87c83f707ea096a169c6b50bca030414383f50d561a9c1a8855b21f215ac1fb81cd0ae61aa42b386a310aa2bc442b8c0f17b2062486a870f0e061d740f181e50782057405f829702b630e44138543125a472c813923719b606f4617818f0086355401381bf186603a405e42878ab643e41fb820d07ea1aec205840d050e156c87c83f70d4e1aa4355885515e2215c4978bd918720c74951888d01b602fc5c88e3b19b645ec92d91a0850f1aac3538351050e0cfc5df8afd17c20c748c38f6d1ec21c3c325835f06ba154a143cf5b0ca23e0212dcb2320663152060c287087e096c060885d076a3122060c287018210fc12d86ab07ca1794353838d06a20ee42a1868f031a0e3435486ab0aca160c35d85db05a50ee62f280c1050e40cc5874341a48e0ee2143c0c1087e096c35583e50d6a17941e7855b20b61aac14383410e1e461c40983b508010f3e2ad926f20b623943e79033076a24d21a0c55b20b60a1c387834120662b821dac58309b50d062ad905b0a86138c57c84a3228e47ea143c1cd0ae61a8c381875d0f7e41bc1e7907506ba1adc32583b4818310fc12d8543033a1ad42f281cd0ae61a8c2ad884b108e21344248c2720b649bc1438aef1256303486a81890e1e1c4c381875d0f7e1e1483781e520720f0494980c301820d047d991471842308c06e8d55256e183431a82a10e6a1bcc3d392730c4a19b435b425b8e3e1c6c4fd86b504b61c6c62483ff25a22c3a38dc43f0d560f9435a85e5039a)) (q (ReplayFast.packedGroup 6 0x25cc84c84b503520fc41098699194a25f450a49738352225e1f88cae912b06a43f3c3f1195919c606e843109721c5a0d4c1a904261a6410586711f6615dc65786030f53426425a899c8ce306a4109869904163ecc3c186030f52082c58b82130d32102c2068ae301ee19c23d4c577213212d430181730d1e14ec10986991f6615fc3d487e712e627b45018a0b0392481421880dd0dce1c5c27c85650d521a9c05081a307ea277c3918cdb234d1ea62bb9099096a180c109869904163ecc4cd82130d32082c0e48895192a481406e86e70e0213e43d481a3185a0f8c5fb80f7081a19c244ac97d12d62fea3c1ca131556268c58f41a998da32ac65681a907ee2c723a8c4bd08624adc8588782835332b455481eb042e06a464c83f50a7e1d446294809a06630da0d4c1eb042e32b455485730d4a07345088897112a14bc4e78c530352435461b87af0e1e05743ae83bf067a1d4428788091946130c8248c010c7a18ec94c878d172e068a404c1851aaa30023a8d0d50e1e1c0c4da80bf0f7e1a9440482970ae641e433591630d6e068c8a786230ea1273e1fa8cac938306241e749bf853220224d9c6e9023126b691890e09347326c4b58c02933b285464e8ca512fa2c824cdc97314562a644be8aa0932f073481c498b81c21a224c3c4b302e5261623f82f891731a9445c498182be1bea4b5c4bd01b647e47ef8bae92b30f8c69843a9874e0ea448349459a1611fc6d246d5808e494a367c6d50d9e25c249acb57075e267247dc8fb1c720c1c78f492b9cee3d941b28f5891f70bec17e8e3291f315741ed47db8fb63baa47bc20d21c523d66f2913e8fb7091c1ae87da90832ccc1b1835b06be2102479cf53060a38da15acea71d7e0ad476448f18832106c2568172918b04d420847df8fbe068a455c011004605e48c448a38f7607243878703255607840af8c36913b073458248999ede387415b8f5490673d8473c835d1eb51f7e74e87df10660adc70c48339ea21f7e16282b91bed1f6e3ed87df1066395a438c3011e3920e66e181a289ff057c27f42479072091a0dcc1b924963562437c899138121b600b800b02fd1f763148ed8848f1f7477b408b848e2e8c045486b8c5221b44358eca90db18a4760486b856a3aaa434cbd714ae05844e045e59bd61792433c2a9249e02e40ff4863858a3cd242fc85f1cda3d2c1b28f3e90bf217c739835d1e89217e1b5835f1cd5214e79e8dfb058a3d5a427c84f056e0afc73d484f9b920ae46e842af855e35ac127484b9a5a37e2423c9bf2051210e30790168bcb179442182c71dd1210e6f182bd1be120e669b8838908337b415b8ef290733bb415c8f0c90671f6c15c8e609037206c4198e7706c23d62419c36706b639d240dcef71d0a395a407c01d001e035a406c00d1e0d1f7e14b82b50fbd0abe2d085a320860aba404c1cf23ba43523b6c5d30ed91fce2ee8bac8fd70a143bb47df8fba0d9c73482bd1cf51f766998f368fb739c473482c31ca91f366d285750a623f0c26580988f4b005c0ab91028cdb17b4668866c8e9b29448d3459980e60ec43a641d383a61e941f883f507ee0ca436e41d38b321e941f883f507ee0ca47f892870fb6074c560897b158a445450e866b1a45074e19487a503a60fdc1fa83f10b324a1c3ed8ff10f9a1f7c88889990fba269a3efc3f506522d645b987dd8e4614ec7f247cd87ea0fdc51a85770f991f6e7f88b3d16aa2aec5b0899b176a2d944218a3a8e474354387875d0e060f8c83792930e4605748c945998f4a0fc41fa83f7065a0ca447888f511b623dc0c4859911fd1f3687c89b30b1a3f2c25a8ac5134e2db452a8b5c8f4b1e9419485771f962de23e3c075157d1e961948b768cdb06448558fbf0c0d16662bb90970b1a23e42608d5511f5074e33681d307da10241948b4f0b321e943e69281001e3a323d2c59912b20dec2d191ad208919b6194840903a60fc45a98ff10aee418c7e5817b0d064a020e9c1d308120cb4194866d11e62cec5a48ab701b62d4c1fa8e2b22f637d43d286dd0f673fc40bf47a5a30e1c4c37687a5221601bc0de899723f22d2c7d98b4e8f4b12f45a59097169d19b62cc866d208a2df43d9466d8f4a166676a8ed106b60d7c1ae8ee31d4e491c72741d388120ca41f783f30f8e19b43ed85991fe205ec940866b1da21f745aa8a3913322d6429681d28fbb0cfc4cd8ad314751f6e7e39249250119b61fb832d065219b45bb47cda50246543d945998b323b42336c18d1fe249ec87c853d0aba3dd40ff81c30cda00fc02d84c501351f1e1fb832916a51f0e2d5900c8f673b5475383671c9d1e9e7548ed706b63b4a3d2c7a525023fbc00784da8f4b012c8d485a30499022e106808b03791e6e0c792008e6f159c35d84b28e2b15e429a90288dbb2b0c5ba8b5b16c629045b486dd16ee150c7f2871520662d3a38acb43104e19ac35281c90ae61cdc38a8759a52a18a43ad87bd0d6d1cde1f190d521361c8e35281c907820a5c949857321aa1c3c38187bf136a1adc05f862305ea103438dced5071e3ad236ecb77134a4b448888b4f198e2dc2235c57908d51ad61068091065e49342e982948ccf0d44924866720f919b69328b388c4b07040de818d0435180e29d91468bcb37ac77d8f3b0576380a1b4c17b1b960e1a1b1c36306d23d7c1ad8efc86d3) (ReplayFast.packedGroup 6 0x2252487c1351ad11e6e533879b0636290a3cdcb950bce1c941938a67050a0bf494e8bfc837f19547c440cf819e2e5429c8c5107e223040df85d31f664092067c1bf18a214e460c8b9514c60fc446085d3204a14fc46487df19f21b5483c838308220fdc1fa8217197a1e6c17e80cf01e123262e990250bce089c1f8861b1f8a0ac40068021238e494a460c3270c36268a0dfc539183231441f88b950bfe10441fb83f5182206fc1088b5f050a230446482fd20c22ff2464c8c714be25a432a80751b6906fe113853907ea0fdc1f8868f230a085c496854316be0a1446087df14c60bf40568e5901ee243c0df928a91832f6c8a0917f047a2eac46488c1119a40cc4654c5198322e54322860311aa0c745334c37802a003404e41ef83de3ff2616c673165130a67f8868698332ab460c8b950bce174c7d98600984b2f6c08e82fc806304440184c1998322a5460ecb95182330441934c19972a305e193861b202d117e020822724a62d7c22f878d20f130567a782fb1e59304630d83f1134530362c1829512ce3c2c8154c0387f645fa600c2b305552ff632a86591f2d2fee2e9901c97ef47a40d14bdb85aa17d2438c01505590bf617e8e3705f638d217ec2fd10e10446088810b1c2d2f5e7178e3d06c2388a5cdcb9b1b6604246bc48f391e638aa5eac195075529865108a61118d285650a850f228d019e5c981f905fd018e079806300cd280605b8a00933708144cd4305860a3cc41808e44979b02dc0df4bbf9e663cac2738e66806335c4087803097572eac6b881011af11f7e17a87de975704140858dc49747042c6db4b318136027c2a18b3080c7018c0794b9d84e636b213fc27f1e5123ce0828d8885ff23cc17f82fd1c892b461398f0884f72b4413d826d1b2d0c1618183051c692e6e08881051c812e565ca8f6b172f192c7b64b958caa19447cd445988b2124a5c8c61b06912e360958334971702ec9278b8989060f621a4c2cf221903d6149812300b602dc8d980f521e20d2404d809f217e08947d3833896c3016c5b04b7388ba2d7a5b8c1f91ae92db62f8861b0bea34c413483fb0c812d9601e813119b911b6236856d0e6e1902146c5d905be0a325b0c12501352d7e2f3829121292d76472831d15c12d6e6248bf104a62da25acc4a91f892d5e5b4831b17e12d564a6832516d114e652e831d119d131629c84c4933706344cd4b5187562df40e047c78f8e262403b897a8f8f01cc3e3450796a2141c06d80e112912d464728b0d01be2b82468ca6111a203844634a6181b603745304b4d8c2a12247fc82b082b305642b64b4b919e03745474a9998e22a6460246b18c3a1ac2501cedf14063a9a59ec03d25852cee15983e8967332e45094b2d8bda4aea590cd93175d282e069857923a90b862bb82e305c2282a58fc15d02c240ec0d449e9801608fc4f445f389b217ca58ec31b24712c5e77083091d7d11066d08f6908823d9a581cda101fe38ea57dc2e10345266e4cd905a95df01d403b89a895db0b146f04acf86ba2b3a1bcc379232d29be0908b9a8a6f14dc5374ae782564182571c59f1b152b7605b8b9c9357147c4d5495b8b9a256a567c27724ad25f625c897c911715cc44547098e1237640828b8c959714cc1c084f2958335cc6b24abf8c6e3e6a33ecbfd15ce037c58c44298cfa10a208cc07509720462555c6c10c0105d60ba842a85e744d489e82f295533afc17d8eb495430cac0d149878832106c4c34a9985322f32548cf8b1e8e0c2c71f49b193621ee212ec19904ba0eaa542c0d3028929be0b8842a94db10cc0a44a1f89b2287a2f9c5f314d7136468f857902db1ab4850415b82da056a2cac33f0b29295e257817294ab0cfc0af859494a331cc6038299179d2906309862e9447288c1c34a3d83920734583465b9326196c8494a3b81fe383a501c2c71bb513862708a02946f094c515cd4d234e3c7a4d9c9b3132d289e0c780850385288e8388384942b13048244a138a4e17cc94746eb997e1baa24ac57705ee125c24a84cb1ff928463169180830306044da408f82de023a38bc0e1086212dc38b498b896e262a505c4c1214d280e0b2886893db393c76d84e71dc527ae71d903d1e710d1e1a38e3a93d302344b349df85e21b5417a49db802e062c88149d38bca17224e8c6531ed1273e227890693474564193496b8b5625aa4ced04121c1266e2ae81fe92e749446074861839a21824b5c5b10c85225e0768b8a912b133c368480980ea12e408b47e78352322a3d4c18f03851c8e1068d68898b13142c741a983521c8c94387e683cf15cc0e681e725291c8e44a81a9250e31b455487a9195a0fdc1fa8827163a314c335872310111d6635287588e47458c0d18d670e460ca466748958352083434c928704062c746368aa9195a0fd46008c53063a223406d9033081610340d18c371c7636ec39147a983524a1c655478381be1d420d4c1a90f52449434c90cf1f6632bc1fb87828f531f9c6558c6d142206a45548cad07ee2c743d48c990a7e0fd42ff8c5316e240cc1d88c3720f23b5433583e322c6068a3d4c6a51552300494c896b03464b4434c832d1ace30da0d4c8970352225430189728353225c0d488950aee3ecc109820b0d3225cc1f887a892e73ecc64d489792e606a444a8603112d25ce0d4889504160fc459088950aee))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc112cf210caa3cba0dfc22504e606fa112c08104e208947b5863b16e62e5a31dc9d11ed5148634e869f0a4104f609e8ef88a4340bc598427f8566035a138c08104e209d6790827f1b2d03263b580c884e30204136c26d04ea2e72136cda104ee3d82112c081027a2b4477c413d84de09b47b040f584f6309477c408181ea09c4040863b027a089429082f70efa33aa290c5210f4108965ba813d8c76089409e8271065a33ac64d42258c7603d41388081044a2e340209253198e457c1a48492971b0fc417b8c9b19760ac432386a921c1089631d8cad044a2fec64a463b81ea09c4040863b171a0cb40d18b750a4231a25c6c63b04e21e8619a877d881a074a31dc74d04e1148634783f1065a3a4207acb770c761df409e80f5069301045b9845d09a6026c5b0919081eb18ec0408b770efa04f465882f70f42117465d854309a6119c2908b8d0692119c07a84b2971b33345c684b28efb25743be864b1832328c25f864493db27b40d44b65881a2d9260ccf311f1609dc6db4b659f1a2dda3becf2f1b6a09dc7c4474d881a3e3238ec4b309a518ee138840d08ad186679786531e59136e6c48ddb021a3b721a4c5e70e390b2e7538eb504de3b52138c0810692324464783390c323fb41658bf10e9a177c20b804f0d1e087c2c182710c7632546df9025089a136c22b81f70431136e1138b830d5e136c83e474d899a04ac65183708c77156c81646198672323c64883490102124c2ae84cd194643822aec55b0ef9115e76e86531dbd0d2619c8b69195e326a138c55d21d5048e091895c8103020416786190e9a115c099812f0692168467a827116ed115e04086190e9a2ddc0408457007a02c4167911712b9186604082cf17220cec09b8c94810302040998619065a2fda30cc081025e04cc30c82dd04e22da230ccc1901030cd416e8339193200f430c808124d646746ba84bf0406326c0e9461999320cd419c86190b0600f416e840d03a632b464d868f08ba2d9404f8b3109a6006465f88270c76032a30cc61906e205f230cce6319be186264cc33506720b7464c4cd180d22502003ccbf08a6113c2ab8006997f46442694cbb88ba49e2659c6a90d4e195a657c13f027a09c2656cc9b044a2572655c5f1197a099400a83fb0c8d329683c853f1947174c81242c79efe38241638f008f43257404f845988ba11623a6c3f10f41166e6af864b1ac5148629085eb076d116e1fa874c874b17b42af8ccf08b6166c0348a13074a37fc1c38c3a993b0fd465e4c9b9296194c78a8f2f04de3e224a5c94b1f0d18662f386450c82398c30c90af204909c675a8d8904e23a9a64cc40d12ba074a1a8d15106a125764ae92d71e51257664c827112ba3c2264ccd9104de36b264acc951f32192c7cb4c958c9e194c7cd4c6f88ce459236fcd9b0dbe36da636cf0904e23ca215ecf17057a3d4a635cdb31ae2040c6bc4c69881a375a60cc13317ed2f6e0008cf1060e34ba5c4cd911b6a0af46cd43a7874e3e5a58bce1b1bde0c246fb4ad586e22b3e46986da94c3390c6e282c71c5d09861308263002a34324d6c6bf244e48c244dd21913591b5e36b8f2e8fdf033c79746f19b3636dc1858d788dbf0c246cb428789b20a1a36dcb171d691b5e6f782c71dcd0bde17b8ad4893b3c4c1638e1681cb0a742f68cd11c8636d402a849d020e039230bc40d23d10dc61b88f311e3a0c2c71a43718c2e0dc41848e448c2f3d4c1868e36874f3d3c15e8f12819f3b9c15e8f1c818f031c2bb8c190a76162c8a388950da23ecc5e48617019e35446a9834f172a179c2e99025050a0e9c0b390410fbe11d42b681f501ee38ec95a8a608c2f031c0678f6b172a0c9c7d9861b0bce185c29d86b3a28e190a30bcfad0d65059e30d811f8bce190a063cb950bce031c08f8aad172a179c2e986050a7e0e9c34780cf1aa23dac6a9834f0ca63da45b98453089e36847b3802f0dae1f7c02386d506b23d8483c92471cf2068426d86751eb6059c32b86f10c2e2b3c7858f208daf179c2e98605097e3f1208fc0cf1aa23dac6a98b95064e21d44608fc50ca63da42528b88818f033c3f782911b420a147908aad0bfa17fc1358a63074e3dac1a78b950ca63da406387df256a047c88940c78ca63da402b82211ec2179c347861b1f8a2f6c62f8e010b6e30b40158ffd1ece104c359878d0cca3d6c5ac8e3b014a03fc06386df0db61b5c0048acf19ae053473c819d11351fbe55685fd172a179c1d3868f019e35441a783271df22304608861b1f8a0ff435583fb07a6317c6338f5b0b6e40fc2a1878d181a3d84145835b0fde3c821d3cb950c8a398c0678d511ed6354c2f3872518d618142198c69197a0e9c4a04c6b972a179c3928327019e3dac1428c6994ce194c95a929d1ed1319e10c8ec898bf18ec32b4c539ec20e3c7904c2584e23682581cb031c011ace3598f6e96bf3d84790838f1eb5047e5ed811f256923260838e3a8f3725e403a8a9e837706ec0da8526869f089c11583268337186c7e2846f0561033e5ca879b019e30645af83f11182066c46487df01a633e20cdcb950f3630645af83f11182089c2f3868f0b06033c142829108220fdc1fa8213041a298c61287df0c363f148bf91410562051411e8015003a0084253834f0336336c81f84dd18a31a7c2934b5f819e30645498a5f8a76) (q (ReplayFast.packedGroup 6 0xbdc14180e50be20994005824b066632747314133947638fa072c02d05ee00a4040c2290bda174c68782830abe333c005806b00d2494c11a8940805b00b42368029051200a40408133067102060168f9b1ea202041598d5d1abe00a42f6829d1c860c2c2af80e5199e01ac03491911f2e250426985fb180902060148289066900b6014802d010204ce144829d197a0fd4082ce630c8a3edc8124081805a00a4144829d0102068c196855f199e01a41fa8cb10c96166c64a86931ac2113c65f40819a02192c15e402f80164b02016c02905120ce409b813308ad00a60168225005a02040178875052200b408280290822072c0d08081005a041401787df028a2e542fc84c31f890686016802f10ea0204148802d0052041420881a1039704a41a341a1805a00bc04081050fbe05145ca85e71fae131c7e24105805a00bc43a87df00520d3c040810508222e541a385e70c360a442fe8b590cae1904063868d185a0fd41f883f70c8e450410b800d003a205c333817f034219547c48e431efe0c041c7891883433d847ad8833071e249a082c02d005e21d43ef8081172a0d1c2f3829116b2031c4af40cf9726237a063cbab160500be040802f052200a40168b951822305a017c029005a02040678411018e0d3c13582950ba617e42ff8b95068e11fc09a848309a606842c084a905fa2e4c10b819d04ae0acc08282211ed636847b08f391c763d9c16380570c16165c3ce80ab082600bc2e184430eaa1da439a800908460eec0e5908084af445c5d68021015e171483e90350f1a4a0c7e040cf819e00a401680810522307465840cf819e00a401688c504ad033e014802d0102033c0d08257172a179c7eb84bf19620fdc60280f705f9041632a8f511b6a390c08285970e890b1e02b8f391ece38ec01785972589095e0168346834302c416a9116805300b4040802910ea0a44014802d0fbe2e541a385e716b2059c261894d1756368470080ff04ad02e62b683d90172191a014c02d069e02046478029172a0d1c14885f90bfa17fc09884d3064e1604252861b0906195c26e83d9118100a60168029068e04d40698bf680ab0bf45f84029991e00b40408b95068e17fc2698581094e12a414a8047129a01fc10e821b0a8606340e0805520fa149c1c1802882870c0472040e391923da2067c081005a0a5203fc8f31d9101563478c9080730b7488b402d81020a3c01c802d0656068c36b81331d6900b601c8055005a033c03f863b0c31033e040803900aa00b41478f2f019e068c03f86270c3101fe01c80e31e5d015604080391e520a3c77382931b2e3cbc135832903461b5c3f780b12176399c0d0836707761d5c8f7402d81020a4c01c8d971c6a0154797828f005a050c0d182cf00fd050e0408039005a3cbc14786d71722038e3258f30805b0a4c6cb8e3500aa0a3c773802d1a5e3cbc13582f7019e3c7442d87190e421ec436c85931e62179c30c83a71d6900e60408039052636d4147855305ee38640a181a306520cac370805704d6390c07f82c70bce3f1424d8edf01fe029410e821b033a07ac0718cd6858f390c7cd830d1241050e040828f0aa60a4c01c826b0c2e0cbc0a181271dbd050e1598e1905ee36d478a8f890efa179c39291410dc60ef41fe8a6100ae050c10c819d19ae0f4c36982c720361bfc1c7835b1fc20d123becc950dc704fc76f4653881a3b7a2a9c0810072154c0d18329059e3d443298e430dc3234c76f4653860e2fc22a9c0390c2e11b60998ede80730204149828f0072068c194832b0ca6192c23682f70f42015c03f85530efa18ee2f38b5880ff0bdc325808104d62744370821d043606740f5807f1e2e38bc6f485e71f8a029407f8cd70936038e07186e30da501fe2c2818d033a08ac325808104d600b4408863b0e421b6403f843d09a623742f3861b0e4a129c35e8c8f0a8641f4065852691bb237407f8e448dc3107c75388110e421b840168e2b246a376a4e8c65304d6041c789863b08ae067410e47a19982330c6d98db70bce1c947e284a71b12087410d818d0d7a149c2a18c8e88db192c040803903460cac1948293051e0b3c23685530c4e1df64698ee08c4f0cac19484a909a617fc647455391a6115a236c653010209ac2368057093a179c313847f0aa61df468d8f111c5e3bbc01785970da60e9a3bec057005a204438c87210db20e9c6788597000118ee0168ce31021154e1358ebf1c56154c75346279e9e390478985538b2e1c64408449d86e22fc2236cd911af2366c6d9859708fe1c6411b8db0883f376c07f8e2a820f041c70b80ff1c81041e08681071b890e9e8c2821d043606740fa807f087a134c25284a7090611b201cc081051e0acc01c82f70ca6192c24e8dcd0bce1c947e2914107e2130c19b40398566020414786530c9600e41d38b91192a166c6b08b8a874f0acc1d38553057900e6040828f0526192c31d8627056609ac3be822b172202c464a89871e2e3e2c09b847f08ea00b485d8f951d2e06841b391ef0e422dec20f8039087a3e7c26985cf096617ac87a90dd133a28623bec081051e194c1d381370c2f185c3b5c2b3066d18ee5c48b911b6d154e09b84a90aa50d1e5fe863a85fb0bf495a4305860a0d1a139c0412329095e76482571c7502060408b6916ee0fc4138c3f5037f0fdc36e40818102) (ReplayFast.packedGroup 6 0x4460728c9100b20444136805904dd0446003803b01ca324402c826f08ba11cc2698a330bd62b74259410f966a16f42f585f7013e06ec20840339df238ec7b38033046e3fa491a410d821e0404720410b82760892072c059052a016407a8b7680b7346c6a882c119b1016600385cd093200ea02ac05500b23da40888db280b304340878da080ab38040888d708077001c01d805900aa039402d90e10ace156c14682910fca187c663841122be45541a48490820f17fc04c405b8076001c072828d0082015414884110216016c090809b08ba09ba072c059020e001c01d85d9009a160c870855b0ad6290402a83f707ea0fc4072812b029a1b72083c055024a1044083810b025209ba085c2fd180d041e0d6826b024a00ec003810705660bac4b0810b0ca209d20d8c543249606c42938b350d3a009438a817e820f049402c81ad0bfe09ac00381a3050609bc08384d3093625841918f211e723db46d085e304b21cac3b28638835b04940a68b76824b015401d828f16c9042e7908f391eda36846a28e0080ab0164003803b0bb2089c0d6810b0082015464882210b060134870855b0ace15ac52082eb05221f9413d812511e212448e5915f09ee027213dd0e10082089c148809b069223c48e541e98cea41f2085c0070076176402c8c9121c218440d6810a825708f4050410b99221a9c113810b0bf2195a085c14d16d1039616f85d90b060134870855b0ad6290202cc05901ca042c60282fd025607a2085c059180a257c18e81e881cb016408582a3191e104460282fd02520392085c27b0546301458b86df0216257a151c05903d2301213dc059000e09ec602831d12bd09ee13d84851ed109d65d18e1a84db04ec208421f9b9e38542738e1c829b09b413a403180623684700810d1ed104ae09087d6820f07a458b82b705690166003803b0bb2089c16f821f029a04ac4788107065e092c005800d00b20fdc07d84670545041e083814c843f00ec147821e854712b41cc84371765087e003803b05be0a3419d874d16e905361b88c0480cf019c1a140e584f6087a01dc0e5054605341a1803b23061042033c0d300cd0ad678e83031ea50a8e01d814d0686039402a811b0529019e15a81a2807705341a180e504d6001c03382a307ee0a546ba8485091600ea151c0670546438435380070c2205341a180e5110612144788cda8547019c0a68343000e323c23d8485180a0bf405683f70961019e0a6834301ca32440338c06807709ec01d4283890a09be137827b8c9e19647b6426f9ed2087e3288f9880cf0bf40f487d700ce35d414a414d81ca001c0a681ad065209bc10f8acf180909be07281ad065205340268583000e0dc460290e10ab615ac5d44257881a098210fd0e10b9a1844317414d829a2b3c603414d86e2301a055c4bd17f101665678c0880770dc47728f2d1e263d3c7cc8e411f223e1c2f1860d196a016405584130076172c3938749200a1674362835906b60a8c32e814d1efa0ef41aa410583ea086a072c25701ca04141a1821f1685095e08280e5168607a45a1831d11fd04160728ad51685039607281050ca204f2072c25701c9098695f8dda84af257409c82ca81cb001c4ae822f020a0b2c072864f129508d60bd89ec81cb173428d80e508ba338403f8a330bd206ea117cd2f1a3609bc6ab4225a4ee3a9a110c05b00a904f609e8f20843f0bf408e86da83d33c8479c83091ed903d607a827b1e4106b624e8107959e2fc2072c5cd0a360392082cf311e2e09bc7c540e588ba11cc38e407f88ba429202fc11d035900a60728cce800f00a4003805f020a01fc5ca8347050a174c81284c7020e42b43ef41a18cc2462a09accb7197a072a082c05f000e00a45ca834700fe0a146518b69098e324485687df197a04d43368bf107fe0c6c633407f800e2e5402f8875064e034c2fa405f800e00a402f87df10ea01fc0f440a587e20fd43d1407f972a0a14655405f8052041414281e90342001c014832716da02c48568647014a017c035846707fa12bc6088dd500fe25320f4c0290342041400381e9050a0c9a0f4c5f10e49072e17f89ea820b00a40d081cb197a0fd401481a122da04120e5c0290342001c65e8c9107fe086c5aa8ec8835b01940fc91aa8343001c5ca410799f2243c36a40ff83f22802071cb39045e3542064cb9b01c63682003c0290512001a052cc0303d1020620f8d88806b041c635402d90da43ba003c029005a0294014802d010235746af800701920cb4130803501cb17b42af806b19a10326014802d0abe333c00a92291921001e0408d5d1abe00a40168ff7066a0ce416785ed053a157c667806b00d20fd44a08c950b9e001c65f83a50a22412a040c029005a0204052c5f119561c92040c081005200b42af8ccf002a48a4052832d19210296014802d199e157c00a922900d20a7404082cf1fee192c2cd8c951ac2001c65f869307490206014802d04c20ccc2af801507da0aa201ac59f0b4221c4132402d806a35746af8029005a0bdc14185ed035a071429f8081197a157c3498069142500d6014802d05ee0a0c07285f122da32f4132806b00d206841598221230a07140e5843d043e33c466c8d5b006a029407f802b01910886014802d05ee0a0c07285f104ca01a40358cbd0b22330c66081cb8ba625020d0c029005a))) (q (q (ReplayFast.packedGroup 6 0x398c3e185bc803b00c400e802b0672001c018802b003a2da4019861f16aa04f2019c03b000e00ac559860f0bce0074018894d191e220c04e80350c8612a40194035808611740634031803a00ac5b480070076179c5598d8f00620b7c00181231f6d00c601d800700562acc307801d0062179c5b48bf10c863edc01a834301ea29bc11240359f6e10cc44b85cd0b820534049812100b100ce347860f0bce2acc00286430a7e12ac84f81fb02922f340fe8343148e117a015c0070076183c015803305ca3ffa019c007003a323c0158033090a253401d8d8f0bfe0b645f881d5008100ce0158007007600c60698d8e80570074003803b005600c40548033129a0a4c0724033800e2e04307832b024e068c31785d904c100c6015801d000e00ec0188033129a0a4c01a40338c1e0cac7ff40318076027400e802b000e00c42408bf1066e0b445ed84730b061aec2b6894d0526041404040318c1e0cac018402b800e00ec04e8033003a323c34788830b06183c2e685e7000a17fc321901318be16dc353807b00560d0c5e680b718a210fa015c03b000e363c159801d191e17fc5f880cf110609ac2e0829100aa00aa03dc09d000e173400e8c8f110600ec2f3860f0066190c62f8d8f019e1a3c2c180e900f60d0c8bf922307f6312414a8b5f0242196476e407b8b6e17fc8098291047e08f48df8c2d21ce49fc03d81b103163312067c033000e00ec054c60f0952047a019c0070076363c0808043013a0074441826b000e00ec30782b312b6179c5f8864305fa02a423382d70066121c0674101800e00ec3078fff000e027400e8473090200ec307862d17e20bf4067811f110618f462f40cf89ba02e204ac11b24d501665548c66808330547b4401d800e007402c82e517a600ec307862f0b4a4b1c02083350b4e336c04e862f0bb22f4c1f883f506a2454438f8c3880b300740208059066a001c16f840d01290166003801d065200ec307862f013a068c2ec83f100b1025616581d280b3436c12b4041800e00ec00e832d1b1d00c631784c323a1007601d8007020600742df80310916183c20885e71566190c7db84ab16e20522018c0310686010400e8103013a160c01d800708221af41f8917f0c8e010c47f80f5045e2acc22881bb24e900c6003801d0c3e0104081809d0076183c1fb8a47006216fc2f3845e8063053401888fe8083010400e8103013a001c01d860f08220fc4106805901a63ffa02cc03b068645fc3238145186e179c0cd4041803a001c01d85bf082202741fa83f100760fdc00385d9003a089c081860f194a1b740a680410242093402c85e70f19023688881a880af203c0ee401d8206027401d8007003a301402b895f0222023414a8add07ee35d41a1408d800e183c2ec862f05d60a4402a405780ae0a542f3809480af183c2ec862f047a08fc2e082fd044e160c20886bd0d76083409085e7000a3f5c32184670cbe1a0c0d4817b0216105c226847702ae439a00ec26b020602742c180070076183c34785ff0b9a10441fb862f05660074523808d052a179c3218467042e209c2a181b7036a02ac915852700ae404c17e8111035e02e4243810c815746243c6405787e20fd4208805707ee085c0ce8667036e21bc0558e5e811b001c2e6803b0c1e0274081862f047a17041758227003a0acc1fa85ff07e209ac14880310056015e48d8919019e40cc48b401d800e173401d860f013a040c31782b307ea10441f8868f04d603f410680d3234a015c14a83430bce00140468121091202e43238579090e00740bc915702020436054803380663802054c65902863cb202bc0070b9a00ec307809d020618bc11e85c101a6469407e82b30d1e17fc13585e705220404015c09d0d1e00ec003895b021e30b47908f391b4238047b48ffd015200ac02b84410895040606991a50822083441f8a11185a06a40bd810d0201044617e81af0085043e32c8c14821b21a4270816312d1042e0418bbf05f63d3473784e71ea902e62c186bb0171040e003803b0c1e179c32184a902063edc5194103820600ec003860f0bce190c25384a5095202742c18737090a1204085834303a202e2085c09d000e00ec1f88583044e0a4400280c7169a0bf449041038076001c30785e70986190a080ce790cb23a4a072c8d309b5027600388430075010e021810d0205016620c841b14ad010e0808dc48077001c01d80e500860fc47e9803b000e185407280590456261c182809d0b9a415c35f86a719b6301204ec059060a261c01d80070c2a039402183f105560b5c02685830456173460290e123961a9c1588b43002a003407a809d021e1c8c05040438076001c2e080e5000e00ec0218fd30d564384647404381ca001c01d86150456261c0218c8f21c204263538cda8087261c02c80e5009a160c003803b0c2a08ac5b48c8f01ea1a3c87085cd1ffe472c2ad856720820b642f584b30212042c2f58147092206ec0218ae300ba0272084cb310086134c24841039c76040c7b441019c02042470b40e58076001c2e080070b9a00ec30a822b01ca324402c81af02222b742088987196217fc2fc8cdb020204ec137410180762b744c380070c2a08ac6588b35082209bc23984d30966143c350878d0cca04944b08129020230ea094ce010ca2386a092c1b70e750406419810117ad) (ReplayFast.packedGroup 6 0x14ec89282090426038c54a40b791c223bc471405f931643045d8402b8aee00ac29d858b0816017a053c88b0dd213e2033d04b159219ac3c581a880cb072406e882d1fbe13e202fc577005614ec2c5821500be01944598fb313ea14ec8a389f7086215ec1fe89e712e20ffc4ee83e5198e27e426b852b138e0c74033406587fa0f9466380650d32233c430893e80cb0ff41f28cc70a760ffc8a38fb300ca01d405380b7188e3174640818700b102de03a808d016e07340678187013a2fba067c3ff17bd02de1fe8be6811b0c7404640a7951e14e452e808d8c6e0e5a032c3e50a762a3462d81cd20f2331c33587ab18f1017e4ff806507ca15dc015853b0b1608542c384b5228e3ecc54b83f9190e254463f8c4d1856017c03a818702be2cba032c9ff0aee00ac29d858b042a2a5c4a885730a76451c7d98065011a321c63f8c4d016e32342bd84310a5e01d40c381a71f5e2cfc37a854d0f2902365648c8c80cb019463f8c4d00ea061c02c80cf18ca031405340658d260fe4350866b0f560734632402b8aee019401584c108161632015c0650aee3ecc072802b141e281c45e8a1b07ee263c0e484b90ae6023405089d707ea19c45e089e30d2a06a40c484d5105a05746c9408d87c626f4020c88b240a1c02015c0e500ca03a41fb802b11d603d4046402b80ca03d403280e907ee03947d981a9005605847d983dd147a245438286f90082325c58c8185122501061ee8a3d122a1c047ee83e30ae23ecc8cd8b1500822c1c56c84b901a503d62058ff081d332a407280651f6603a44b18ff1041603d41ee83e3147a2c9c5e8888b1af6466a07acb27187a260465040e992c6039403281a902c23ecc074868302f600ac1058e5301df19bc61e402b82c200aa074c1a902c20f8c0d180c503be1c1c3768ca106460462015c02b0f821e4c385891503be072451e80c507be2b62072c97700ca3ecc54e88d7154a14bc03a84b908622ac41fb8a2f030a037437d87b702ba1d9c222841d1a1606a40b184e509ce29cc1ee83e3240a2a2452986e70f7a1a944048113058a1ada069c32300f501962bb8fb31926034c2608467228e163428782151f920ff407783e705c2019437b894f13fa31f488f84bd00ea368a069cfb301a608547f887e713fa2a540b0894f18fa321437d8b1081a727f464980d307fe2a547d9894f18c631f46428c4b0ae612f40e6852f00ea10c40c38faf00b205743f38d0b083a11145f9877301be18dc3bf40d381a608547f887e7152a27f4071d1111621034e1fe8c9280c333bc7ef808080bb026402e80611f99033e29681611062077a05bc15d02c21dd464640a98a5a05840d340a588aa473204ec52d122a05844184081897636ba03dc0c51365019e06f8637256e1e043c387850eba1cf4949831107260e542844065891e0bb4248405f98560ebc62640598a5a0584418906e80ab0a5412f8aaa8087384414a84530bda03e2020cb1500ea23aa01dc16122722cda015c93115e630c437d8c34803b2bbc5b74007803a00ac14e8007003a1d04015403587e232c2003c01d051600740158065000e00ec0208035236e32441fd8fd306860ffc8d54041882203fc02f8285068500ee003802b006a46dc01d83fb1fa60d0c08e806680773244015801d000e104402f8035236e0d0c1f68fd2806b0a1400e402b803a00ac394801d051600ae00e800700561dbc015803500aa00746028cb1191e02940e5402b807600d44c3805500560074003833505ca0b4416f804116ee301c4b086f1008609f4099403b806a261c02a802b003a001c01d80418082438201dcc070076258201ac055000e16fc02a801d0be232f4003860f005600d4818833880ab0074144800700aa06bc03d81cb180a001c03d8987003a08a402c800700aa06bc03d81cb180d01ee0038055005600d44af8485019100d600e8007005601ec01a868f0be2183c11483f10b9a10441fb83f51fd6006c2de84dd1122150c10b407b803a17c4003860f0c810166870861102110156063802b129a001c00e80c7005625841f883f50bda0a141348343002a46ba01dc0c7035e072a01ac02b000e25340648485018d00ae003801d005600ec01a8137025e17b42e6855f0c0a1dbc035848b029100d6003802b0076187c00e81af006a072c5a18c050bda17342af8ccf0c0a01a4349853f01c5010611485ed0b9a472c302403b806a00ac00e80070076010402a8c8f21c2261c11491cb0b9a47c202ac04d0b060cb41fa845b04c6156c2b5859f148101060208c9080873c5c717830b1ddd010601d832d006a00ac00e80070b9a08e40208c0716ee18bc54885a90dfa0994378800b00d601a413e824b1a3634744a040418056333c00e403b8056007400385cd120a0514266904e806b00742f880070056000c13284c318dd00ae0158289003900ce71b82bb1c5d00c66c88d7d06c236a2015c031130e00ac00e8229000e00d464785ed006500d600e802b006217b41fa83f1130e00741148007006609a46028015235e072a019c5cd133900c600e80070be2183c2e6862f01a6190c261828b028900ae00e80071a5600ac6488c070396104430a85c10d86081c10685ed1962007411480070b9a2cd42de8c2d192206a46588a1900621e340bd868502c6058453840319bfe0e1c538911115e100ae114860f0be2)) (q (ReplayFast.packedGroup 6 0x253418e868f0b06333c6948eaf179607e471880df1906427c1db409d80760634004887d1106039c4a6915d013a00ec34785fd0012220c2fc85ff18f614ac83e899d0cea0e043188c5f198a320c037878281db0e0483e409d8012322201dc03b07ea03b401d80f9198e06a41ee809d022600245b189ef18822a1c0878b0481db00ec1fa803b013a044c1f180f9198e06a40768009020a27844e4898d0d4a26fa082c6a501f2331c0d4856f00120f8c0768629021a19ac69186b714fe04143de410d87c603e466381a901da0f7483c853f021a45046c78ca30215043607c83e321c2226c08686a91ffd03b600480ed1375044e1fb803b801200ec64789fb02262c3c549800922222b24644411387fe00ee04e80ff007600245878c4913f62da41d88a932442331c644403b801200ec1fe8c608077027407f800902262a4c62489fb16d20ec40c38acb00763222089ca9313f631ec5b480790a5e31241d8818716b62d5c140872d0e5e1d3c304877b073a06ac281815d02c2111c644841d105d04468a0889a821f0ec4910409d813a0fd404e800907f6323c441888513f631842fc85ff0bfa26748208c7b07fe043c5f88b0f18be06146aa8c82821f19d485c409d813a03e466381a900120fdc08788190ffe44443f4410f81f217f42fc8cc703520f8c0d183dd001232cc8708d8f228204344f78a8722222c12086c4090012043468c89c8813b00246478cc7191227ec04e8b0f22222a4a04ec009191e0ff463085ff18f6331c6448c4913f60274549410d87c6102c08587dd0c520df46c6410b8816102443541058d4a1d6c0828a63145a04260e79294820b1d6c7ee917d21aa2b92076c00907362b5a04ec3e7039a061c004809d020a01bc03a8c83129a03b4261832b150904160e686a502c2135c2978187007641bc380875b20b20e441df40ff8012323a06cc3e30346002455683dd001231c435280f907c60f74004862901fe257c1fb8b2307ea31540048c0515320c5c8be87610ec61ce48358d990592479c05f80d901c236746538b750986094c18791fe81ff00241fa8c55020203fa081c939111a2f82080d109111503e60048aad07c6068c07c83dd001231c400486a5180a4a6407fc3f7164503e60048a1681eb35ec25140e984a63c8a071c1cf0eb101064bc80411741034e6bd888a819f12d46d281a88187072459040719ca21954724404388a63842020c9790f3601cc2ff8a428057468c02140098aee00ac93780cf250e002449f905b0a7a451c7d989471292239448e850700bd00262bb802b01a64a1c29e9147019e002462e905b161a010462390d50e1e1efc7de87030afa07347d98c77190a038c1f284f70ae61a944da8c81222a02fc26b852b0cd6155427490370d6d010601592870a7a451c0678009190a3ecc63b857720b62c3413c819117da07cc03781c107020f92004c0cf01c6034c015853d228e05cc2bb8587096a4a1c0ce857f01d21a3c07a81c901ba481438087bd01f219c42b286a301420d6488a837501fe040402f883d0b8e1a8c2b2804101ba07242bf904117963fec0f881830eba1c4c49b83bf0782088c3c286332152151420a846503ca078c15080c3029e1cd4379800902d201c42958a4c8203445433581c9187e06242b9889281ff06444e783aa81f303d406980cf1f6600ac9438c5b0aee14f42c384b5240a1b9c07c905b080103e606e853d03222fac8c3863722161c4c0378785038212840ae854504b503d62bb802b20b64a1c937853d228e161c25a80e3019e03a47d98b0b08021a3c29e82790322141c5ae8ae10c6e4adc3c386ef0e7a045c188806f04a22d42074c0cf0aee00ac82d92871f66318c63e8b1101ba017c5f940cf81c6034c015853d228e15dc82d928724de3ecc35580e9128e23944a4894f03921a3c06740e981c61aac1fd80d3005614f48a381730aee161c25a905b250e49bc7d9857f01d232145868c7710f6311c87081c90312141c5f683c90c6207b418e8713239241ac0628b1d034a2d9c1f08c23222a2f042fc87b9190103a67d9802b250e15dc82d853d228e034c07186ab0b0e12d4937857f01d21a3c28383c901ea07240208671231a069428284fd07c2430c6108463259e15b426c8c7881eb038c35580e921c218c41e485770056416c93780d3250e14f48a385071f660fec2c384b50afe2c2c57c8ae1256e1e1c377873d09f22c740d28abd07c2171c88a85f924563f8a074cfb300564a1c2bb905b0a7a034c07186ab07f6161c25a8c7d1622312c0e48041240a062433881a50e021a2c34a83e1079e14ac2b987e703c6057491d40e380564a1c2bb905b080615dc015928724de2544015853d228e4a1c64380d301c607242bb802b0a7a161c25a92871f66037402081a507c2324c0748c7f0ae630ac6268bc1031232340f6870f0e261c0c3df878503c64adc854815d0c96153c94d8daa81d300ac29e914702e615dc7d9857f04f21a4c0c8921f0792173c9158bcb120e396c0b640e5a182332a071c5770056416c9438b1281a700ac29e91470aee161c25a928724de3ecc06980e3152a233c5468a8f16961a3c0728a8300be2972072c3fb0d5629e40c486710aa2430a071c02b250e2a5a069c5770056416c9438a28819f1c5c48e402b8056449444a82130a7627f401588950a76133c6d287e7112a) (ReplayFast.packedGroup 6 0x6fe0be810f02c606fc0f6c009155d06fe1f6841107e60c4c4bc88d91462299c5458073155e073c33c8061153e1314553417d87ea043e0878009044605f408781bf219e31620dfc163021e05f40df81ada19e286a0bec10f02c60fdc1f88ff1035205f42b881ad02c206fc0f6807303e215fc3478fcb203e14ec88a85570ab619ac6df8da7076e060c22741f198862e6402c41eda222238a0dfc00907623b520d6c1ad219e278a0d6c00907e20fdc86788bd131e272c0c4910501b61c3c3ae89f1046e32dc715417d801210441898ff103520fc41fb817d225206b453b87f50fee232c5128a5900e6073c33c8ba100c22a0453d8a690377471c53e41ad87e205f47f881a907ee0ec40d68253199e3aca0d6c8c71442361c52d417d87ee22944b7896d12ca25a40c481cf01b625dc0f68fcb0e26156c83590e10c622c72087c10f16ee043c0e99259037d043e08781ad18ad043e0d68163143206ec1d88ec702fa094c0878960835b058c1fb822113c224e457e8be100e607c40d6422182c606ec1fb83f103be0ec476381f18812001a0efc9ef0336077a0f2cc71164640cc61c416382c6074c11781e507ea2dda0f2c16303ca0f7c36e83f716ed0796111816382c6433c11041638442150c0b18191132642ac349800707be412c394891082c7058c62b8221000e058c2a183df007606ec603825308122e9451583ad1875058e0f2800707be00ec110854320f20fdc7f28163249210240f88225047308e457e4225837615cc1128be1181e24e412d815d103508961129033210e2f62112c921247a24ba0f2caaf044208942a18fe5000e00ec204866703ca298c53f923d14e108961f88aae84430894110824d20ba05741f983f5156231d42b98b271812096c4b1424d99620fd4112d287044a2c8c1fb8cb08473073457286a5000e127c01d8af0844b08840f5822503a608bc36e42378e364a4a112d287044908be0048410844b08845568c7118aa257c60282530ae640cc12d8c3902ba00ec0de8cc91d69088e0e9841084434a1c01a42078a1e148c0e141fd8d4a27244f0849f13a907ee62a84ff164507c64a18c41210e2fa20f4d0810a02247a0f3c1c9036a307a0bac53102e907964668a5b210e29da0efc9d5206626320ddc31b064a24820dcc31b064a231a0aac1550f6506d62b982d2835b0c6406d8d85035a38920d8c1a902f644020d7c47d130906b693a91b283570c6c1928918834f396469541a58c1e0bd20cdc03b000d0636097882a82db3a8c1ae8ea482870c7476240539592014c26c85351a3e19ec279812f20da2f2c3da814282d70c6451b416996fa09e2085c22d044e042a0b1d24704e606f20abc0772105044e00580170225053e28886950e65053626c83b88293131c53641479826419c62241358f4604d203dc31d00f50516129831b1e41015e057805681f3158407c40ed858a03b20a1c03b22a104f601d9156827700ec59d4133807622aa097c68d185904ae01d8388825300ec1c5412580760e1a091c03b0709048601d83e8823f00ec1f5411b80760f9208cc03b1d01045e01d82548227151c0bb410f871a1662086c03b0fa5042e01d8a22820b002424a410389be276a080c03f0371022e01d808a81f3137c3d240ed9d3e2bb2074c69120f5039e01d8a4a81c700ec80440d98aea135203dc3251329017e070805e807700ec004807b18e60f74648407b80760024648803b001232c401d8009155e0f8c5e7807b113e228406c80e3077a101a071cfa701ce2e4c0ae81e712c101ee01d80091922002401d8cb1001200ec557807b164a15cc01d8009155e28643d7911102ba4abc0d4407b80760024658803b00122abc2b983e3179e28641f98c5701c6081c4b089970e0a1be407481a900f62b2c64f40e9830e0024296816125a6244c5bb85ff193d038e004803b155e15cc1f18bcf0d4a18a407186b70cd641b41de8009179e301c5288867062e102475c407b864601d425e807a81c700ec0048aaf07c62f3c3de875b22fa301a06cc19104f20e04069c40b204d0276335867b1a4606a2047c009192100ee004803b011e0f741f180d9104e0fdc49683f522ba0e040d4809d160a31045438be9174e07242b8840b081206f448280e301a6250a071cba7062e18a447b809316c63704074409d8076023c1f180d922ba06a404e800907ee0fd4413866b034603b45168a630ade038a076c571039a03b40e68009020604043ac892081db00243ac8ae481a73eac6bd9038813b00ec04783e301b2209c1bf8381125a1a3c2a188f71f520edc8128dc1135a042c0d1408f8012034c01d8c8f22ba32242b783fb013a1a6c1f3808f01da00240c88cc5204e086c042855f03221a6c1d5837520f9023e0048a93161e0fec6308543110a064434d916f011e03e45f8815d07020dcc0b5825b207e09741d5894d0bf2336c066802705120a9c508929081f3150c32d40d381f20024647868f0076150c0698b6911060f840d28629064241f4913867516b60ccc7f2895b1e45034e0048c8f007602745878c491526072407c83e1034a04144a680d30ef104160488009039215cc3bc870f0e261c0c3c281e302ba437434785fd11062fc444285ff18f6262c64184c308ce12b40f4882a81f3100404ec3ff007603fc43e8543031a00244418bf101ce027419c8b5b17e2)))) (q (q (ReplayFast.packedGroup 6 0x1ac0348059014a0fdc50c8c5718e6295461d406b80d20164052807b1f4e0fdc0ae8c5718e6165461d4069814a016403d8029065202a410b8407174a0284347841121c217fc05a806905d20b9c3f2870901ee12a40f7849280d302d410b85730186259c8db829500d20ed4035870916560a1c05f80cf181e466440d40cf83be033c4518af0818702d410b806f0e76030c067810f95fa4b444f040cf95a6077a061cbd901862bc205ac221117502a6052807b00520ca4003840b019e101c5d28227047e0b9c2fc80a1104e43843f281bd07a2063c0c5817f09de293c01387b9016a1c2405440cf805201ec19485ff00b202942a1819d080e199c050868f104e24b49158c0d00de02a40678afd17c207cc62740cf819e2c145788ae5067e050a067c57303921de4387870303c6057406790330786206a067c86f018707cc61740a9927223a44a19033125d02961ef800680f7066c65883f500f632c204ec57302ca19bc3ea407f98aa31c461c81fb03bd01ee1f8806787ee079462a404191b228c453a8979030a010202ccaaf07ea2abc1fb8aaf145a2ab401485ff07e223545318a8701b6073c53f8a9b0312479c6aa870f15461d7402c867912e901663ff88010d4a209c49685f9133a20ac33a901914e100a602c8029021e06fc108820b00ce01ec5bf866b07ea01fc06781a913522b1c4db890280ff15cc4d48ac712062d1c5a980db02be030a03dc05900520fd45bc406780b200a41fa8a4280c32ca40d440598052043c0df820b00ce018402c8ac7120606745a380a91f660072033c061021e06fc1058059005201ec1f89115081a019c04e8ab9030a01fa04ec009030e01fc55a8abb063a3d8404e83af156d01fe3358009136e441496881a90e1e15d433d812f0e061d745a48341117101ee4808b45158a02a47d9920a80cf0fc40a288da80c3043c0df820b00b200a451c8a1d118628d406d8bb50e261bb47e78fb3147d0166014810f00b2084410588a912f626644ca8bb51f661c4c4cf87851316268430189a680b300a408780590dba0fc45bb405984062692014c10f00c206fc02c83f50416084403d80a500522c9c4768b0916fe07340da809d15e900a61fa8211039206e45bf866b005201cc0da89b703522b2403f402996fe19ac29d86cd0d2600242bf80670f1648ac49981a900520ecc2ba8a1f1776052a052c3ed00b101fe0548bdc80f7286c45f8991139a14ec03d80db07da27cc8c387130dda3ecc8a38a09116a291202cc10f00c206fc0e9807f014a082c108813502c601cc0a38b0900b22c020a3c5730f76444438781a90e06033c0a3807300b2079a0b1c8ed25a2444412a413592c601cc63a805918b104ae2b989e5132207240c491050e1e1c0c3ae87bf13e61a94819906f136a4a4c1e089d902ba02fc19e82970fbe422409540a5842208dc50d407f83a6043c0df8061026a00241058211014a14ec88a840d02fa01fc0b58af7035602740b18aea82d701cc2bf83b100b205ac56f407f80e6084429d9115081a19ac0048fe5136e1eec96881a90e1e15d46638da50e061d745dd807f11721eb41d88c0a82fb00240a288df11c60c6c1d88f60828b4454335853b00121e2c3dd92d103521c3c2ba8cc70e061d745dd88b9125102961058211028a01cc0be8b0715fe01660e685730012061c1d88059014905f603981ad039201cc2b9800907624884052c1a91b5a423c6d280a5013d051610588eb1276248c129817d0afe48840d48531081a0c6c5154135837e00240e9810f0416084403081350a763f94206814500f6088c4c189c301b607c471d4223842200240a2807b04160894111897e844b0844004814500f607243bc870f0eba08944e28c532525089606d8253044905164578145115904d645e89e300f6263c0e4840d0ef21c3c3ae89f125263d841c78f21026a272a0e9c10f037e082c2bf806103a614ec1f8823704a20ec4206825702d6093212bc251076223b491092d104ab06a4067893284a324f4580807301522f92126cae9039206d491081a9019e2f7211bc53b041608442bf88bf00f626444e680db13ca094c2068225196e33b48d34225842201ec1058e3103e3180c07b41d3821e06fc105821100c20fc450d8b270373258c03980a9181106b60548be2829731b46d64061821e052c108806112f206b420681b88377299c0f98a9e8373082c51888d900e606e41088fb30c06027c48488d11aed052e557806187ea06b40df810f04160844205840d0a763f9411285830372074c03983f103e21a3c0a581631ec20ec43fa8a2514d229640f98061037629ea0e9c8cb03a6231a112c1b912da25a4111c2531e4107c64b78a7714b6074e1d88a36837f043c2058006835b2ac41fa8aad021e082c10883f10b06103446b897700e62a240dc8a8114ca28bc1d8825301b628ac29491e0819f19ec59f8691149102a60c280db175e1c4438986f90dda02a4067910a82fb0ec449d416387663d82087c163021e05f40e984111ace0fcc1fa8009169e269452192d1158505f6087816302fa0fb40df81f10359088647492d1125d07c61f980091432258401d8c3b036a4b4444e41ad837e043c0be816307e6001c7f881a90ae206b40b081f100e608842bf8693203e3f2c29d8b7f0aae19ac6d3818301d2113c1db4221a2222c9a0f8d0cf12c5) (q (ReplayFast.packedGroup 6 0x31cc5c9833f039a1a94949849f0ebe2ddc3a58753040228641d7815f135e0dbc345806080cf01040f6805480b301541ef840700830fd40338055007602841ef800900d21a3c87083f7008217fc02c807f15e2215442b8bd913aa306c6078c2f031244446aa81a90bfa0634619407f80120184087800907be15cc05286a520a61d7c3b0875b0e9640443c287bd0d6e01fc0af870c80ff188c0048029131a28144e4898b013a283450581a880b317fc05083f721c22a1c516805914c629fc3ff8801153606240d48d55025e2e1455140618cd619bc030404180aa00ec03480a107ee438403383df001200a419686dd197a01fc0548bd913aa303c4b98040815315cc05281cd047248bc0fe40a593de48bc582407f950e28b45318a7f14e21a940e7849e80d3019c1fb805507be00ec004807f1559019e02a803b014200a4196820d00ce43842a1892d104e0fdc2f38093037a070c0c5829b00d222dc81240698a86070c0c581bd144e00ec5e382e905ce08fc8df814102fe11ac07d406780aa0f7c01d800907ea019a02ac02900aa084c003405d839243443dd405994e22a1c4ba836d14fd01566a4802880a728643d78b2480830c6c224402b83163a32014c02906520164029804100aa408c6d28ac9047a14c426c857f02ea3ecc214802b00ba46e40cc90b680bb13640948533234602640cc91b880ab00a402c805307e601042ba853109b215fc1f6902300aa2dfc2fc8267025e17fc366805d23e619345be84f10b7a498c30986930afe180c23483a9092e01145ea405d80aa0164020853100a61b3401485ff025e408c13385f91b4a0ca400483ed1a1611fc8d285bd0012469468586930aea14c426c857f0c0610ac508847107520bd4153861d02b22f5202ac0590082408c014832900a60fb41fa83f30a62065c2ba87971b4a136402a8241047e017432681950afe3ecc8dc405d8a62136406c8dab0b561a5c1bc825d0f9a15fc7d9914707523f5a02ac009018615d429880690e760152020c02906520164029804107e608f402e80091ace08441fa80a50266069c05485f90cea02d4091914d24c628441088029047a00242bf8329102e0bc475686b10912149205ac029065201640048053008208f46b38211014a0174054867502660fcc1fa81a70bf206a419e8a11102e02fc05a818113e6444458440b580b20174020802900a60024194823d1ace084405280a9073e45dc2ff83f307ea01bc51881bb11b102a601483291ace084411e867f12b2038c8a58fb3216e468a052c129024a0da41d183a1073e00fc1bb404180ba06a40298059001200a419483f507e61044108817b01522dfc29d86cd0cd61a1c3e18665008202944ec8d23183d029641981650ca23a5a02ec3ed00a70164014805d014a02d46d280c700a600a41948d670416369429884d9047a00242bf8fb3085206bc05b8e10818f08f40048329018706bc68540b7847a0ca48dc913b234502d601480a5047a017402c83291ace084405a80b722960ca44b385ff216d02de1948d67042208f409e800f002e0ca40838966816b01640528029047a0ca46b38211021a452c4b38fb3216d029602c802906520024208820b00ba029405a840700520ca400484110422099c2ba85f9041615fc050911521c217fc78180b71a1647cc4d840b79b4a002423f81a5016d02d602e80a500b200a419480090822082c10881a9016a030c02089d922222bd2061c66f008204ac9688d2311de2bda05ac029014a17e402c853b014244542e390e10d0e16c435940a580b200a419480090822082c02e840700b202840528575016a053c06c86bf0b5616c405bc5310d6502d6050800900520ca4208820b04220ed48658da509b215fc05a90fd04d21f3414a8acd0342113a05ac57509b215fc6d58e110e62054c238856c814b016401483290012104410881a90416029405a8a72814b05ec34181a9036219bc8e2897680d31364004857f0a6613cc326919f21f6498c158900f1a61017602c802906520fc402e822f041601a411e81a70a7617e405286d080d3016402e80290bf20ca4117820b07e2069c034812f1b4a0ca41f8857f0c06347c0528645044e29ac50886ad0b7a15a41eb862080d306a402c800900520ca41f8805d045e082c0d380690bf2084429d86030da2242405287e50186010405b80c7126502de33780cf0392031c05b89908187017402c853b00520ca42fc83f1045e082c0d386d1014a090411386ad0c0619142bb81a900d208442bf82eb05aa11d43108d0f0ada336c59a81c707aa19a433580410186033e5e087ab03d22622061caf50f162762052c577001215fc2fe80a505f20bbc0e8847307b102962bb80090afe121423a82f104560a941eb905080d301742ff802880bb016403480a5005208f41948fb3018614c42ba8175155617a42f6805d0529030e0148329047a04348a590b712cd02d64eb911115e5029605a90ff00b20294105806907e215dc05485310afe13643988dab0d8246e400b90ca816b3ecc02c40a983522ac459391111435029602c8009236200a2034c06900b101ae04387a880d3002401483290422104202cc06907e601ac02c806900520ca410b83f51ace15cc61d8a19245e2c92035c06b00f601a401485430d26001c13c840b032243cc6de828b122101ae1f680698336) (ReplayFast.packedGroup 6 0x8340458410813300a4886408b84d600a404580090346006c09083ed07e20f1c04c8247075a315a02cc02900b2068a04ac5230a26428a029c935075a0ecc4ee4023812a004c02985d5004600ec008867301da183c2f385bc81db006c0048c910036486408d405380a6006c08f82e91c42046a011c01b0236008c1fe801b02360f1400d8009023e0b8c1748053004603ec08387fd0232175401d920d0b561a0c346810f0436028408d83c907f6024c0e09227031e03b2087c10f100a05b2083c0530036047c1748009020e086408686cf021f392c726835b1c8d04361e2811a820f008c00d83fd023503ee029801b023e0ba408d803b1c421a7c3414095803603fa029c0230026014c2f3803b0022173430785bd0036046c356809512d60f241e2814d0d0640fa04ac01300a6179c01d80110b9a183c2de8695012a03c2076c9b908ee179c2e6896b12ce419430284810f89025600980530bce00ec00885cd0c1e16f434a801b02361ab44dc8005023e0ba417180090cca19cc34f83fd07f605ec4b583c920ca11dc24080952276024c0db918f0f4e03060ea894c812b30343e2860480a7006c08d803b00a6353c913802280a7014c00d811b001232441e2903e80a7004c00d811f023600ec0088009142217a49138c90806b0fec64840238012324400dc409004600c401a802917a600ec00d920d0a6a15e402981190b9a18bc30a86110c1e035c00483ed07920f2c60390651972192404a91b716ed008e00d802917a600ec90680350b9a18bc30a8409081614d401d80290af2014c41c401b805200d42e680d70012301c07d803520da00a42e6862f0c1e035c04c81a300760024083801b0ffa33ac5db823b0fd6331450c8aaf163e205415b8022803700d401485cd0c5e185430880d70132048406080ed007603c428b83c90052068c3a384090035041e01483c5024103ee01a80ed0052173431786150c22035c04c800102420f243a383c50052068c42f84090182006a078cb2920fa05ea076c50d0a3900d6004803481d70f140c940d78026370431785b50c1e2672067c0cf01ae0d740768e6881af218c6f940cf909e0ae415f835d1bf900d601a8030818f212c067835d018d030e06180d71eee0d947c740d980760aba06bc0c306d60d747c240cf9eba382c15b8f42818f213c73840c39d363a1c1af8e8e815300a40d1813b07e2026601d8009187500561f6801480eb0fc4018c0290241008e73283091cf9006e42088f4803300fc8fb40118036089c11688831092002403a8011006237fc00d87f9102607243e788490b72089c00f85a7045a0064340857310ba1de4387870303c620f4078815d01b62f5a008c01b001221241138023002208b40bb912f0062085203ac01b110601d400d88831092030c10780a880eb204c018c01b1092008c00880a9040a05dc0048227002208b400c8209040a1f3c3f08fb310ee026403a80308187006c3fc884925a21f82054cff10012089c0118011045a05fc0548f82816f08ac11391a5066102a62dc85a70d0d006e00d800910aa02dc054801b0052089c0118011003e08a411692610186035c35a813102ee397c32c881a8187089c01481a30b6a08ac2d3862f0bc902de05b80a9003600a40d180c3016e20a41fb83f1100e40cc41140c38456089c114822d04620eb45a082471666223c77b8d17067e0c541e5883a816f006c01480b707da048205bc01b00122192054c4090037001c05485b9044e169c116801b081a30a46ff401b8052068c11582270022007c00d9106815302a401481a30b6a08ac11385a70c5e0d3417b840d026e216480f8854815320dc05b80a907de211205bc7cb003e006440580f101b600a40d185b50b4e18bc05ac6291c8502a601481a305321f2c01481a304561fc48a980c51bed02962cf854a812f004c66d40258ab644c2010c43901d645c200ac20d00520cbc47b8091002a00844b382690b3e483a00ac013002a044a010d2110529004e00980290b6616943178bc91789006e41080d68027221c4018021014a1f8c01087d100261fec0ae841702c2057c440882f1099004e00d8013014a02a404b80210b6616dc2dd85ad0b4a2094039802481530294009801b020e00842d985b70b7616b42d28d15004b195c01080a502e6105c009802504ce473c0bc8879097a13046bf40218b4a00a42d9862f0152169401485b300420ab400980d7049e00ec05a81a71a56068c0fc8dd6815316cc0148021055a169431780290026008406b81a3015202dc2078420816b008401483f10552004c06b85b30b4a18bc0548121016e0a3c19a40a98052068c00985a50fbe179401d824e814b02a405a80a504222f12052c0a5043502de2d98021055a0bda052c0a502e6105c20d92ac814b150c0b980130042035c01480a9014a02d62db8205178502a62a181730b122f12052d1470435027624286d080ff14ac0c38161219901a61f8812080cf15dc5c7406184561e4202cd15b19fa0d3202ad15b0bc20d32029cd73108d007600e89028083161429a81d70be500a602080550076002461d80550012010403380291432057c2b9806900a500a60208055001232c402c80290bde0644106805507be0182034c3f300b101864c992430d260644596891104f101660148059008201541ef803b0012019c6588c3b18ae))) (q (q (ReplayFast.packedGroup 6 0xfd44528fab115d061601488b282e7065c0b9803b037606120cbc1970aae142c2c38006832f066c0cb8173030a04fc3b5419b881a065e2ab850b0b16001a0b9c5630aae13640448ffd1a02125a044cfb3011205cc0cd901482e7065c2ff8172832f022401481bf00763ecc00341739f66323a044c089034a05cc0c3c5d3036105ce0d28089030e132c2b18557092e065c0dd85ff02e6006c64741a5830e132c0cd41738466336415b8d508113158c2ab8089092e089c26e81430052061c26585f7191d02260c384cb099a089c26f851901aa0694044854102ea05cc26c84df0a9200dc0148b551aa106960ba8029030e132c266821d1a11061e2b185150aae142c247849108c206940c3403381ee05ac019404f868600a427d804f0096020c0d441ad9bae00a20d5c799005100ce0198dc48347176402581628237046c01440bb81760f640acc0bb035e3fe40ac41a18c2a05fa0cfc03d008a06f20c8c6a90471055e25b81568217042c0084181896e1a2206cc1a1005101061158040810b03640cf4021810a00820bfc153005102ae01d80aa82d719f44aa88eb01c2248a0b4c55b11f100060008d510572357209dc7df03aa0c9a09ccfa503a9046e0048798821b346c6ae82c31aa1033e05183da818f065401d80cf021a2e7c90a85b103ae02a40d68139018d0436086803b037e0654439410d823600ec0e78683023e04ec29b83f107da02a4004810c819f04e42ee862302360654054803b03ae033c0df837910e6486a086c10d1431046e01d81d70236212c09cc3c7027504b61fe87428237065401d81bf0076046c0f98873241901062f38040823700ec8cf81ac821b0ebc62a41018812047a060c0290182046a066c139025a172205ec0230076004406680270b92049c05e40c187f608a2038ce8d06f64a7a030d2d113f500d667d8d0706b6340a015c035004602a401d8009005217e42ff8061038a2a8457d816b05120a4c0608071005642ac07687d90f4e32445f88c490aba438411e8ae7060e38a41c78e2680e317fc0308aa1001217e40e2803515f6008c05480710346043c27784f1240501c6014810c80c300a4086806080571a7434f803b00560dec0b4819121e60a2c111402b8d3e409c6de802a80c300d401d802900c201c40de90e30fca08da038c0350d3e0184035823b0bf217f401d8011001200a4080818100e219cc277811b1922025c09280a30471040601a869f00c201ac11d85ff0bf21a742fe803b002202a4004802902363244092858307f6438460681ab0202030421d84a70f4d01c60c087e502fe05441e84061847617e434f85fd004600ec0088009005201c40bd867309de046c04b812500c207a49168c910473160c7e090e080e3002401485f9006a008c01d801100e219cc08d8239192108f675d838f1d7901c605486cf00e108ee2fe803b2455068e054803b02f6043a01ac0290012068c01a811a805b00b42fc8268834700a40048c91047600ec0148009043217e410d8aa1034602442a180230022028434790e10bfe190c04b80cb0ce6303487481750986124a11dc03b005217e408d80110b4216c434382290473160c1e48140846f02a4004821b021d030600480c0845b04a42b64171821e02a2028c17100a108a6004822580523242011c0230151088e1e283aa8443002454940a9807600240548c26806300c408d421f8bb211e210bc14d0235084e2ec81d8841f214c7b882bf1c0905a60b48fc6829f0acc0a740d9856603620ecc2b303b1035e15980d6834727a40d1406180c2068a02ac2b300a9035606a81a2805300a40d1411185660442106c2b31679080e1598dc084030acc805402f856600ba0fec2b3135907ee1598cf480af0acc02b41f385662f4a0f8c2b3241d07be15990ba83db0acc56041e985e6068a082c1050345050e0a181a283cf0acc52041e593be068a0f1c2b31ac9077e159876c83af0acc3f941d58566445a0e9c2b3101d07461598776839f0acc95e41bf856635ca0ddc2b3047506e61599144836b0acc83b41b185662eb20d7c2b3246102ee15980ba835b0acc14f41ab978e068a0d3c2b30f3d033606681a2834b0acc67541a1856633e20cec2b32281066615990f6832f0acc8724195856640d20c9c2b31fd906361598ff4831318ac0d1418785d6068a0c2c2df0345060611f81a282fb0acc127417985b6068a0bac2e7034505ce16e81a282db0a940d1416b859a068a0b2c2b30491058e159824a82bf0acc19a415985660aa20a9c2b30559047e159811e81a303440d1414fa176045c40685791f4905361fe8c9082973ecc30340839132020c10f82b71cde139c7a641478106087c1628e951f26139c7ce40418c360462009c01300810186009806081ab004c06a40ab802602aa0a2c0131339050e0098a108283004c5354137802626aa066c013019904d60098cd28147004c0514133802620aa098c0130f1904ae00987b88253004c820412580261ab2090c0130d5d046600985bc804f004c013408b842608ba00ac20d01160cbc01481a3002a04ec2084015811602441979261041a104401d80148117458408c808b16ed04661f89161011609c2034c02900d21042089c3c7078a1f6a083cd6f1bbe09dc6f340fb8a1614640e1408ba2c2001c204808a81db150c86c81bd038641f40c5829a8117) (ReplayFast.packedGroup 6 0x15e205811e809b0134706835d1c2501361b583651c0d010e06380a90086015c42782b9009a387a02bc0c7008602a44298dc7009b0dac425404381520adc1628042808f006c08f40439eae010c0ef8e7080870dac7a44037992200dc4a88a5f192500de01b89ff192614ec7d9914718fe01346434037806e00e62bb905a806f324c29d8043191a011c01c85f90bfa22242b88b130392015c63f84bd0a5600dc0ae816f085a15dc8a38c8701ba029c02c8b7f20fa313434589c080b30374335813109d611a40c487890f1e125c48686ed017e194408a403780863234589805718fe14ac649853b006e01bc02c9147190d016625e80dd0ea219443758080806f324c01c90ef1626015c63f84bd0a76010c64680470bf222248498cc50306062c83681310cea451c2348c8700ca00dc0a180d5020a05b409e4057807217fc649403999262dac02c84e31626015c07e803900863234649853b00c5016607e8b6b0072010c6468047192614ec0b7805916263ecc63f80638a5601dc8a38c8702ae421404040598a760814473899b21ae2d8429d820511ce117486b40479856011c02bcfb318fd011e295857720b64b3c5894043992614ec44a8c930a76451c7f88c93008e015c589820513fe25446438043009a31fa021cda5008e010a02bcff103d6085413c8404808f15d4023926f12a2416c649853b00122c4c8a38c8701ba191407b8bbd1c89011e7d98c930cf630ac2b989ff1fe2011c104922f1625011e63f8047190e27fc4a8804d811a2fd2023c60319250106365894480730c944a84033929a2544001894e803b0074019895300e62822019c01d15de01e4084400187ee00a400180090002144434a869b0072010404e86d1228e11f41f881a7008e00cc2ea8577031a06540f180e7246d011e0208029000214448a383f1034e15dc2c586d108fa000c943809d0072145c1fb80090b0638440d480470bb2079c2068083229a498a023c0330051010600085110aee162c01c8517005200242c183f102b2103435c87df1f4a04ea000c0010073022c42880030ee1000600080410b42015c026840d02360004206804d001201042d080570052375c9438041000210347f883f50b460fc401481730006160c01c81d30aee0d5c7d280470141000602680090082168402b85a307e200a4001858308220c9c3ef800107ea08442ee81d50bbe074c1ab8e11008e15dc0508fa480af0fc46008028809b1734020c3f1005200242c1804d0082022c20883f50422016402b819d0d761f7c000813b0aee3e9202bc00300121afc0fe855b0d4e02843ef813b03a60d5c0318047a29a039a020c029009a011c0208d0100ad010635d804080c714c46d2847f09e90106023802902e615dc020804d0012160c2069125005204e40d640579f661afc206855d1fe23ff2023c04100520134004804705ed013623c81d90d521afa023c57707ee00a40018009081a44942c684c1090a03dc0b580b480830fc4014819d03f9000e0238003003f1034867400592d61a1a001c53b228e1a3c52f8047067214ec00f804d21c202944b580570ed600242c1800507fa08542ff85f902060a3c020800305ee018c0c780d480c7002429d801f14be011c19c804d21c20ff410a85f900061a3c147896b014a010417b80bf242e17fc28383fb11a618c41498313222a33141bd8045024205a406781c70b0e01b425a842f00c604548e486e721662c32031c91d1292251c38b88e4800b1a3c88a8a5f008e0ce402b8293000a08145c18401198a485c48840578a76163c2ff8834800b007c52f80470672013410a85770009013635386a9012d001629d804707fe445400f868f0012160c87081f703ea02944b58b8702e647f49158041000a048c75682f6808f15dc02b807d0012011c1938875009a14ec2c384750171015e03e8009008e0c9c43a80b10d1e489c87086a90561011e88a85dd009a3f2c29d858700fa015c52f801f0d1e00242c180890bf217fc0a28129016e1f7c05f80471f4a451c23a856d038e07d407c8063042a009c877815d0a0e38ec29c8b5d0ae603d40f040b782ce129405c4089811244542ee801f0a76161c03e868f00120d040dc81e50b5605141db81670c763ee2044d115003e177433a80090a76297c02b807d1f96161c0268383011204646df86ab0bce02dc2c18185179502262d486a9032205140fa8b7300821f7c0238215026e0702026c07d222a007c00484dd009a173c06580412456042c00080370112328a03ec60300fa14ec2bb8fcb0b9a015c52f801f0b0604443558129179607dc0c2cb83042904466df800321c101f688a801f009a179c03e40578052015c2e680d680af00a41f8801f02220fdc52f91150012160c02c87df000204ec2ee80d900ae02cc2fc85770459042e30d860f064d02de2c181f713462f2c2e9814481571f1c6c0864b1b05007e7d9822b044e14ec004801f016e0274193401f8a76007c44a853b07ee23f48a388770fc21f3c43d808d1079007e008853b0012007c3fc88770ae6297c3e784bd228e0614055915d10fd02ae43b852b0f9e204c43d92050f12042a00fc0110b6a08ac113801f0b5e169c347802920f2035c1db80ab05ee0cbc0f741858f9e21ec40987e112fa21da084c8bf02120fdc4594109830a229c45983f1115a22c408487631b32)) (q (ReplayFast.packedGroup 6 0xa400b80130022077c013400580ea006407f8005001208840128b0e80330ff401840138812004408f81788023004400c8021005200ec054808f0d1e03c47108030802300640148009191e001400c8029007600440548009011e160c050868f21c200c41e283c907f60ff410c802b021e004c0bd83b521963414276812f0cee13bc0998b86803300c408f8019000a040401a4019820200ec00c811f005a011408b86cb0e7e05ec9168151005e00d6004805700d232c2017c0a9005e102c01a402f825e14d401d801101d20502016c11f020200b200cc0190202011c4e940138152004c0294025815200240304019878e00c200bc0290076061a00ac037152d003e00790cf002e00a400c81bb001e3fc43418009001e00542bb858d08fa4a1c7f88234802b002400780291406009401480150362003c0048dff069601140aa4025801e3fc434140238aee163200cc22f001f00a400781ed002a00240128023003210341a14023801e15d401481ed0a622084004840d004500960078211104200a40e980408047015489a8874801f08440bd800f0046009400a802902fa003440e817e804b0054014816502fa00340d881bf0352002414780290342051a011c0150052003c0be81b1001215dc0dd804f0fbe207410f400f881a00540148009004600940118fb3001e027429d90fe8047003c410802900120154193800d103a054a007c20b104200a4004802300aa21d4021800b007a01242bb908d1a42003c84c80c91fb1003e0148821001221d42bb8055001e0034193810d041615fc23a802f0c3a15b41eb81dc805f002443a8099064d008e00a80290012008c242802580320d0a011cfb30aee08444108029001242640118343041a052c30085ed0529008e01480198c2a11e200ac5d30b9a005200bc001187900562d185a10b3e00044108029001217442e78e1103520054105821102f6005c05f81d31f664234106863f00322dfc2fe83531f0629d44ec8161126602ac2b8816100b900660d4800110422c9c50d8963156203bc4db4017801200542068874802b15dc2c5850b005200242bf804d0f3100160028013806203041f6811e800b018c009803b000a3a34007919524920f3400b8015023e008c746818b06f6150c03880cd0381005e031803b000a3a340c5837b01a6018c01d8005002e002410d8070802f018c01d8005002e3a341bd80eb2491005e1fc8030800b005c0128031002a018c2e7803b00260fec66786ab1b7e0f1c3028093000a40545dc8adb029204b4054800917e231245b48253075a23ec78d4005804a1a3c03185cf002e00c43558dbf0126004c3028015023e008c01d83c7244e00144e980d1005e047401f881d1f6e190a002c0250d1e018c2e7801700621aac6df80930026181400a811f00760fec66792270a862bec02c800f00a20014032801903790146213805080cb005c09f8059001e009434780310d5636fc03185cf00261814011803b07f6333c91385430152001400c85db1e090166012868f00c6173c00b80310d5636fc04980130c0a005408f803b244e00bc093803f1f6e001201fc0250d1e00c43558dbf0076004403183c70792489c2c1801702b604ac21a8559017900be01d8fbf01da0252012c017002a023a00bc017005e01d42a180130052015c86c81c30a3e42ac07d81db0d92081c0de803b00c606e400d8011001200c4076803f033e066413f814f0166198c0928059004a17dc38e403f805202a40048aaf16ee25840628231020d00be00b80630026150c0048625248e00c404783fd07f60ce47f2821b103e2da200bc017005200ec031801304e6002401780310012053411b402f992200fc0d98063002600ec2c185cf2456148200bc11f0026006c02b803b00c609cc0048171005e019400b928510da0a6c277920280cb004c00d802f007e116404d402f802600ec01e81d3005e080404d80b30a9211742124063802602a401d800900c600a400a882703a201940358961063e10241b1406b80c641f4346906d005209e401d8fa300ae409a032c013104e00245bb40638a86002483c8c908027150c009806520f241f4876800900c501960048065023e085c015406580260194207912080cb00a400980c7005b00a405480310046044a009c013081201940188009023e00b2032c0130a86002483c906d05260f442078c908027004c346803b0d263e8c34780650d3a0244054800905220d8c4b0831d180d0196009868f00124364031c0570449004e2a180090d4200c4009805700c5004e00985fd0a861a8401d806b2156435c01581f112cd004e0098023006200ec3f283c713a5004e01d80110062008c2a186a1008a004c0db808703661f940518065016202b40ff886b0055019600985430d4200c4048800903de018e014802d829a00aa009c5fd007600442fc80310a861a8400981190ce615240c583d100ae05d4015829507f200b2009c0450bfa00ec00885f9006204942a186a10b622074277813707a2015c0ba802b00260a5202cc5cf0269013605d802880873e7478c82c31edd009e06380a9009a010c1e68084804300a407f401988de10cc2638011003205dc0108026809b030c02682c500c624aa021c0c70152212c0218058809b013440a406380c60dac1ae8f5e80c739fc1af8e7480b3083c1b5884f1cd1) (ReplayFast.packedGroup 5 0x14004800300020052002c001001e253c00880051622323c2688007192500160008013001a2fcc54a81c90022003c4a7800b09a20014072898a80230004007894f002e002c0088b110412008a008c00117e62a544fe8013001a1fb4389878501c2002c0c08010802f0024000800f22c2253a009c001001e253c00584c9002e2a540098b1103924a9c4fe80190f921c3a00cc0010f762a5200bc00119160004007894f001613246d240138002003c4a786c7191d003e0048001152a00dc000800f16223ecc003400f80022a545f9800f001a18dc00981c91f660014895805f18c60fec625400f800203f4007890b00022a5401b800f000e07e47dc4013897a00467d98004801f003c033800c801f000407e8bf30aee425c88f9063000a18dc1cb89fc801b0004642400b8002323a003c0010012000c54a80010012000c00587e7001a27f40038573039a00146b6803300fe1b92006c0390011002e004857520b60004004800313fa000400480030a62451c7f88209006600145f9808d1909001e1fe800118c2000c63140058002002400a800318f9000600488210012001400080070032103400280010026001e2bf8005000215dc003857f0052103405d850b0b15001e014802d017500160008005001215fc2bb80070052080c7d9801f2385001e014802f009a006a002c009000212142468029001e4a1c84c8da501c6074c8f54001800a000401485d302c600340d08006800b002400e8011000200a42ec80d702c600340058213002e082c50a80f3081a001200ec00101b2005c206801c8023005c014800100f60844008807b005200040c981e3035200840158193003a068c0da802680430004014819300f6078c00b82110b8210340d480290326008401485dd0cfe058c00680248057103400b402582fe0072010c025003a012c8a681630b4205fa00bc0290002057c00b401183f6177430f80111f66027c015400180120004014857f001e09140ea80af0aee001c01a809c80030a3c00080290012003c0038fb30486005c018820b12121914002c5c1000a0084492400580760c8c00280db17fd00ee4768b1b0646001406f8bfe8003000400440358a16079a018c577228e130423385310bad00160028e3a805f001402d402d800a0432015c0050c69009e0028082804b00140a34021800a072a00ec0050fbd006e0028342803300141934017800a1042009c0050355001e0148629000a001c0008821002600140038925002e191455f8956802f3ecc50a86031cc63f6a009c00500520c8c3298f6a80234a1c0008fb300390026003800580120014648801b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27950 : (runProg 6 (evenMask 217) (s27950,get4 s27950 0) p27950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h30 h56 h62 h64 h78 h87 h92 h95 h102 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u31 := (R u95 Z1572 95)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s27950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4172 u48 48) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z808,Z5022,Z808,Z808⟩,⟨(R u95 (R Z1619 u87 87) 95),(R (R Z5572 u48 48) u87 87),(R u95 (R Z1619 u87 87) 95),(R u95 (R Z1619 u87 87) 95)⟩,⟨(R (R u116 Z2675 116) u120 120),(R Z6973 u30 30),(R (R u116 Z2675 116) u120 120),(R (R u116 Z2675 116) u120 120)⟩⟩,⟨⟨Z166,(R Z4568 u32 32),Z166,Z166⟩,⟨(R Z1014 u52 52),(R (R Z5135 u60 60) u78 78),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u102 Z1983 102),(R Z5768 u32 32),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R Z2994 u126 126),(R Z7238 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z356,(R Z4796 u60 60),Z356,Z356⟩,⟨Z1154,(R Z5257 u63 63),Z1154,Z1154⟩,⟨(R u43 Z2214 43),(R Z6244 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3451,(R Z7435 u30 30),Z3451,Z3451⟩⟩,⟨⟨(R Z511 u78 78),Z4924,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1352,(R (R Z5421 u32 32) u87 87),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6760,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3682,(R Z7702 u30 30),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4260 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5059 u78 78) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R Z5608 u32 32),Z1755,Z1755⟩,⟨Z2731,(R Z7037 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z193,(R (R Z4708 u48 48) u63 63),Z193,Z193⟩,⟨Z1065,(R Z5172 u78 78),Z1065,Z1065⟩,⟨Z2020,(R (R Z5815 u60 60) u63 63),Z2020,Z2020⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7295 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z384,(R (R Z4821 u48 48) u87 87),Z384,Z384⟩,⟨(R u56 Z1214 56),(R Z5302 u63 63),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u107 Z2238 107),Z6336,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3495,(R Z7503 u30 30),Z3495,Z3495⟩⟩,⟨⟨Z579,Z4945,Z579,Z579⟩,⟨(R u95 Z1398 95),(R Z5454 u32 32),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u113 Z2507 113),(R Z6820 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4404 u48 48) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,(R (R Z5083 u48 48) u78 78),Z922,Z922⟩,⟨Z1850,(R Z5658 u48 48),Z1850,Z1850⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7139 u30 30),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z249,(R Z4751 u78 78),Z249,Z249⟩,⟨Z1107,Z5202,Z1107,Z1107⟩,⟨(R u102 Z2077 102),(R Z5994 u30 30),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z3317,(R Z7328 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z400,Z4853,Z400,Z400⟩,⟨Z1267,(R Z5333 u87 87),Z1267,Z1267⟩,⟨(R u107 Z2277 107),Z6426,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3546,(R Z7579 u30 30),Z3546,Z3546⟩⟩,⟨⟨(R Z615 u92 92),(R Z4966 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1490 u30 30) u31 31),(R Z5489 u48 48),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u49 Z2527 49),Z6872,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4488,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z983 u87 87),(R (R Z5108 u78 78) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1885,(R (R Z5712 u32 32) u48 48),Z1885,Z1885⟩,⟨(R u113 Z2921 113),Z7198,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z320,Z4771,Z320,Z320⟩,⟨Z1135,(R (R Z5225 u32 32) u87 87),Z1135,Z1135⟩,⟨Z2155,Z6092,Z2155,Z2155⟩,⟨Z3378,(R (R Z7367 u16 16) u30 30),Z3378,Z3378⟩⟩,⟨⟨Z472,(R (R Z4897 u48 48) u63 63),Z472,Z472⟩,⟨Z1315,Z5367,Z1315,Z1315⟩,⟨(R u109 Z2321 109),(R Z6590 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3594,(R (R Z7643 u30 30) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R Z693 u16 16),(R Z4997 u48 48),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1550,(R (R Z5527 u48 48) u87 87),Z1550,Z1550⟩,⟨Z2575,Z6933,Z2575,Z2575⟩,(R Z4082 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4198 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z812,(R Z5028 u63 63),Z812,Z812⟩,⟨(R u95 Z1653 95),(R (R (R Z5585 u60 60) u63 63) u87 87),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R (R u116 Z2680 116) u120 120),(R Z6983 u30 30),(R (R u116 Z2680 116) u120 120),(R (R u116 Z2680 116) u120 120)⟩⟩,⟨⟨Z176,(R (R Z4586 u32 32) u63 63),Z176,Z176⟩,⟨(R u116 Z1022 116),(R (R Z5145 u60 60) u78 78),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u102 Z1987 102),(R (R Z5774 u32 32) u48 48),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R Z2998 u126 126),Z7246,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z363,Z4801,Z363,Z363⟩,⟨Z1161,(R Z5267 u63 63),Z1161,Z1161⟩,⟨(R u43 Z2225 43),(R (R Z6258 u16 16) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3456,(R (R Z7444 u30 30) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u43 Z531 43),Z4928,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1356 u92 92),(R (R Z5428 u60 60) u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2483,(R (R Z6770 u16 16) u30 30),Z2483,Z2483⟩,⟨Z3707,(R (R Z7737 u30 30) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,(R Z4310 u63 63),Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5063 u32 32) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1774 102),(R (R Z5614 u32 32) u60 60),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7058 u16 16) u92 92),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u1 Z200 1),Z4735,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1089 u87 87),(R (R Z5178 u48 48) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2032,(R (R Z5851 u60 60) u63 63),Z2032,Z2032⟩,⟨(R u109 Z3145 109),(R Z7301 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z388,Z4827,Z388,Z388⟩,⟨Z1238,(R Z5313 u87 87),Z1238,Z1238⟩,⟨Z2242,Z6354,Z2242,Z2242⟩,⟨Z3501,(R (R Z7522 u30 30) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z588 u16 16),(R Z4951 u63 63),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u95 Z1404 95),(R Z5461 u60 60),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u113 Z2511 113),(R Z6830 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4430 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z931,(R (R Z5092 u32 32) u78 78),Z931,Z931⟩,⟨(R Z1862 u52 52),(R (R Z5667 u32 32) u48 48),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R Z2839 u87 87),(R Z7176 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4755 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1119 u30 30),(R Z5208 u87 87),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2084,Z6016,Z2084,Z2084⟩,⟨Z3321,(R (R Z7334 u16 16) u30 30),Z3321,Z3321⟩⟩,⟨⟨Z404,(R Z4861 u32 32),Z404,Z404⟩,⟨Z1281,Z5341,Z1281,Z1281⟩,⟨(R u45 Z2301 45),Z6440,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3557,(R Z7593 u92 92),Z3557,Z3557⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4974 u48 48) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u95 Z1495 95),(R Z5496 u60 60),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u49 Z2531 49),Z6905,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4514 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z988 u87 87),(R Z5115 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5722 u60 60),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2942,Z7215,Z2942,Z2942⟩⟩,⟨⟨Z330,(R Z4779 u48 48),Z330,Z330⟩,⟨Z1139,(R (R Z5234 u63 63) u87 87),Z1139,Z1139⟩,⟨Z2176,Z6118,Z2176,Z2176⟩,⟨Z3393,Z7411,Z3393,Z3393⟩⟩,⟨⟨Z483,(R (R Z4907 u78 78) u87 87),Z483,Z483⟩,⟨Z1322,(R (R Z5377 u32 32) u48 48),Z1322,Z1322⟩,⟨(R u109 Z2326 109),Z6692,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3632,(R Z7654 u30 30),Z3632,Z3632⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5003,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z5537 u48 48) u87 87),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6937 u30 30),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,(R Z4102 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z822,(R Z5042 u48 48),Z822,Z822⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5595 u60 60),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2712 113),(R Z6997 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z184,(R Z4664 u60 60),Z184,Z184⟩,⟨(R u116 Z1031 116),(R (R Z5151 u32 32) u78 78),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u102 Z1991 102),(R (R (R Z5782 u32 32) u48 48) u63 63),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u107 Z3033 107),(R Z7255 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z372,(R Z4808 u48 48),Z372,Z372⟩,⟨(R Z1173 u31 31),(R (R Z5274 u32 32) u60 60),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u107 Z2229 107),Z6298,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3463,(R Z7454 u30 30),Z3463,Z3463⟩⟩,⟨⟨(R u107 Z548 107),(R Z4936 u63 63),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1364,(R Z5438 u48 48),Z1364,Z1364⟩,⟨(R u49 Z2490 49),(R Z6784 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3713,(R Z7776 u30 30),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4350 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z894,(R (R Z5072 u63 63) u78 78),Z894,Z894⟩,⟨(R u43 Z1789 43),(R Z5622 u60 60),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2787,Z7083,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),Z4740,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1094 u87 87),(R (R (R Z5191 u60 60) u63 63) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2046,(R (R (R Z5867 u48 48) u60 60) u63 63),Z2046,Z2046⟩,⟨(R Z3153 u126 126),(R Z7309 u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z392,(R Z4835 u60 60),Z392,Z392⟩,⟨(R Z1248 u87 87),(R Z5317 u32 32),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2269 107),(R Z6368 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3517,(R Z7536 u30 30),Z3517,Z3517⟩⟩,⟨⟨Z592,Z4955,Z592,Z592⟩,⟨Z1421,(R (R Z5468 u32 32) u48 48),Z1421,Z1421⟩,⟨(R u113 Z2515 113),(R Z6849 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3842⟩⟩,⟨⟨⟨Z87,Z4444,Z87,Z87⟩,⟨Z936,(R (R Z5097 u48 48) u78 78),Z936,Z936⟩,⟨(R u116 Z1873 116),(R Z5688 u48 48),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7184 u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z285,(R Z4761 u78 78),Z285,Z285⟩,⟨Z1125,Z5213,Z1125,Z1125⟩,⟨Z2093,Z6044,Z2093,Z2093⟩,⟨Z3339,(R (R Z7344 u16 16) u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4867 u32 32) u63 63),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1302,(R Z5349 u60 60),Z1302,Z1302⟩,⟨(R u45 Z2310 45),(R Z6458 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3574,(R Z7601 u30 30),Z3574,Z3574⟩⟩,⟨⟨(R u45 Z637 45),(R Z4981 u32 32),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1501,(R (R Z5507 u60 60) u63 63),Z1501,Z1501⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6913,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,(R Z4012 u32 32)⟩⟩,⟨⟨⟨Z148,(R Z4536 u48 48),Z148,Z148⟩,⟨Z992,(R (R Z5122 u48 48) u78 78),Z992,Z992⟩,⟨(R u102 Z1970 102),(R (R Z5744 u48 48) u60 60),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2970 u60 60),Z7223,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4785 u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1143,(R Z5242 u48 48),Z1143,Z1143⟩,⟨Z2201,(R Z6134 u30 30),Z2201,Z2201⟩,⟨Z3412,Z7419,Z3412,Z3412⟩⟩,⟨⟨Z500,(R (R Z4911 u32 32) u78 78),Z500,Z500⟩,⟨Z1338,(R Z5403 u48 48),Z1338,Z1338⟩,⟨(R u45 Z2336 45),(R Z6722 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3641,Z7683,Z3641,Z3641⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5009 u60 60),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u95 Z1602 95),(R (R (R Z5546 u32 32) u48 48) u87 87),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u113 Z2614 113),Z6959,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4234 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z826 u78 78),(R (R Z5050 u48 48) u63 63),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5601,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2719 113),(R Z7005 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z189,(R Z4684 u60 60),Z189,Z189⟩,⟨Z1044,(R Z5159 u78 78),Z1044,Z1044⟩,⟨(R u102 Z1995 102),(R Z5802 u48 48),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u107 Z3042 107),(R Z7263 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4814 u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1207,(R Z5295 u60 60),Z1207,Z1207⟩,⟨(R u107 Z2234 107),(R Z6312 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3488,(R Z7459 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R u107 Z558 107),Z4940,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1382 u31 31),Z5448,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u49 Z2496 49),Z6800,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3721,(R Z7784 u30 30),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4374 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,(R Z5076 u78 78),Z907,Z907⟩,⟨(R u107 Z1828 107),(R (R Z5644 u48 48) u60 60),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2813 u63 63),(R Z7108 u92 92),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4745,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,Z5196,Z1099,Z1099⟩,⟨Z2056,Z5972,Z2056,Z2056⟩,⟨(R u95 Z3250 95),(R Z7320 u16 16),(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩,⟨⟨Z396,(R Z4844 u48 48),Z396,Z396⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5326 u63 63),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u107 Z2273 107),Z6406,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3531,(R Z7569 u30 30),Z3531,Z3531⟩⟩,⟨⟨Z606,Z4960,Z606,Z606⟩,⟨(R Z1437 u60 60),(R Z5476 u48 48),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2519 113),(R Z6854 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4458 u60 60),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z959,(R (R Z5103 u78 78) u87 87),Z959,Z959⟩,⟨(R u116 Z1879 116),(R (R Z5706 u60 60) u63 63),(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7191,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z300,(R (R Z4767 u63 63) u78 78),Z300,Z300⟩,⟨Z1131,(R Z5219 u60 60),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6066 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3357,(R (R Z7358 u16 16) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z449 65),(R Z4889 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,Z5357,Z1307,Z1307⟩,⟨(R u109 Z2315 109),(R (R Z6536 u30 30) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3585,(R Z7633 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u109 Z663 109),(R Z4990 u63 63),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u95 Z1507 95),(R (R Z5516 u48 48) u87 87),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u113 Z2555 113),(R Z6920 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4048 u63 63)⟩⟩,⟨⟨⟨Z161,(R Z4556 u32 32),Z161,Z161⟩,⟨Z1000,(R (R Z5128 u32 32) u78 78),Z1000,Z1000⟩,⟨(R u102 Z1976 102),(R Z5755 u32 32),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2987,(R Z7229 u30 30),Z2987,Z2987⟩⟩,⟨⟨(R Z351 u87 87),Z4790,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1147,(R Z5248 u32 32),Z1147,Z1147⟩,⟨Z2205,Z6220,Z2205,Z2205⟩,⟨Z3434,(R Z7425 u30 30),Z3434,Z3434⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4920 u63 63) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1342,(R (R Z5416 u60 60) u63 63),Z1342,Z1342⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6739 u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3656,(R Z7694 u92 92),Z3656,Z3656⟩⟩,⟨⟨(R u95 Z758 95),(R Z5015 u32 32),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u95 Z1610 95),(R (R Z5554 u48 48) u87 87),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u116 Z2663 116),Z6967,(R u116 Z2663 116),(R u116 Z2663 116)⟩,(R (R Z4150 u32 32) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4180 u60 60) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z809,Z5023,Z809,Z809⟩,⟨(R u95 (R Z1622 u87 87) 95),(R (R Z5574 u60 60) u87 87),(R u95 (R Z1622 u87 87) 95),(R u95 (R Z1622 u87 87) 95)⟩,⟨(R (R u116 Z2676 116) u120 120),Z6978,(R (R u116 Z2676 116) u120 120),(R (R u116 Z2676 116) u120 120)⟩⟩,⟨⟨Z167,(R (R Z4570 u32 32) u48 48),Z167,Z167⟩,⟨Z1016,(R (R Z5138 u32 32) u78 78),Z1016,Z1016⟩,⟨(R u102 Z1984 102),(R (R Z5769 u32 32) u48 48),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R Z2995 u126 126),(R Z7239 u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z357,(R Z4798 u63 63),Z357,Z357⟩,⟨Z1155,(R Z5258 u32 32),Z1155,Z1155⟩,⟨(R u43 Z2222 43),(R Z6252 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3452,Z7438,Z3452,Z3452⟩⟩,⟨⟨Z512,Z4925,Z512,Z512⟩,⟨Z1353,(R Z5422 u87 87),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6761,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3683,(R Z7703 u30 30),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4270,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5060 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1756 u38 38),(R Z5610 u32 32),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2734,(R Z7044 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z194,(R (R Z4728 u60 60) u63 63),Z194,Z194⟩,⟨Z1068,(R (R Z5173 u48 48) u78 78),Z1068,Z1068⟩,⟨Z2021,(R Z5838 u48 48),Z2021,Z2021⟩,⟨Z3105,(R Z7296 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z385,(R (R Z4823 u60 60) u87 87),Z385,Z385⟩,⟨(R u56 Z1217 56),(R (R Z5304 u48 48) u60 60),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u107 Z2239 107),Z6340,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3496,Z7508,Z3496,Z3496⟩⟩,⟨⟨Z581,Z4946,Z581,Z581⟩,⟨(R u95 Z1399 95),Z5455,(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u113 Z2508 113),Z6823,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4420 u63 63) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z923,(R (R Z5087 u63 63) u78 78),Z923,Z923⟩,⟨Z1852,(R Z5660 u60 60),Z1852,Z1852⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7141 u30 30),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z258,(R Z4752 u78 78),Z258,Z258⟩,⟨Z1108,(R Z5203 u48 48),Z1108,Z1108⟩,⟨(R u102 Z2079 102),(R Z5996 u30 30),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z3318,(R Z7329 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z401,(R Z4854 u48 48),Z401,Z401⟩,⟨Z1275,(R (R Z5335 u48 48) u87 87),Z1275,Z1275⟩,⟨(R u107 Z2278 107),Z6434,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3547,Z7584,Z3547,Z3547⟩⟩,⟨⟨(R Z616 u92 92),(R Z4967 u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1492 u31 31),(R Z5491 u60 60),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u49 Z2528 49),(R Z6885 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4490,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z984 u87 87),(R (R (R Z5110 u48 48) u78 78) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1890,(R (R Z5714 u32 32) u60 60),Z1890,Z1890⟩,⟨(R u113 Z2924 113),Z7200,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z322,Z4772,Z322,Z322⟩,⟨Z1136,(R Z5229 u87 87),Z1136,Z1136⟩,⟨Z2172,Z6096,Z2172,Z2172⟩,⟨Z3382,(R (R Z7368 u16 16) u30 30),Z3382,Z3382⟩⟩,⟨⟨Z475,(R (R Z4902 u60 60) u63 63),Z475,Z475⟩,⟨Z1316,(R Z5368 u48 48),Z1316,Z1316⟩,⟨(R u109 Z2322 109),(R Z6592 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3595,(R Z7648 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4999 u60 60),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1556,(R (R Z5529 u60 60) u87 87),Z1556,Z1556⟩,⟨(R u49 Z2588 49),Z6934,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4084 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4202,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z813,Z5036,Z813,Z813⟩,⟨(R u95 Z1654 95),Z5587,(R u95 Z1654 95),(R u95 Z1654 95)⟩,⟨(R u49 Z2688 49),Z6988,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z178,(R (R Z4588 u32 32) u63 63),Z178,Z178⟩,⟨(R u116 Z1025 116),(R (R Z5147 u63 63) u78 78),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u102 Z1988 102),(R (R Z5776 u32 32) u60 60),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2999,(R (R Z7248 u30 30) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z365,Z4802,Z365,Z365⟩,⟨Z1164,(R Z5268 u32 32),Z1164,Z1164⟩,⟨(R u107 Z2226 107),(R (R Z6260 u16 16) u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3458,(R Z7447 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u107 Z542 107),Z4931,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1359 u92 92),(R Z5433 u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2484 u128 128),(R Z6773 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3708,(R (R Z7738 u30 30) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4330 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1775 102),(R (R Z5616 u32 32) u63 63),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u102 Z2770 102),(R (R Z7059 u16 16) u30 30),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u1 Z206 1),Z4736,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1090 u87 87),(R (R Z5180 u60 60) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2041,(R (R Z5854 u48 48) u60 60),Z2041,Z2041⟩,⟨(R u109 Z3147 109),(R Z7303 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z389,(R Z4828 u32 32),Z389,Z389⟩,⟨Z1239,Z5314,Z1239,Z1239⟩,⟨(R u43 Z2244 43),Z6356,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3506,(R Z7532 u30 30),Z3506,Z3506⟩⟩,⟨⟨Z589,(R Z4952 u87 87),Z589,Z589⟩,⟨(R Z1410 u92 92),(R Z5464 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2512 113),Z6833,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4431 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,(R Z5093 u78 78),Z932,Z932⟩,⟨Z1864,(R (R Z5669 u32 32) u60 60),Z1864,Z1864⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7177 u16 16),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4756 u78 78),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1122,Z5209,Z1122,Z1122⟩,⟨(R u102 Z2086 102),Z6020,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z3322,(R Z7339 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z405,(R Z4862 u32 32),Z405,Z405⟩,⟨Z1284,Z5343,Z1284,Z1284⟩,⟨(R u45 Z2306 45),Z6442,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3566,(R Z7595 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4976 u60 60) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u95 Z1496 95),(R Z5498 u63 63),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u49 Z2532 49),Z6906,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4516 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,(R Z5116 u78 78),Z989,Z989⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5735 u60 60),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2946,Z7216,Z2946,Z2946⟩⟩,⟨⟨Z333,(R Z4781 u60 60),Z333,Z333⟩,⟨Z1140,Z5235,Z1140,Z1140⟩,⟨Z2178,Z6120,Z2178,Z2178⟩,⟨Z3394,Z7412,Z3394,Z3394⟩⟩,⟨⟨Z488,(R Z4908 u78 78),Z488,Z488⟩,⟨Z1323,(R (R Z5381 u32 32) u63 63),Z1323,Z1323⟩,⟨(R u109 Z2327 109),Z6696,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3635,(R Z7656 u30 30),Z3635,Z3635⟩⟩,⟨⟨Z724,Z5005,Z724,Z724⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z5542 u32 32) u87 87),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6942,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,(R Z4104 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4214 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z823,(R Z5044 u60 60),Z823,Z823⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5597 u63 63),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2713 113),(R Z6999 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z185,(R Z4672 u63 63),Z185,Z185⟩,⟨(R u116 Z1034 116),(R (R (R Z5152 u32 32) u48 48) u78 78),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u102 Z1992 102),(R (R (R Z5787 u32 32) u60 60) u63 63),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u107 Z3035 107),(R Z7259 u30 30),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4810 u60 60),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1201,(R (R Z5276 u32 32) u63 63),Z1201,Z1201⟩,⟨(R u107 Z2230 107),Z6300,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3464,(R Z7455 u30 30),Z3464,Z3464⟩⟩,⟨⟨(R u107 Z551 107),Z4937,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1374,(R Z5442 u63 63),Z1374,Z1374⟩,⟨(R u49 Z2491 49),Z6787,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3715,(R Z7778 u30 30),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4352 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,(R Z5073 u78 78),Z904,Z904⟩,⟨(R u107 Z1815 107),(R Z5633 u48 48),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2790 56),(R Z7085 u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4741 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,Z5193,Z1095,Z1095⟩,⟨Z2048,Z5903,Z2048,Z2048⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z7310 u16 16) u92 92),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z393,(R Z4837 u63 63),Z393,Z393⟩,⟨(R (R Z1249 u87 87) u120 120),Z5321,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u107 Z2270 107),Z6392,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3519,(R Z7537 u30 30),Z3519,Z3519⟩⟩,⟨⟨Z593,(R Z4956 u32 32),Z593,Z593⟩,⟨Z1427,(R (R Z5470 u32 32) u60 60),Z1427,Z1427⟩,⟨(R u113 Z2516 113),(R Z6850 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3847⟩⟩,⟨⟨⟨Z88,Z4446,Z88,Z88⟩,⟨Z941,(R (R Z5099 u60 60) u78 78),Z941,Z941⟩,⟨(R u116 Z1875 116),(R Z5693 u48 48),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7186 u16 16),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4762 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1126,Z5215,Z1126,Z1126⟩,⟨(R Z2100 u120 120),Z6048,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3351,(R Z7347 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z437 65),(R Z4875 u63 63),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1304,(R Z5351 u63 63),Z1304,Z1304⟩,⟨(R u45 Z2311 45),(R Z6460 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3575,(R Z7602 u30 30),Z3575,Z3575⟩⟩,⟨⟨(R u109 Z657 109),Z4985,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u95 Z1503 95),(R Z5509 u87 87),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6915,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z4024⟩⟩,⟨⟨⟨Z158,(R Z4544 u60 60),Z158,Z158⟩,⟨Z994,(R (R Z5124 u60 60) u78 78),Z994,Z994⟩,⟨(R u102 Z1972 102),(R (R Z5746 u48 48) u63 63),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2975,Z7225,Z2975,Z2975⟩⟩,⟨⟨Z348,Z4786,Z348,Z348⟩,⟨Z1144,(R Z5244 u60 60),Z1144,Z1144⟩,⟨Z2202,Z6156,Z2202,Z2202⟩,⟨Z3415,Z7421,Z3415,Z3415⟩⟩,⟨⟨Z501,(R Z4915 u78 78),Z501,Z501⟩,⟨Z1339,(R Z5405 u60 60),Z1339,Z1339⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6725,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3652,(R (R Z7688 u30 30) u92 92),Z3652,Z3652⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z5011 u63 63),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 Z1604 95),(R (R (R Z5548 u32 32) u60 60) u87 87),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u113 Z2616 113),Z6960,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4236 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z827 u78 78),(R (R Z5055 u60 60) u63 63),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5603 u48 48),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2720 113),(R Z7006 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z190,(R Z4692 u63 63),Z190,Z190⟩,⟨Z1062,(R (R Z5160 u48 48) u78 78),Z1062,Z1062⟩,⟨Z1996,(R Z5804 u60 60),Z1996,Z1996⟩,⟨(R u107 Z3044 107),Z7288,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z380,(R Z4815 u87 87),Z380,Z380⟩,⟨(R u56 Z1208 56),(R Z5297 u63 63),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u107 Z2235 107),(R Z6314 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3489,(R Z7491 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z559,Z4941,Z559,Z559⟩,⟨(R Z1383 u31 31),(R Z5449 u48 48),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u49 Z2499 49),(R Z6809 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3722,(R Z7791 u30 30),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4378 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R Z5077 u78 78),Z908,Z908⟩,⟨Z1833,(R (R Z5646 u48 48) u63 63),Z1833,Z1833⟩,⟨Z2827,(R Z7109 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z239 65),(R Z4746 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1101,Z5197,Z1101,Z1101⟩,⟨(R u56 Z2059 56),Z5978,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u95 Z3252 95),(R Z7321 u16 16),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨Z397,(R Z4846 u60 60),Z397,Z397⟩,⟨(R Z1253 u120 120),(R Z5327 u87 87),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u107 Z2274 107),(R Z6410 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3540,Z7574,Z3540,Z3540⟩⟩,⟨⟨Z609,(R Z4961 u48 48),Z609,Z609⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z5478 u60 60),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u113 Z2520 113),Z6863,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4468 u63 63),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,(R (R Z5104 u78 78) u87 87),Z960,Z960⟩,⟨(R u116 Z1880 116),(R Z5708 u32 32),(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨(R u56 (R Z2863 u52 52) 56),(R Z7192 u92 92),(R u56 (R Z2863 u52 52) 56),(R u56 (R Z2863 u52 52) 56)⟩⟩,⟨⟨Z308,Z4768,Z308,Z308⟩,⟨Z1132,(R Z5221 u63 63),Z1132,Z1132⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6068 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3372,(R (R Z7363 u16 16) u30 30),Z3372,Z3372⟩⟩,⟨⟨Z455,(R Z4891 u60 60),Z455,Z455⟩,⟨Z1309,(R Z5358 u48 48),Z1309,Z1309⟩,⟨(R u109 Z2316 109),(R Z6574 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3589,(R Z7634 u30 30),Z3589,Z3589⟩⟩,⟨⟨(R u109 Z664 109),Z4991,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1517,(R (R Z5518 u60 60) u87 87),Z1517,Z1517⟩,⟨(R u113 Z2556 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4054⟩⟩,⟨⟨⟨Z162,(R Z4562 u32 32),Z162,Z162⟩,⟨Z1001,(R Z5129 u78 78),Z1001,Z1001⟩,⟨(R u102 Z1979 102),(R (R Z5756 u32 32) u48 48),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2988,Z7234,Z2988,Z2988⟩⟩,⟨⟨(R Z352 u87 87),Z4792,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1149,Z5252,Z1149,Z1149⟩,⟨Z2206,(R Z6236 u16 16),Z2206,Z2206⟩,⟨Z3436,Z7430,Z3436,Z3436⟩⟩,⟨⟨(R Z508 u78 78),Z4921,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1343,(R Z5418 u87 87),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6742,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3658,(R Z7695 u92 92),Z3658,Z3658⟩⟩,⟨⟨(R u95 Z764 95),(R (R Z5016 u32 32) u48 48),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1611 95),(R Z5566 u87 87),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u116 Z2668 116),Z6969,(R u116 Z2668 116),(R u116 Z2668 116)⟩,(R (R Z4152 u32 32) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4188 u63 63) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z810,(R Z5024 u48 48),Z810,Z810⟩,⟨(R u95 (R Z1623 u87 87) 95),(R (R (R Z5578 u48 48) u60 60) u87 87),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨(R (R u116 Z2677 116) u120 120),Z6980,(R (R u116 Z2677 116) u120 120),(R (R u116 Z2677 116) u120 120)⟩⟩,⟨⟨Z172,(R (R Z4572 u32 32) u48 48),Z172,Z172⟩,⟨(R u116 Z1019 116),(R Z5139 u78 78),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u102 Z1985 102),(R (R Z5771 u32 32) u60 60),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2996,Z7242,Z2996,Z2996⟩⟩,⟨⟨Z359,(R Z4799 u87 87),Z359,Z359⟩,⟨Z1158,(R Z5263 u48 48),Z1158,Z1158⟩,⟨(R u43 Z2223 43),(R (R Z6254 u16 16) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3454,Z7440,Z3454,Z3454⟩⟩,⟨⟨(R u43 Z519 43),Z4926,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1354 u92 92),(R Z5424 u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3684,Z7728,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4276 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1768 102),(R Z5611 u32 32),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7056 u16 16),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4733 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1077,(R (R Z5175 u60 60) u78 78),Z1077,Z1077⟩,⟨Z2025,(R Z5842 u63 63),Z2025,Z2025⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7297 u16 16) u92 92),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z386,(R (R Z4825 u63 63) u87 87),Z386,Z386⟩,⟨(R u56 Z1220 56),(R (R Z5306 u48 48) u63 63),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u107 Z2240 107),Z6350,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3498,(R Z7512 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R Z586 u16 16),(R Z4947 u48 48),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1401,Z5458,Z1401,Z1401⟩,⟨(R u113 Z2509 113),Z6825,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4426,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,(R Z5090 u78 78),Z924,Z924⟩,⟨Z1859,(R Z5662 u63 63),Z1859,Z1859⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7142 u30 30),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z261,(R Z4753 u78 78),Z261,Z261⟩,⟨Z1111,(R Z5205 u60 60),Z1111,Z1111⟩,⟨Z2080,Z6006,Z2080,Z2080⟩,⟨Z3319,(R Z7332 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z402,(R Z4856 u60 60),Z402,Z402⟩,⟨Z1276,(R (R Z5337 u60 60) u87 87),Z1276,Z1276⟩,⟨(R u45 Z2299 45),Z6436,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3553,Z7586,Z3553,Z3553⟩⟩,⟨⟨(R Z617 u92 92),(R Z4968 u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u95 Z1493 95),(R Z5493 u63 63),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u49 Z2529 49),(R Z6892 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4494 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z985 u87 87),(R (R (R Z5112 u60 60) u78 78) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u45 Z1905 45),(R (R Z5716 u32 32) u63 63),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2928 113),Z7203,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z323,(R Z4774 u32 32),Z323,Z323⟩,⟨Z1137,(R (R Z5230 u48 48) u87 87),Z1137,Z1137⟩,⟨Z2173,Z6112,Z2173,Z2173⟩,⟨Z3388,Z7398,Z3388,Z3388⟩⟩,⟨⟨Z478,(R Z4904 u78 78),Z478,Z478⟩,⟨Z1317,(R Z5370 u60 60),Z1317,Z1317⟩,⟨(R u109 Z2323 109),Z6640,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3613,(R Z7650 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5001 u63 63),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z5531 u63 63) u87 87),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u49 Z2590 49),Z6935,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4204,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z820,(R Z5037 u48 48),Z820,Z820⟩,⟨(R u95 Z1659 95),(R Z5588 u32 32),(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u49 Z2694 49),Z6990,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z179,Z4652,Z179,Z179⟩,⟨Z1027,(R (R Z5148 u32 32) u78 78),Z1027,Z1027⟩,⟨(R u102 Z1989 102),(R (R Z5778 u32 32) u63 63),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u107 Z3028 107),(R Z7251 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z366,(R Z4803 u32 32),Z366,Z366⟩,⟨Z1167,(R Z5270 u32 32),Z1167,Z1167⟩,⟨(R u107 Z2227 107),(R Z6284 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3460,(R Z7449 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u107 Z545 107),(R Z4932 u48 48),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1360,Z5434,Z1360,Z1360⟩,⟨(R Z2485 u128 128),(R Z6775 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3710,(R (R Z7739 u30 30) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4332 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5068 u48 48) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,Z5619,Z1781,Z1781⟩,⟨(R u102 Z2779 102),(R Z7065 u16 16),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4737 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5184 u48 48) u60 60) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2043,(R (R Z5856 u48 48) u63 63),Z2043,Z2043⟩,⟨(R u109 Z3150 109),(R Z7307 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z390,Z4832,Z390,Z390⟩,⟨Z1241,Z5315,Z1241,Z1241⟩,⟨(R u43 Z2246 43),(R Z6364 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3508,(R Z7533 u30 30),Z3508,Z3508⟩⟩,⟨⟨(R Z590 u16 16),Z4953,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1415,(R Z5466 u32 32),Z1415,Z1415⟩,⟨(R u113 Z2513 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4432 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z933,(R Z5095 u78 78),Z933,Z933⟩,⟨(R u116 Z1866 116),(R (R Z5671 u32 32) u63 63),(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨(R u56 Z2844 56),(R (R Z7178 u16 16) u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z276,(R Z4757 u78 78),Z276,Z276⟩,⟨Z1123,Z5211,Z1123,Z1123⟩,⟨(R u102 Z2088 102),Z6032,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z3324,(R Z7340 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z406,(R (R Z4863 u32 32) u48 48),Z406,Z406⟩,⟨Z1287,Z5346,Z1287,Z1287⟩,⟨(R u45 Z2308 45),(R Z6454 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3569,(R Z7598 u30 30),Z3569,Z3569⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4978 u63 63) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1497,(R (R Z5500 u48 48) u60 60),Z1497,Z1497⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6907 u92 92),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z4002⟩⟩,⟨⟨⟨Z139,Z4528,Z139,Z139⟩,⟨Z990,(R (R Z5117 u32 32) u78 78),Z990,Z990⟩,⟨(R u109 Z1930 109),(R Z5738 u48 48),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u62 Z2963 62),(R Z7217 u92 92),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z335,(R Z4783 u63 63),Z335,Z335⟩,⟨Z1141,Z5236,Z1141,Z1141⟩,⟨Z2197,Z6122,Z2197,Z2197⟩,⟨Z3395,(R Z7413 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z489,(R Z4909 u78 78),Z489,Z489⟩,⟨Z1327,(R Z5387 u60 60),Z1327,Z1327⟩,⟨(R u109 Z2328 109),(R Z6715 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3637,(R Z7657 u30 30),Z3637,Z3637⟩⟩,⟨⟨(R Z746 u16 16),Z5006,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u95 Z1599 95),(R (R Z5544 u32 32) u87 87),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6944,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,(R Z4112 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4216 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z824 u78 78),(R Z5046 u63 63),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5598 u32 32),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2714 113),(R Z7002 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z186,(R Z4674 u48 48),Z186,Z186⟩,⟨(R Z1036 u92 92),(R (R (R Z5154 u32 32) u60 60) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u102 Z1993 102),Z5796,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u107 Z3037 107),(R Z7261 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4812 u63 63),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1202,(R Z5282 u60 60),Z1202,Z1202⟩,⟨(R u107 Z2232 107),Z6304,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3465,(R Z7457 u30 30),Z3465,Z3465⟩⟩,⟨⟨(R u107 Z554 107),(R Z4938 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1375,Z5443,Z1375,Z1375⟩,⟨(R u49 Z2493 49),(R Z6796 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3716,(R Z7779 u30 30),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4368 u63 63),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z905,(R (R Z5074 u78 78) u87 87),Z905,Z905⟩,⟨(R u107 Z1819 107),(R Z5635 u60 60),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2793 56),(R Z7086 u30 30),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u65 Z231 65),Z4742,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1096,(R Z5194 u87 87),Z1096,Z1096⟩,⟨Z2049,Z5956,Z2049,Z2049⟩,⟨(R u64 (R u62 Z3172 62) 64),(R (R Z7311 u16 16) u30 30),(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨Z394,(R Z4839 u32 32),Z394,Z394⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5322 u48 48),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u107 Z2271 107),Z6402,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3521,Z7567,Z3521,Z3521⟩⟩,⟨⟨Z596,Z4957,Z596,Z596⟩,⟨(R Z1434 u32 32),(R (R Z5472 u32 32) u63 63),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u113 Z2517 113),(R Z6852 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4450 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z957,(R (R Z5101 u63 63) u78 78),Z957,Z957⟩,⟨Z1876,(R (R Z5699 u48 48) u60 60),Z1876,Z1876⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7189,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4763 u48 48) u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1127,Z5216,Z1127,Z1127⟩,⟨Z2102,Z6050,Z2102,Z2102⟩,⟨Z3352,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z440 65),(R Z4886 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1305,Z5352,Z1305,Z1305⟩,⟨(R u45 Z2312 45),Z6484,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3581,(R Z7603 u30 30),Z3581,Z3581⟩⟩,⟨⟨(R u109 Z659 109),(R Z4986 u48 48),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u95 Z1504 95),(R (R Z5511 u32 32) u87 87),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u113 Z2553 113),(R Z6917 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4032 u48 48)⟩⟩,⟨⟨⟨Z159,(R Z4552 u63 63),Z159,Z159⟩,⟨Z995,(R (R Z5126 u63 63) u78 78),Z995,Z995⟩,⟨(R u102 Z1973 102),(R (R Z5751 u60 60) u63 63),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2976,Z7227,Z2976,Z2976⟩⟩,⟨⟨(R Z349 u87 87),Z4787,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1145,(R Z5246 u63 63),Z1145,Z1145⟩,⟨Z2203,Z6160,Z2203,Z2203⟩,⟨Z3432,Z7423,Z3432,Z3432⟩⟩,⟨⟨Z505,(R (R Z4916 u48 48) u78 78),Z505,Z505⟩,⟨Z1340,(R (R Z5409 u48 48) u60 60),Z1340,Z1340⟩,⟨(R u109 Z2356 109),(R Z6732 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3653,(R Z7691 u92 92),Z3653,Z3653⟩⟩,⟨⟨(R u95 Z753 95),(R Z5012 u32 32),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u95 Z1605 95),(R (R (R Z5550 u32 32) u63 63) u87 87),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u113 Z2617 113),(R Z6961 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4244 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z829 u78 78),(R Z5057 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1731,(R Z5605 u60 60),Z1731,Z1731⟩,⟨(R u113 Z2725 113),(R Z7007 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z191,(R (R Z4700 u48 48) u60 60),Z191,Z191⟩,⟨Z1063,(R (R Z5162 u60 60) u78 78),Z1063,Z1063⟩,⟨Z2006,(R Z5806 u63 63),Z2006,Z2006⟩,⟨(R u116 Z3080 116),(R Z7293 u16 16),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z381,(R (R Z4816 u32 32) u87 87),Z381,Z381⟩,⟨(R u56 Z1211 56),(R Z5298 u48 48),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u107 Z2236 107),(R Z6316 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3491,(R Z7492 u30 30),Z3491,Z3491⟩⟩,⟨⟨Z565,(R Z4942 u32 32),Z565,Z565⟩,⟨(R Z1385 u31 31),(R Z5451 u60 60),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u49 Z2505 49),Z6812,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3724,(R Z7792 u30 30),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4382 u32 32) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z920,(R (R Z5078 u32 32) u78 78),Z920,Z920⟩,⟨Z1837,(R (R Z5651 u60 60) u63 63),Z1837,Z1837⟩,⟨Z2830,(R Z7119 u30 30),Z2830,Z2830⟩⟩,⟨⟨Z244,(R Z4748 u60 60),Z244,Z244⟩,⟨Z1102,(R Z5198 u32 32),Z1102,Z1102⟩,⟨(R u56 Z2068 56),Z5984,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u95 Z3255 95),(R (R Z7322 u16 16) u92 92),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z398,(R Z4848 u63 63),Z398,Z398⟩,⟨Z1254,(R Z5329 u87 87),Z1254,Z1254⟩,⟨(R u107 Z2275 107),(R Z6414 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3543,Z7576,Z3543,Z3543⟩⟩,⟨⟨(R Z612 u92 92),(R Z4963 u60 60),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1466,(R Z5480 u63 63),Z1466,Z1466⟩,⟨(R u113 Z2521 113),Z6870,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4474 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,(R (R (R Z5105 u32 32) u78 78) u87 87),Z970,Z970⟩,⟨(R u116 Z1882 116),(R Z5710 u32 32),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨Z2893,(R Z7193 u30 30),Z2893,Z2893⟩⟩,⟨⟨Z309,Z4769,Z309,Z309⟩,⟨Z1133,(R Z5222 u87 87),Z1133,Z1133⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6076,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3373,(R (R Z7364 u16 16) u30 30),Z3373,Z3373⟩⟩,⟨⟨Z459,(R Z4893 u63 63),Z459,Z459⟩,⟨Z1310,(R Z5360 u60 60),Z1310,Z1310⟩,⟨(R u109 Z2317 109),(R Z6586 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3591,Z7639,Z3591,Z3591⟩⟩,⟨⟨(R Z665 u78 78),(R Z4992 u32 32),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1546,(R (R Z5520 u63 63) u87 87),Z1546,Z1546⟩,⟨(R u113 Z2557 113),(R Z6928 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4070⟩⟩,⟨⟨⟨Z164,(R Z4564 u32 32),Z164,Z164⟩,⟨Z1003,(R Z5131 u78 78),Z1003,Z1003⟩,⟨(R u102 Z1981 102),(R (R Z5758 u32 32) u60 60),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2992,Z7235,Z2992,Z2992⟩⟩,⟨⟨Z353,Z4793,Z353,Z353⟩,⟨Z1151,(R Z5253 u48 48),Z1151,Z1151⟩,⟨(R u43 Z2212 43),(R Z6240 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3437,Z7432,Z3437,Z3437⟩⟩,⟨⟨Z509,Z4922,Z509,Z509⟩,⟨Z1350,(R Z5419 u87 87),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6755 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3660,(R Z7699 u30 30),Z3660,Z3660⟩⟩,⟨⟨(R u95 Z767 95),(R (R Z5018 u32 32) u60 60),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u95 Z1614 95),(R (R Z5569 u60 60) u87 87),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u116 Z2669 116),Z6971,(R u116 Z2669 116),(R u116 Z2669 116)⟩,(R Z4164 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4190,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R Z5026 u60 60),Z811,Z811⟩,⟨(R u95 (R Z1624 u87 87) 95),(R (R (R Z5580 u48 48) u63 63) u87 87),(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,⟨(R (R u116 Z2679 116) u120 120),(R Z6982 u92 92),(R (R u116 Z2679 116) u120 120),(R (R u116 Z2679 116) u120 120)⟩⟩,⟨⟨Z175,(R (R Z4580 u32 32) u60 60),Z175,Z175⟩,⟨Z1021,(R (R Z5143 u48 48) u78 78),Z1021,Z1021⟩,⟨(R u102 Z1986 102),(R (R Z5773 u32 32) u63 63),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R Z2997 u126 126),Z7244,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z360,Z4800,Z360,Z360⟩,⟨Z1160,(R Z5265 u60 60),Z1160,Z1160⟩,⟨(R u43 Z2224 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3455,Z7442,Z3455,Z3455⟩⟩,⟨⟨(R u43 Z522 43),(R Z4927 u32 32),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1355 u92 92),(R (R Z5426 u48 48) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2482 u128 128),(R (R Z6769 u16 16) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3688,(R (R Z7735 u30 30) u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4296 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5062 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,(R (R Z5612 u32 32) u48 48),Z1772,Z1772⟩,⟨(R u56 Z2747 56),(R Z7057 u16 16),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u1 Z199 1),Z4734,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1078,(R (R Z5177 u63 63) u78 78),Z1078,Z1078⟩,⟨Z2028,(R (R Z5844 u48 48) u60 60),Z2028,Z2028⟩,⟨(R u109 Z3143 109),(R (R Z7298 u16 16) u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z387,Z4826,Z387,Z387⟩,⟨(R Z1222 u32 32),(R (R Z5311 u60 60) u63 63),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u107 Z2241 107),Z6352,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3500,(R Z7513 u30 30),Z3500,Z3500⟩⟩,⟨⟨(R Z587 u16 16),(R Z4949 u60 60),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u95 Z1403 95),(R Z5459 u48 48),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u113 Z2510 113),Z6826,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4429 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z930,(R Z5091 u78 78),Z930,Z930⟩,⟨(R Z1861 u52 52),(R Z5665 u32 32),(R Z1861 u52 52),(R Z1861 u52 52)⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7173 u16 16),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4754 u78 78) u87 87),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1114,(R Z5207 u63 63),Z1114,Z1114⟩,⟨Z2082,Z6008,Z2082,Z2082⟩,⟨Z3320,(R (R Z7333 u16 16) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z403,(R Z4859 u32 32),Z403,Z403⟩,⟨Z1278,(R (R Z5339 u63 63) u87 87),Z1278,Z1278⟩,⟨(R u45 Z2300 45),Z6438,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3555,(R (R Z7588 u30 30) u92 92),Z3555,Z3555⟩⟩,⟨⟨Z618,(R (R Z4969 u32 32) u87 87),Z618,Z618⟩,⟨(R u95 Z1494 95),(R Z5494 u48 48),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u49 Z2530 49),Z6904,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4496 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z986,(R (R (R Z5114 u63 63) u78 78) u87 87),Z986,Z986⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5720 u48 48),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2934 113),(R Z7206 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z328,Z4778,Z328,Z328⟩,⟨Z1138,(R (R Z5232 u60 60) u87 87),Z1138,Z1138⟩,⟨Z2175,Z6116,Z2175,Z2175⟩,⟨Z3392,(R Z7402 u30 30),Z3392,Z3392⟩⟩,⟨⟨Z480,(R Z4906 u78 78),Z480,Z480⟩,⟨Z1321,(R Z5375 u32 32),Z1321,Z1321⟩,⟨(R u109 Z2325 109),Z6664,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3620,(R Z7653 u30 30),Z3620,Z3620⟩⟩,⟨⟨(R Z696 u30 30),(R Z5002 u32 32),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R Z5532 u32 32) u87 87),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6936 u92 92),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4206,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z821,(R Z5039 u60 60),Z821,Z821⟩,⟨Z1665,(R Z5593 u48 48),Z1665,Z1665⟩,⟨(R u113 Z2708 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z181,(R Z4656 u48 48),Z181,Z181⟩,⟨(R u116 Z1028 116),(R (R Z5150 u32 32) u78 78),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u102 Z1990 102),(R (R (R Z5780 u32 32) u48 48) u60 60),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u107 Z3031 107),(R Z7253 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z369,Z4807,Z369,Z369⟩,⟨(R Z1170 u31 31),(R (R Z5272 u32 32) u48 48),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R u107 Z2228 107),Z6296,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3462,(R Z7451 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u107 Z547 107),(R Z4934 u60 60),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1362,Z5436,Z1362,Z1362⟩,⟨(R Z2486 u128 128),(R Z6783 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3712,(R Z7764 u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4344,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,(R (R Z5070 u60 60) u78 78),Z883,Z883⟩,⟨Z1784,(R Z5620 u48 48),Z1784,Z1784⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7073 u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z4739,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1093,(R (R (R Z5186 u48 48) u63 63) u78 78),Z1093,Z1093⟩,⟨Z2044,(R (R Z5861 u60 60) u63 63),Z2044,Z2044⟩,⟨(R u109 Z3151 109),(R Z7308 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z391,(R Z4833 u48 48),Z391,Z391⟩,⟨Z1244,Z5316,Z1244,Z1244⟩,⟨(R u43 Z2251 43),(R Z6366 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3514,(R Z7535 u30 30),Z3514,Z3514⟩⟩,⟨⟨(R Z591 u16 16),Z4954,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1416,(R Z5467 u32 32),Z1416,Z1416⟩,⟨(R u113 Z2514 113),(R Z6842 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4434,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,(R Z5096 u78 78),Z934,Z934⟩,⟨(R u116 Z1869 116),(R Z5675 u48 48),(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R Z7179 u16 16) u30 30),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4758 u32 32) u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1124,(R Z5212 u32 32),Z1124,Z1124⟩,⟨(R u102 Z2090 102),Z6036,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z3325,(R (R Z7343 u16 16) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4865 u32 32) u60 60),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,(R Z5347 u48 48),Z1301,Z1301⟩,⟨(R u45 Z2309 45),(R Z6456 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3572,(R Z7599 u30 30),Z3572,Z3572⟩⟩,⟨⟨(R u45 Z634 45),Z4980,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1500,(R (R Z5502 u48 48) u63 63),Z1500,Z1500⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6908 u30 30),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,(R Z4010 u32 32)⟩⟩,⟨⟨⟨Z141,(R Z4534 u48 48),Z141,Z141⟩,⟨Z991,(R Z5118 u78 78),Z991,Z991⟩,⟨(R u109 Z1931 109),(R Z5740 u60 60),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 Z2965 62),(R Z7218 u30 30),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z344,Z4784,Z344,Z344⟩,⟨Z1142,(R Z5237 u32 32),Z1142,Z1142⟩,⟨Z2200,Z6124,Z2200,Z2200⟩,⟨Z3399,(R Z7414 u30 30),Z3399,Z3399⟩⟩,⟨⟨Z499,(R Z4910 u78 78),Z499,Z499⟩,⟨(R Z1330 u30 30),(R Z5389 u63 63),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6716,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3639,(R Z7658 u30 30),Z3639,Z3639⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5007 u48 48),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u95 Z1601 95),(R (R Z5545 u32 32) u87 87),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u113 Z2613 113),(R Z6950 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4120 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4228,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z825 u78 78),(R (R Z5048 u48 48) u60 60),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5599,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2718 113),(R Z7003 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z188,(R Z4676 u48 48),Z188,Z188⟩,⟨Z1042,(R (R (R Z5156 u32 32) u63 63) u78 78),Z1042,Z1042⟩,⟨(R u102 Z1994 102),(R Z5799 u60 60),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u107 Z3041 107),(R Z7262 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4813 u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1205 56),Z5292,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u107 Z2233 107),(R Z6310 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3467,(R Z7458 u30 30),Z3467,Z3467⟩⟩,⟨⟨(R u107 Z557 107),Z4939,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1381 u31 31),Z5445,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u49 Z2495 49),(R Z6797 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3719,(R Z7783 u30 30),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4370 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,(R Z5075 u78 78),Z906,Z906⟩,⟨(R u107 Z1827 107),(R Z5638 u48 48),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2797 56),(R Z7098 u30 30),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4744,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,Z5195,Z1098,Z1098⟩,⟨(R u56 Z2055 56),(R Z5968 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R Z7317 u16 16),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨Z395,Z4843,Z395,Z395⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5324 u60 60),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2272 107),Z6404,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3524,(R Z7568 u92 92),Z3524,Z3524⟩⟩,⟨⟨Z602,Z4959,Z602,Z602⟩,⟨(R (R Z1435 u32 32) u60 60),Z5475,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u113 Z2518 113),(R Z6853 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4452 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z958,(R (R Z5102 u78 78) u87 87),Z958,Z958⟩,⟨(R u116 Z1877 116),(R (R Z5701 u48 48) u63 63),(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨(R u56 Z2856 56),Z7190,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4765 u60 60) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R Z5217 u48 48),Z1128,Z1128⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6052,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3353,(R (R Z7356 u16 16) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z443 65),(R Z4888 u63 63),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1306,(R Z5353 u32 32),Z1306,Z1306⟩,⟨(R u109 Z2314 109),(R (R Z6534 u30 30) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3582,Z7628,Z3582,Z3582⟩⟩,⟨⟨(R u109 Z660 109),(R Z4988 u60 60),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u95 Z1506 95),(R Z5515 u87 87),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u113 Z2554 113),(R Z6919 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4040 u60 60)⟩⟩,⟨⟨⟨Z160,(R Z4554 u32 32),Z160,Z160⟩,⟨Z997,(R Z5127 u78 78),Z997,Z997⟩,⟨(R u102 Z1975 102),(R Z5754 u32 32),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2986,(R Z7228 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z350 u87 87),Z4788,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1146,Z5247,Z1146,Z1146⟩,⟨Z2204,Z6182,Z2204,Z2204⟩,⟨Z3433,(R Z7424 u92 92),Z3433,Z3433⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4918 u60 60) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1341,(R (R Z5411 u48 48) u63 63),Z1341,Z1341⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6736,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3654,(R Z7693 u92 92),Z3654,Z3654⟩⟩,⟨⟨(R u95 Z756 95),(R Z5014 u32 32),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u95 Z1608 95),(R Z5553 u87 87),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u116 Z2662 116),(R Z6962 u30 30),(R u116 Z2662 116),(R u116 Z2662 116)⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4252 u63 63),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5058 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1754 u38 38),(R Z5607 u63 63),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2726 113),Z7032,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z192,(R (R Z4706 u48 48) u63 63),Z192,Z192⟩,⟨Z1064,(R (R Z5164 u63 63) u78 78),Z1064,Z1064⟩,⟨Z2018,(R (R Z5810 u48 48) u63 63),Z2018,Z2018⟩,⟨(R u116 Z3092 116),(R Z7294 u16 16),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z383,(R Z4820 u87 87),Z383,Z383⟩,⟨Z1213,(R Z5300 u60 60),Z1213,Z1213⟩,⟨(R u107 Z2237 107),Z6328,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3493,(R Z7502 u92 92),Z3493,Z3493⟩⟩,⟨⟨Z573,Z4943,Z573,Z573⟩,⟨(R u95 Z1397 95),(R Z5453 u63 63),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u113 Z2506 113),(R Z6819 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3735,(R Z7794 u30 30),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4384 u32 32) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z921,(R Z5079 u78 78),Z921,Z921⟩,⟨Z1841,(R Z5653 u32 32),Z1841,Z1841⟩,⟨(R Z2834 u120 120),(R (R Z7128 u30 30) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z247,(R Z4750 u63 63),Z247,Z247⟩,⟨Z1105,Z5199,Z1105,Z1105⟩,⟨(R u102 Z2076 102),(R Z5992 u92 92),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z3258 u128 128),(R (R Z7323 u16 16) u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z399,(R Z4849 u32 32),Z399,Z399⟩,⟨Z1255,(R (R Z5330 u32 32) u87 87),Z1255,Z1255⟩,⟨(R u107 Z2276 107),Z6422,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3545,(R Z7578 u92 92),Z3545,Z3545⟩⟩,⟨⟨(R Z614 u92 92),(R Z4965 u63 63),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1489 u30 30) u31 31),Z5488,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨Z2522,Z6871,Z2522,Z2522⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4476 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z971,(R (R Z5106 u78 78) u87 87),Z971,Z971⟩,⟨(R u116 Z1883 116),(R Z5711 u32 32),(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨(R u49 Z2902 49),Z7196,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z310,(R Z4770 u87 87),Z310,Z310⟩,⟨Z1134,(R Z5224 u87 87),Z1134,Z1134⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6088,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3375,(R (R Z7366 u16 16) u30 30),Z3375,Z3375⟩⟩,⟨⟨Z471,(R (R Z4895 u48 48) u60 60),Z471,Z471⟩,⟨Z1311,(R Z5363 u32 32),Z1311,Z1311⟩,⟨(R u109 Z2320 109),(R Z6588 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3593,Z7641,Z3593,Z3593⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4996,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1547,(R (R Z5522 u32 32) u87 87),Z1547,Z1547⟩,⟨(R u113 Z2558 113),Z6932,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4074⟩⟩,⟨⟨⟨Z165,(R Z4566 u32 32),Z165,Z165⟩,⟨Z1006,(R (R Z5133 u48 48) u78 78),Z1006,Z1006⟩,⟨(R u102 Z1982 102),(R (R Z5760 u32 32) u63 63),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z2993 u126 126),Z7236,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z354,(R Z4794 u48 48),Z354,Z354⟩,⟨Z1152,(R Z5255 u60 60),Z1152,Z1152⟩,⟨(R u43 Z2213 43),(R Z6242 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3439,(R Z7434 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R Z510 u78 78),(R Z4923 u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1351,(R Z5420 u87 87),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6758,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3680,(R Z7701 u30 30),Z3680,Z3680⟩⟩,⟨⟨Z772,(R (R Z5020 u32 32) u63 63),Z772,Z772⟩,⟨(R u95 Z1617 95),(R (R Z5571 u63 63) u87 87),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u116 Z2674 116),(R Z6972 u92 92),(R u116 Z2674 116),(R u116 Z2674 116)⟩,(R (R Z4170 u48 48) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27950 ok27950)
