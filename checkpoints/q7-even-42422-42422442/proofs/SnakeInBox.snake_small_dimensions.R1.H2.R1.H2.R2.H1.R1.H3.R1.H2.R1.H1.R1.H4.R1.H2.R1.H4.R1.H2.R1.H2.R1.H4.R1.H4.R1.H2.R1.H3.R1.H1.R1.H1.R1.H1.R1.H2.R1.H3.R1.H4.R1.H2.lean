import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s31364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 9298167898639304491024) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906611341) (lf 9150539925943575281722) (lf 15906611341) (lf 15906611341)) (node (lf 132507057873069) (lf 8707800048277673082928) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 900799099506311300) (lf 878307490117713936) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 1080977167783411740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 1310815) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727597867123)) (node (node (lf 26939175837705) (lf 13087752250) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711688361) (lf 9372026940224896368670) (lf 16711688361) (lf 16711688361)) (node (lf 16980386013) (lf 1062952875548573708) (lf 16980386013) (lf 16980386013)) (lf 1711436586065756268)) (node (node (lf 1279038238836817932) (lf 1144052856904466556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575585) (lf 8265096202707324796972) (lf 12953575585) (lf 12953575585)) (node (lf 16443547813) (lf 11946688562) (lf 16443547813) (lf 16443547813)) (lf 3408159))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 1134993975837704220) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125297806) (lf 1117002671636545600) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503521126143666995278) (lf 1044949475376562256) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 11476885643) (lf 116553869975580) (lf 11476885643) (lf 11476885643)) (node (lf 11216124835161333628944) (lf 900812295054360606) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 2023623) (lf 6493893499862860808200) (lf 2023623) (lf 2023623)) (lf 16980582645)) (node (node (lf 88520417976457) (lf 16644333688) (lf 88520417976457) (lf 88520417976457)) (node (lf 7010609527555859234970) (lf 900822191330246696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457348688) (lf 846773496498749454) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 115457101795695841518534718)) (node (node (lf 105014031999119) (lf 9297870661063897497616) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940565910645915652) (lf 131953878499386) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 6494001601647080685604) (lf 15503777959) (lf 15503777959)) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 12482723868) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858284177) (lf 1117005970708299854) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913457) (lf 8781695128555888640080) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940485) (lf 954870333990141982) (lf 9731940485) (lf 9731940485)) (node (lf 1080969475564830864) (lf 116558836432926) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16711885001) (lf 7010555456314998652936) (lf 16711885001) (lf 16711885001)) (lf 17114783987)) (node (node (lf 3422724115) (lf 109964049014848) (lf 3422724115) (lf 3422724115)) (node (lf 1135012671898730668) (lf 8855446054063609479208) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1925349) (lf 846770198366470164) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 352291) (lf 9297933711458680799248) (lf 352291) (lf 352291)) (node (lf 128107132035269) (lf 17047289982) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 93469628776486) (lf 136905372803273) (lf 136905372803273)) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577771) (lf 1144016568389681180) (lf 130304007577771) (lf 130304007577771)) (node (lf 680003) (lf 9150593983432754987092) (lf 680003) (lf 680003)) (lf 132507057856689)) (node (node (lf 113810124972175) (lf 1080971124227833896) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548437) (lf 9371810767442782191646) (lf 1548437) (lf 1548437)) (node (lf 1728715) (lf 765699906978791436) (lf 1728715) (lf 1728715)) (lf 8389615675)) (node (node (lf 153937533632520) (lf 1008922877850550356) (lf 153937533632520) (lf 153937533632520)) (node (lf 105565935583390) (lf 138550008840236) (lf 105565935583390) (lf 105565935583390)) (node (lf 7047258181) (lf 1062939682751217700) (lf 7047258181) (lf 7047258181)) (lf 3457297)) (node (node (lf 1368103) (lf 9297996761853464100880) (lf 1368103) (lf 1368103)) (node (lf 1695947) (lf 139654083887216) (lf 1695947) (lf 1695947)) (node (lf 16846266603) (lf 1098981674580869162) (lf 16846266603) (lf 16846266603)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 9372026932528314974224) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472298791052) (lf 9298167921729048674362) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16175177957) (lf 8781695110963702595632) (lf 16175177957) (lf 16175177957))) (node (node (lf 900812294115631236) (lf 1134986279256350736) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 62125695672361) (lf 1080987063388209180) (lf 62125695672361) (lf 62125695672361)) (node (lf 974919) (lf 1004407181514620964) (lf 974919) (lf 974919)) (lf 68727597867093)) (node (node (lf 10035389090457605750796) (lf 1638595) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11585104751532957909018) (lf 94569274638376) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 794719) (lf 107761535320076) (lf 794719) (lf 794719)) (lf 139105067245805)) (node (node (lf 10478164980977407000588) (lf 837748699420655632) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557105825) (lf 8855446056262632734764) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274535) (lf 129754989854828) (lf 7047274535) (lf 7047274535)) (lf 3522847))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289417) (lf 864783491727163420) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192783) (lf 8855365002464456196160) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 1062977068025610344) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 15944059559947) (lf 123158389325852) (lf 15944059559947) (lf 15944059559947)) (node (lf 132503030833321) (lf 9150341752166807830558) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777753) (lf 103364831543304) (lf 1777753) (lf 1777753)) (lf 16980549861)) (node (node (lf 114909770817677) (lf 17047249022) (lf 114909770817677) (lf 114909770817677)) (node (lf 9224218816401005428890) (lf 9150422822457658785832) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8302034753247350751392) (lf 1044938477173276686) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1148555359906676926)) (node (node (lf 8191210140627843072142) (lf 7084306408210998558736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 13423345728) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642281) (lf 93469494558756) (lf 66528037642281) (lf 66528037642281)) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 14227767324) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206729) (lf 1144030867007455316) (lf 15101206729) (lf 15101206729)) (node (lf 62129722499121) (lf 130855843250256) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 1135014319085289502) (lf 1171471) (lf 1171471)) (node (lf 7718002739) (lf 138549069316126) (lf 7718002739) (lf 7718002739)) (node (lf 1007699) (lf 1044938476770623496) (lf 1007699) (lf 1007699)) (lf 13872496543863466164312)) (node (node (lf 1220629) (lf 954868679756505152) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 9298239969427482083368) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925351) (lf 1044938477575929876) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 1400995) (lf 13422952464) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 138552290541646) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 855787294433984550) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884139) (lf 1080969471201902620) (lf 130304812884139) (lf 130304812884139)) (node (lf 1990867) (lf 9372026976508780085344) (lf 1990867) (lf 1990867)) (lf 1085498367919587504)) (node (node (lf 7600770206283894702214) (lf 13087637548) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 2007189) (lf 1117002669354844190) (lf 2007189) (lf 2007189)) (node (lf 1663131) (lf 10738565132) (lf 1663131) (lf 1663131)) (lf 17114833147)) (node (node (lf 2080612379) (lf 1144030866671910996) (lf 2080612379) (lf 2080612379)) (node (lf 139650863194270) (lf 8264979109117012951084) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315693605) (lf 103365234393126) (lf 7315693605) (lf 7315693605)) (lf 3375385)) (node (node (lf 1035920284480454790) (lf 8855301925681393827856) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 900825491073138746) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 130853293113386) (lf 16040943819) (lf 16040943819)) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 756691601501437980) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028331806735) (lf 9372026955618059157562) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177901) (lf 130853695766576) (lf 16175177901) (lf 16175177901))) (node (node (lf 5033271307) (lf 92369915805724) (lf 5033271307) (lf 5033271307)) (node (lf 35737416572945) (lf 1117024657037197340) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777863) (lf 1728700) (lf 1777863) (lf 1777863)) (lf 13724936101522781798484)) (node (node (lf 97316511015053) (lf 14228676692) (lf 97316511015053) (lf 97316511015053)) (node (lf 105016045559979) (lf 113260972589096) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843423) (lf 81373390077966) (lf 1843423) (lf 1843423)) (lf 1139548160517701820)) (node (node (lf 1288081174635470874) (lf 1116971880478375952) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 581699) (lf 9150666019036560490540) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 882809991307231294) (lf 16040927463) (lf 16040927463)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 10994520700901422022666) (lf 1116985074618007580) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1513262256791076880) (lf 9371900858127027437632) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1144046262788374734) (lf 1099008064067895404) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 9887580933094851559428) (lf 139651063988252) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 106114751733905) (lf 6862963501421172195358) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120967257) (lf 6493992579054663139336) (lf 8120967257) (lf 8120967257)) (lf 2023543)) (node (node (lf 114910844559497) (lf 954870335869190202) (lf 114910844559497) (lf 114910844559497)) (node (lf 139101174472891) (lf 8265006128515753967656) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 738678309751390228) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 123708011454623) (lf 9297915697060171284496) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 131954281152576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 936852087592583204) (lf 132506789404873) (lf 132506789404873)) (lf 3326257))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 16912449564) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206673) (lf 1135039060915486832) (lf 15101206673) (lf 15101206673)) (lf 13577312605488242360368)) (node (node (lf 43432789811215) (lf 878304193193394216) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376418857106) (lf 8264979101420431556638) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608356753915930) (lf 114358336749576) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1693419988130267224)) (node (node (lf 10182981046450943836164) (lf 1080971125838446656) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228341791) (lf 102266124582956) (lf 4228341791) (lf 4228341791)) (node (lf 1990891) (lf 8781532965983954173972) (lf 1990891) (lf 1990891)) (lf 3293453)) (node (node (lf 10773348921001831055364) (lf 136349106503696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668906121) (lf 138552693194836) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579047833768) (lf 127554489745446) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473729))) (node (node (node (lf 1140924421) (lf 756683906732064784) (lf 1140924421) (lf 1140924421)) (node (lf 103915728511117) (lf 113263120072732) (lf 103915728511117) (lf 103915728511117)) (node (lf 64327403610133) (lf 9372081028500401651824) (lf 64327403610133) (lf 64327403610133)) (lf 1085497268139327664)) (node (node (lf 927828394254614662) (lf 954857689941966892) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675118133396) (lf 8265096195010743402526) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6510321749) (lf 91268860657676) (lf 6510321749) (lf 6510321749)) (lf 17114816755)) (node (node (lf 2080595979) (lf 1135030259721961539) (lf 2080595979) (lf 2080595979)) (node (lf 21475369022) (lf 954873083708735532) (lf 21475369022) (lf 21475369022)) (node (lf 15906709733) (lf 1062942981286101034) (lf 15906709733) (lf 15906709733)) (lf 3522841)) (node (node (lf 26940786663461) (lf 927851484065415184) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906513093) (lf 954873084648259642) (lf 15906513093) (lf 15906513093)) (node (lf 1941613) (lf 936852088397889584) (lf 1941613) (lf 1941613)) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 109961766223900) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929432590) (lf 927851487286640704) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368016167084) (lf 12752224318) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9597722763) (lf 107214866432028) (lf 9597722763) (lf 9597722763)) (node (lf 11215908654132547092496) (lf 1144050653250650140) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023635) (lf 5239505895649074839560) (lf 2023635) (lf 2023635)) (lf 139104664576213)) (node (node (lf 114908697059465) (lf 15033983072) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015911276715) (lf 136350717116456) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 846766899428884494) (lf 1843297) (lf 1843297)) (lf 14093884496544902529118)) (node (node (lf 88521357615247) (lf 6862900443329807499280) (lf 88521357615247) (lf 88521357615247)) (node (lf 1663171) (lf 13423296570) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 1071984265401319528) (lf 16577847527) (lf 16577847527)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 109962705862684) (lf 129205167038635) (lf 129205167038635)) (node (lf 16174948559) (lf 9298239982621621616704) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 107764890763326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887652997286160605188) (lf 13087522846) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 864788446778294416) (lf 9371720695450234617886) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14564368585) (lf 6494001586253917896712) (lf 14564368585) (lf 14564368585)) (lf 1040503)) (node (node (lf 7674638247921714299016) (lf 1080971125435793466) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12953559213) (lf 1135017068535447592) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 855771900063236116) (lf 843843) (lf 843843)) (lf 3285391)) (node (node (lf 123158188531870) (lf 7600833256674315042832) (lf 123158188531870) (lf 123158188531870)) (node (lf 15503843527) (lf 14228717652) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803301) (lf 114360215797796) (lf 136905372803301) (lf 136905372803301)) (lf 3309875))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 954865381221548060) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178546321) (lf 1144052857240010876) (lf 132505178546321) (lf 132505178546321)) (lf 132507192074449)) (node (node (lf 87420906365067) (lf 1008898686447255592) (lf 87420906365067) (lf 87420906365067)) (node (lf 2007219) (lf 900825489194090526) (lf 2007219) (lf 2007219)) (node (lf 2056413) (lf 7674485122781442850828) (lf 2056413) (lf 2056413)) (lf 1121531563521933528)) (node (node (lf 10671546515) (lf 116561655914580) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405471) (lf 116559775957036) (lf 106115691405471) (lf 106115691405471)) (node (lf 8929278100447367282850) (lf 792723705108496420) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244303)) (node (node (lf 15369314469) (lf 900822189719633936) (lf 15369314469) (lf 15369314469)) (node (lf 8560262138234951729288) (lf 138553498501216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 882808892466692138) (lf 7315742763) (lf 7315742763)) (lf 3178821))) (node (node (node (lf 110510650499207) (lf 13087408144) (lf 110510650499207) (lf 110510650499207)) (node (lf 6936768500368374268044) (lf 136352864600092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632852) (lf 104464342736958) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880243)) (node (node (lf 44531361898509) (lf 1116999921515298860) (lf 44531361898509) (lf 44531361898509)) (node (lf 170432221659174) (lf 9298167906335885885470) (lf 170432221659174) (lf 170432221659174)) (node (lf 6241820701) (lf 855787292689154060) (lf 6241820701) (lf 6241820701)) (lf 16846250171)) (node (node (lf 12550660251) (lf 1144046255204073507) (lf 12550660251) (lf 12550660251)) (node (lf 12953575613) (lf 1135017068803883052) (lf 12953575613) (lf 12953575613)) (node (lf 16443613413) (lf 1062946279820984368) (lf 16443613413) (lf 16443613413)) (lf 3473693)) (node (node (lf 57727649128487) (lf 1144024266179592208) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906513037) (lf 1144024268998164538) (lf 15906513037) (lf 15906513037)) (node (lf 13429734148749317144620) (lf 12617908272) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424599))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 9371954874934276915216) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062970472298791108) (lf 9371900854828492554298) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16980484331) (lf 8781587024572645507120) (lf 16980484331) (lf 16980484331))) (node (node (lf 7379454313395251101828) (lf 109964250185744) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709976289488437388) (lf 1117005965339246620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 1826976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528306159701)) (node (node (lf 44531361882121) (lf 13087801408) (lf 44531361882121) (lf 44531361882121)) (node (lf 16644571304) (lf 9298275992726942973982) (lf 16644571304) (lf 16644571304)) (node (lf 1810645) (lf 1071960074803331084) (lf 1810645) (lf 1810645)) (lf 1711436586065756252)) (node (node (lf 10478164980977407000588) (lf 711647907975233552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691323553) (lf 8855392013067104190508) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369543845) (lf 104466222415934) (lf 15369543845) (lf 15369543845)) (lf 3440927))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 1144001175226662940) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125265038) (lf 1135017070146060352) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735787) (lf 1062963873886077008) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624500363) (lf 116559171977244) (lf 13624500363) (lf 13624500363)) (node (lf 91882494649641645356941328) (lf 7822176178857304195102) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1630359) (lf 846754804398145544) (lf 1630359) (lf 1630359)) (lf 136905641205973)) (node (node (lf 97316510998665) (lf 16644595832) (lf 97316510998665) (lf 97316510998665)) (node (lf 9224227824150620029098) (lf 7600896320263237877800) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457315920) (lf 7674638246268285353998) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 140204578824383)) (node (node (lf 8191075032088930599054) (lf 9371657637358869921808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14295834821) (lf 136351925076026) (lf 14295834821) (lf 14295834821)) (node (lf 9076870068535266164902) (lf 846768000416923684) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578863022218) (lf 12885426204) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132506252353743) (lf 1135020369217814606) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856716849) (lf 127557308317776) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11611021453) (lf 1008895937332641822) (lf 11611021453) (lf 11611021453)) (node (lf 8855301943827363070096) (lf 123155906297886) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 761931) (lf 8560081958509419560968) (lf 761931) (lf 761931)) (lf 17114783975)) (node (node (lf 3422773267) (lf 109964250579008) (lf 3422773267) (lf 3422773267)) (node (lf 1564735) (lf 9150593959243499175976) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 93468420816916) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 417827) (lf 9371720687753653223440) (lf 417827) (lf 417827)) (node (lf 114912455598217) (lf 116562057658446) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 846773498109362214) (lf 136905372803241) (lf 136905372803241)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 103915460059301) (lf 109964048203804) (lf 103915460059301) (lf 103915460059301)) (node (lf 679955) (lf 9371954912317672259668) (lf 679955) (lf 679955)) (lf 132507057660081)) (node (node (lf 113810124955787) (lf 1134999476013858856) (lf 113810124955787) (lf 113810124955787)) (node (lf 2007229) (lf 954873082769211422) (lf 2007229) (lf 2007229)) (node (lf 2056403) (lf 792721504743063564) (lf 2056403) (lf 2056403)) (lf 8523833459)) (node (node (lf 18791202836) (lf 1080980471888609364) (lf 18791202836) (lf 18791202836)) (node (lf 139650863194298) (lf 139649520484396) (lf 139650863194298) (lf 139650863194298)) (node (lf 7047258149) (lf 1098968479770247204) (lf 7047258149) (lf 7047258149)) (lf 3522833)) (node (node (lf 10847144904496058220550) (lf 9371783738148436525072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1925323) (lf 138555109113976) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 12617859114) (lf 15906726091) (lf 15906726091)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 9298275985030361579536) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970471896088716) (lf 9371954898024021098554) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507057823917) (lf 127555160834096) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1138699) (lf 1135014318145765392) (lf 1138699) (lf 1138699)) (node (lf 35737416605713) (lf 1117015860944044060) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856315781190) (lf 1004407182454145074) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 66528306045013)) (node (node (lf 10035389090457605750792) (lf 13826023502) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11585104751532957843482) (lf 102265856147496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778319) (lf 114358605185036) (lf 778319) (lf 778319)) (lf 1139548161054703836)) (node (node (lf 1279072873654419468) (lf 864770297587531792) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953460897) (lf 9150593961442522431532) (lf 12953460897) (lf 12953460897)) (node (lf 7449927719) (lf 130854501482606) (lf 7449927719) (lf 7449927719)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (node (lf 15637749897) (lf 109962437394460) (lf 15637749897) (lf 15637749897)) (node (lf 53331750412305) (lf 8855392024062220468288) (lf 53331750412305) (lf 53331750412305)) (node (lf 9372026984762366017742) (lf 1071984267280367720) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 24740957888523) (lf 131954482479132) (lf 24740957888523) (lf 24740957888523)) (node (lf 106114751766673) (lf 9297915704756752678942) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288981) (lf 855771899257929736) (lf 6510288981) (lf 6510288981)) (lf 16980549845)) (node (node (lf 114910844559501) (lf 878307492936286266) (lf 114910844559501) (lf 114910844559501)) (node (lf 9224227823600260169882) (lf 9297996775047603634216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976714764448) (lf 1062952875682791438) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1148553160883421374)) (node (node (lf 8191210140077751713934) (lf 900812294114836496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369674949) (lf 113262583201856) (lf 15369674949) (lf 15369674949)) (node (lf 108807751488355205487820840) (lf 846773497975144484) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416811) (lf 15033171996) (lf 59926672416811) (lf 59926672416811)) (node (lf 16174948553) (lf 1080987069293920352) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 8781713156148537688168) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 17043571204107) (lf 1144021518340046878) (lf 17043571204107) (lf 17043571204107)) (node (lf 11289920815357025861650) (lf 139648580960286) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1007691) (lf 1062952875280138248) (lf 1007691) (lf 1007691)) (lf 1693419988264583256)) (node (node (lf 1946329107) (lf 954870336271843392) (lf 1946329107) (lf 1946329107)) (node (lf 4362592287) (lf 9298275998224501112872) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 1062952876085444628) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 1466531) (lf 116557896908816) (lf 1466531) (lf 1466531)) (node (lf 128107668971721) (lf 123159530176596) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063144) (lf 882808892198256678) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 1116998268757737500) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728659) (lf 9372063005305799114848) (lf 1728659) (lf 1728659)) (lf 8892402629997261095088)) (node (node (lf 927820697673220230) (lf 837764099630121004) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12684927125) (lf 1135017067864358942) (lf 12684927125) (lf 12684927125)) (node (lf 2056347) (lf 846766899294666764) (lf 2056347) (lf 2056347)) (lf 16980599027)) (node (node (lf 1946378251) (lf 1080987068958376032) (lf 1946378251) (lf 1946378251)) (node (lf 1581121) (lf 8855274919476792344620) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 11141382182) (lf 7852564549) (lf 7852564549)) (lf 3408153)) (node (node (lf 1035920284480454790) (lf 9150449830861283524624) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906463941) (lf 7822284280641524072506) (lf 15906463941) (lf 15906463941)) (node (lf 16040943787) (lf 134151828045866) (lf 16040943787) (lf 16040943787)) (lf 3342673)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 11342766217) (lf 10603446300) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465414) (lf 9298276008120105762874) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484325) (lf 134152230699056) (lf 16980484325) (lf 16980484325))) (node (node (lf 2885804043) (lf 107213658325020) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446953) (lf 1135039055815114780) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023641) (lf 1540191) (lf 2023641) (lf 2023641)) (lf 13724936103172250566740)) (node (node (lf 114908697059469) (lf 15033172003) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916399648939) (lf 116559507521576) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 103364831592462) (lf 1827023) (lf 1827023)) (lf 9335178535360133824700)) (node (node (lf 10551960982613777399822) (lf 1134986279256293392) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 9372026947921477763116) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 12751994942) (lf 16577798375) (lf 16577798375)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380184383522) (lf 1134999473395925020) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1513271052884099088) (lf 8855446067257749012544) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1144046262788341966) (lf 15839232108) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9887652990688889487364) (lf 10603487262) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132504104607913) (lf 900814494077648926) (lf 132504104607913) (lf 132504104607913)) (node (lf 794713) (lf 846766899026231304) (lf 794713) (lf 794713)) (lf 8523817079)) (node (node (lf 114910844690577) (lf 1008908582051905594) (lf 114910844690577) (lf 114910844690577)) (node (lf 12685107373) (lf 1008916278968844328) (lf 12685107373) (lf 12685107373)) (node (lf 876645) (lf 765699907515662356) (lf 876645) (lf 876645)) (lf 3227907)) (node (node (lf 123708011454609) (lf 94567664025616) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893181639) (lf 136352327729216) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404841) (lf 1044938478649671716) (lf 132506789404841) (lf 132506789404841)) (lf 3162419))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 17046683676) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948497) (lf 1144046260170244208) (lf 16174948497) (lf 16174948497)) (lf 132507192107241)) (node (node (lf 43432789794827) (lf 109964250382376) (lf 43432789794827) (lf 43432789794827)) (node (lf 1548467) (lf 9150422816960100646942) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 130851011411976) (lf 1827037) (lf 1827037)) (lf 16712130793)) (node (node (lf 14295408787) (lf 1116999922857476160) (lf 14295408787) (lf 14295408787)) (node (lf 8523341883) (lf 105564659515436) (lf 8523341883) (lf 8523341883)) (node (lf 1925315) (lf 130851816718356) (lf 1925315) (lf 1925315)) (lf 3326221)) (node (node (lf 10773348923200854310916) (lf 138548129792016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560262142083443769540) (lf 139652204838996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052578913616040) (lf 130853024677926) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506497))) (node (node (node (lf 2751602697) (lf 9663963152) (lf 2751602697) (lf 2751602697)) (node (lf 130304007577741) (lf 116561655005212) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135043605) (lf 9372081032898448162936) (lf 64327135043605) (lf 64327135043605)) (lf 7852679219)) (node (node (lf 1187857) (lf 954870334929666092) (lf 1187857) (lf 1187857)) (node (lf 4228276263) (lf 8855392005370522796062) (lf 4228276263) (lf 4228276263)) (node (lf 8389402717) (lf 846770197829599244) (lf 8389402717) (lf 8389402717)) (lf 17114816747)) (node (node (lf 3959676955) (lf 1135030264486920288) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028272) (lf 1008916279237279788) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443580645) (lf 11409817642) (lf 16443580645) (lf 16443580645)) (lf 3375389)) (node (node (lf 22542605918217) (lf 1080973871396290576) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027366541) (lf 1008916280176803898) (lf 14027366541) (lf 14027366541)) (node (lf 68727060930661) (lf 1044938479454978096) (lf 68727060930661) (lf 68727060930661)) (lf 3490133)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 97318121808009) (lf 954849988058529820) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405666967695) (lf 954873085050912832) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 1044942878306795588) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 105564055535644) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333661736) (lf 1144052852273938460) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1728663) (lf 6493884492663606050824) (lf 1728663) (lf 1728663)) (lf 16980549875)) (node (node (lf 97317584773263) (lf 16107044899) (lf 97317584773263) (lf 97317584773263)) (node (lf 105015911211163) (lf 138549740404776) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600517712) (lf 90169483231246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902398014)) (node (node (lf 105014166282395) (lf 900806796556615696) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 113262180548666) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 15570567272) (lf 16040911047) (lf 16040911047)) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 837764100167843978) (lf 1080958476085461020) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448465) (lf 9298276011418640646208) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946257) (lf 130854635290686) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95117487743115) (lf 837759151492251678) (lf 95117487743115) (lf 95117487743115)) (node (lf 1080969475564863656) (lf 102265185058846) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16711885013) (lf 8560036922513145774088) (lf 16711885013) (lf 16711885013)) (lf 16712130803)) (node (node (lf 7674638256168252850316) (lf 1116994973108994106) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980123837) (lf 1144024267790204968) (lf 16980123837) (lf 16980123837)) (node (lf 942115) (lf 1071944682177413140) (lf 942115) (lf 942115)) (lf 3293443)) (node (node (lf 123158188531856) (lf 8264916043329066860560) (lf 123158188531856) (lf 123158188531856)) (node (lf 13893165191) (lf 15034024032) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388489) (lf 129753378816036) (lf 132506789388489) (lf 132506789388489)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292645) (lf 1008908577555300380) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 9372026966613175435342) (lf 132506252353681) (lf 132506252353681)) (lf 132507192074417)) (node (node (lf 113809185431691) (lf 1008898681950724136) (lf 113809185431691) (lf 113809185431691)) (node (lf 12013838485) (lf 7822284265248361283614) (lf 12013838485) (lf 12013838485)) (node (lf 1810587) (lf 846758103201513484) (lf 1810587) (lf 1810587)) (lf 2056315)) (node (node (lf 10671546503) (lf 131954818703472) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117051) (lf 123156845821996) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876069) (lf 103365100175396) (lf 1876069) (lf 1876069)) (lf 3293455)) (node (node (lf 11611185285) (lf 8264979093723850162192) (lf 11611185285) (lf 11611185285)) (node (lf 8560262142083443769480) (lf 139653010145376) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960523) (lf 936852087995236394) (lf 7449960523) (lf 7449960523)) (lf 3195205))) (node (node (node (lf 92918464454789) (lf 878304191582781456) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707709976289488486564) (lf 138551887888412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406084) (lf 116011228725310) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846315699)) (node (node (lf 26939175854089) (lf 1144021519279570988) (lf 26939175854089) (lf 26939175854089)) (node (lf 1581225) (lf 9371954882630858309662) (lf 1581225) (lf 1581225)) (node (lf 8389369885) (lf 882808890453426188) (lf 8389369885) (lf 8389369885)) (lf 2072701)) (node (node (lf 12550627475) (lf 1144046255204073539) (lf 12550627475) (lf 12550627475)) (node (lf 106115691421873) (lf 1144024268058640428) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676933) (lf 11812470832) (lf 15906676933) (lf 15906676933)) (lf 3490077)) (node (node (lf 57727112241161) (lf 9150512881256066826256) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611397) (lf 9371873833230728282170) (lf 15906611397) (lf 15906611397)) (node (lf 13429788191944845590572) (lf 104465416306736) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 97318121824421) (lf 9150666003643397701648) (lf 97318121824421) (lf 97318121824421)) (node (lf 990906280788394124) (lf 8855446063959214129210) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 15906726061) (lf 114361021104176) (lf 15906726061) (lf 15906726061))) (node (node (lf 900812293645844612) (lf 1008913528579162128) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1450033) (lf 1135023662652096540) (lf 1450033) (lf 1450033)) (node (lf 729159) (lf 116011094540324) (lf 729159) (lf 729159)) (lf 68727329415253)) (node (node (lf 44533509398541) (lf 1638435) (lf 44533509398541) (lf 44533509398541)) (node (lf 1531963) (lf 9372062969021915398174) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 1098981672567603212) (lf 16980353237) (lf 16980353237)) (lf 1711436586065690716)) (node (node (lf 1279072873654468628) (lf 756683904920027152) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953559217) (lf 9150539918246993887276) (lf 12953559217) (lf 12953559217)) (node (lf 9003074085041038983332) (lf 107764757299268) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473695))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 11879653513) (lf 11274616860) (lf 11879653513) (lf 11879653513)) (node (lf 8781650092016033906830) (lf 1144024269400817728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 1071971073140834384) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7453250302387237781643) (lf 116553870237724) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751766697) (lf 8264898036627138740254) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023575) (lf 81372987424776) (lf 2023575) (lf 2023575)) (lf 16712114405)) (node (node (lf 114908697043081) (lf 16912769148) (lf 114908697043081) (lf 114908697043081)) (node (lf 9224227824150620029082) (lf 8264979106917989695528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622460577) (lf 855787292823371790) (lf 123709622460577) (lf 123709622460577)) (lf 1148555360443678942)) (node (node (lf 8191210140627843104918) (lf 92368640737296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490495621) (lf 138550948364346) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 8560036937906308562980) (lf 1908841) (lf 1908841)) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1638428) (lf 1417261) (lf 1417261)) (node (lf 123709085573265) (lf 1008922878186094676) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695761) (lf 8781713142954398154832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11610988677) (lf 1008913529518686238) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 131951999451166) (lf 1466419) (lf 1466419)) (node (lf 1007709) (lf 855787292420718600) (lf 1007709) (lf 1007709)) (lf 1144050661371822310)) (node (node (lf 10109185075051814354963) (lf 954868679756480547) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 4362592315) (lf 9298167911833444024360) (lf 4362592315) (lf 4362592315)) (node (lf 1876163) (lf 846773496901402644) (lf 1876163) (lf 1876163)) (lf 3227913)) (node (node (lf 1351843) (lf 102264245534736) (lf 1351843) (lf 1351843)) (node (lf 128107668906181) (lf 131955220676686) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 8560081975002093977638) (lf 132506789159081) (lf 132506789159081)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 927847081589604380) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 9372026969911710318676) (lf 1745107) (lf 1745107)) (lf 132506789224625)) (node (node (lf 113810124955783) (lf 1135014319756378152) (lf 113810124955783) (lf 113810124955783)) (node (lf 1351829) (lf 1008916278297755678) (lf 1351829) (lf 1351829)) (node (lf 1728667) (lf 103364831576076) (lf 1728667) (lf 1728667)) (lf 8523833451)) (node (node (lf 18791202824) (lf 1117009268907638868) (lf 18791202824) (lf 18791202824)) (node (lf 1144019871287689374) (lf 900822191598682156) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7852630117) (lf 11007164452) (lf 7852630117) (lf 7852630117)) (lf 3391763)) (node (node (lf 92370185240710) (lf 900825488254566416) (lf 92370185240710) (lf 92370185240710)) (node (lf 1663115) (lf 139654620758136) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 107763548586026) (lf 15906726059) (lf 15906726059)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 9372062961325334003728) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472298741900) (lf 9150666026733141884986) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16980517101) (lf 8781713125362212110384) (lf 16980517101) (lf 16980517101))) (node (node (lf 1006739467) (lf 1144021517400522768) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446957) (lf 1135030259721961500) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777875) (lf 116011228954686) (lf 1777875) (lf 1777875)) (lf 13724936103172250681444)) (node (node (lf 79724190736521) (lf 14227767331) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104749883086422042) (lf 105564391079976) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1040479) (lf 130851279847436) (lf 1040479) (lf 1040479)) (lf 1139548161054703804)) (node (node (lf 1302559) (lf 109960826683408) (lf 1302559) (lf 1302559)) (node (lf 869299194305052832) (lf 9298167914032467279916) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7986798631) (lf 134153036365940) (lf 7986798631) (lf 7986798631)) (lf 3195173))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (node (lf 8560081976655523119240) (lf 1008898681950502940) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843434513) (lf 9150539929242110165056) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144046262788374758) (lf 15570796648) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 24740957921293) (lf 136352529055772) (lf 24740957921293) (lf 24740957921293)) (node (lf 132504104607917) (lf 9371702681051725103134) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901717) (lf 10738532360) (lf 8120901717) (lf 8120901717)) (lf 16443547861)) (node (node (lf 97317584773257) (lf 109964250529850) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953559227) (lf 9371783751342576058408) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976714698912) (lf 12617629710) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9408965512754617893054)) (node (node (lf 106113677910161) (lf 8855193839290336739344) (lf 106113677910161) (lf 106113677910161)) (node (lf 14295801989) (lf 116561118134336) (lf 14295801989) (lf 14295801989)) (node (lf 13282160193960349040680) (lf 8560081973902582349860) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3244337))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 16107044892) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399313) (lf 1135030264822464608) (lf 14027399313) (lf 14027399313)) (node (lf 111225344864161882050265136) (lf 130857453863016) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 43431850270731) (lf 13087604776) (lf 43431850270731) (lf 43431850270731)) (node (lf 12550824083) (lf 7084387480700872769566) (lf 12550824083) (lf 12550824083)) (node (lf 614427) (lf 12617580552) (lf 614427) (lf 614427)) (lf 13872496543863466164312)) (node (node (lf 1946329093) (lf 1008913531800387648) (lf 1946329093) (lf 1946329093)) (node (lf 8523358271) (lf 9372062974519473537064) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 12617678868) (lf 1892547) (lf 1892547)) (lf 3195149)) (node (node (lf 10773096719422698307588) (lf 123154966773776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119311039013001) (lf 131955623329876) (lf 119311039013001) (lf 119311039013001)) (node (lf 8855486620552901755048) (lf 1044938478783889446) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408193))) (node (node (node (lf 1122313) (lf 107212047613968) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 1135012667535654940) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 9298276037806919712880) (lf 1744981) (lf 1744981)) (lf 1085498367919390896)) (node (node (lf 927828394321764490) (lf 109962706837548) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16443220117) (lf 1144024267119116318) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956932425629850) (lf 7231862344203410636812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980599019)) (node (node (lf 3959660571) (lf 1117015865977405536) (lf 3959660571) (lf 3959660571)) (node (lf 175926223028272) (lf 9150422824656682041388) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564517) (lf 792727003643379754) (lf 7852564517) (lf 7852564517)) (lf 3424537)) (node (node (lf 126455045701766) (lf 9298023783451228373008) (lf 126455045701766) (lf 126455045701766)) (node (lf 13624713357) (lf 9150449853951027707962) (lf 13624713357) (lf 13624713357)) (node (lf 16846250155) (lf 855787295105073200) (lf 16846250155) (lf 16846250155)) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 837756396002066460) (lf 15637749927) (lf 15637749927)) (node (lf 100948774286038799349235726) (lf 9372062984415078187066) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 12617924658) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885902347) (lf 1335324) (lf 2885902347) (lf 2885902347)) (node (lf 62125695639569) (lf 1144046255204073500) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777815) (lf 1827004) (lf 1777815) (lf 1777815)) (lf 139104933028083)) (node (node (lf 88520417992841) (lf 15033720928) (lf 88520417992841) (lf 88520417992841)) (node (lf 103916399583387) (lf 123156577386536) (lf 103916399583387) (lf 103916399583387)) (node (lf 2089183) (lf 1071944681774759950) (lf 2089183) (lf 2089183)) (lf 1139544861982818492)) (node (node (lf 1288081174635470862) (lf 1143993478645252112) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1614019) (lf 9372062976718496792620) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 13154648132) (lf 15638257863) (lf 15638257863)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 10994736873683535806474) (lf 1144006672784883740) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027448521) (lf 9298167925027583557696) (lf 14027448521) (lf 14027448521)) (node (lf 1144045712696983758) (lf 15973449838) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9887652997286160605194) (lf 10940039198) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 132503030800529) (lf 9150359766565317345310) (lf 132503030800529) (lf 132503030800529)) (node (lf 991321) (lf 7231862342004387381256) (lf 991321) (lf 991321)) (lf 991351)) (node (node (lf 6493974569610265067656) (lf 1008913531397734458) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16980091067) (lf 1080973873006903336) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 792721505279934484) (lf 876647) (lf 876647)) (lf 3252619)) (node (node (lf 105563922088080) (lf 6862963493724590800912) (lf 105563922088080) (lf 105563922088080)) (node (lf 15503794375) (lf 138551351017536) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 1062952877159186468) (lf 136904835915977) (lf 136904835915977)) (lf 3195187))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 864793387331960860) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353737) (lf 1135043458961997944) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107217)) (node (node (lf 9961376916589078724614) (lf 954870334661230632) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466533) (lf 9297996769550045495326) (lf 1466533) (lf 1466533)) (node (lf 1810643) (lf 6493893502061884063756) (lf 1810643) (lf 1810643)) (lf 16712114409)) (node (node (lf 14295408773) (lf 1135014321366990912) (lf 14295408773) (lf 14295408773)) (node (lf 69823216705567) (lf 13423181868) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925283) (lf 134150351650836) (lf 1925283) (lf 1925283)) (lf 3162383)) (node (node (lf 11611218085) (lf 139647641436176) (lf 11611218085) (lf 11611218085)) (node (lf 7969930299079227113608) (lf 131956428636256) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 846773498377797674) (lf 7449976939) (lf 7449976939)) (lf 3522881))) (node (node (node (lf 9740061023700435124228) (lf 10939924496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 123158724870172) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 122606285127700) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577896691)) (node (node (lf 9346855575561) (lf 1008913530458210348) (lf 9346855575561) (lf 9346855575561)) (node (lf 170432221659186) (lf 9150539910550412492830) (lf 170432221659186) (lf 170432221659186)) (node (lf 6510321693) (lf 846773496364531724) (lf 6510321693) (lf 6510321693)) (lf 17114816699)) (node (node (lf 10671579283) (lf 1144037463741677664) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 1080973873275338796) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241477) (lf 103365905481776) (lf 15638241477) (lf 15638241477)) (lf 3391773)) (node (node (lf 57727112241189) (lf 1117002668415320080) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906611409) (lf 1080973874214862906) (lf 15906611409) (lf 15906611409)) (node (lf 68727060930605) (lf 1062952877964492848) (lf 68727060930605) (lf 68727060930605)) (lf 3539285)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 128104984289445) (lf 1008893184392282140) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125297862) (lf 1008916280579457088) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 1062957276816310340) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11476770955) (lf 107215269134364) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 92369580261406) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1827015) (lf 846753704886501384) (lf 1827015) (lf 1827015)) (lf 139104933028069)) (node (node (lf 114909770817679) (lf 16107044931) (lf 114909770817679) (lf 114909770817679)) (node (lf 138001528610987) (lf 139649252048936) (lf 138001528610987) (lf 138001528610987)) (node (lf 12986944728738600517712) (lf 846767998940528654) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544365527102)) (node (node (lf 105014166282391) (lf 8855148803294062952464) (lf 105014166282391) (lf 105014166282391)) (node (lf 1459212463387459588) (lf 116560715481146) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911015) (lf 15839002732) (lf 16040911015) (lf 16040911015)) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204834) (lf 1116987273641295900) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 123709085573321) (lf 9372062987713613070400) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946225) (lf 130855037943876) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731940491) (lf 109962102816798) (lf 9731940491) (lf 9731940491)) (node (lf 1080961228892078224) (lf 105563719991326) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272265) (lf 846770197561163784) (lf 15101272265) (lf 15101272265)) (lf 17114800375)) (node (node (lf 7674638256168252850312) (lf 1135014320964337722) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 139101174472877) (lf 8855364989270316662824) (lf 139101174472877) (lf 139101174472877)) (node (lf 106994141370981130044981282) (lf 1098966279941685268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 303139) (lf 8855211853688846254096) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 16644636792) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 130852890460196) (lf 132506789388457) (lf 132506789388457)) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511147) (lf 1080966172666970140) (lf 103915728511147) (lf 103915728511147)) (node (lf 8855446076609906933904) (lf 9298276019115222040654) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507191877809)) (node (node (lf 87420906365063) (lf 1008913530189774888) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443138213) (lf 9150449838557864919070) (lf 16443138213) (lf 16443138213)) (node (lf 2056415) (lf 81373255860236) (lf 2056415) (lf 2056415)) (lf 8523849851)) (node (node (lf 86871553228934) (lf 138551888470140) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117023) (lf 131952938975276) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315726437) (lf 855774099891798052) (lf 7315726437) (lf 7315726437)) (lf 3326223)) (node (node (lf 15369347237) (lf 8855274904083629555728) (lf 15369347237) (lf 15369347237)) (node (lf 8560262142083443753096) (lf 136355548954736) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 1044938479052324906) (lf 7449960491) (lf 7449960491)) (lf 3227973))) (node (node (node (lf 110512261177481) (lf 864770297587589136) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707655931444491223180) (lf 139651399532572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117540287063797563540) (lf 1310803) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9224480056519836713138)) (node (node (lf 44531361898505) (lf 12483584058) (lf 44531361898505) (lf 44531361898505)) (node (lf 2040001) (lf 9150666011339979096094) (lf 2040001) (lf 2040001)) (node (lf 15101305045) (lf 936852085981970444) (lf 15101305045) (lf 15101305045)) (lf 68727732084845)) (node (node (lf 12550627467) (lf 1144046259834699888) (lf 12550627467) (lf 12550627467)) (node (lf 106115691421857) (lf 7822347323339725979692) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676901) (lf 103366039699506) (lf 15906676901) (lf 15906676901)) (lf 3522845)) (node (node (lf 26940786647049) (lf 8855446040869469945872) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832672909) (lf 8265096210403906191418) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091627) (lf 107763951239216) (lf 139104396091627) (lf 139104396091627)) (lf 3391835))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 9298239956233342550032) (lf 11342766245) (lf 11342766245)) (node (lf 1062963874826322060) (lf 9150593969139103825978) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 139104396091621) (lf 8707908134668730171440) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900812294115631238) (lf 1080971122617221136) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 35737416605737) (lf 1144030862041055260) (lf 35737416605737) (lf 35737416605737)) (node (lf 974937) (lf 122608164306980) (lf 974937) (lf 974937)) (lf 68727597867109)) (node (node (lf 44533509398537) (lf 1638467) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638576115755) (lf 9372080983420424912926) (lf 34638576115755) (lf 34638576115755)) (node (lf 2072797) (lf 12617613324) (lf 2072797) (lf 2072797)) (lf 1711436585663037532)) (node (node (lf 1279072873654468620) (lf 9663905808) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953559201) (lf 9371900847131911159852) (lf 12953559201) (lf 12953559201)) (node (lf 7449944167) (lf 127555966599272) (lf 7449944167) (lf 7449944167)) (lf 3490079))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 15637815465) (lf 837761893560287260) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 8265069192104676802624) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 13960183888) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1155085) (lf 116561319460892) (lf 1155085) (lf 1155085)) (node (lf 97318390276241) (lf 8855193846986918133790) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798002143725928598) (lf 792721504474628104) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16712114389)) (node (node (lf 97317584773261) (lf 16913031292) (lf 97317584773261) (lf 97317584773261)) (node (lf 9224227824150619963546) (lf 8855274917277769089064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976714764496) (lf 936852086116188174) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1148555360443547838)) (node (node (lf 8191210140627843104910) (lf 6862945479326081286160) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 139650460008506) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 846770199440212004) (lf 66528037642343) (lf 66528037642343)) (lf 3326251))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 13825064988) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595473) (lf 1080980472224153684) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695729) (lf 129756331606096) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 774698310208405636) (lf 1080971123556745246) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959840787) (lf 136350046027806) (lf 3959840787) (lf 3959840787)) (node (lf 761883) (lf 936852085713534984) (lf 761883) (lf 761883)) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 954868685058244672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244511) (lf 9371954888128416448552) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876131) (lf 96766955749396) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 1368227) (lf 105562780467216) (lf 1368227) (lf 1368227)) (node (lf 119310502109321) (lf 136353267253326) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835670185) (lf 96768163708966) (lf 136904835670185) (lf 136904835670185)) (lf 3506491))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 954868679756480540) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728707) (lf 9150666047623862812768) (lf 1728707) (lf 1728707)) (lf 1085498367919587536)) (node (node (lf 711647915559436422) (lf 11544059948) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 2007205) (lf 1080973872335814686) (lf 2007205) (lf 2007205)) (node (lf 2056395) (lf 855771899526365196) (lf 2056395) (lf 2056395)) (lf 8523833403)) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 1144019871287689374) (lf 7822257251347178405932) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315693637) (lf 792724804620124198) (lf 7315693637) (lf 7315693637)) (lf 3178773)) (node (node (lf 126455112851618) (lf 8265006115321614434320) (lf 126455112851618) (lf 126455112851618)) (node (lf 15772278987) (lf 139654889193596) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 129753781469226) (lf 16846282987) (lf 16846282987)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 9372080975723843518480) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 9298239979323086733370) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 129754184122416) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2885787659) (lf 107212987154460) (lf 2885787659) (lf 2885787659)) (node (lf 62125695672337) (lf 1144037459110920220) (lf 62125695672337) (lf 62125695672337)) (node (lf 1827033) (lf 1540179) (lf 1827033) (lf 1827033)) (lf 13724918087124272316500)) (node (node (lf 88520417992845) (lf 14227767363) (lf 88520417992845) (lf 88520417992845)) (node (lf 94905178124557991190806554) (lf 13423149096) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778271) (lf 134149814779916) (lf 778271) (lf 778271)) (lf 1139548161054572732)) (node (node (lf 1288081172555055118) (lf 1080943082922541072) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 565315) (lf 9371954890327439704108) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1540256) (lf 6912794663) (lf 6912794663)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1080956277062172700) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 9298113881832055013440) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080995317913796814) (lf 1071986466303623276) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 80999653353768227677749252) (lf 138551552344092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030833297) (lf 94568603549726) (lf 132503030833297) (lf 132503030833297)) (node (lf 729173) (lf 6125057697579801018376) (lf 729173) (lf 729173)) (lf 9298276040563618513108)) (node (node (lf 114909770817673) (lf 954865386523361338) (lf 114909770817673) (lf 114909770817673)) (node (lf 106115557187757) (lf 900825489865179176) (lf 106115557187757) (lf 106115557187757)) (node (lf 1013431976446263456) (lf 130851414065166) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162371)) (node (node (lf 123705863954577) (lf 9150341744470226436112) (lf 123705863954577) (lf 123705863954577)) (node (lf 15369543813) (lf 123158187999296) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803303) (lf 882808892064038948) (lf 136905372803303) (lf 136905372803303)) (lf 3309873))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 16643981340) (lf 59926403964965) (lf 59926403964965)) (node (lf 16175079633) (lf 1117024662405972080) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510795824) (lf 134156391448686) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43431850270727) (lf 837761900606865448) (lf 43431850270727) (lf 43431850270727)) (node (lf 16308986035) (lf 900822190659158046) (lf 16308986035) (lf 16308986035)) (node (lf 1007643) (lf 8560145008904202862600) (lf 1007643) (lf 1007643)) (lf 1693419988264484952)) (node (node (lf 5704491029) (lf 1080969471201927232) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956063) (lf 9372080988917983051816) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892515) (lf 104463537258516) (lf 1892515) (lf 1892515)) (lf 3244301)) (node (node (lf 88255274378863047984037892) (lf 131951059927056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035209) (lf 136353669906516) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 12617826342) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440961))) (node (node (node (lf 1140924423) (lf 756683904920084496) (lf 1140924423) (lf 1140924423)) (node (lf 130304007577765) (lf 1144019866924613660) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327403610181) (lf 9372063014101892137072) (lf 64327403610181) (lf 64327403610181)) (lf 1085498367650955440)) (node (node (lf 927828394321764486) (lf 109964250415148) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443023509) (lf 9150512888952648220702) (lf 16443023509) (lf 16443023509)) (node (lf 1810525) (lf 846767998806310924) (lf 1810525) (lf 1810525)) (lf 16980598971)) (node (node (lf 2080595987) (lf 1135030259721961507) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028272) (lf 9371783753541599313964) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 103365502828586) (lf 6778560549) (lf 6778560549)) (lf 3490073)) (node (node (lf 1384489) (lf 9371810759746200797200) (lf 1384489) (lf 1384489)) (node (lf 15906463885) (lf 9298023806540972556346) (lf 15906463885) (lf 15906463885)) (node (lf 15772246187) (lf 882808892869345328) (lf 15772246187) (lf 15772246187)) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 864777994168942620) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465358) (lf 9372080998813587701818) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484269) (lf 936853188714823742) (lf 16980484269) (lf 16980484269))) (node (node (lf 5033517067) (lf 1597468) (lf 5033517067) (lf 5033517067)) (node (lf 62126769446929) (lf 1135043453861691420) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728711) (lf 1099000917376532542) (lf 1728711) (lf 1728711)) (lf 16712114419)) (node (node (lf 97316511015049) (lf 15033172035) (lf 97316511015049) (lf 97316511015049)) (node (lf 138001394393259) (lf 131952670539816) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826975) (lf 10738581518) (lf 1826975) (lf 1826975)) (lf 2089087)) (node (node (lf 88521357615255) (lf 86871082516496) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630403) (lf 105565599039546) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 13959954512) (lf 15638257831) (lf 15638257831)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431499) (lf 11543085084) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101206735) (lf 9371954901322555981888) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 16376103028) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997285959254020) (lf 10603749406) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 132504104607889) (lf 9297933719155262193694) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272277) (lf 8560027915313891016712) (lf 15101272277) (lf 15101272277)) (lf 8523800679)) (node (node (lf 7674566190327676371080) (lf 1080966176089964602) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 139100906021037) (lf 1117002670025932840) (lf 139100906021037) (lf 139100906021037)) (node (lf 942183) (lf 103364831641620) (lf 942183) (lf 942183)) (lf 3260675)) (node (node (lf 123156108132496) (lf 900814493138124816) (lf 123156108132496) (lf 123156108132496)) (node (lf 13490512007) (lf 139650862661696) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 12617809956) (lf 128108608430249) (lf 128108608430249)) (lf 3277107))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 109963645501468) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085524113) (lf 1144050658216755320) (lf 123709085524113) (lf 123709085524113)) (lf 132507192107185)) (node (node (lf 9961593089371192508422) (lf 1008898681950502947) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466517) (lf 9371783745845017919518) (lf 1466517) (lf 1466517)) (node (lf 1810635) (lf 846754804666581004) (lf 1810635) (lf 1810635)) (lf 16712016089)) (node (node (lf 116558232961156) (lf 1144021520621748288) (lf 116558232961156) (lf 116558232961156)) (node (lf 8523341855) (lf 113261241024556) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 765702107344224292) (lf 1990851) (lf 1990851)) (lf 3211535)) (node (node (lf 11342749829) (lf 7084387473004291375120) (lf 11342749829) (lf 11342749829)) (node (lf 8560226109437932765320) (lf 136354475212896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742795) (lf 855787294702420010) (lf 7315742795) (lf 7315742795)) (lf 3547567))) (node (node (node (lf 92918464454791) (lf 9664225296) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304812884109) (lf 131954818023452) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762089264516544363790356) (lf 1004407180440879124) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846332147)) (node (node (lf 26939175854093) (lf 1116987276527599660) (lf 26939175854093) (lf 26939175854093)) (node (lf 170432221560870) (lf 9371900839435329765406) (lf 170432221560870) (lf 170432221560870)) (node (lf 8389369941) (lf 7674638245168773726220) (lf 8389369941) (lf 8389369941)) (lf 16846315707)) (node (node (lf 10671579275) (lf 1135039060579942512) (lf 10671579275) (lf 10671579275)) (node (lf 21475369008) (lf 1117002670294368300) (lf 21475369008) (lf 21475369008)) (node (lf 15638241445) (lf 1044931881311469616) (lf 15638241445) (lf 15638241445)) (lf 3440925)) (node (node (lf 26940786663433) (lf 1135017066924834832) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832771213) (lf 1135017069743407162) (lf 14832771213) (lf 14832771213)) (node (lf 13429788193594314408036) (lf 1098981674983522352) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359063)))) (node (node (node (node (lf 1597579) (lf 3228009) (lf 1597579) (lf 1597579)) (node (lf 11342749833) (lf 1116979577059786780) (lf 11342749833) (lf 11342749833)) (node (lf 8191291231262545068174) (lf 1080973874617516096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584177088541573222) (lf 13154877508) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11476787339) (lf 13423370268) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333661712) (lf 6862945487022662680606) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 2023647) (lf 7231754255613330292744) (lf 2023647) (lf 2023647)) (lf 139104933028053)) (node (node (lf 114910844559503) (lf 16107724912) (lf 114910844559503) (lf 114910844559503)) (node (lf 102816351084699) (lf 7084387486198430908456) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457348696) (lf 846770197963816974) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884494345342271550)) (node (node (lf 105014166282383) (lf 9150296708473952649232) (lf 105014166282383) (lf 105014166282383)) (node (lf 1459221259480481796) (lf 123157785346106) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 15973220462) (lf 16577781927) (lf 16577781927)) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 1053936882281627786) (lf 1144008871808172060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132505178595529) (lf 9372081002112122585152) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 8707908152260916215888) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95117487743109) (lf 109964250300446) (lf 95117487743109) (lf 95117487743109)) (node (lf 1080969475564863632) (lf 13423067166) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711950553) (lf 846773496096096264) (lf 16711950553) (lf 16711950553)) (lf 16712130791)) (node (node (lf 7674638256168252833928) (lf 1144021520219095098) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091053) (lf 9150539916047970631720) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 10738630676) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 319523) (lf 9150359758868735950864) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 16913072252) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 846770199574429734) (lf 128108474212521) (lf 128108474212521)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 97318390292621) (lf 1116994970222805020) (lf 97318390292621) (lf 97318390292621)) (node (lf 696403) (lf 9372062995410194464846) (lf 696403) (lf 696403)) (lf 132507057856721)) (node (node (lf 113809185431687) (lf 1080956277062393896) (lf 113809185431687) (lf 113809185431687)) (node (lf 1548453) (lf 9298023791147809767454) (lf 1548453) (lf 1548453)) (node (lf 1826971) (lf 738678309214519308) (lf 1826971) (lf 1826971)) (lf 8389615723)) (node (node (lf 18790645768) (lf 139651400097918) (lf 18790645768) (lf 18790645768)) (node (lf 140200551866527) (lf 136350985551916) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852597349) (lf 882795697656070180) (lf 7852597349) (lf 7852597349)) (lf 3375377)) (node (node (lf 8412490009117514285188) (lf 9150422809263519252496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 138554572243056) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1062952877561839658) (lf 16040960235) (lf 16040960235)) (lf 3260741))) (node (node (node (lf 756683911430455428) (lf 864770297789153296) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8707709976289488486540) (lf 1008919572671741980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406036) (lf 1728672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007157)) (node (node (lf 44533509398543) (lf 12482797626) (lf 44533509398543) (lf 44533509398543)) (node (lf 2039977) (lf 9298239963929923944478) (lf 2039977) (lf 2039977)) (node (lf 1843421) (lf 1044938477039058956) (lf 1843421) (lf 1843421)) (lf 14020088513050675347548)) (node (node (lf 837756402512576650) (lf 1135043458626453624) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575601) (lf 9150512896649229615148) (lf 12953575601) (lf 12953575601)) (node (lf 16443547845) (lf 855781796473192498) (lf 16443547845) (lf 16443547845)) (lf 3359007)) (node (node (lf 57727649128485) (lf 9150593946049359642640) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906414733) (lf 8855392020763685584954) (lf 15906414733) (lf 15906414733)) (node (lf 16175177963) (lf 8560226095687728234544) (lf 16175177963) (lf 16175177963)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p31364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f6628b8fd89f8f1b747e381909fb7127c2528fd986b239627ebc50508fd3f56430885f1ee53dbe27a8f6e9e0f11947834f879f0e3dba3c4c7d70f113f4e27f84510a511efe42387be9fa313d42598f6f1f9f058c7e6c8071f97211c3b64fc98d7e1aec2ac4fc79cca3dc27e2cf3903213f0e36e8f6a9f831b9c7b54fbf8dde1c3a7dec7cb0fa62184406877f10160644263851e9ed70d347b58f729e6f3cdc42f4fbb8f960dba7cfc50d09ea3e7a7dcc62908393ede28a835d034a13ac3934f8b9f161dfa7dac41b0c5d3ece37986f10ab13dfe23486f10cf93aee2328eba8f0f1e1c7bf83729f63145437a835f0e593ebe070841e9f5b1194281847e9f57119423f447b874611ea7d4c43b07c21012290c4f30a121f2c401885106e6148432487049f4f15c430c4fa5814e061a7d1c46508f53e86406880a9f3f12cc7cecf830a3d3e6e0b681849f3306147cbcf410ed53e560b48f3103210ede73481628113056c1db84a6810f021c00480889f2714043874f4b8b723d2a777c5910ae23bba7c7c6970d4a156234ec6bd0a2a1a5434e86e91f1d3d460a7845f1ea13e4637087029f1f1c947c6c6230c4a15627c4c50d1f113e2e43088029f13147c7c3c80310c21dfc0c84f5b895e117c7ad4f859ca23e0e1b88f8190163dfe40687d29efb200c7bdc86110bd3de607a81829eef1bbc7bac5070c1a1c427b9c50d0d720d3438d4f718a1a1ae41ab871a9edf12cc28f4f6d8e363dae42f88611ed31f2c1b84f67869e143c2798f351eba214c2438855100a147a7a9c5111ea53d9673a87029ec721544294f618a1e0d1c0b981908fe3211c3f84f5f89f2117c25584791d0239427aec50d0dba3cd438d885310aa218a7adc47902c63d663f788550ed53d5e37a86bd1eab14541ad87269ea712fc79f4f5188f21fc4423877703093d3e2c887249e9b1c0c28f8e759cea214a7a5c6bd0a2a16bc2ac86f30c461c927a4c0d102153d1e34a869d0ab13d1640687869e8739dc0c24f4190aa1dd279fc5010a553cf6405880d10913cee1a58e5b1e730dc43bf8f3790c21f2a79ac6dd0e053cce0b48e5b1e630614797c77f1e5b21843b94e9f8a223a7a0e7c037039d3cae28183a308f93ca625a81649e4f0274751479580ea1e5442687408b4316842cf84a69e4b17ac31641eb838e16840f54f238aaa152402e81e89e4321243b7c80d0edd3c7e04e80c69e3b15c42e54f1b8ae6172a78cc111018d3c5e2f2809d04d60902755ceab0f193c5605084ec881b16742f5840d03d93c4e2f2823c9e2317747844f0f8b2e08447644f0d80c2129a292c49109261492785c5910c593c2604982349e0f13f423f4f05813e08fa781c5050e1d1f8640087e09e0320643c54eff876a0f6a77ec25f013a08ea77dc3fd09d93be62ec85fa9def0dfc1604ef5811e02da1d0c38f07413bce3c68eab05353bc604680f7015d3bbe32985cc83d701a40f5481f907e207a776c5df0c313bae0be817b00451d36427874c9dd3141c3874ee78f461cd474e472f8e5e001a772c063047e15240f64ee381ee0a62770c17b06493b7e3ca884d1dbb1ea414c4edb8afa186276cc83f10513b5e76182a09dab0e3c2b583a188e60e82769c4b908fd3b461fd83eb09d91ece42687b28ee3059439fc73f0ee11c5627384088e1b1c3426c87149d9f16442e64ecd8b22172a41ec7df106720cc41e4ecb9d56209a398c5d903821cc2764c06303d13b1e3a68eab909e1eaa416c1e503ce004c2a482428e63023c2fc88250e623aaa39ec73d1059206642687948f3320942fc47358e6a1e622f1c53d0e7a20622f0c5e10bc613b2762c29b1d871e5442687a89d831e5c3d0c84f0f413ade10281c51d82077c29f85411d6d3b06004800b03d2152411f47b78bca08fa39cc7390f6d3afe3cf874a9d7b0e54024858307613aee25d84808f3f21343cf4eb98f2e1ed642787b49d6f07a4206c013047d101e20684d7080d3ad61f284089d6702dc758c82b0ea320043a84eaf8e9e3ab641f87dc9d571e7c11a4ea9838a01242c181de9d4f20a43c7c83f0f1d3a962f780a304813a8e2f5823e9d431e7c42688249d3f13f425b85289d3b070402a81e28ebf1d7c077c8610efd03b6076801301dd3a6e028858903c53a6605184ec9d2f027c2f282429d2b0dd4749c845108e1f3a292c5110a4a1c94273841c9d232a8457485a915cd174e28884bd08ae14a22e8c5d30a7e1742747c51108ca12dc2534cb783f207c465b4e8d8a2212fc2954e8b8a2210dc1f0841e8847144c2114e89813a097c06343c5878a0ef42534e878bd618ba742c5ed047d1be637c86f70ab13a0e73081ab07bb05dc01143d787ba12441eb45e98bd2179c2764e81900a39fe42a87ee9cfb05dc0524e7b830639e63f888470eed39de3ba8e7590aa2012739c51307660f8421a841e88470ecc2114e718dea1ca2737c511089213fc2934e6d8dde1c4a319c5eb048518c631985490c6139ae0b28e698efe21843b44e678e3639963c3880d10d10c8e0b6830886430c8c27583209cc7161c2ee86209cc305640ba81aa9cbf15cc2e44e5d8c06184c2ac4e5b8a1e05a472a4e5982f2069272bc4b50d9539561a581909ca718fc31d8e289ca3142425584f10a3d33b6284842f0966148a28dc4b30a3532d60de81ce993f32d40178029193d32d667680251969) (ReplayFast.packedGroup 6 0x1db65b490870a02149c1b687cf108e1db47ee49bd971226f45b541918a1e064242fc4f9029e3e6a405c47f11da2d4c58486e9101640c41a18509205e3ff2405c85f0a12202a5b8c847108a41a242fcb91205e1dfe284902a88ff23b45a983af161211fc3bf84bf098242245b9477f96a62c241d788ed08fe3fc47ce885f17262e3c149877f11df0d141b6477f9e7e1f2c3e78861108e1dfc3b68e5b157206bc4e18073210623bc0af485f8a1a1b9c1a4905b0a22140429389bd05260db47b687cb0f9e121c430884710be1db438e861d1fe6058c0a48fd716e210f45be49bd8a0214442939063208226f41b680730f9e420c4238b830eda3f5c83dc14902bd418e22b8b74a0b72e24149836d1eda1f3c24388470eda416a7f8cf9d08fe2dac5b482930a22140429383770f9e211c3b690871fbb057c03989b508ae2d927cecb510a1241dc5c9880b852640a47b7447f88fe202c7ce907f097a42127cecb69097a2d92405c4a920fa202c25c8f9d16d911fe7ee8b5120fe140423f8b9517260a4c2d484b506ee1f3c42388450eda1b4433f8ff302c62e1c5c2c1491f5511fe28086e70692401c5c8829306da3db43e78487108e1db47f98163170a052423f4fdd90163fc45b64d498dda1bac2ac48f18876100a477c14920c5202e28484b11fde202c40687d3109223bc83b837705262e4a477cb6b16de16a435986ce91db0c0c7ee8b53097e0ebc2608b7321122d944768b09095212ec26086e90926123c39284f520f60e6c311862502da23bc478848d1a921b5c16982df0cfa3e343038584a0f713d45ac847788be053c7cd8e7908ed352647786e90e1a181c32986571f1a19f416b8b59029e420c6a482031a8923c633f8f471ea223c27eec3031fba1af483d85c1211941ee1818fdd0d7a41ec846c6a10db141ee1818fdd0dd21af428a87250b72194c350870d0e160b4c26a867d11de23b47c64fdd96a60ebc7ee907b16a241dc5b150639fae2e1a7eecb53075e42245b990630a02145c7ee508b8eda211c3e78370a1132d9483b8b7aa10f05240a78fd716cd41fe83f8b8e9f3b142427a8f9d172a2e1c7f7814f0faf203c7cd877d8fae1df2842cb7b200e2dda841c4f9029e057c7cb8f9aa0ff401c5c54ff1a0fe13d42848fef200e201442a87751f3605240a78ff1170d418e2809062a10314047f4507d96ca41f483fd077172941f62588f9d16f541ee5ad90798a023fe283bc6e706923e742438f6ca00f14343739006a0eb2184286885f0e353cfe2888f3e9f3b13d428483491f3941ce79e86cea0e31da4837c86110be41b6373850d06a61ae438d506b89ea1b9c0b683551f133e242438e669fd314440d78fe89f5f145c1d984411f5d41a635a86cea0cf0304011504588be11da1d7d045075d419681d8376a0c71444295852708b606d2830c50120851e1e2878786a0bf3d043e6505d8b52382a82dcff302c62e040a4905989763f5a1d7c3af20af141c821505585260dd21d7c3af16b51cee00388010e750ebe1d78b5ea0a713d40b48f878a1e3e1a751c1c91d4541460be83e509d90ebe5a983af0a1e3fbc40188610efe396a827c07302c9413637783351ee9412e0a48184a093143c1ab8190a08f0a546bd4fb987663ee21d7d045075d1fce40687f28ec71f5c3b150458a02410c18147e590c21f92821c6ef066a1a84387504185260a444de503f8072031a3dbc1c90f6d3d2e36c8f7f1e950ebe19a83aea07b133c2628184a077058c81ccfcb0f9d3f5e2328fd688f7119423d4f2b88ca3caa81bc7d506ed40d61a68370a06720e441b4f9f8a0e183438545af8d7e16bc36c43af9f3e0ebc55747bb8b521b3a1d7cb5b0dde0d7c0bc83250f761bbc8188b5e80970ebc02547bb858a14247f78807108e1db4405880d1092200c43087bb161212c435a90270d9d40c628a86bd0e4d3b4e23285050d563b4a7cfcb631f3e2d4a7ebc69f1fad40be1498b5c9f3f2d6c1a68f9ea05b12bc7f94ffd9ffa3dba815cfef2053202c40687d306ed409e17b81fb02c9409637086b3203d408e0a781849f8b143c7e248538d96210e4218852a0433d8c3e6501f86aa399e2868e66a02b12d480a501d896a13ec22f814f0d1211e480dcf5d0d953db62868f6ca017117c0a7900aa03305540a98022a02f0f842764feb8a1213cc36e8fea8d9313dc364501582c63c84365484390aa210a809c77b101a216a364c6dd0d66117c25686890d91404627c814f1eb5399e73381909feb14547fa500f89b2136c192500d88be402e344847888ff1194355847ea01313ec25a86891ea1401e35983491ed91e1e3c38190a00b106c07650039e6e0dca3f7c5111fd11b2623c87ef0fe62154406884310c6216c36487190c721bfa7aece7f10853d363598f5c8f7b142425884f31e990c2617a83090f7a1f1642a87c4a00321843dd4fff9ef621023fbc8610fee122a7b0c6c10d86156279cc34b1e723d827fecf8106e93fee2678f709ff3144422a84bd0a4d1f563eb87d48fcf20e43f34ff78c1a114c2044ff58dd21c9a781c6ab1e053fce0a781629f8f143c1ab8fc69fe311943558fd69fdf12c427a851e9fdb142435a86e706a63fae38d8f7d0a3d3fa622d852c9fcf0d141b84fe58a2e0d7c72c4fe388d213b27f0c5970b993f7e27f8fdd889e149a7dfc3311f7d3cb60c28f2d10bd)) (q (ReplayFast.packedGroup 6 0x5cc873511783be00240f44b81895e12cc5c0511585f62c2228dc0730a3537f63f187929a8f37f42398d468d9b1ad4366504982d24122875c61d0dba3dec875871d01920d0c0d4511382d2064237fc8510dfd44463708764a21f1e24425510d9f42147a885c099018d442637a872ca20f0ecc20e510582d206122fec6070bf91aee35d867ca20718342298670a20313a420450ff8afe0ec2847d08f08f143f61d8857b081143ee03181eca1f31bbc19a87128f331ff43cc45d78bae1d9287bc6e921eb1af439250f38a2e128424b872d033613b2878c7e7101143be1a890ed82e60642875cf7b0fca1b7430e871909121062874c5910c5d406e80d8478a1cf0d540c850e5894a06927decfbd08f1438e273840aa1c3029c20550b5a16a40b286fc0590101437636e90d18d66434286dc35f21b31bd439350d78fce1e1286acd4909d9434e36e8718a1a3187438c50cf807e00e420350cd89ce102420180450761432e02080c6a19339741f18402a18f132c38c50c5899e1c6a861c3a907a943060778f7b1ff73fec8244861896e218285fc5d50aba42f62d685f91026207285dc6dd21731acc38c4f719ee23ffc8154f2182ca3c8483450b782f206aa85ac73f10d542ce04f8ea2a1630594790902aa15f1cbc3c550ad9ec21c92855c5f10c9d42a6359871a970b19fc5c250a78766107a852cd490e1d428e3598feaa1431fe440e509f8af2186284ec3e309d9426e2f8866aa127424c3f65099897e149a73dc4fb029e39ec41b509782d2063a84ac4f50a3e05a4401909381de063a848cf7d0a3d423e73f88050a3d42360ac8022a1131acc843c6dd0e3542163558482a107029c06481369ebb3d7423a507f8c3641f61f0841ca0c71a2427b8f5a9d5732d475582a29d0314747408478828f05640a345e98bd218ba82dc6e90e51410639d87faa04b13ec7c84fef860a0d027f6c4b5029e20dc7decf5902c11d9e39787669f7317ac1204f958d1240aa7a8c6e90e493c4e27a902e9e130f8420f4ee58f221d4405c405f80b2017c20f4e9b82923eb2741c05f094d32de33f81490901218627e852690ab14247de484f8a1e3e52426c4f91ea1211e28b8e82908b05cc812483f89623fb2398c2510e6120e621f8fb8839f15bc0e7483589f63cd2417c5091fdd022628b8088905b071c7894827839220b2411c1c91dc9205e0e48f12902b06fc784440d83921032406c1f7196d148e0fd8e9a8327143c0c9450b8a12148a165c1c30595078e0df81e2846b070411a4231838208c2119c1c104650e7e1c7839e873b0e3c1ce41d3837a074a20ac50b082911e622f847888eb117c23a471b8a1a1c6a0c7c50f031d065628781948e3b143438e47198a1a1c62390c50d0e41106628584188827142c20944178a16105a0e8c1bd03a107360de81cc8ef720343bd4733907e1cca3a2c83f0e891fe642787f88fb7213c3ed478d909e1e32409c84f104d1d8641c87608917211c2454811908e211239bc8550e6d051642a81448ecb21843b247c390c21f0a3e4c7c9106920063e488228fd71f243f547e38f921f8a3f4c8010fd11d6e400875a8e8f20043a347fd909a1ff2397c84d0e5d1ffe426882e8eab21343aa453d902a14f23fec8110a791fee40b853c8ff3204c29e44d18ffe13423b2c7fb09a11cde3fe84d089171fe424541458eca0512003c737000d1cce3998006a03f1b9c0b9901ea05f12cc28ec5090a3911ee25c850308f51c7e286871ea0571ad472b4e558a1e39527a7c5151e9d3f4e2888fd28fdf06cc3f74ed5806a3b52788c1c11e213c160e48f049d93071c7644f2783923c9a74bc1c91d2d402e2ce8e869d0b07247424e718a2a39c2319c1c90c650ec61ca83b08cfb11a433e414788d6051a0efc1c503bd07b60e381ec8477072411d452d8a2214b2295c5110a55149e288852683d3071c0f441e7838e079a0f2c1c703c9120e232848288fb119423e448188ca120220fc513083d14be288852e84870724121423d839208f2120c1c9048108fe0e4823e8843144c210441d8a261072212c51308491cb628a872c8e4b145439247298a2a1ca2168c1cb05a106a628b81a88347145c0d14e598a2e39620d2c5170349069e28b81a68e4f1454393472b8a2a1caa294c4bd0a513ff637490309eff1b047bf4f1783923c5a787c1c71e1d3a960e48ea49d6f096c75b4e6f897a39ba730c5171cc106ae28b81aa9fe30ed42534fdf876611041ed451b896614240b28fcd0a353f761f084088ee31dc44074fd78b821b627e8cfff0d953e7601c807e88ff13cc36e86b308fd3d3e3618f4e8bfb17f47b04f6f8b26173a294c51109fe11242944ed98a123f425c9c5f90fbb3b643ee4b8f89f63e6a5c4c1691f8d2e0e3f9885a96fb14447ef4b6b8aee17324dec5091edd23b625a8689106e3d74366484381b203740114837896a13ec805451f8a12147a23fc4b108fd202e35a86ca8fa31b843de477590861c0a3b6cf9902bd19360b28f210d9d11fe4298702875f202c18183af097e13045b943af91da11fc374830320621af428a87250c360d0c4058b53075e2c244de829306da1f4441c88370eda140429384270d421b6438585a50be219323b6cb0916a60c0c23f86e920620d0c1d788ed101626f414985150eda0db43e688550eea217c5c0869f0a0a3f5c5b4c2e10e1d) (ReplayFast.packedGroup 6 0x487491485df23cd24ee162833b064236fc480833b0dd23ba4162833b06423ff437487291fea1b0c91482fb2446177c6df92110d523d84467893b1eea486c49b4dbf8dd21ca491485df2422487419d8ff5060a48bc910921323de36fa917c3050dd21ca491485df24220cec781921d058a3fd436186a90afa0bc417d922b03d236fc120922d8016006c0ab522b801200540ab52298dd20cec2838710a43716a46e84dbfa43636fa913c6c303cd48461799210a44b07d40fc8daaa447194c78e5213839217ac9098240a3cf479c9005221802e00647b0521f8afa077a90ec33b0dd246e290dc3071b914866173870ca42f24c490ad0ef1181484e00f8f609d0312ac740521186763862907c4370a4d4836683824d1bc5482e8af85caa41309646d34fb9813a3ee2903ca5f015a277a902ce77030d36a60e281c91b51480e1838d72a303460436752018bd608f26d0c1fb1b4143ee25885a920e6147a0c5c59d21f506060c084c7031547fe258851ea3fb05248eb51fb8e521cac3618fb2a3f30d7442150a1a14216b28fbc3791b1d47d62a685530c5d47ce2a0862ea3e319fc79e51ef83da1b0c2ce872ca3db1ad4258835722eb45d48a3d1470a3d47ae1a19052a3c320447e591e09e5712e423d8f2b202b19fc0a49014a3d306fc0e182f6a3cf0c84192817d047d479625a8162a3c712dc27e852aa3c312d48f0902a8997132c20951e1970a058a80ac6b52029477e1c3852aa3bb140c24151db89b2136c1934fff8d963ffc38c51d98c2209fa8ebc4b91e5547561c08d7aa3a70104022847c908746f442183dda37a06a40d3815b07b947467b0872a80f701ec03b8022a39f026407551cd887e18a433751cb8966147a7aac6f51ea947262d688010f25471e0d68359071947162738402a3870d640bc8324a38305e40d35139a272064279ed02b1e7a26f21ddc3bb01be107a8c6c07d231946fe35c8feaa37b05d40ac81a4a11f13c48474dfd9bfa0e7a0a3c175028d46ee1ac81a6a373141c30b8710a36f185c20551b58b5a01d48d9c74710413f6e37a8fdb0e4d46c640289bca35f05d427651ad8cfe40528d5c60f0e2142360ad908ca33713fc8cd51a9829e12bc8d3c169076d4696872852b1f6f124c24a8fb6a1cb136c26c835d21ca468e1ae8726a343124c393516d89fe45b28cfc6b511d9467625e84570a5d466e228852ca3331b843825197897a115429751958d6640728c9c06d07a946463c7874ea31f18a40754e9784f23a5c141518d8b8a11641eb518b8c1e0a0a8c2d185231a462c6ea518d848e094c679518b849a33d28c2cdab230a369a8c4c24704aa377a8c3c24f1be946161248ceaa307183c13d43b7876e06422cac5950b26129a630c4b318c1457e2b9915ea2df1ae4831d0630a393f46359916e9e6b2e0c79a471b8dba3f4438d51819e7a14728bfc3251d0a0c828bec00b047d45ee0498230a2f3110c296517784d61eda894c09d225145d626384c51ccd45ce0688d2ca2e30a94141516f895a1a2427b901aa2db113c296516b897a14aa8b4d02b22cf3ffc83647a18f421eaa8b2c16d09f6061a8b1c42f205d441627a9104a2c30d2c42a83708edf1dbc5ac45fd8e4e1ca436085fd1f1a4546354870ca19b1cf42fc50758bb215942fc8ea104692e363cf8234938341e4280844f0c1a43347ba476f96a62e340d881b3146e1dbc83a9151138145767e5902ca2a341e40d88f99156527065a989c105fa2d7a4e0c14f138141d67378b74a0c741d440147c78ef61f1a5c6cb8d146e418c8a851578a0e1834201506396a6053c27c838720c545463b78b5ca0c73d6c33f8fbd8c1a1c325c6ca37171a2d4a7bcc6890d953cb626085c107a52e3617e8b8d16bd05ae0b5873a971b053c8318ed917191dbe3b78b589cd339a48774ab1a04a3d8c3c0476f96a628dc558876e9cf705a4257814f09f23ef423c87ed0fea03bc3be8f79031d2ade3b2877295632adc0d88e7b2126053c28084f922a23cb45585151a2ba3efa73dc4af029e140427c81b11f322ae489a8ab50d6a39ec80d816d0cfe3efc5584f9982d239ee0a784f916f33e648164ab7829e06c40d98b791383270473d8ab6a12740b47f6ce6920912ade8318ab69cf72d840b48e7b106e3fb407a90929383418c4e04b79836245445bc8e6f15652de60b48fc71cde2de28a8c14f09f206c48ab82fd156a45445b65157a2ae39bc5bb51579eae39bc5bd476f8ede2d625c0c043018d1dbe8ab8b810ede28da411c09f00451eee04f88228edf2d4c8aa8b8b205a1dbc42486b505f61eea8afc5710e19457633f8f5a9e5b05b4796906ca2b7053c83151598ffa1f628abc2fd16a545560a78ed89db7179476d4f43829e13e40b48f431379454e73b89bca2a30d44427514f89ae149a8a6c67f229720448155149813a08fa8a3d0c11005451621c84209f3b01747ce5143873213b28a0cf951e7a394289fc4750736101289ec4f10a3944ee314841ca2733e2c72851378cfe3efa89ac3811ff944ce2c88fb2a2630d440b9880301de06423ddc7bb161144be2f780a3047d44b63e087bf1e8a3fee4328ffaa2571acc36551298a8208fa2dfc5b70b7e1562893c5df0ab11fee3fd87e1073d449637a8324a23f01cc88f884922471dbc0b251219d5e0e7a88fc5a90da14476068818ea2370b140f082f6a233))) (q (q (ReplayFast.packedGroup 6 0x17941205333838a072413c510fa056443c877533186b64c2c295532f80e64cb62d48f20a2e307548b8500d895a4032995c5e5048510560688414a5970d5c965532980b201fa993c5410aa21aba992c58104da4ada37fc6e10a1e1bfa991c48f09d94c8628a8ea5013a13b43798240a223124c396450f8a1e444298fc06d02794c7611b8326a63717c413f5319a296215a29ec2f505f20b2c2c7853c9ff71e0c7fd41cf8c52073a734ce6925f947361c08d8ea15b1ba438843e78d66407a0e7c1cf239a139c1f385bb21594c5e1ad8e70a62b316488c8bf6a62739d47c85311848e3592987c3b50b4518063008558a61b03840d3530b8926436274cc5150dea3a64193530982c63f348e549ab8b5226aa56bc34d068a2b5a854c0090016039a7b4c34f1ed203bc7bd90a88f0f05cc1a38786a1530d3c85484cf03214c1e1a4900325f14c1625a86ce8c9b12d432653038b6616f47d95301872e119c2534def817602fc01146d1895a1b426a2cdef1bee11cc6a24f5d80b200e404148a39146229c011453d8e7214f2368cf5d0da144460b99110a14f1104853525184b24942922c1f92489451e27a9146a5ff1ad487d52fd896a413a858c4b521613c8625a8f208d9b12d43664c898262322297dc24924793a062788e80a4af07f492b4fdb86be3f6a8c3c247230d318625a8c6088c712d4834414588c6051291bc6dd1ee5488e2c89222a41f13fc90743e987d248da41cc09f0475073e28a8838837b06f40e7482d84c220b277ec1c91df919e633c85510a9618bc33d872c8d93143436452d5896e4b528d2c1b1234942662809098a5f31b9c1a490a8a5ef1bbc19a8f029eff0b3c7bf5135a26a3d4a265c61d09961c727c4c6dd069e3e2297ac6c30d823ecc7c68728a5e705e428b86ef0a0e13b2978c17903454bbe350870ca5db12dc27e8fa2a5d70e541cb854d0a8a12f422b83d307aa01f42e552e9897e390627f852a9c7f38fc6ff863d1c814b9e31684249b5b086c0ef4da589d61c4265dc91f0c3a24a2406ccaf1b5a20346d281fd1975484e9098ddaa5cb114c8ab431b863613b2971d22904f54b8637784eca5bf10e48abc3950732455a96ec44725b70e641cb913a9b8b183c19f870c9b5b32bc6618dad03e63712796c395072e3cb296cc21d25714b5e0b6884ca5ab13f423e484d895e2132969c5910bce1562383c28f0c9d1c0638084c50e0d193e2fa864ea5a326f47be906ca59f1e24435871ca2cf12d48b39068a59b0ec420152cb86a2278a964c925124e156288bc597040a15dc88b52bf847608f400592bea58f072c0e48328a2ef02748bb52c58cfa1562761c0551d85148e0df8522a587017403f52c186d60c0a42ac85506e9487e021921ea57f15040ef52bd8956451a95dc09d04754ae62bb92b78086077a95ac59703cd4ace33982caa563320c1b585110a2e06e2957c57704464ab601e81dea53f085c94a52898e8e1e42924c75501ad325e173870e991709249244c89845219941614c77879e020a398d28903a5134e2b3873088e3176411a43678a2e145464a833906660d9c19f824505be0b8416982e3253e134c2478fab0a2a145c6448c9718ee322c2b680330ce605040e9878b0f660b2c2388fc115963cec52944718a2a144428b8bad176a2ebc5db8abd09ee11c48a352ab8c3a2f22954c59d03cd4a9e30e8a46a54b0b5419252a180c6079294fd29f0a2a145c9508bb6a54717542fc52a186ae0d3455e529f8a2a145c94f8ba7069e2aea94fc5150a2e0d1c1a48acaa53b1044731529b80ba07a294cc05d03c94a5e3d0829ea52b0174949c59703d12c4630e8b109ccb3994390525b8f1e496a948c81924e14a3e07981b6a51b3c04938528ba01608b2944d191015d4a1e028926ca50b083c941c05d250316740f4527f812608d293ec6a10e2549ee28985150c6149e62ee8234a4ef190493ac5870b5949ce083829ca4e30154936526f80aa078a936c58b03c549ae28985150ca618c2934c5dd248d499e3028558a4cb01542c481e2a4c7027c319513d895644f2930c7450f59497e400879ca48f024c9238298a4bb1674764525b805e073292cc031073e3abc0585257848e49560148cb480d301a4031841ea4a717941308f04a4a315a4925924f9d4e17e2926c587249949260479248a49b158c8e4924a9f6b177c2ce86551f69492e0178cb4a493177414e92478f4208d2922c0550b123b0e14e8ec303c5490e29885350bf1490603a923f8fc61d2291ec08f0469486e02d921aa47712ec282869f1f45189e31383b9083948e61d58402a46f038c73e50d58a0e435291ac3c90aea00fc1d852338ae215e436c50f180c647ba209c4290c3a48cc38c8487091214748788412a467219c43487e71f42104c242851ca46313d47c1851ea45f33d46d582591be948a611e8243013a0a0a7ffc6b31ffd24ee283893aa44f258c80888aaa43b40cc404493b8dd20cec38782d912760cec70a4f758dd23dd265cc00f003a031a658ca770b5228aa657ccb103fe07e41018cae996332c410081f51971368690e8df899633684658521d9b6e094c683521b80760212906d20d1b6d484e6d8824d19f948460998d8ea4130b6470a51e7a3ce4824679824f19d548261289208a3cf34046da824d1bbd36fe2be870c92773fd417d922712760cec3748729058a) (ReplayFast.packedGroup 6 0x43bc7c5913ea81713d441f540989ea147aa02c6890f794fce34e93bea23f13cc8174193a7e6200c0c950e7900a3d8c7bbc4f327b52b5e1a58ad69ebb0cc47bb45ef821a3d72051c5ef0145435e25a911e9f1313cc7c44bc78cde0fc433444c780da171c1ec44c380e62c82242c17301de439a20ac0d1178d064e068842b280a142c26384c3090a064c86b8414a7ff43049ff54078c22102aa02c42b205e4fcc40154038b6a0ed41e954018c1219c2290cf7b0a4133ae12b8ceaa7ff200c8174d238dba1c1266cccd90202348a9ced39d0d19132e38f848909954ff67d09384a2c312cc8b053f98ed23f2c077880727f14fee217851aa7f3472c2638190a2eb12cc1ab86b922e94fde35c8e66a7eb12ec7d653a389664e8a2bfc57f08054fce077819581a206529f8c4b327093e067c0850aa7df0f9405253ed852e2e828a1c4672285405e3149016a7d710bc285533da67a200a9f4c78f24954f9e4f2842f183d4f96306844b08054f8e21d93e187c210829efc6e109e64e149eece750e094f6e37093d98bea1c129ebc44b0cd545162e283d2a02f0f848a245138a26405a1d6c3ad08f94f5604385d110194f4e8eb847b235b05248d653cd9ce6172298fc5ad073e44ee3ed881ca157186c85545e38d02178a864c3e1086a441a7f1c5590df23f8a21cc3e1087244ea7fbc5071fed420e2ca85ca9f4b16a483448558c3a2992292d19b0a491a660a784788b7f029c0c04525a79a21542df8ba9089a149403e88551f4a1a644de8bae9f4b21545d64699829e13e40b48803100a03bc7a0818f2106060a2dfc8551f4a4c7c5d445b78a0e113403e847b07461a641eb85b7219216fa97ad2f50e4d4f461d68482a79f093c6b753cd90aa290a6b5cd6503e235aa9e1cf6d27860dc29e5c7c90f39443688687d2876f053c1db53c99e7229029e3c34b03294f167288a48a097412c7d553c38f9a3d0481e5311a62235ca42acfa510aa4f0619a8d8e90ab3e9442a85010ba64eea9a2c6ab1e0d311633f8f0690ab4d1442a8305149605a4622537b8c2e1c4a9a2c855268a3ce49bd8fc4a77b07dc943537b82d2296a52cc1cb03920c8242ac85514b23e949bd882f1ca24c7c524537b860a4dec4034c459caa4dec3c14a599e723e94622882f1ca2296498fc6ab08f531162588fa5100e3f2c0b181491da629048aa8b9c90ab2eec62284b5263e3e949dd885502d220bc76c8803100e05240778fcb031e0594064806d17721aac282848321f20fc41ff813690ab29cc53b86ab0a0a43e430b8a39051a0d2c42a53bb9e722e62622cc4517764c7e72888071f9640b45224c459f4a4c7c9dd8c44a63f2ee425a8fa5263e109c285880301de4bdc72d93b8a63f12d429282b5277a20bc401880701de3f2c98f53bf8dd23e7a98fc169263d4ef67d285050d56183487c93b8a7774bdc79c8bf2a7733ce452b53b78c220abc14153b18e4a3dfc7c6538f8082055a7d2d38f176a4ec40b49009271e2eb48f18fa4a76b475c174847a9f4b4e3c7d28bae9e1310ec7844fa5a71e4ec40b484f5137a20147a08fa5100603bc0c780c9100e3f2c25a816500da04dc2268ba8a76701b40b253b1a71e290a9d7c3511f0d4eb68a99164a757152430c53a98aaa18629d3ce6b031d4e9634487d09e1b01947864f8789e63e1a287c50f07be10229d1c4f326114e86229813ea0bf0dcc82f8186a1fb43f4202535fa6be274a9c7cf3b271d4e7e2288e9ea73b1ff441d4bc9979203444e9538f8f82294275cc4f70d123e42405c453080d1f0679d938f1e7212c49c2880f0faa201c4088803200203bc35a834b0f82202c72a82f90d9e0dd40ca868102de01542c481f905963ae40f1538fa71e292a98fc18f02ca032498f539b8d5a0eac24153998ac6074a9cbc2e11b1d3de62568f78a72b0a5c1b953938666363a9c8c0ad030d4e3e79d852914894e361468376a717465c522538980fa04fa292c6c70605110e29286290886135c26c841d09421c9289fc4b12709403627b900c8fe71fcc1ef913ea70f030c2034f4589ee3e42424c3ab25d91f0635a82f50f823e847a293869017202c420884901de3e849c3ce55098e147a9c2c4f30a3d4e0e81b884aa70340cc42c537f9af632b40fe8d64852328941488986a6fb0a4c1bb452f88b614ba9bdc6b506964d429bcc62917914dde2589160a6eb0754141537385222c529b8c28706dd4dbe37486a986c21c9a34dc6a90d3615629b6c7350e9d4dae25e843d0a4d4da62d486cc9d2b3a543655367852e0dda9b2c34f21113c1e25b8f06a6c70a2c5b153618e9a1d0a9afc29717bd4d769a891798f9e0dd2862c4b50d660d3c86245258c52110c8bc85250a4d4d6e2e2866aa6b3091c6db535190223f2c3df84632056479479482f505f219cc0a09350a6af148c0288794a6ab2f541468b5aa6a72f541498b14a6a30b2c75c8522a69f0a1c1bb534d8d121c0a9a5c34f17b51ed63cb87b505954d261b483268e5b1b0c3965347845e09e29a2cbaf068e2e7a2d0c5a103d14d0e2a2854d0b951b162a685570d8a4c029a0c5450a9a1722973c54d072e154c1cc92e6a03712b480d533f84364c9299ecf7b0e3d4cee24584d0a4173d3c90550c58d9621040778f7b218a0642326c0730c994ce61e785d0861f07040e1830ea66f07940f380670b41028e0518242a66b)) (q (ReplayFast.packedGroup 6 0x100a73bc5f121c11f9673b8180832b10b40ca44cb9ef61f9430e842d099506561a7841703291a2e78092548d071a2c34190a0a9a3053c36454cf89f2408aa66c86125da15d41e0844f0b9946be0b491051e5e0642235c46b235d532e7cb8160a9930d4c5a84ee98dd63ba2a63c85f291f3e5c81654018056523a863c6ab218d16ee2dd9400a98b0064010815d2601530e2268408a2671af4a2e91330e4d530628a92a9266e138c87a54bf856e0e32a5ec4b3209d4c7616c931ca977079c95486c31ea1468e0d481a7094a13ac8d154b983ce4a840f2854d00120f720bfc01f004205fc8a154b7870224ea9d3c07302e64e9aa5ac44f10c152ce38882e30e1552c63c781bca95f15c43298618a4bf162492f54ad8b0e16b440d94ab9032148a92fc5ad24be3a723e4c63b0b16104406b86210f921d72a53cd8f05be529a20ac415158d529ea538d64a85300aca1454a980b601fa040c0810026031aa46c58900aa52327f0c2111fc14ace0a092b29e33026478c54a7849e35ca9e7d3cf1b1136b62c4948c9afb00f46d64d6f9ae609346b24d579ade09346ad4ce1860e35f266fcd5719c2091c66f4d5784a609246ab514f8d6a4d423f3c7d51fcd1e1627a816d015a481481744178f1221ac3c287e701a2187420b443d897a10f48a79106a94b018c07554a3869646a21a3c4f9029e0d1c427453ba11a129a0a2c38f0ad60e7c3ec87df10661a3429d8673028a1cbaa33d46722793d2e35e8f4a8e371a24359871aa8c7141ca315045829e4112a50c1b90a494cf699e89bca93f1af486c549d83663a32a4dc14929311a6627c869882bf40e40af54998d4e4fd20c1c4f9029e060aa4bc1b11e7d525635e90da956f143427c845f02da217c3738ab6a927141427654638c2e518a8bccfcb22f146de28391b6a923106c31850838aee420aa47c561073d50fe0bc86f506be0c9a24ec58b0bba50fa24bc8190f3e3a7429a8814877f127424884a3092e165411483bf0b9952360f1925f0b55522e359871e993f00ac64f472d83ce4aa439654898c1e518aa43c35f1ff93d3627b86891e9952168c2827916a5520e19d86ab10c24bb41f8870c803b3e0c4de4017802e007407554818bb2023c05b947f9d7e08d2a3ec1cb03920caaa3dc29713a14eae1a583451575356675780b699c7338c6ac473184b215a43984d6d8a7e4eaa671cd6d049a338a84fd327213d51e65cb835115792d6e7158b5a8c9b16a4326518989fe149a8c3c6a71e0d394e17492ec9c5f140437783350e1d38ae7378b548b27164c2ca83c5076212ec2e84e259c4a394c71086391c4538967128e2b0c8a38ba6dac1270222068a6d3cda72312461c6ea4da79b5636d41258da697071a248128b83201951de7e38bd89cd701cc2578e6b21d9482e374920aa63b494c386515186b624ea35dc0231dd64c72303c60722a11a5e2ac85cb0df21a5c16786ba807700ec1128117265151d62b48259249546ee0d891baa8e712cc7f553d989f64f629fed3fd10b54d1e0b691650616029c9a343238dc20c8aa38c60f25dd428e25890a2a8df44341b9546d86920dc2a35c6b9069a4f0aa34c4f3096644347f35467a83a200a97cc4b121224be279bcf3720d951963598f6c9f0338cc6db824f1bc527062598f8106e115fe227860d0a021c4438689c109ce15faa31c6ef066e1c42a30c6090ab11fee1c787faa8bf0a6c3d6873524e13b9e7738814a8bb1af4395545b87fe120a93fc5971d910e862b583a0907b15d41d846938bb249fa1d0c473074220f4349545988e60e8441e868ea8af18ec2088432860f360c1838d6ea8ab1844203545383d607a403384a69d4f3a9c0e9528d879250ea0e8d28d03a151462c581f11d85513e009800b0105513613392aea897356c6ba81f11ad15126009800b00fd511e31e92a2a88b18ec951544387a2021a1e5c6d7079617422b6c56d00660742a20c79d0f4e50fe0f18005046950f61a7884ea33b06bc8ce543b8aea173aa1cc457286f12f4293543586ba24ea901c059239d05d60ba81a29b03364c9018d809df3093c77c5433802a006c075532ba6560a0a8c0c4b12301174e0d785d2a8630d7c0bc90d91ce2129485981aaa85f48fc1cf4e439cee2e3a702ce431c1618fc7024e438c861904721542d809e009407a8074a85715742c486450b5950a62b08523284f0e7ca12c7db0f2d508e112807ea843027c1214d5f801603aa675cd5f19d547be0bc86f51f6242cc19350f1a3de43c40ad81aa876f2d6c5af83b7155d507e2f682408a1712c4285541d8fca3dec20b541b8d124312622c4fb1e823d8c5c78c451f2150663b98851171e4094622c1491889505e00981e8a45f07fc9254d63811a02ca6afcd5f245e094c6804d5f84b2095467a4ceb9b6a33ac9174d319ac634c42398d5e9f271ba47c954158d720be2a09c5ed04794bbe19f92eea18f1414374870a88330dac29244178832105c24490c6a823200c7bd92f9100e1acc1a69350a81f1bd43924319863218caa06c0f327ce3072985c34d200648da8b1c2972052458a88ac5e51e090ede51b91ed16c605a4258911516c20cec49d86e906863c0c1db8b58a22b47b45b18f8b16a20d6c9858a37227e201473f883716b2201c7e5881108c63e2c5a8832d23da2d8c1ad8803200212c435a91e1201e0b1481391149f17) (q (ReplayFast.packedGroup 6 0x4b22477c68912c11e1627d839507323d047b181871cee1c12121c8ef1232225c12192e50f0925960d691f707191e163c289bc91f705240a791d712cd1e1640284f51e8205b41ca839908a6061c053880b080a17c4281848f9ec63d040b68185029e46644b3424390f2225c13b890b12fe123c27a84b1085614744038fcb100a39fc7a0880301de0e541cc87852a06090c47d8965106e459447980a7280d23ee4e088fb12d243846e242438a0e090a4e0d435205a2302121c4f50f0a12c428e88051cfe3d041828553003e259441b916511e6029c12182ad06724762247c4f5096210ac28e88051e82200c0778305072a1e14a81848f13822592247c505091d259617d851b11c9123e4b2848f1d2a50d447d86ab1b893a56a6f88ca9a2b13d4258851d100a3d041ca89c18fa22e3c33f814923b925fea05889691eb47dc0d448ef84ee234ea8488a98366466a442c95b0b52234a3f3c68912b91f5e65d8d1487ab10ac214888684ef1f5c484890304ee0f543f388851e56229a442c46d11510f561ea88ef072a531c442896108aa467479d88c091df12f425c88a907aa531c4b048a98022008400f80190fce53cc4514455872a00441cb8019097a451422a951087ab0e540088397003222a425e914508aa0f5403f8f39111e06bc29742778fae240c48582770fce22ac2148345138109de0bf890904ee4bac48c4885a9d23f9c0a487cf229a120213bc7d71212240c0bf890b11de25fc13b8e6f110909de8a984f902da12b41ca839904ee25ac14b86b5068a3a5482f8689014e02b44b991b711e909de13b8f90a2a722a44368277115525fe477897f114e543c454497f91de2424481817f121625fc4e5896312c209de14b842d097a0e540088399072e007c27f8449080a0f4c1ea8403018e4d0c11482771be125fe477890912fe543c4b9896d92da47f49894f919cde25aa4bfc90909722592477c7d7121223bc4bf84f5105e20147a08f9b0292475c488497f8962229c455886d09724fac4028f6312ca22bc2798f9112db19fc23d4965872a547a477c7d71206242c27887e7115621b42148297205e203c3ea88ee8fcf1f9c41748ada2a6217a3ebc90902fe1f5c4b284af260222b23ebc3950fae25b496a92ed029219fca8a897f115a4c4e27d8b8f0efa21747c847d789720e5498981490fae547e28286ab1f451f5e259897f09e64e143eb88aca62712e41ca847d090222b427785050cfe26f4989897eaa3b1a24488551b85c2120aa8cc33f1c55543e1ca8e539ca64b5279fd50f1e7d545e0d7919aaa2b0e5435592ecaa27378c6fc824b1c65515622980c328a9544603f83d4a74f12d49d3550f892647d47a84b83829e2e0aa86c1af273d542e96a82ef25d945161ca8397097a11548a25509872a00441cc801f09fe2df4737844f096e43f42018611018d4816056920482ff05fca83c2fd12055416353847aaa0705cc88e54e5872a05240a794e512d153d6214889f29da22aa7a2d4f5115213ec27c8f44a9eb13cca7a5501a91e2e3aa7fc6e109f645945c78705005a023ca7ec0b329f73afc23854f98dce1b844c054f789fe102aa7ac4f509e23aeaa79ce510fcf1f9c40753cf88aa3cb20bfc17f279d53c625f8b7ca9db116479653cf912e4f3ca6394f10dce53b483b8f44a9e30e544b4923b13013d161ca8f44a8db217c7a087cd28d953be3e68370a79f4f3c37094ed1f8651a44ba54eda9d63dac4b453cfa98e225a980c85f029e38e63bb8fcb02c5365630e8d3a82ff0dac1828d951e72223c0bf88c91c7220144de88c529d6531c4604e39872a3d047b1885f171e409471c88c082ff223c28a839500220084374923b02fe23040ab8501029e06e469f4f4592e648ec4b04ebb872a0044010801f0032228c91d88ae9c73052433f8eba9b2b4c04a6383451b2a3e144544d95a6021af49e794ed1b2a531c4574d958d7a4f3c9808395068a12bc7f387cd0f9e3d8c7e58f4502c611cc6ca819d1c712e363478b8d107553b67fe819d1ea54c0648886bd09761454980839509761af43538fa309020b8426c8d8f033a1c9aa75c3950d4e4bb2a74c4b520763f9aa73c6ef2285539625d86a70901538e2279156a287145c0bc9142a9c34694a6fc6e902fd537619c9170a79f144425f93009ab74f3c6ad531d835a4c7262dca091602034462d4da589b63692a6dc6ef201e1c42300c60b0c01536628085268f9317543e454d78bc23e9aa6ac4bf0db1534e12d8d7ca8e7176497d54678672363a9e0c2e70db1357e0048d5ea6bb01cc58751f7870247da8d1c6b928e5430e9c28487210d3fae8368b629fb718746cf4dbf835a363a5aec2e71b7e077a5abc7bf282923a6474835d06b24d72474c8e7035a23a47ed91a316a220e46c082d31b1d23a60d688e910863fac5b186b929923f648e093c1092a128c07086dd16ae28dc5ad84b3137a4554401880716b23dec7e5871902ca18740368b5d16aa11648614feb835a2d6c5b184b30d72519c5a88feb2781519e5ad906d10d23e844de8a36a7834f045b0531d82f21bbc1ac8331034e0c94193931d238d4d765b18a3716b64b445a8530790d23e844de514f88521874a334fbba29e1f3a265c297069a132c7dd4ad78d6a0d34983935c86cb0d9456b8d92a73b1a64822856b2739438633f8698a14305248f24f0189d2) (ReplayFast.packedGroup 6 0x47047ec849507b21b1c2a68545065a0bec2e582b7238d0f661ca839707a604641ec43d5915e19fc23d88af00e2242c451842708560f544e591570d12222a451c0110042007c00c88d5114621b4278851b05f6224a46ac9bd100e3f2c46a902d139523564de88071f9613d4816851b05f6235263ac47319b922be46488af065a12e41ac839518ea0ba423e82d9201d31d6196839512ff12047d1897d85ae403a457c071114e01c4728914b100d229e79e88a6911f053c847485391722324481888f1252214c4be807112fe200c89f882f115d25fe7bd9237115e5044417497d8a0a539a429c88f00e2214c49589270dba54743de4901920224ae4b4898122b622c2480c5530aae15342a292c91f86240a47dc4731aa51f9e3f38958919706ec8e0488f91961bd48a184ef00e212c428f888f100e204442980110042007c00c88af1f2a228a447c88f11962442470d02b196e058a465c6f50a06450a447c6f5228613bc03884b10a3e457440348538732119c97947898d66214c41a44c78aa61534317931680e301c445c8923098e1e2446588e111f6255c480888e91f7232c4918f5711c2131c458807112160044010801f003213fca4e80e9111a53ac06894e502ae3442470c4c709fe23843c48923098e12fc29388fb08ae250a47dc8e112161e2444080d1003201c400f80e9098e248c47d8901a79e250a47dc7171216154c2a689510c56187469748e185fa248a465c789124605fc17e892a917f14441cc84670a024b82447c9230aa6153435e862f281d1e26263892302fe24044478929112e154c2ab854d0a8a396c3c4886b246e4184964488f82fe240449184c70aa6153435e940f29e218ba43dc3570d723994824471f885a105a038c071123222fc491817f0e3e21ec4478939292a25f2447c17f279e257ca4a890090f7232ca75887b1272258c81687691ef648dc470897690f753ac9e78959205a1da47bd9237125a23844ae471f924653ac45f888f02fe242c43d88fb0c3a132c4e5886d069a1ae485a871e90f753aca4a887b113224c44b3c29702c305841bb48fba9d622344588969052e5394257906491c31404a7348cb91564f3c44f48bf924622fc46381b125d1231e7378942917f01c449182fd1299223e0388923028a24623c2c1af1fa5131e038891882c345743e7414589fe06bc74640cf8d7a503a066c14f030101c6491878510f2248c038890b12fe12cc21585191e8a14744038fcb113e12cc0b1814f12b101c649184b3121610ac28c8395072e13044658f4512fe14744038fcb00e222ac63a904f02c2131c47040718966242c21589230a32232444788cb117e3d1428e88071f96201473f88031ef6154c2a6878503763d5c3158011004225fc0ab839908ce4bcc1ca88c70c3a507406780cd1a2e22bc47d89671aa2058434c88f300e2133c0a24d178dba23ca463c96922aa22c245fc88f0982232c46484b3121610ac28c8395002200841cb8f4512fe14740ab88071f9622fc63a94bd118e224a63ac4c109660e541cb814f297a2354463c5c727660f6245fc90b292a47d465d8d3a911f1e1428c890b0022008400f801901d23d144bf81b702ae22fc26088cb1a2e223c460814f118e31d435e94c49a2f034468b48bf896610ac28e880301de22fc88e8169113d23ce30e86b90e31232e2258f2c8f0b1e14464c17f1201231e465890b0aa615343158d95118d1e16479851912163d143c288c929ea22c41ab86b91a9e1b7425990629a9f14647a292bd1d7523263c288f3119245d482b898091931e140b488f31f8e24a23c2c8f30f0a242c44788cb0d7223246a788c729da22fa6a7c61d260e434a464d057119125fe1ca84bb0a061a9c7d148f38a9a154c37a90f50c5e53b44844785a92a541c1cc846725e625fc7e18928891f1b749ee424382f246ea0bfc17f0486248a13bc1b323c5090e44b890b060a09dc24784b102da13d43c284290a3a200c40280ef1ef63d044e0824309ea0e5468a818511e6052428290849a2b13d481148f392d250d490b4243891e13d44858277048612c43c284290a3a20147b18f4102fe15342a28d151cee1b849ed90250d121c1447985f10672459405391710b96353c2d48e2c9cef13d40b6902312cd3456485848f0f0a13d425884290a3a20147a0816d1a2a061447d895c9a9f23949d288d493831b9c86847858486247a247c9190486123c4558277060a0044010878512ee545473b896302ae25f40a791f706a6353a3c2c8ab072a2e0c7c88962891f270448582771d2a090c2a9854d0f0a18ac24789690d66187480f8d9f03622302247c785091e242c25a839525da545433f898129f218747ff4785891e242c13b8e95060a0e5400f8019234a39dc464896725aa4bb48f182ed0366222c0749172891f242c74a839507321bec27d87851f2243843c08f41091e45942f880a729ed438613b91a524291e16370816d072a1e147c8d2d525da052433f93128f0b25a486e886309fe1e1274ace951706270274ac01108da00840ab824304ee05fc4e08e95029e3e44975895c9f23242c00f801911163e448d288c901d203446884f919216154c2a6862b130218746a94e95802211b40108157048609dc182890b0aa6153473b862b1cde053c6a9861d12bd39de280851129c12706737889e92ff154c2ab854d0a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x6e24a1c03d043e01fa49fc7e11056208492185ac927b44ec2d649318e8e1ebc14c492d822a4ca2494c56303ea16242d649278ae2197c2e644678b2211a42338571224d247e32b89198bbe18ba484c04f01f601d2481c20f25292336270846509aa43f245cc48d26451d8e07c8762912f162c93893cb0c41222e3cd875b01ad21e66fa8cf504a23752404c53f0a8218b218ec019003e039a11ac5dd250e3b0411a431b863a0c6a3e4c025020601d23b1c055011a1f22285ccdf19c511f60bc912482130084084847d087e242223ec109111624a401083970732107430d847d1232242479689230962221449393851efa42ea084c10908fb39bc4844109821200841cc847d11723ebc484447d8212246448480210732429c06484b3212a225a085c28f08f904264848903123e21e4084829505f62332084c91910f2247c2178021072a0e5c0848923098224c40648f45125a203c3b1810b086a464a084c919123e21e42178021072a142c40788090ec640cc49880c90212029c21a90c92156101a498ce730041240e48f891910f2240c44b84f522c524b6817891892570264089841b29490e8601a83a092234eaca3c4731805e1cc2485c35f23dd24060d691f88c5700dc315488f8956223a47dc4fb1a4523be257904491ab22149f948d38ace0e7a464c12d2845231e2b48ef884a7094c91748bf84961a4a458c2671db522be35e94d49157177ca5748a780da327a34cc4af0d31228e1159442913f4b9c010489984da4b62446c275243d222e96d8020910f4b740104885a5be0082441cec90a923c12436c6f5276120e60be8e988fcf030c9db47d78a0e4f923c4c50123551dfe55890ee8e37085c94d46c582d24e42357c0392215194601c809d024a031a315c56f1bfa06f22a9d1f706c515362b48cb48a8b15148c894748a8b00bc07c80b2875b140c1d6452f9a8e384a22ece4108b9131e2b5945887bb0724005801f013e0f7220cc839083111562b492548833069c0bb823a882f342c72382591b710f5665a853124dd064e9cf84ff0a524b320bfcfe5094a3ec2074c35901c24702038c2870efd00860388021120501c60bf8f3b112d0086038817f01d2225c010816903260f544b98fc712e9064e464807101d2225c010835b03260e547aa8493065a246479e867f12fd064e0c98417105e201c7e5902d1221105e4778972832740444538960804303a403886c70aae151401086af04ee155c074854500e21b1c01086af119213f425b88d3098e149c44b817f02d2242c21384491106257c4ad841722390086737889700e205fc074839525da004401081570fce25640a78e7b1a7a06cc44140e981d22464464807102fe064c481915107a9065628094888327064c074d4e301d1064e48c817f26ee01c2074c8c9032a4544074845502fe01c448585250326253444e88810962034484a4193919206548a880e902fe11540388525121621e448c834b03250656038817f01d20f5448c40e988aa232448585530a9a14bc31580e9032a10647ed88b0883323244858011004254540ab841912ae252c30e814f1a751066a8a85011f7e19fc7ed901112d1065628089511f7e478c33f922681d3154c2a6862b02fe0634038890b003e00640ca841901d2221c06887d6832b05fc038890b1cde0dac292895f032a220a297cf3f08ab2324038817f0a5e115448c88bf02ce1b1c1a58e5501de1f2c32888ab272a21b4975889e8ca305fc79d84558a5e1154463894c8a5f11540bf807126ee240a22ac17f00e211548f688c922a224a223ec0ad021111562a9854d1192454431583310dde05fc23e845512ea14040d988b10e1e5454446867f1cf625a223ec96b0a0206cc38795151156221c33f8e7b12c511560bf818d12160044010801f0032187448c81b32a2a03a40ab8d2f1aa60344436814f13950a262d482890ca10f568f6892882ff05fc22a83d5126a14bc23e9079125911f6038845502fe242c45c83d5126a11f449f86b3113214bca8a8931029e13e480d867f002200840ab83950aa6153449c862b0c3a228a297c45502fe01c444c86c70022155c0108545127a14bc49886af02ae1a240a78d548a5f05fc22a807111720f5449a847d127e226425a839525da19fc3c4447d91320e5423e893d22b6394c498447d9132145c1cc84670a025454374893109da13e40a7816716f1115623e88b902f2007c00c8455115e222c485807111721b1438d8179117e255444e86b5203a478c4a5445588aa222c485807111721b1438d84a50d8e4bac8fa8fb11976250c363934105f622146cc4455921601c445c86c50e36125429788b902f2222c00f801908aa250c457c0eb2375222e485807111721b1438d888b02f222fc8f1892b1f86249a451ce4f11f638f2445c8b90d8a214e25290da8e3712940bc88bf035e067438d90d9072a214c7e1892b25aa4054976485391162604265897708aa257238dc1b102f222fc1ca8955113a1ad48ad894b25aa46b497646c59172007c00c86c506be3f9485b81af01d51b1645c8179117e145c03886c70d8a12a425e84b710a6228c7ec8e5912aa252c4ab83430e35228e0d8894290a701c436388b90a2e1b1425b836b117205e445f890100e111f648c83d591720f5442943d98d6a1fda177cfa305de11f21eac90900e223241ea8359035a) (ReplayFast.packedGroup 6 0x2bdc7ab8af525fe0bec55145bb8c2626f44038fcb1022200c80084b30b7642540648bd3121a243c80b8f5717862f3c06991e5029a001a2ddca591f96230457b8f5705f62bd486c8e7b1ce22a8c7948493094252f4571806d1396113469e85ba8c270d0c1ad905315ed03a60d680e88197429c0658a488c070b1423e449b869a12cc80140cb937a203c3ea850701962fac24d8bff271a2d9c30b833f0c0642b4601460390063deca088f7318021b6c93e449ba0c6300c46a93bf23e23002065c9bd101e1f5419a904d2156032c24d8bcd271a180c5e78f3d0cfe3b045ac4603866a521c3508ec1170d126e4de880301de396c56040cb866a42ac2838947129630c4065948706be50fc6168f3d0cfe43e476086130c063d844858839093642da065c949128a26f44038fcb1022200c80084b30a3206e456d9053212a0d0c7fe8c2d23ca14940a689cb0196001a855c9bd101e1f544038fcb10063dec80084b30d722eb40b1834d1ee64cf40b2941502960bd41ba87b58dc607dc3da9286a0c70d34259837120c63daa853cb9d1492141c8218bcf226e3cf2847d17515814216a18943e925f02b40c048d5925e23546015003a0060dd4831c4c52219214e4298fe4a0af1b849a34fed9fda3ca2822c4b31f064e12801d0031ee54106280852ca0570ce49715023a5562f9a80fc4ff0a25406e96a83f310c140568c2827916113ffe6668db7040238b27fbcd071c6609446f14fdb888e0ad403d813c9fa71bbc7df8ea589b60ca2008c2b700220cf475291830c1e4862008c33b00213f1e17d888c9a673b5c932401180220adc8814d3180a216248da4cf38dde0ca2223c399088d004675282b722be34cc69881c5255e3f1c0d68fd31f72088409c887903be194c17e82e70012002c00880f119e61c3c26b8627220e173a7ebcdf91a0334046f14fd3856e34cc6988fc706d61dbc282822105ca3aa417384829f8f4abc7dc813e8eb7035c3ad87ae9f1b378c9ac8df89a6318346998ea5056e1c346d3866d05f60dac58486ab0ede4aa46984d339d4a0adc32f8f8d025204947dc82fb1b4e34ca7dcc22125713e3632f870d08b23a9415b88791f720b9c386915f05f63e3458485971a613ee615b865f1d4a21e4386836b0d561dba770c2cd1dc13e2e04e8f17283e1c427aec6ef28253a967c582b71eba114c3068ea50cda3ee47fb4241813a09027d8d17d03bd3e462d985589f1b0bec36a85ce9f170cf4307870d05ce1f9a7bec2e725c537de30786ab0e19378640b94130e21377e33685910ce1111e1cb8447004135e667592bb1b4d060e0b4948f030535c66fb8d05049237826b5c13924c619b2680c2491a0d33ce27386271a9121e643c8cf31ad609246804d6b9bbe33ce12b824b19e534d623294929a674dfc5844d319ad635ea223c447083d091e0a78d311a6a091c6994d61a94e35c46b08d789ae3529c6b84d61848e35827a2c50509053cfe1aa91a89e17177c3298f0a9e5b006c00680c6907b011441e4ef9850a041c07d8cd89db70d6c1c64ec79eae0d6c2e58ecd0d864422556c059289203aa553caad154e2aac3648aa29d831bbc75dc50726f52cfe42d877b03012cc6585835316392c7e1c28d8e8f330bec043477f8aca1e6239cc73915391cee1a991be8e731dfc58540078d6a3cf4231814b1e52013c003873b0e721e6c959852305ed1dfe58f8b31145a2d0c27d83510efe213a46bc7c506451dfe46d88d70d6a13ec1a881730dc21dfc3408687167e21043b4877310a21c1487787810f061f143df832306160b1c2ec8f2908c605348b282f9011e3a660288e958b12410259fc0ef21d92cc658f8f8b06a205cc51891af21de44e40a4878101de2cfc7b1880316612cfe7c58b3e966313cc812851f0cfe12a47d64b1f85fa2c7c5138a2d28d228a258fcb1f1e762cc258fc97722c22c7a73dc6f525e91106220862e9cef19b433886252519399615b93a09cab13a426d80c108760384202803f026d23c61f088f09c9f40f43824e47835e3d4a34ec69d1ba9175e36f85d70e09390630b92ee9c7b0d348b7477589ee1b7435986890eea3de2709c3730f961f4c6fecf7b1f42430a6fac23f225e08f40be84ec8a8b09642a24839847a20e411f4dd589821af47eb4d99870e35ea23ec35f08f9365602c841b0232353a6aac6392545354e2b38031073d354631c90be9a9f027c0754d4789820b8c36c4d3d8cb619741ed4d3b8ac6080465a4d1183f63442697c08f03e6093411a4d178a0e1022688c02526ad342e08891ce876312ec1d8431983920c649624ce38a063f7266fc577043a173266ec577043a172a65dc20b24b91e8612580fb117e1e8414e4cb786ba06b49864c61895e318264fc4e709b248e25c2c38b1b1d1bc637886f31f1a47425bcc0371d552ac630880c30811260638191b0884b12ec4c0431d872e0084443831d0c5210924c0c5730d461b624bfc4d90a5525de0b993ae8ae715d42b98fa292eb1284395497389660d14918496b8372363a4b4c19d06c11f1e5c787c706450bce1798d688e0713ec36d84d91e823d8c0c28b850e05258ea1c81b492c318f447d426984d2205a4afcb1d06ae2a724aec34d17c1256e08080b892b33b1c14e495781ee3b0a397c1f924c914e602a81bf10321cbc29c926e92ab081c954495183f24db4932494d833e)) (q (ReplayFast.packedGroup 6 0x2e745b38477182e0d1c3c28b0688ef104c25f8b9d16ce11dc60883470f0a2c0223bcb9d08262d9c25f84f9095e2e9c1a386e110be11dc3be839b10ba4f6c38285f10f0a2ae4456c451270d104e5ce88ad08262f6472888051e82217c5d2441388262f5483b8ba0899b15d42e644138dba03cc27c814f12c22e7c72888051e8239fc7b18d15030223bc47d84cd014e0e6c2f8841311e62e6a4b0c6dd09f2217c1a487730efa3b047bd885d12c21c72456cb67173a2f6c4568ba688f33cd423c4f858ae23f825cecb67173a30065f38bcf869a39da5cecb9d1f862d9c79d84bf0f0a2f3a57acaf527b12f3e5808bcf0bea2ae422880c318012e765b38b9c985b1b949ce4b9d973a30b44ae8e76985b3e1461680e118ca0f8421d8e73092212841dc84210db2202417f85cc985b0dac3188c2d204638d41998b61051a384417f82ba985b45546164fcf8c2a499a72dce5b158d17f62fe8fcf20b5300ea3d8bdc971b0d145d1432b9d0e50fc169832a96cf2d9c5c647fd8ffa1d025c6cb8d29462b1a5b3cb8d18062d9c465902696cf2e345b38c03a98e2e8a5b3d02716ce300c14281609b1b436c6c68ffc98072e345f18b8d029e12bc8088163179e1dac7e585f10dfa3d047b187cf17ba06049ec937d014e2d7c6018b188bfb1bd42fe5027829e2e342368c6109f24c245eb4f5989f240b47ac88eea04304b408b91c0a02f03846c6c6c31d0d361642981bb0236359a69ec493092a34f269bcd371b0a11cc6c650138b2247cc7664def80d637ba801c333287d3ff61af8e709acf436c1af84a5216d0cae1af817906552f366b38d7703f6329a5c6cbcd29e22e340c68ffd275646a27fec6bd21b20d0c8d4431d87320c727e7c629004134f639384eb03492e3669e8b8c9f0b19fc8084f659eca4e1269ec6bd21b643641a18d3c819f033c31480210dea1af419a86a12086181c26d92c710d934f67c28ac28a97152c69e4a9d85262a727d2cfb321e93c2626d81a29d831b840b683730f961f343e18f411ec60c2c9ed94fe9a7f1ce45554bcd979a34fa71cce6f0e1534fe1b5814f1c7206d469f4e95a98e2e9271cd4951c72531c5d04e39a92a38e273bc4af029e2e1a71cc14f095e38e40b1903926cd38e60a784af1cee38e442f4e7782c63f2c17f87cf26fa269a727c2ff05812e360a784af17192f365e18bcc9a7f4e5c69f4d3d8aa218ba5e6cd3d179935ae07093e29a7b12bc0a78d3d171b2e34a638b9e9a7b053c2578b8d17aa521c6168bd898cb03847844c2d895e053c0b18bcf0ed63f2c2f885f51e821f3c0c08377014e2d6c142935318070ccc9ba4c01829e12bc27c8163179e1dac2f88e7f080e0e6c4774bcf829e12bc27c81630ed63d047b18e4e979b2e745e1c4bf177311448c44b9da946053c2578ac3171b3f3c4de470b8a0243dc37486a1115e1c2c17f8eee970f422c0b148cb8dea0d7c393849316f917f619a85fc8d230d7c46542c98592157c348496392c645aa5b3c1790a0214441af8ff51ce2124c24c86c3241e17a25acc97317392bde178911b04591a4634894ab107517ce27d816d0dc20d1457b8fe70f961f343e18f411ec60c8c1859165204a1c1416485d9011e17cc5c643098d6a13ec0b686e11fce0d14a7483090f961f343e7814d02960b2480087c31e823d8c4088fcb05f20c2c8b290250e0a118c7948051011e1a1c2ec8e94962706bc4294af789f64f6c57ad02127192bce101906891af235c4314ae385aa09ea56dc32f1b1d2a8e0d99466907b3f2c827432589ce13a419246359bbe19b441e83e10c6925264a48e6f17712a1620c94a6907b19c4201883d08111bc637892f494cf4f649c08706943713ec9ed494b8dc213ec9ec9013272108be117931a92932f2c0658a48928f44c49f54945857e37e2487c0ad0516417a486c4d909ce101231ac3e30c6923ce21d840691ab114c3089455246a19c2460c16d2721032e06588c111e60bf427a8bcf179a4bfc46a48c181962304479c9731759230606588c105fa146463084f51396147c4038fcb297a235617d8b1291830c1428c82fd18c2235446082b709ea0c1428f880301de23cc1ae81ad08320e34485c2d31b0123ce8778ac091ab4b445e948c1856e114c30894550186537419c827f1cee35aa452c5ff28c1228619b8ec08ecf3f0c5e846039b4245dc7c6415188964d6a069c4292839032e06580d3173a05445244171817a419a0a8cbd1137a203c3ea88071f9620444018f7b02a205e425981710c062eb40b2837717a61bd4878876708c652545e74767850a01b42d282031626184e11682df2549180e1a1835f003a30c20b8d237175905462598603114222945428a6714364e141a593f91006058c0b28f8701de009c0b78171278e054402787668c0726f440180ef1582396c5d640d381a62e722ddcd07289240fa069ca4901a6184c17d85bb137a201c7e588111006400419684b311822f3c35a846316263e94813860318c923067ab8bd290730fcc1414613937a200c7bd86b917a21b7438c861b0b762f344798bc321922ee22ddc32d06b229644de88071f96204417e8bcf08c63ca417d8b13297a080c0fd89cb035a0adca5c8d6681a726f44038fcb1022200c800832d0966423c2dd8613212a03245e9890d121e3d5c5e791e5177205340038e7301a62f0a309c4f515e6) (ReplayFast.packedGroup 6 0x70c1b5817921e212cc4de88071f960594036836516be400c199823908fa0b3c181836da8fa184c2de8f9086cb1bd40bc947d050a033c1438b190c2616f473d432b8a4248da0e1c15f038626f440180ef019e396a0e1c0cf06560d94601836d02be12cc27a80cf28de070c5f2436d86d60cac0dd80cf180635ec9c982be86cb057c1b580cf065606ec4298c03137a203c3ea8b8d06e90cae195834782be0d1c18280cf09362f921a3c973019e126c60a432b82be0cac0678b8d00390cae37a90db1ace3ff436180e10655057e0678bd6828b0d341a34143852e2752067c143019e051425f836b11e6478a0a1cf3b028a050c56040cf828a10941b6815f06d606e41b592f706ca1af4067936e8b7340a44de4425828a050c1b68f3b158220ec35384bb06d6121c46188c50d7a16e42d784248b7312ec35185b90db117ce2298ab08a9f0d3456544878ed62bea212cfb310da1aa21b6c15f028a0db421284f529363cca212c2ff137a203c3ea8377153a2b121b6cf3b028a2b0a0afc1450286032c79d8af0828b050c0a2836d02be109484c923b20b21a7c1f882e10e191096a7890611c72426421289cb0d423f045ff8f6b052e13143464425889231220afc36d090e057c212854f0d4e1ed4783454faa0a31620afc36d090e050c0a294f1084a057c2a785f316224fb498545f38f8e1a9c2f94425a9d610922a7d4eb084a275458889c4884b13f435e84251d1a119425f85170d4e0bfc45794cd0a9e16540ce91328f8f31143e68fe68be711ec5fc448782862f441b694f1028605141b6815f06da39bc0a18c470be62fc20afc48702be1f1a3fbcff9177d1f1e35392ed07462efa3b3d4331cc1057e7e1815e890f1d9c0afc7c729e22d9ca4a86a71e0e052423d8c5302be0bfc59d436d82860db447d8487160e032c5838ab6890f0db4831814306da23ec24387f691f7050c47d8ad50fed23ee1b6814502861fdc47d81791f86243c1a684f508ca51ac7b5837102921b6c3e98fa1205e10ac281851323ae310a487cfc313a523ee7e18bd886db050c1b687f711f62d6482c48fb92c22f6a1b6c90f11f620ec1b64b698cba389a5acc1491db10db65ac8b9f068a2f6425d86a705fe4dcc1b687cd1e823a6c5c74b59828a273247dc90f02862d6447d4b67a92a275259fc6bf1f921be484e43a9875212023e3d49517a505160a287c696230d2462294ee960f41643dac14928d5126e4de88071f96200c7bd900109661ae41a6849b1db250547b9933d05ea05940a587b49573136c0b3904a890f121c7e08c08890f0d3436e949b090d1f1e3e3906315712b5619a8ad49573050c55c87c695f33eb417287e695ab1a9c0bc84650a2e1bbc282923b1da239b255cc7f70d720d347e193c3029241645ec44879eda0dc4243903a956f3f045fe495d883e00821d3c3a7090123ee0a18bca8f8f05140a187c711f61fdc25d88870d7a526435386d905ca0b8416b87e71e96239c0e48db71f1a378c330824f1c651f1e0a1895d0f8e1fdc82c814912c22f6c27a89bd100a3d047cd8ba692c3416434f85070dd22da23e3c5070a2e521c0bc86ef0f8e119434f923b1da243e24aec90f12c225724b3c44d28052586a4c86a708f6052476c8bf3189617cc626495d82861fda2f9c1430be5243e0a1949511f71f1c5ed883b937a201c7e584b32936058a3fbc0cb17951f1e0658c6283870d245d1414383863f0c0a1478582d205b45694143a98e050a0e1c1c316ce2f923b5cfc315f116fe1a78ac2888b042401143afa6c627520e1c1c329e20eba0a1c50d095e117c808902d0d720d347ac87690ed63f2c3fb838f0ad640047bd8e7f282a47a40a182f4875f070c5b384450f8e13e40a783af1ebe394433f88051e8239fc477839b0a0e18342df8f9e875f0ebc41d45bf89ce16fc20543af86d651c417f83af205a531c1a68fcb0f0a2c9241dd4c718151f1e0e1904d08891e163e793708d0b029c405444596ce243c7e1915517b1070e0e18961088a3d4c25f88fa888b2d9c0e18961088a2f8472384f906d61a84830836312ba1e1441d4445838625845b3868521323d4c1b581b5088a18c47a9909906d606d409984450a02258c830836927562f046fd8e3b05260bfc588468592c2070c72386fb16ce1a144b3887310ee1f1a342ce470d0a27524b0c1c30df62d9c487814f1db2245c48987c6921f053c76c8bda91f70dac479cbb90369050e2c781429077531c4ee47859c320cfc715828b0d191a16720814f205a3e5c342468d8a021e141a6833f06e61c3c3e586db1fa9176e2838fa889a310dc83e41438ce612bc28684f908be4e7434686e510761c843d985db0596050c26847c78a1a117c25786b9205a1da43fb834d200250542c7901105ea19cc3b58e7f1ef613e46168f728f0b0d347158373121e1f2c2678fd48387070c5b38c008eff0a5c35bc34d22f240b20afc07302be4d9a342c92f1c55070e5b381c31f862f820e1cfc3038511de0568b3f27b1070e0e18b6712ce2752209c345174d0d1e79b905483870d1ca36814f173a104c1a381c3097e13e43c2943d15a9070e36e850d01e613e422f814f095e11e4342847702da217c1a48ab712c21dcc7a0877d0f8e0e4c3e18f7b0f9a21740e1830b210e0dcc47d85d704961adc3bf447789f2053ca1e84bf0f0a2aea1a3c413097e))) (q (q (ReplayFast.packedGroup 6 0xc140af814317b60d3403d42c582862bec4918ad084bb4d2c2df8afa839b185c386416b973e248c5ed406f80de25cc0b586fb00de057c25a86b5298e3f9c1a28ab10f961f3c80088111f960bd417c906905923ca20b5c06f02be12d40a1836b0d6a230c7f383450292052c0a687cb0f9e2ac480088111f9619fc17a82f923d241a479482c503c207ec02885a500da05ac0ea82f1045a09c412e82a7037631f46408d6519d235cc1ec856d011e0e44857416b8286057c46d83091689033e33f86ab111e252203dcfbb06e101be037807b019e1ba419f815f0d6e3cf2067c06f02862e7c06788cb1291033e35588a080f701bc067890f100e3f2c24d902d00f62e9a067c06f02862f6c5cf8bcf00f74bdc4a4406f80f6243c4038fcb02be3ca40368f3d096a204483485a50cfe200c80086b523d23b640a6814b0292203c3ea8245019e0dac1bb828515e60c0c0ea822d03c20bdc16292b305e21ee43d983330e8e1e2c3d488ff039a01bc14e864b0c8e19044848db91b7636f47da8d1a80df243c4028f4109ea0404037816b030d01ee2098143019e0dac79d92c115862e7c084835f0666400c0bc86f50ba611f411b823921e23614167836d00f606ec348817f00b2463a209c87510ee057c487880f0faa0ddc14288071f9620444019001003a075425a86b520c63b6479e90691e52104c0a4867f0b4a01b41998af690ef050c0af86b517b614341a68fc3206a3daca358ab112de25c43e587cf09921b94371814b20020f6440884890abe4c1243ac36b019e0c0a439c90f100e20440af8f790195217e754880a909b23ec88447cd82862b0a3bfc02101c2111c44f476b8c224f5a30fc58b03c64f2c30f46a3868a2e7a346c00b156d06565ed8915032a2f62341c6dd27b1034e30e80d28ba7214c6b390db1ffa400c80b81ba88b70abc06193a0875f05540c8c50327a1050e79d814282c30fe46834143828605843468949116e22cc3414161832214040b085d30d1a252448389050d050586346894902c21dfc43b88730d050586346894902c2246c48e868282c306448408923032241e43468949202219fc6e28e2f1c56276414581608287050c3b5816d03221a8c346894910be21347a0867f0f9a3e4c9c6951882870644280814328720ebc22d8ae68ed7116c0c88501028650e43468949202219fc7178ace8d472b2c22dd51702850ebe0a1819106d6116c84094d909261a8c182936f075d1a8e0a1819108b653642499081075e221c7a886250c462aec83c8e2f117a1a6a1d7c14303224204280836b0ed5050e0a183af1cde2e621d7c68d066f531c4a44143832225140a18e2b075e0a2c146899710ea273c0cac35f0bf9050e4a286a309f206440ca8337029e3d6c33f8f9302862f824a2c19106d62b0419a904d12892b06351819111970cdc377814f09f23d6c35bc67f1d751a0e0af814f09f23d6c49184ad0d660d3435b902d26a21da439f88652002212c7b9948b282a1b3c37286410b0e1a0a23cc4ad0d1211e2341c1f90d0506463468949179e06445608e950d45064646581690d460d2c0c887831f96057c2568ff291972b044658be713a62c4c5644abf85262afa465cf3b11952ade1f290fc91971a8c55b8ac111963a5256ac1990bd1232e56480f311964d7c0b04ac192c21a8a55fd38326d122964528402956f1a8c4b08be68d471a344a4469f8ba23a44716468d8d1a1aac23d8ab70d3e248c5cc469f8d1a1a8c355847b156e1a7c5fc4ab7a5ee1a32558c3711d26395a263c58b0c4100d601a84c6838702f40e14a9d8aba35524f8c3851b3115160468544939718fc94e49b383f650aa4b1c0291a751abe08686ae92c3456c0af4923a00e057a477c4f911dd234e01588d284a7158c129490f905e057a067c6c7019d23ee31286230c5200842ac453d823e4012244c4890a79238625a88e08b2714fc2c9419388a2064a479c2df16b923160fd94ac87b312d41ec48c3a9d2057a44bc1c7297121b62c38d508d8b13ec362468d8d1a478a176d1d705da11ea3e3cf2b17811ed6208889682fb05f41f28fe28d1b52d4346476b92c62bb234fc4fd096e1dac0af468d82be1a3434f84fd096e47843e783771fce4fb23b5d1e10f9e3f9a34fc76b035e1a7c4e4476b8d1a1a7c9dd8abe8d1b1dac34687b517be1ed40af8e6f052e2b5c62c47b58f6a39bc7e18c528f6b0a5c0af84b709fa0ddc8f087ce8ed71a343b38e6f13ee273c25b815f241e39bc43087b506ee0a143b583f11ca51ed63e58f7b13f243744f8476b90c21ed43b583f31ca51ed63da86dd15ea26ca3dac3af138617d4707476b86660a0c17282e71e0d1d9e25b8bb88d1b0dac3b3868d03691d9e0d7815f1e763cac55f46a98d9a191c38046a390c21aac86383f125d91a7e1d18e528d1b05e427e84650dea0d7c28987670a2213f423281790dea13b41f183e506be51f48a184b7084a423401190b700ca3a3c91086ad109116f68368f7b28311486166814686cb0b841b2442582aa0eb21b2c2e31e0d057e0af80cf1cde2ef21a3c1492689070e2298eb482bf057c1a3407b86be1bd40bc947d110e0ccc801847d046e08e416682cf00f60db20afc1c30b72057a0e1c1c312e6057a0e1c365019e070c1a58ac68387033c49181c317450dd68298b0286cb00740af41c38dea0d0c142815f019e) (ReplayFast.packedGroup 6 0x4ef471a80d51bc648f429a81e287ef197c1fc8d0707e2387c0e285970416249c78e8435073e0084299856b247a38dc6f185e51f1d0d2e2d08ccd1bf238cc1fb8d07004a095c08080b90e9e1d2c3a98751103e1cd43cf873d0f5e51cc6f1834b1c4e192492187bb1c5a157410185ac8f77341c12b8025020202e43a787450a72373c02881f700e914e610592b48697095c3dd8e3502020354716864704060a7206ac7550202009432c8591114234b4027808d0fd2373c0fb8539053203540b7834b1f891fa62c885772016082c73985cc8f77511c9de8a9d0ace15946e78e2d1c3e38dc2cb820b00920f04a1d86a721fd0fde71985a11bf20fdc12295131e4e333456a8e27020e38d44b98ea903de3ee4716855d15e2206c41088190fd24ef4a2b8dcf0f7634b256ac3f315f625ce70f8567199a3ee47168203127f500489d8af087ef28dc6fc8ccd07ee389c08380c3130d0fde71985a1199a37e41f98e1f0ace0fdc7dc8e2d0c8e080c49f940087ef0fcc70f85670b4233346fc82651bc617641fb8e2d0c8e2e4ca0043f78b42030c6fc8ccd12b638d41fb89870b2219646668df91922325407d8d8f1a5a106c4b98e6f15aa06da4b9c5a10b2219642bb82210b99256e1f98e1f0ace511c412882910321e7c75693bd2802373c716859704164ae41328de3117e25ca2d0cccd1bf236dc01481fd12b616846838da1020202e492d874e8b4337e46db81fd00520ffc70f856f0c560e7c1228f8d0fc61d2448485a092b733346fc8db703fa00a471982550a9a1e443a88b9b12b6341a5cdcdf91c6636dc12a8ccd005207f42a6878d0f562e6c713864924e52e6e6fc8e331b6e15a412a8ccd005207f42a687910fc20fcc1cf8e1e971b18dc32c85f90baa38d25c3c21f03bd2dae3a7878f12890e8637d821d19ba077c75486c70d42011c70f8e37074235325b3d1151a01245e320891696bf046c6c74b5d84b249325acc40f0c41246e32c891a967704746c748318ac6389c6968e350c7e10447318831103e49d40f79448965f192c6994b138ac61624494881b103a20643c681e3000232d2588d279000632d2583cccd1c3e00ac2b08909236649da57dcf271c69168688a8d2c879b52a404183cd0b412bde01c812518ed2bd62c485ad10025102578c63924e92b5e01280af26c22422565c08f0bb235342fc802d1d652abe0828031159602e429985610e9638b43cf944d247a378a4b8c5671aa6095c4b887e115962adc07b882b1c4e023c6968aaf1bc52b462be826f1af92b060468ac0959b096c8594acb8062041489080b8958303e44874ab7806235641cf4aaf879e36547168a81953a38d24b9cec91a5925c601882571aa63abc05c496f82064962445c08d0e5e015444541198232020a4b0cde3011e49e24a2cdb70ade00c40e94923825e363a48ec2092505246e2c8822316d5245e10181011916378c2f2856124ee2074410878d0e8e094ca168db71a5a099c782491381723ac4a22490f8ac24962459c08f011a22cc6f14907821e363a482c12d1b1d23fe0908d8e91b7104454048d78786387a465c26f1ffd230e3c79398917b34bc6e748b7999a36dc7ff81f30ae23f846e748b58da6514a119ce351b2a34b2057c08d01ea02ba118c8190f3e45ec11882331a5a001429a85dd03c638d492e8dce8b1f45dc4468f8c80af163c02b81e29167494c69648a188363a1a44fd2451b9d21de0f98b0890ab2154537434594860d145204875948621ce520834914a5213e9538a528bdb17b4a10407b869601ea426ca311e9a28ca3fac98701a2291a3e7c24d1a0d1f369428dce8f8f29ac34489488b7f08446e745519d7e49e22a1c5430aa21862292cbed0a4a2b322dcc01d0b7e16e20c4c4f9201a1fd43f8877d10ae0624267934c8f6741b41a988d68e3f2fac5f6868917dd1adea538d888d47091415f408180720202348c4fd096e477a2fecf31212d174e5c28df88b7f0d545cb45b982d2007442784c51cce1acc5d9456d82d251da2a7d1cd1c31126e1ab93f6890f1214a0c44138e3e44721b6c9e500e62cba184cbb10c3a2eaa17bc63f08c50bd60a4814f27ea2522117c0a7045d0b3e155832f238d0b2636e86e118290b160d891e284bb00745da4195886e41fa0b5d06d23c221920afc01d1761050e00e8bb280e300745d7406f957a007679d815f02d6243c40787d5028601c4037801d06864eac5578335271a29642fe8ac482bf05ac487880f0faa050c038806f02be00741a193ab155e4e3445a8ac515921ad476c8f3d10e6052433f8f7f0a063eb42418493075621320b5c0710f99050e03881430a9e00720a1c07106d60da40a181b904ba0b1424383351b0501c60b58071121e057c4038fcb12e640b44a48f2b173101c616486f502be065400e834302f243c4487880f0faa0ddc1428071100e3f2c408902d08c63ca44a485a500da184c7958b0e8593243c0af88071f96418c81687c7129106560bc890f100e3f2c408806f02be06541af86f521e2118c79485b900da169414282030c262c220cac30500de126c5b1416b82d6050c5cf8913122e057c25a86a31cee2e1c184894902922f647698bba82d705ac38b92b100de057c25a814302f21bd41648bd9032a0cd49aa943f20ca44bc0a78d3512910b264b0894902be050c7958bba82d70b240a1816a8593)) (q (ReplayFast.packedGroup 6 0x7c43d889439a0e24761ff89138c56387a3d8c02f020a256405c45a184660352002c08301aa37e41f883f91c3e341c0188005007a15f42d082451a024abc0ef8e2d0412373c3d88e35216634b404680f712261cba3d8c0d5000a020c2be803d0b4209140ef82091b9e07bc1fc8d0707e2387c0188df90f6234b404680f724e2244e9b680b08f63020c2d0824507f22d9c6fc45a18106001406a83f91a0e0fc470f85a11c6a246c71685610f62378c0478ab68f63035400285a11c6a246c71680830afa00f41fc8d0707e2387c0188df904ce36540ef8d2d04123bc44a88dce8b43020c002857d01aa00f41fc8d0707e2387c01885511bc6099c5c34551811e154405b400581060fe468383f11c3e36845b580051c6a020c1fc8da11a0e0fc470f803101aa37e477880b71a5a023c6ca8de2800b020c1fc8da11b6e0fc470f8df90b42020c1fc8da11b6e341c1f88e1f006203546fc89450f161e4440c87511de202dc69680050466373c0f8926c8467085c93f408381aa37e47198233128638b432380831c4e19c43d88d0704ae04144898e35123a373c9228d2d131e2b5e08a8d8e9227157454e89131056000c3f4c75101691ec60418e271c66250c716855d1bf2191c11980d50f6224746e781f90b122e7457d8ad71a5a378c13290b28f63250c04186711c4e37e47198e2d0c8e08cc06a8e350baa1ec412295130fd2373c0fc8a398f6a25c63578d2c8fd338d4713820911061fa23d8ce331c6a020c4a186711bf238b432380d5046628e408687b11726373a3d8c03d04124ca2041ce33128638b42ae8df90c8e08cc06a86511a0e095c0418e35123a373c0fc858915ae378c6ca8d2d098f03dc92240839c66035411989430ca2341c4b88df904ae38b432385d50b0e2a74412882b0e7a20643cf87ff0ea21ec40418dcf03f21cbc24e84c7053a078c6968de3081e03cc0268d4e810700f402e82090232020c69680f3011a02d24b8c0d51bf225c446b46519c6638b43288b9b173b09147939512973715746fc8647123a373c0fc858915ae378c56ac2651e4d19467198e2d1bf238d456a8dcf0ca22e4e0fc886c95ab049401e805d041201fa328c2450ca2544a4a1c23301aa088c4a18ad50b22246c2039235251a2e36172949895ab250c11980d5044615dc01e8c91192a38d456a866d080e48d41e485cd0ba2164c90d949895ab38cc6fc89431a0e035411992af048a088c01e83cf023234b404680f7016a1d4c39e856585ce511c2b28e368233016408c494381aa08cc95782451c6637e406182651bc617644a1891b1c4e192417382e5114638dc7d68d4d0aca48d42fc8e1f10523ab476a491b879e246a4a1cdf90466035495782650446030c1228e331c6a18f456a866d147201644a14ad59bf238d431e8de301aa0f3c1f985ef1c3e34b452685671e223a845c64253820a00bc7728252846737e456a82330ce238cc713864914992b5e2ec90cd28812b567198df90466389c3248db704aa15a406a8ad51a0e0a0c2038105005e48d405c89130a061d4c71a84090e7a0f942fc85d91d46378a56ace331bf208cc713864901aa433c6db82550ad226e46e781f115aa38d457d8d2d15ae378c2ec85f9104a20a43cf878f08e2000c2a64ad795ae42ca57dc64901fe3b0c14e8ecb24852b5e06180d504564ca256ac1f104aa15a4a228825105220643c7926d0002153251cce351c4e1fa669693e111b508ce7198df91b6e09543f48d07050600bc1198dcf137238b432381ff04a649443c885d50bb21d4471a8de3016e022c7514233805e37e412a856901aa07c42a6878b0f221e4c3cf87510e7a51cc11949b9a53e0352119cef1288e08cc6f147e99c6637e46db825501aa0fcc70f83f70b4338b40ff862a87ef36dc7198df904aa0d2c6e781f10c550d2e02e821715ed03566fc8ccd0b420d2c06a824507ee389c08387bb1a0e34042f287e91c5a080c48b8f051a59245e012808d285a4d8405847e9999a37e42d0834b01aa09141fb8e270f76341c0128d01020e1fa46e7805103ee245c71a90b31a5a023405889738e9e1d143e449178f76341c0128107277a1e5c3a680b101161eda3f4c5e50afa082c7d847bb820e0ffc4468e1f03de00ac7dc8e2d0c96158469882071b9d0fde12283f107f2387c6838d01005604042f283f71c6a19548598d2d009e0234058874f0e963ab43aa94011c5a164406b8795881e18ba1fbc3f91a0e04041f88e1f00560fd448b8e2d0cbe0fdc6e7805103ee1e549de43f78bca3e9c2cb820b1e3a505c821933481ab0d2c2d08ccd1bf20354713810707ee341c01280b90e9e1d2c3a2879f0f761fa471682030f922b5c0288d2d1b9e081c92e47e98b420d2c6fc8ccd01aa0fdc68380251c4e041c05c874f0e6a1d2c3cf87bb0fd2378c91e853512e6373c02881f703c525ce32985910bbe32ec1058eef12c339cc31747e9869616846fc8ccd01aa0fdc68380251c4e041c05c874b0f3e1eec3298267216634b43f48dcf03ee2b5a3ddcd071c6a258471a8df9199a389c0838267222a34b409c93e1082226e21fbcccd01aa389c08383ff04ea223470f83f707ae28e21fbc02b03de082c6e7805100ea1d043a188190fb60e7c29881e281ab0fc41fc8e1f1a0e00ac08080b90e9e1d2c3a887351d5a1e7c3d794011c5a0fdc6e7805103ee) (q (ReplayFast.packedGroup 6 0x492a0a0c0830b7e333471a85dd0d1600040a083f90e3600e40918831018d16fe4b187910ea21f8439894010b7d03566db80050d16035404145bf9c3e05f61ff8d0681ab36dc71691770f6e341c045802f016e230c3a740059b6e1a2c0418e35000219840028de30bba03540f7817d1b9e07cc66681d30283341c459814083a7048c15e417d8106000471a8f0f1a5a3c443d187a51d5a1d443988d0707fe387c01b856f073d03566f18e35161208a41088ccd1b9e34bc9438d070f2e0ffc3c681bd1c3d001600080831b6e38d49298d2d000a240c6e7805501aa341c459802f016e1d3c3a58755015e387c1f88e27082203e406b40af8f1e15bc0e94005810636dc34580010cc217947d3850724a634b40e485711c6a32546668029000a341c057874f0e6a16fc0f988b71b9e43244168597004205f43db45bf961249c42df468b810638d4000824504e609846838de3116617740a0d47f0e61020e71a80011c661754041824502821a2c6f181c104a2093c6838db711324cfc10d8d7d1c5a38dc754855b0b0e1ccc70f468b848a38cc2ea868b04364abc6be8eb71d5238b42ad85811b9e387c2c38e37037e1cce1c785a185ca0b542d08d4c8bef06fc31c85870baa49b46d6879710261fe434085f68d1738cc6db825901aa341a0a0c083048a38d471985d50002333434581411bc607041288d07113238b42ae85870c721ccc70f87a700561fec0f793251c6e0b543398e148e6722647168ea9040a23146e74141999a38cc0008eb71b9e0504716855d03f61e9c7548219000105060008eb71b9e01440df88990aee087468381df1d5200940238e1f080e35341c786650f6a34b407a808d01621d3c75687331daa05049048e368f6b047c15e468b999a020c1228e351c6617540008db70ad20964683868b1b9e07cc3ee8e2d0c721ec63d383f30f62389c3da8d2c8fbb07cc000822714491ec60228f188d1738cc0418db7049e378c12c8d070ad2091471a80010c4238b47ff86390d1634b43d383f31c4e4f8433388da8f4f333449f8e1e8d17341c04e823f0a92083476446218002127610892b4810738d471985d50002020c71685870c722a7441288290f3e1ffc756849d0d1633343d38de31e2249e43108d2d011e103c02c8d0b1a0d1e9ea6985810b0638dc70f8ed505ca3532345c49d1c6a2a74415875110523ab441288192802387c34585231b9d1a2e00082051d6e3aa46f1826d1a0e023c01280b6893b38d454e882b0ea220a43c788250f3e20640008db712c633343458de31e2234b43988d070e36373c0fa849c8e6300bc77a471b841e016468590c90bdd1a2e54e88290f1e36dc4b18ccd104a2064000868b1b9e07d4a3a92711a0e34b412f86ae8d1736dc4b18ccd0002083c79183d51a0e00bc9cc43d584be4522041ce331c6a000404188990aee087468383d5199a534c6f1808f24f21e943a880b7016a00c40798e1f0792021a1eac0011132341c71a802507aa08742bb85d51d6e096c6e781df1d5206fc2c580471c3e35341c7856705ce0b5471b85a19c2a094e76a867322b1020e7198e35000236dc0418ccd0466341c017825307ab52046f1429da9f602da129c0011c6a38cc0418ccd0466341c11489031b9e0a7469687631c4e04c4129429d8452045c02c8d4f2192021a119c2291b6e15a409180d51bc608cc6968f110f4e1cf4a228e2704a70f3c04342338ad201642f78af70792389c70f9445006e1f741cf40d5824600e474440839b6e15a471a80831a0e03546e78db700023c3c696808d01ea1cc2041c5691c6a00040028de30106373c06ac05103e6162c34581e2810700a42b48f0f1a5a3c443d1878f03a50016000825f146d000606a8083046600f42be8001048a2e1a000cdf9000a389c1298e2d0c9608cc2d0808301aa0004683810507aa378c04780b50ea21ebc14e81ef03f24a0c6e743d58afa00f413390b303be34b4104889e800337e432583ff111a387c0f782090ac2373c2c485ad1036207440c87db03c600041cf4253846616840028e27010603546fc92af0446091413a8eef1a0e0f245578e1e8467020c3018db71bf208cc71681ff000a389c1298082846736dc04185a10bbe00142c88653046609146d08f8d115642cc1f784011e2e0724377862f0e1e39cc20f8e5f072e3d1a119cdf901aa020c2d0871b1b9e07c40028e270466378c1ea8d07005e041405c874f0e961e3c3cf8cb50a664bea1eacdf90e36373c0f8891c846716840028e27010603546fc91771a0e00bc08280b90e9e1e3c39a82331a5a1c6c6e781f107a91c6e2c8871a846707246488c9500b2498c1198f0b1b9e1bd40f881bd1c3e0e5401f8eeb1da116860028e27010603546fc8e350c8616841228603007a15f40ef81ef0412373c3d88de31fae177451c47b18afa00f40ef82091b9e4abc71691771a0e041488a8d2d0822222a2d0c0051c4e37e471a8643010603542d087e91c5a250c6f185dd0f620ffc4468e1f03de08242b08af51b9d250e0028e350b421fa433780831c4e37e4321826714751fa60028e27010603546fc944d255e378c13a87b18bba341c91e8105011e1fa43d245a1800a389c0418df91b6e168471681ff04a7094c4a145a19b6e00147138df91c6a190c2d08d2d01fe26e4a288dce8b4300147138df91c6a190c04185a11b9e) (ReplayFast.packedGroup 6 0x387c68380691bc609343989191037901a62ef865704c2205c6fa86ef0dea202430c401f9b6e0014000803100da01a46e78051015e389c00f8de30142341c12689730e61028602880290cae0ffc1398e1f0ade0e7c3f1874900ea03cc6c7838b057d007e01880050002324464a81c904c2494c8bb87b7225e34b4683801f01421ccc2b8859121aa22aa057c06d1b6e00c41f883f91c3e341c2b780af1bc60934398919124a902be01883f91a0e0fd400285df0002195c6488c9504c2494c3db88171bea34b405086ef29ae1cca034c06d000a00c4000859d123e0f840578069041a07a2057c001006200142ce891f0cae0fe47da84351a0e34b47c28732806300140008e33015e38b42ae803b1a0e02dc1c781ef0b7e33340188e27080e19142c18ea929a60b941228acb1bc500c600280010b7e333405b838f03de38cc0578e2d0076341c098865d0a7a16846968de3011a094423887a50ea21e5c01888d7010d16fe1c781ef016e00040028e33015e38b401d8d07004a07ec6e7925d1d6e34b46f182510f2e3afc349438f816e00040028e33015e38b401d8d070aba0e3c66692850436373c2c485bf1c4e101c32285831d52534c1228de30bb242f22d6c81f0b5916fe9428dcf043604c432e853d1a5a16846f185d904a23b9a2d0c25b057914f6098841b15590e3e0578e2d071e373c00080051c6600ec68380250b4234b404680f50a7a02c22d0c001000a38cc0578e2d0076341c01280b7159a378c3cb853d8e9e133639a8522871f00040028e33015e38b401d8d07016e081492e85bf1a5902de0578e2d000a00046db80b71ffe07d43e640b78002001471980af1c5a00ec683802f04b251d43c887510e6202dc05c8de3011602343198d2d0382389c0818ccd1b1e016486788c88383197429e88a12922166486d403b8aba01546f181c10bb200ec6db826d099a07bc9928ea91c6e387c1c7854d199a4a146e785890b4115360fd89551b9d133601d8db704da01546f1855d099a333409192850436373c15e863724be25c2266c03b1b6e09b40268dcf07aa389c4d9881d0fb60864a008ea91c3d0f561f9829da852387a026c59d040a49740f48ea91a5a013470f940100561f8c3a4807501e603f45b482bc807701546f185d9049e039c66692851b9e07d49428dcf0b1201546f1824f0bb215747738d2d00b2342c20d8e270c8a17e4414878f0a9a00cc01d8d4c81cf15744b187910f261f8439e94010bf2387c32283f31c4d02be71980050002196c2c886211b9e0f5468384cd015e337c3ee8001000a07bc2bb87a31bc609440478025053902be26681ef000200143108dcf07aa341c32d8e331b6e09640f98ccd015e378c14085d90e621d2c3cf88151a5a045c15e40af8c42373c2668db703e63334000800507aa341c0178e3304b207bc2c8865b1d0e039c6968e73011a173405b85750e9e02bc70f40e79d0e0f84792811700b2228404f82c101ce10241c590e4899b000400286211b9e0f5468385910cb638cc2668db70aee087466f87a31bc61ed43eecccd12360f2420347b580a20094345874f0f2d1e8e12d85eb1f611e5e0478251016d1a2e75687451aa61f2470f83c11c4d133600080050c42373c1ea8d070b22196c7198259005e51d43c887510e6202e405b8de3011a3a1c696841b19c6389c2038103246a33321eac5910cb638cc44c8db700aa378c2ec824f07aa07bc0f98ccd0d1634b440a87a3015e133470f40af806e02ba345c12300724ca21eac8991b6e01546f1824f0b22196c1ea8d2d092e1e2c22a81bd199a387c11484cd879213321eac65b0222089c0e8c2c101070e2c58f40558bd60f52002c0011c6a020c0028ad1199a015471681d11b9e07ec1298d0711660094a1492871c3e1e5c1f8874d1c4e040c05842538b0e33341fc83ff1c4e387c31f8561127a50020e8c0551c5a0004041800515a233341378205111a3aa46838e1f1166158492c896f01e6389c33182bc80ab000404180050afa09bc71a821d03be3aa40238e1f1a9a0e3c02a8de3038217740e88dcf0b160b9c16a8e371c2a15ac12941d1800a020c000826f0afa08740ef8009252501560028083000209bc2be821d03be002c33088b1266a141c3778c96800b020c71a80011b6e001402a8e2d0d16373c0e88d2d24a6378c1268d0707f21c6c71387e10c7e208449441d19b6e0154716868b1b9e07d42b180831c6a49c43cb87db0e36341c01781d08e37158c1ff8e1f006e0e7a345ce3500aa38b42c38db70ac6001404180010d16378c1268d0707f20ffc7138e1f0c7e00dc1cf87d90fc21ffc41089cb0b5a34b438d8ffe8d1701547168db70d16020c71a800124a634b48bb87b71a0e022c0178733041e1ed471380f90c7e1044058875308671fac21947b58cc604c415e4733999a3ffc2dfc0f5122d01560028db70d16020c71a80010cc212746e780551bc6093468383ff1c3e1174666822903a511762b7803703e60144a13926c80ab00040418db70d1612746e786611c6a494c69680550b7e341c459802f0e6602c43a7874b0e6a1d5493880d703de07cc2078411199a389c09883cf19120f2c1c5845c8e6703d407c8ccd1c4e363c1c58c888b7f45dc0414141a53e333206ac04f01fa035a002cdb701060014716856301aa378c0a08dcf03ea247468387312322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c5a080b7054638d43d6871b0e8a1a2c03a802707431f944de40859c6637e42a28035010a2c220face331bf2151401a8b09192a32442e881f5199a4ce41e483d11c3e18ac6db8407219e030ca54908283eb38cc6fc8545000200d4584801d010a10d471a81198c7a02da042c0511bf238cc6db827b005211543c5879110321d1c9de8075121238d40838d2d0b222284713403583e207dc6db8ccd05ce0b9416a8e371a9a385433980850d8e0e841e480351c3d02166a68e370ba20f240fa40039bf238cc31b80030d8e021471686710cd216242ae81f9291a16ac696881b10321e7c08c85cf1b2a19446f194731a0d04662918ccc810b37e47198001003a17042a283a116121b4c66681190cb2389c2f78283007a2bec6968059010917be7138df91c6617bc57d8d2c8da717041d085450c6e02dc71a86591c4e041c15187ad0f1e3ab422a88d31b6e387c5c68ebc8743325464881f103ee36dc666803d0dae1b4c042805b1d05000e31b8df91c66000c71686710cd216240fc83a10b9e19446838257161209fc6ca89571a59173e6fc81f91c66000400e8db704aa2c2413d8d951a5a0f56762872e874318dc0018e2d1bf207e46668e330aba0e841e7cd070202009469843a18ce20f5471641f3999a38cc2ae8df91b6e09548e48962800737e47198001003a07cc2a28003199a046432c8e2715f634b456b8e331bf215142c8928d1c3e0e8401e9328874318ac6db41199c6637e42a28b090c6e000400e866d1c6a0f3ca2f8d2d023217bc01e828280071514584863700a202dc71a86591c4e041c15187ad0f521e3c3a2879f08aa36dc1d0868b00ea341c001826508e2378a2a2c24504ae095468392b91b6d07ce6fc81f103ee36dc66682e5007a15dc1738d4d1c6e07cc6ef928d0b9e07d670f83d108e612044a441f3992a32441e785cf1246228ca54859483a73b1429140c7848a031a098c4db1e0100be0e98e331b9e341c0f981f5005e36dc3a882ab1d524844203402f805e51d43c887470f6a333408b81311a5a151471347b581e6014403a465b80a207a20fac1d103e6074c6838e3303ea196c6db47518002007458641f584b22c2415782ad0a9907ce7198dcf03a6341c0fa875103e607ec0128db71c5a15dc6c787b501e604cc08d8e271a5a02343b18e350f46378c12894fc8f9b0e2c1604751999a24143a847b5970a0b020fac1d31a0e38cc0fa865b8ea20abc42f41f59b9e36dc0f981f5199a38b4332865b1c4e38d43b18d2d022e1d423d2c0ad13a91c5626c87148f2f1364871423389b644020e9c23303a6015412f8e331c6a1e5c088812b1a5a389c89784110c7610845e2479784be0af20e9c2330ea2044409581231c66373c6f18d2d1c4e33340e982ab0f2e36dc44c8e2d0aba07ec322925e8f2f093c43b41d39b9e000400e8123199a1e5c6db826d03a51e5e0f98b0c8ea730cc00e8a888ea3020c2a641d39b9e22647548e2d1c3e50a40e98ccc8a9b06ec6c742338466015412f80011b9e38d400e854d022204ac15b8d2d1c4e44bc20884211755153602a8e35013a097c5c080c71b6e011401c8e1f08ba3332119c233113200046e78e2d003a1d440958123056e199c666854d16191d461368ea91c3e22647168e33170200eca148667199a112ca2742338466196c719803b1c591d2e1f68efa84672e140008e331b9e378c6db8e35003a093c58681f303ea33341198e2c8e672ebc398c01d14951c6e2bb8ece8d27015498b8efc8cfb4d744e445a18b4238a229ec53d1c4518866958cd704b234622dfce7128261ca22d0cdb3049e377221fc5ef087e480a29ecddb049e36c229dc0fd1a410efe0e28fc91f1e0b5433e42918522290a092c3bf024913463e38a6c847b091411e44358aee3b321fac5170a750f3684681aa863318a401086250c463d8418c86f0877f041c0808cfc874316442bb85ce803f007c66380ff194502be0578d12871f00f496142298fea284a106c4d10922483a05cc739146502d605a8003017107a60128074824b32740828cd0816f3b149de40af81f632a2050c5970dae22d2034c2551c51013602e8039024a0f3201bc0371966080c6d9403783fe07f466440318ad2493c22a401f820e03ec693400983921be4a0f400581f63aaa000c001000a00c432b85df003e2b44137857d199a18640348e2d006e07bc0fd81df1b9e00249404037800200140188657003e09bc2be85df0c3201a47168ad1199a00dc68388b3004a01346e7805101420fc4713810301624d8403a40a180020014018801f04de2b4466686570afa177c30c80691c5a013414e8dce80d316441d040378432223200fc005000200c432b8c91192a36dc00f81ef011633349428dcf03ea38b42b883bf1dde488c1e883cf07921b4c7138e1f094e01a401b856f073e378c3f187530142341c1268730814300e409194a8811736dc2ef865700da07cc7ff88b71b9e16447878960803f36dc01880050002007c66680a11c4e01a46f1808b1a0e00bc12687310e9e1e3c65a81bd0ac6387c716822907923bba045d2851b9e36dc1398123011634b40578e2d0b121c6ca128e9c815f195c11482bc811709cc3574069806200140008c91192a098492991770f6e01a46968d070116141c1fd80f91156387c4878e2c814300c40028001192232541f883f907ea) (ReplayFast.packedGroup 6 0x38d431c81ef007606f40868b5d1a0d043671a86390002007412f810d225e04440958d2d1c4e10842088c28837b07bc000801d056a0aa4086811916a501365c2804c8283043408cc2591a0d0136000801d161a000c95a92991ffd00ee7198003009a00ec08c8df90c8e14e471641198076013431b8e330006081495a8e2d0c8a389c5c2820524220b0201dc04d1bc638cc0018db7049e00ec6fc827b0c8e38b410a8b0903fa050201dcdb7009a38cc001811903de08441078e2d199a18e471a803b1a0e039e23780e682332e146f18e331b6e093c0268637000200745a9828101860b02026c003009a081c02681ef1c66378c2ec8001003a000c6db824f0ad200c46fc81bd023238d20dec29b0f5a1ea43c7879f1621046610981ef199a0464073c18b1a59025e3d6878f24ad00c60f7820f00623332026cde3000200747198003012e01346fc951301ce09fc0df925d1a5a22fc0de879f1c5a1ea414d829f040603cc7ce8ccc837f01340018e331bc6025c6fc951301ce09fc000801d1c6a06f4716855d0b0e06fc14d85ad0f5906fe6fc8203199a000c47f838e837b4ad400140e79d522c2470f80e725724adc716853f04064a6c66640e789a6341a04bce331bc6000c6db824f009a37e413d8b09012b07f40ff8ccd253e38b2026cb8500020074001804d03de0254102820b041237e4a898ccd16a6046413f8d2d012e24ac3388e27020e241c4f440978cd200ba04ac04d1c66378c2ec8001003a000c6db824f16a60a0413d8211041e38b40738ccc809b378c000801d1c66000c0de81bf1bf2544c5a9827f009a497469688bf0f3e1ea414f80fb01fe3334713891b0ca101360de81bf00020074a898b531bf2378c7198c8f1926000c71a82e70e1a38dc0268c33187213d437e854d01e60a7c3d4879f24f2025c04a8765100626f2026ce3504fe544c6fc8e33192a3244336804d12b633320dfc003255206f46f1802f0002007471981bf1a0e09445a982af0a9906fe44c826d0cce04ac15c41bd80064aa4000801d1bc638cc6db824f16a609ec14085690bb2000c2fc8e351c66093c41288290f3e1e3c7888d2d02223c3c1608e2d0cce10fc4b18ccc806f00dc6d58cbf040237ca00fc01f038232fa02bc245047d000e02b82fb000504362ae8f271d1238d402280390f4d015e000801d1b9e38cc00181ef00ae38b40de8df90c8e0434683825716a60a0c10f8001003a333408082a3099a1eb2086c0571c5a38cc0de8df90c8e000400e8dcf000607bc0df810d03a609940f986af01e634cc69641d39c6637e4323855d1bc6544c0fa410d837e015c7168e33037a37e43238001003a373c00181ef1b6e09541ea8d2d021a15320dfc0571c5a38cc0de8df90c8e1574000801d1b9e000c0f78ccd045a01440df826503e648640798d331a5a42cc3348e35129e1d4c61c85d50c3e17dc23f8dac837f38cc6fc864700020074a8981d2837b000c1128003199a08640de8d0700ae38b4000801d1b9e38cc00181ef1b6e0964a3a8b530f260a0439e880108de26cc6968e27037e2a020dec0571c5a000400e8e33000606f4091821b00723a246db8de3049e2d4c154803b1c6a18e401741bd9c5a373c0de8639007638d20dec02f0aba07bc154803b1c6a17543d841199bf2000400e8e331bc6544c2ec843480af000400e84711bf238cc02b8d0704ae000c5a982210505015e2388df91c66000c02b86370c7a192471a8e2704420fcc70f85911bf2000400e8e33000607bc6db8255037a2d4c3c6827b0f562284696829901f60fdc6664057844238cc6e78df9092e34b4000801d03de36dc12a8b5304f6015c1158ccc80af15a412a8001003a00a408c8eab1c6a041c713865900ad125e000801d03de125c6db8223199a1e8407d8de305421eb439a93bd15aa38d224bc001003a095414d87ad0f561cd4409924324dd11c6113800288df51d43c8874728590f46695824b1a3d0f3e76b93bc8463125c76e41f3813a09945c041c18a7637c2057c0af1ae906fe0e0926282bf385c0818cf880af16444504035938e00744c3402f82be2932001c02f1c66373c6fc8003006a38b432381f900ae07cc58481bf1a0e09fc11884c71a5a36544368e34846337e40fc8d071c66191c7138105248a26b456b8d2c837f37e471681f9161238cc32381bf0aba09946f181f58bb22bd20f9c02f1b9e000c01a8e2d00ae37e471981bf007a0914a89825703be44a468341bf9bf207e471986471b6e095458940579bf207e471986470aba1624666805703e60f3c0fc8b0900a238cc32388df0aba16240df826505ce378c3868e370bb251045a485e31b5907ce6fc8e33048a544c12b80859a0e44a495b40579c6637e432381f2806b00bc6e780031bf238cc01a8057199a021458b86490c7a389c48d8e34810b015c6668e331bf215140018035161236dc14180851c4e0fcc1fb8e1e810b151404283c9122502163248b3480af000c0fa86c7000237e401a8e330a8a007404283d11c4e046471a871b0782387c02b8d070202196c91f8d5280af0f44713801d0a8a00d408c8e350e360f0470f802b0ace2c246478c9304ca0b9c6f18e370bb20e7c3ec87df0fc21f8c40c879f046220cc415944100ae11c40b685fb0a6e163404b84fb0dfa1a3c237933a886b03ec92343d180a200d42a2801d0c92)) (q (ReplayFast.packedGroup 6 0x74a428f8d07e60a6470f94b10f5900162c880030bbe15c46fc8ccd1a5a03ec02781ef192a324400281bd022607240b0855911561bac2838df48227164400185df1bf2000400e8de3022609147c688ab038a0502089c1e30a6a491a002cdf90b22000c2ef8571199a03ec02781ef0032000400e824f0b92044c0e481611156141c1fc83f1000a00842ed888082c3000400e8003048a09ac13381e30532341c6db853127d21eb2089cdf903de035e00183f9040100665c28018816f141c04a406381fa03d4089403b999a34b4027800307e2070470f4019999a000400e80031bf2006431b8063007607f41018db71c5a2234329865f1a0e38d4713805d016e34b40e38de31a02177494b923c816f18dc027808d0822035c219875c8077018c05b803b00c6006431b8df9199a000400e800301f6062c71a816105421eb43a282351c5a2c1c1a5829d84ce3aa211ac04f0006197c14f8e26831703ec02786370002007400186551c4e0a9414f40639bf2333400180630202041c089cd0707f2389a031c18b1c6a02dc151806303de006431b8df9199a000400e8003046a38b43378587053a000400e85dd19160a8468387a90132044c3ff8b5901d5062e151818b016d0a8e0f780190c6e37e405b8ccd0002007469680fb05450d2e6db802912110a963a387af05410a8e15087ad0e8a242401482071b6d006605b82fb25420062129c4b32129006617d8df9199a00647168203016e000c69680fb255238d43208b07135a094c1f8813882c337e40018de302c2322c4468d06853b378c14dd115038e09140df8db68413341c122810d811a1d6c77140a19bf2000400e80031bc6024c06b87550f520a641fc8d00803302dc64a8c910006165c2b8801903de02842e54019816e165c6668019021a08247648235842a02da104cdf91c6a389c32180030ae2165c6968411042a2cf421185cc821b165c0868d2d042a3b22086c0030ae2165c6fc8001003a03ec10a85cd04121d1c3d7810d053105866fc8001003a378c7c692688033000c10a8018816f33340018dcf016e0a6c15b86570cc60acc3308e351c4e38b40fd829d1a5a494c6f1823502c2341a14ec0fd13490a6e05b86371b9e3334000801d000637e40fb829b1c5a0a7471a93bd10321ea4150810104a6341a14ecdcf199a02dc6fc829b1c5a16240fb863700a2000400e80030caa389c0838d331a5a0a940f1429b83ee000400e80030ca6197c71a82311c4d08d60fd8003116634bc11a8db7048a3aa414e422180060fe46838ccd01ea344205bcb85016d0586001888d04e63c646db804508ba387a05bc2fb1b9e3334000801d1bf207dc1108e350b164ef4118879d1c4e20040b08e2d0c8202dc14d855b24ed05866fc81f700a2000400e80030ae2058414dc003021b0fe408680028443373c17d829b199a37e40fb80510002007400182211c5a1624152834b1c4e041c32582a324c20a7a1a5c1f700a2000400e800302c3078c080816083c73b7c0f142a5848a42cc7c68fc71a0108866fc81f700a2000400e80030442389c083822b12620a7e00187c900ea341c014888d1b6d0a6e6668df903ee000400e80031a5a03ec14d8e2d0ae2097c71a93bd0462206471387a905320fe4086cfd7021a368214dcdf9199a03ec0fb8001003a000c397879b10321d1c3d482990b1e3334a168d0684bf000c2ef8eef0b222582127c1f70782082470f87410e8600ac40c87db24de14c41cf423f80a2000c29194290f36387c3a383ff0f92341a118c107041d08ae6fc8003048a42cc7c687bb1a0108862ef841b21d1085e2b88591279a247a109c3f10539083e32183ce84130f04484802b1c3d0806000801d1bc6340411841c784ce445200cd2930032165c78e85710b9a13040e385df08ce49ac7e4945283eb1794133857d1f6107b668f824d1a3104960928c9c828315f40a0855883a7177c2c884411ddd0706920940082831a6c7744125997a093465940e7824a039c0a041bf8ac600a4755417582b205d20dec39707322572092c12519ad050669080f91be102562f28095102d049667a80ff19f9043613385e51f6100fe1e4803f0b9a233490d859281cf041407b8d26812b1bbc6fa408599b633ec2398d0480bb049465f8cf5020637c2026c6951dd100c66ab8ce4800b3d1c85240038006001410380032552000c018803ba54234b2018ce33000600ec0028eb71bf238d431e8001003a00c412282651a0e03dc14f87ab10261592018ceb71bf2000400e88831d5234b470f80850ace18f412b80f7288e3b2c14f4005809a0bec0268db71c6600c46fc82550076000400e800316a60a0c04e80950b3a18cc0028f250316359c4b5400583de38cc6fc82550ad2000400e8637031634b4002859d00ba07b204ac031000200747198df91c6a18f45d88e33006237e471a863d009a07bc6db8255000200740018669042e33347798454809b36dc71980311bf20954001809516120a0c0268df9255238d431e8b16809b38cc6fc856904aa4aa471a863d000200740264005800a333204acdb7012a37e2002c02900090136334866d24fe0fcc1a58d2d1c3e333407d8b78806336dc0268e33007600c402a8d070006083c66681ef01cd00c600182111c5a07bc01d8e331c6a175431c810d00620a941588140821b000c1088e2d1c66) (ReplayFast.packedGroup 6 0xcb43c294cf0ee603bc737911d15d1034613a869104ea0cec13a8273022603444a491a522b63e644d040d18676252473780d122b6310a068c949029e469427f8e6f070e45b4998915b067238ac05681810ee61de40778761041210b408580d115d50826607950315fd044e13a833b0412044c7378c4083fb05a41184113841209cc13a8e6f03fa21848f1844f0362044c5068a0b133e121c19689de8227478c0d88c55065a0ce43c28113160a2e543628f2f2239044e0898afd090e30320fec20904e609d427f894909f20a6c5068a0b03fa06c48b6852d0a56281421384951fb243ac4ef885106724f6c4df41fd92920cb40fe429b84e609d44a482091cde0a6c4a4814f065a0ce462a8c4f1c560b2423b429ba2da06c41968785299e1dcc077911d158d082613a833b04e6082413a86911cde25241968c43029e13e423c8b8317f508267378275041227dc4fc832d13b22e0c1f38949058a266a104c275053639bc14f91e303620a848f181b110c2109c196833904120a8c5768bf916f605a44a542a3a1ba187436e8f7b14ce50645b2420984123162150cc5118a62b9c422832d17e90a7e14d8e6f12920cb414f94cf02da2fe45fb94d117e90a7e3b987771ef61fc441b8c5118b227045fb429b9cde45b45be81b1096e25240a7836b065a0ce43b780ad03021dcc3bb80ef0fe220dc98a8aea8533007460f427584e600747378ba884e739bc522426b97062e5a130ce6f0005097e42a8a688457540c3af822a849f1b9c1854105803a041211fc4b51d72448c42d4235803a2902118c4af299e053ca65422b885a3d22110c689157d085600e8a4884272b6400e8a188423279400e898c84132bac1f38bf682271e14108868310a2082434188592066216c3bd86c502262bba108cab5137e104c5bf420f8dc2117c27b803b041e17c42878850841f1b8422f84f70d1200ec37f87f310b508264cf848513bd03160a780c4840f05c420340c58b722eda025c0c500950806257814f29962e3a0fec991141a267c79f89de83d30c245db41e39f322b7a0e9d0b32381071e1768a6283830d1c4a441bf8dba11dc0a4814f230e2eb20c5c14f2a0106262de8c1a82fb00741468a3682c31ad417c414194920bb452241138c3a10b438340f1a03e03c2086cbb51fa2053c52141058eea292206bc01d142502de00e8a5280a3007436e805128c902ce00e8a9b1ed22882050c0ff020a326204bc10319a9024e0a78188811700745274063803a2942028c34f142500ee27b934c805301cc4fa4005803a2892001c01d148900060028001005200645af82c0800300a40028019057633340008e2700a238b40028d2d0076013c0148003048a09bc6db8fff12c64a2414f405180a238d466680050052006415d800304e6018c68340518052097a000cccd000a34b401d80290032000400e800300a2022c16188cb13510146666800500060fe468380251a5a00ec014801900a238d404582c3048a09846f18f111d7e358a045d2110009018e001826104de378c95a88bd1b6d0146014800500323334000801d0006074c16189a904de022a014c019199a000400e80030052025c0288e27281a040c0be83d680a3025c7168005000633340148019000200741fc8d07015a2d4c1378db712c61e443f0940107e2387a01dc063000500a60028019000600a49298de300a208146db803b006901466e78ccd00a200a40f780050032000c5af82bf048a09cc68388b3004a02cc9b081e88077000400e82a702221f3c5a94029800a0064000801d1a5a02846e782111c5a024c71a80291c4e18fc2088c1f084630a2014c0050142373c1088e2d040a36dc666802903de00ea049c0050142373c1028db7199a00a4696804f03de000c2ef859d0c5e103c05b8de3012601d49248740816f098420640a183de025c7168ccd014208fc71340a1844234b204bc227000b00146fc8019199a000400e80971c5a080c5864097800a4ad46668df91b9e07dc00c8001003a2c34002c019000a03cc2a64005800a07bc6fc8ccd0002007400180971c4e02dc716864b0536028404b8e271bf202dc716864b03de3334000801d040e36dc7c681be816f0854050c0971c4e00140f78df900323334000801d1b9e01441188e3504562d4c05081611bc502860288001003a000c14c81e30f5a1ea429885350f1e1e7c92b92fb1b6e09d46834097800a006459d8034800b37e400c8ccd000200740018d2d01f6001471680971c4e192c4f48c1f02720ffc1eb4097800a38b46fc8d2d03de000c04b8e3507e22c1a04bc0971bf2333469680fb009e07bc000801d000602848059177081a103c10440a18b3a000c2ef8df901f6013c0f787950141025e0028e2d1bf2333469680fb03de000400e80031b9e2cbc1098e26800b34b40f78df900323334000801d000a38d404b820b016e389c3218bb0816f000c1fc8db7005237e407d8001003a341c6d0808d1dc61eac3a680b2812f37e46968e350006333407d804f0002007464a8c911b9e083c2c58e2703c6091406b85e5016e3e9a002cdf9199a34b407d804f03de0064000801d000600146e7820b021a389c04b900b22ee04e44f38e7327cd025e6db8df901f6000400e8de31f1a491c14c8533012d04360018df900020074089900b22ee103c6838da10219044e6db8df90002))) (q (q (ReplayFast.packedGroup 6 0x3ca48f283d90b4e009c02987fd00e906460288a4a802f0ce40df8b61002e0cb413a8261137a20147a08f63053e23e447b8b6d156a24040b68b8f204a34540a4867f0322252214fc339065a2d4419c8b6122b625244de88051e821f445c7867f02920a7c473810903222402130c1bf04c10a7e1768ab284eb06fc0c6833900a20eda130c33916b5091e9ee913e837f098413a8387037e0d7456441bf86720cb414f81bf070a0b8c17082df048d09d61c382751e8625248f5829f86720cb40df8385053d0a8ea538d9c853f0b8c17082df1ac2142c200945a84c3005c13082bf070e0de4196829f056e0ce40df82e305c20b7c15182479ac2142c4a483ff048d0a8e443892105810a7e14f8379056e35ec19c832d037e0b7c988429f910e456c4a4829f065a0df40d682a311760b0622982690de10afe15f832d174608c45ee42bf870a0b0414f915b129244fc403832d057e0a948728fb723c10b0614f915b12920cb41be81ad05460a9215fd13f100e3f2c4028f41096613ec0b49095030e032405393b302690a961768ace854744fc4028f631e82456c4a484fb02d244140c3814905361c1438086db0cfe1c9c150c4931f59098600b826100a22f5c049816d00a240244a4837908a6221c1348273922a1bc2134c5030c120eac3568c9f23423e8a130c09304e613ec0288261014e45943be885d27b62f52130c16d20122524196826119d20a841bd91d504ae09246ce82691ae50a8619c832d037e242a130c6e106720cb41c4837d04c217d49ec885b0ef645945c78149054606fc15086190bbe1bcc39442a19c1e09246f3426180a22f52049c051065a2e7a00bc33901262d84130832d00a2005c5c58b6d137a05b44028f410549005e8ad8949002e0de419c832d057e008416181cb0392360447540178672456c4a482a1137a20147a08503065a01441be81b7057e008400b88eb0581005e15f80210a061f445c7867f02923eb42418493092a0eac39386f109d6005c0d542a185da0ce40288b7284a312e41d3409384c2024c15089d113a60cb48ad894905da0de412842c38a060b0637886ad0756546a128c9d904a227da151c5032735094627a82bf004244fc3e886e1274a201433f89491e823d8c2819165171e1c140a4825904a2120c6d483ab0de1024e13082a301260b045de4093865a0b045df84f5227e20147a086c511822b3c1ae8092858302b417680cb029e0e8215fc62912ea10e2049c4f5015a024c89f8949100a140c7a093910302059c26781490f7a19fc7d68483092212541ca83ab087206ac00b86f0854701445eb805117b201440568093053325241768bba84c30ce41308b6105322e448ad894905da2dd214cc339065a014414c89bb136a26fc9d2894905da26da14cc339065a0a6467688051e820a8c5b6816d054b34544a482ed16ed0a8e19c915b12920bb45aa4299867201445c5915b12920bb45b94261853201441968261140a281c4ee89fd053f20bc27d816d0dc220147a08f63030e1c1414dc25713e109865ef829b17ba02b41968093227e252440282ed04c10a6e028832d180a319c5c1894905da312a14cc32d05320a7c27d85f505360a64150c05113990a7e1968051140227844de816d100a3d0468a894905da27da14dc9bd100a3d8c9ed870113be1a244a482ed13b10a6614789f084eb01445ec427380a22f5a130cf4122ca2fd2118d0e71379083e7cb91e484130a3401741bfa40216fa089c8611291043679f8948821705a42fe40d18dc205b43b240c5803a2ea2059c073145501be7088d0d049237a2028c05101a22ee4249919b035e06cc2288861016600744a4806f1fea0d0c8d48abc80df007419a919b03662ee425f81af018a01ba059c0d100a20cd48cd81b3148639bc9dc919b035e06cc737821280a30344228886100a225245dc84bf233606bc0d980b314d63e6456e40b3977212fc045405181a21144430894901a2466c0d980510682030c22880b3177212a40d784ff0216456c50b820f14a9042e05980d1233606cc0288341018639bc2288bb9095213fc00e810b041e295a085c0d1233606bc06b405180a202cc0688bb90926466c0d9845110c239bc86c834312921a248ad8a630d6a2ac2028c0b301a2466c0d781b308a221844a48689202201440868a6e80a3014405b40b381a22ee425f919b036602cc54b801d187502ce068919b036606bc5dc845110c225240598189092639bc08981890216308a0c4cadf003a2882089d0d9068646a452840b38166043461f410b9e722fda068c4ff01a212fc8ef84ff01a212fc29581b502160984737870b292a39bc6118a6317d20d940c58c1a8217044c06884bf241e53c4737810b0312084400e8e6f184a39bc25f90611c8238ac056920f0d72007460c8be90c3a05b437383530e42218c7a094cf0302526c60d4189a9e239bc14c410b94ee042c108411381a239bc089820904220074a788e6f046206241b28c30831339bca78823104e600740df818917d106fe00e8333037e2d4a139c01d29e20d946154231803a0a64612814f003a1b7423b8b530666062c5f442099cde00746114113930e39bc06884bf241e044c085c10b14f9044e06894f11499042e53184cb14e10346068827509fe10dc1c3852c81a303444e882750d22034413a8113234a09cc4a48e6f1882) (ReplayFast.packedGroup 6 0x123a17bc2f705fa09c44a4898b1ca2201c7e594bd05fe28a20c0cbeb14aa0d040a789bd100a3d0473f8611030223bc053839b080e112c5f442f785fa290c01180cb09e6394440282f59ec6348c2f88e7f1e820b4e0a788ef03020e6c34240d18582034400b80b681a3005c1608bb701a20b4c19c801716c50b4e06882fd067213cc41f92d11479034616984f30dc20b0400b84b3270a20147b1870501a2294a171c1ad23ee0b1a169c2451fdd0b1e1228a84858b21446fe885a858312cc39d408f89e626f4a53848e80e312ac047402380a2008c5ec8071002e01440118bda83230144399407180460644028802300e2008c0288bd50046024c19c802316b601440118a4b0d0641bc4284291987e007454d402380460a4414dc25d14a10a4600b82fd00460cb413e8a9b18e6305c41788051e820b241768c5884fb0cb45d292d114a1034614d93ac811f053c0684089802e2eda011c0230112023c13e86dd1ee621ac3ea834d003a29741998a3b06d608241b7427d869a1b74195408f802e02dc0114089a8d2008e00b80890046023c19c832d05222e841968a4106720cb413e8b50852313cc5308c1116de17d44de88051e823d8c3828701052240f2047c0170046023a153c169239620147a094cf054e4412047cbb7005e290c047827d16a50a9e0a4949901950a4633f82f481a3390c9c24089802e008c04480d1065a2e82068c339065a034414886dd09660ce419684f30d721dd44a482a70bea348c428885b10ae3dec7d088110e320bdc28e42a785da2d92148ca5f16da09f64de8e750d0503461968c1514c21ad480e894905da2fe2044c023002e00bc25984f301a202241998b530bea4ff4691408997da2954a6880891291034661e8a6f0d6a40744a482ed184900b62d491668047005c01184b3270a200c4028f7b1ec641b47bb8be08047005c01184b3270a200c7bd8fea80470ce4259938510063dec8368bb6802f008c06880168047008c00b801d06d600b41a0949f06864114528402d8666005c00e8a41002e00745289469002d008e00b801d005a293a00bc02305fa005a0c4ca3313264fec54940bb89e63d92011c051175e008c16380bb14da06244de88051e820b0205dc2c70176084c13882e31baa298a109c2e1293102ee52184b3270a20147b18f41058e02ec109827106662d4c13e93d9005d09f6a4d903c817712cc9c288051e822e3ca4d80ba834344f490e864e8047008c0d0421394aa084c044c2ed17d1008e01182c70d7a351c13e808914c509f635384bb0db109c68aa80ca842745545f540238046068616386bd05c2436c52a8ed9029e52645f540bb937a20147a082c880470b1c10982e1060a0d040118a6d1db2053c13e402385a60b840a382e30dae008c2e094990112226c44e8f4a811326f44028f41058a306a011c2e10dae0a9c35e851508ca3eac24084d709b20e542ba8f4f21ea1c9c2e683c5078202240df83bd033a068420f8e870c5e15540118e7d014e09c405d93ad052235ea164c2c501950a9e1538a42858f00b45d9421385f6084a162c16d1a290b0e0848fb2858305a48828d15029209f6a4c8c2e842709f45a982ff042509f6016827c854f05b44de88051e82533c5d6427d86720bfc5d940d180a21cc2016c0d100a200b439840d180a21b1c00b8baf005b0344016806281a31b1c00b8bb5005b44fc40787d5005a1b1c00b80d1060a08b600e834506e1034600e86c70426024651b8333148100b63638017148600b4363801704262d4c1998051037244fc4038fcb102220147b18f4110061f0c80084f30a1224441b08c79172e1b840b687d104fa2e3c8b280d1061e175c34086870296053404882a6805b1b1c00b8a43005a1b1c00b821316a6023e1998b96805b1424279913f100609f44028f41171e05b40c3802d100e3f2c40887c320021f4434386810dc2091c1168343061e0c8c18582c70bb2023c153c4631e523a640b0427d87261184068422d8d8e4e944a4816d0fa219fc00b8051045a06ec89f88051e8213cc153827d03490a9e69e8ab8845b13cc0b6913f100a201c7e588110dc2091c2f887d10cfe1b1c00b821316a60ccc2318f290b4a01b4116830284fb125425289810e4d08b67a08187014e0754153822d04fa0b048788703092a17b40d542c189d605dc55c86332221083e1078b8e83534c6481241a7834e06a424a8ab884270b0410980628583084c00b8bb484270b041098a4e85830b041098245002e01441a086f505860d7c0bc90f1032213cc6c284b10a3e201c40788111f961f541bb8f2908c60a1c03685a50c262892161c0170582084c02881b90f82284a160c213002e290a109c017003a2ecc00b824506820b04161821306be1bd40bc90f100a2361441788071f96204437a835f02f2118c79485a500da184c181421380a20afc10942c38582005c122834100a206ec16188530427456c4a482ed04250b0e1228341060a0b0a013c6df004d0b0e41788071f9620444028f411006400407784fb003a05a43629105030e21fc43e814d0156001c84b42c1803a005c0288bae857f0634a50429f9e8223044e9427589f6481489f41418cfe1a241d78948802f005c5288017149e005c13a832d148244fc4028f630dc200ec0a04275802e0642130c155037f12e41d4405385da295a013d2ff08c6)) (q (ReplayFast.packedGroup 6 0x12548469155034f10944a4417f804e014c068801706ba06fc0bf40d1804e0bf40e582fb00a612cc27a89bd1006201440387c31e823d8c4088fcb02ca01b44e7824506ba005c0d680d1112e069c6068939126e2c9c231890103b632ba0d3c1a705e6153a0e5c027139e009c0e58ba0837f06b44e7402780a60d7449d8027037e10bc17d84b31e26201c7e594bd02c640b40a4894923ae2ce20dfc2fb002e009c17e842f223e201c7e58811100a3d8c73f81bf163220dc4a485d30d5219fc23d935d1e5106fe14a85d2834f05b48b286e10e0a08bc186402785f6014c01381a705fa13d44e892ff1349069e4de88071f960d7400b84f5035a0bec15582fd034e0a9497f902d23ca3cf44a481490cfe08c446788d1037e2c82152c01706ba06b417e902d12922e8c118ca59200603a47f2823700420b8a0d3c35d035a26f44038fcb127613d40d38be325fe40b48f28f3d11c623944a481490cfe06fc59c41a7937a20147b18f4109ea01c4370902512921c146ba867f034e191c31e80e11b0e404c6c5402785f60bf44de88071f9620444028f631006014c1ae893b002e13d428482a504620a9c97f89b1161221bc4388f3d27b21a1c34084c9004d0a9e84289de846326f44028f6309ea08c497f89b114362c22118c9bf0462282a152c2fd00a60d7449d8017035a05fc0e58ba305322cac8a086b512924f4c590429989ea4bfa0dfc1bf1201072e029835d002e06b40bf8419237a33840e582d10aae19e44808e55196d074e0a0890082ff05fc0e9943e80a7146402941e98c6e07a2143c2490aa109f62ae8af084eb13044b3424f802e181a123c0510afd08b60288788842b005c7814213802e0bc2104c0511f25071e00b8c94800f001c8f24191872212220c2c499167d060600b8af882fb005c9a4416f855e23520b3c3311fa503360288df881770524769894880a702ec02984b305fa26f417d8bdd100e2c5c4088fcb01972bcc0b240bb80a613d40b380cb09ea0bec17e80bb0199059e142801712c9034615588e8817726f44038fcb09ea005c9fd8b1901763ca2066c9d105f61acc87d89a48197275417d93fb163902ee0368000815302244e24093a54207940ad90b680c747dc00b838c80a7005c2e940239b7e005e0288023002e0cec3994023802e0cec19a802300a6024c11687d31f42018c35593be8127008c06580931f0612c4011801d0a3e1314a328a528127024c04580228127008c00e8017066a024c8318a608127005c01182ff067e007404980a9050e418c51f40a9803a418c51a4093803a02a404980ba8197005c011801d066a21ca05dc7cb0fa63dec7d08e5120da2a1a054c01d06e60d2451f934f1469024e170905880c7394410a4053802e0cec19f802300c60b840298ed30005014e00e805306ed018e00e820902fa28ea029c7d31f424f12011c01700460cec5214023802e0cec19a8b9702da13d400b833b137a20147a0818502920b247698ba8802f008c0288bd9002e014c0118be680a7008c031805281134244836405380462ed413e802380a60224011809300a2292c028829917062f5a048c16d09f60d4c36e906d10c63d043e28f6322ca093c41a8705015241d2044c2fd00a70644011c023002e02dc00b805300460224196808f066601445378b5302d2024461e82bf04ea27ba048c01701120cb40118053011e29bc27982a6811f288c00e8ae08113023c011c05301a2008c00e8089012201441b581b9256213cc06b834f1f123d9c70982c502ce05bc691825504ae529c1888317062631ec6738d5d1afe0bac33982cb1a721ee43f0874b1daa3642044c0d1046a008e8ba8023065a014c55e402381a2008c0658b96804703440298023172e290412282fd019a25244de88051e820a9436289c480471b7402984f30046014404480bb06660cb45a981b918fa320c63f84b3270a20147b18d230be2529c18a8317030229ac15f8a16830339fc7a0832d0a120b4c4a482ed0a0613b41ef873702d22b6205dc0d11482022402980d100a202ec06581b90a49032e19c8b50817703440448023048a0d0415b845309e626f44028f631a4617c44018f7b0cda186c85d8ba28113014c0c0832d011245d450b408980a6060401189bd100a3d0473f84f31ec6348c2f882d301960cb415382ed15b1014e00b8053016e02ec1968053011102ee029808f81a2005c5d340539f86084c029832d0176091c0e38051065a06ec1998b53137a023c403831110223f2c6c98e5905ea12541ca88e112a5091e1098053065a1b7427982f714d644fc1238803100e17c440882c685ef13cc4de8803100a201c7b188111a4617c4163cf7b00460b1c85d861b08c61694229866685eb0d0c196833316a6023c72c81c907ba0b8e24a842521190b1e029832d04262eca029c0d1172e02ec068805301a20ce4109802309e626f440188051ef63d8c6918ba3214642eca64861b068617c44de880710220b1c1c486690b4a118a109c2130175060606882fd172d02ee17b818112920cb436e84ab01761a245d9418185c60bdc06880230302034419c8949019b12ac36e8e51017620143448f4114be2db490380cc85c70bdc01182e3065a1b7427980511292318472880bb100a0bd43e342e385ee1b7406882e317da1c7c3de42e381a20ce44a486dd09e650145b68e5105c6) (q (ReplayFast.packedGroup 6 0x2684364899e8127099c132840a80970bf40c48bd901060bec0c48b150196012c0de81890d720bec1ac8093065e29640848bd7203a25240ee81ad1086076ca2541dd821229640bc89cd00e62eec79090b10972169433f81b7101a0984a2493290799012e0c4804b17b506f6525818981960084528808305f600845128359065e12cc9c288071f960084a5e8987035a0e32094ca9b22ea2882065c04b0252032c5258129854e012c509917514a5039651a91751421032e561856d17b5012e02580cb01c9012e1ad90d90d821b0c24986f500960cbc52c8f5705f61cb4072818905560e340ee8231036e06f44068b4315522d2c5188129161d06f608a8121025e0a0c0de8fce836f0b9417382d5201e3eaa0c4c1b715b503960258f5717ae09c4527404b865e0d6c52c86f5057e2524164847d287e0b1c11b82d905aa1ca486c86b100960c64308828301ca16941698a4b11da2f62072c67107e61612025c2c902f20d6c86c84990dea1ca415f8d6710a61b0c35884a109260b3c197847d05f60b5416b822f21e20b1ca1f89491b1a2284072851309de06240258251101a28b480e8b4484a31e6416d892c80973d5c37a835b065e4d0c763804b04a106260108e51100e20447bc818885b70e941e942d3929212b47288b71100d0b2e2d48bd485930afc4a4835b05f6077416490d90d620b2c5ea894904e2450454942cb85962f648ad8a4a859713c487d42c992922c54138914114650afe06582be858f0e2c42942bf85f6077416382bf05f61ad41648b150c9a2732164c6b5054e28943268986858f0bec0ee82fb06b61bd439682bf05f60aac11882c7162a16a47058f2103ee3742163c2fb054e289452884f325fd08c67ab835b0462174215fcbd5054e29320eec2ad002e0d6c37a831d0e5a436498b8a59045e0e3425284a10d861b0447d81b70c020774141810f024237ba153c01709ea146403682a484a3296435d423189720bf417d80171d8e14fc2b9897d04a104a61b3827108ca0bec25c933705560bf400b81cb274605241c6823121b24c5c25086c304a23f7c1ed862f1d0e04a42ef827e84a33b1c78d8250846313d48e588071f9620440b48f87096600844af807104610a96259877123950a8616d8fac84d3100c8bb84048397146401081cb040703cc0f040cf88a6005c3f3861128aa033c0ea86711bbe0e8ca1d41cb8542080c15281cb04e20afc417880301de425c0649053068609c42298447054e09a447e86f0854f09c48f68f2b17f1080e4de880301de43bc15089bd100e3f2c40880210a32005c794846305f6174c1018d3e854b0a945d282a1054a0a9a15fcf2b13b10a9e1538f2b04e10a9e01084f50a322fd497f82fb0e710a9615282a1096244c4a0442a5854209c401082a51e562baa152c01705421b1c138802112da0bec34f42a185fa2e8c17e82a100420a941a88374854b09c44b68bbc854300841388b0312da2ba214fc0e90de108c68a38be4845f005c77041e1836e02220e5c0211575012e30a90cf009506fe00b8e26830326ac4fa417f8c72380a0b0c6bf1fe105566568d7b020233a20a1c1e102c1033e25d86a7030103160dd8089802e363a010c089004226f44038fcb205a25240a18f2b0189022641d8270804f042480c402185f6008404480270153371433f86ab20222522013c0cf00420224013815509ea0d6415680a913a62c6c5f3851b1ce210ac9bc4155819e0084044802723ee0ab40748109124a1bc45f340e9802e15040ee860b25c5033e0448021002e033c3078dc501d20d6416c94da81d3008404480cf1b8a1aac4a4867f0c1e0ab400b82e7230640ac2f5866d084e053c74040cf80420224156802709ea033c1ac809305fa12cc5f191ff100e20447e580711635033e0108089004e0bf41568be3174a1acc4de88071022200c7bd84b30dce1c6430d86cf177e16943b54089804e008404480cf16c22c24a1a80111386034625989bd1f9a413a067c08905fa009c0108017019e42148268be6819f1464067943500220552067cbe317ce03440bf8ba4811300840448017019e3ef2044c2fd004e008427a808917c647fc4038fcb01d2274ca5e8b1a81d313d48ff88071f96204425982b701d209c2044c4b3011213d441f8ba4811313d40448c1282ab1e940aa417f89ea20bc14f880482ab16ec00c402785f6005c5c2802680db01b400c40cb802e11f47aa82d905ae0a82038cf2908c6032c0fd8dc6804f01c489f88051cfe20dc4a488071f96009c0548f291e5619f2074c6b30e2e0d64049801714b205e40d6877f1fb24704421849501b20554367912b02ca45fc2d2867f00da0b544068fab09022c248ed80450f6e33aa038c02705fa12cc9c288071f9601c4054c017238d01c658c94bd13a1009e00b80210152034417d82fd00e226f44038fcb004e2712068c35d035a52fa038c519003201c46c78949035a25b404340a985f60bf400b80d1170a2e9c2598ba322b625244de88071f96204427a90a30d662cc436785a508ca12cc28b802717323ca406580a9097201b40d69337179903464de88071f96204425982fb05fa005c2e9854f1662032c9688be4804f2e8c97e8b0a8043014c1ae893b004e2f7c010802705f626f44038fcb297a2c5a010c02700a603440bf89cf002e50fc11b835d14b206b40748fe50042) (ReplayFast.packedGroup 6 0x62401680730a02012c7f6932f17420d4c56281b1012347dc8b58799195500b60c4803700a602a428082fd03de012c01689df140a0d4c048899f0362525c820916b07961e64014818101a102464ef86e70a0221ec30e89fb26d627d2016c04b006e014c054818903820bf425a80910a0203a407681b122d600b44f941c1809627120c4c03700a60244054850105fa012c0c48073038231bc60a8295039a2c140d8916b18ad07361158c5f26d6315a0e0c04b006e0cf402980a9012206240e680730a0207040e7c1b122d61e6465641c180e63ca43b480ef21de1cfc4258b010b5207020e6c073182216a4794873f10960706366867f03990626048850105fa283425a80e9134606c48b589f881d34b2c8d391a9038102a601b8053067a012c05480cd855a183c1168dc50dda3df2054c03700a6140417e804b01520334520827715220d4c0748a1f036245ac53c416d999e0dfc66140e9852a01cc17e8e6b04562524541843710c103468fb8cce819b0a644c440a9806e014c048850105fa07bc025899514c22a6454a82bf00e607ac2d48a230362525c820916b07961e64661837f04a2333a048c50105fa07bc49d94b7297608241bf916b05ce4f52029c037012202a404882fd006e0cf402580cd02da014c068807303f241b42548c6110ca14143558fcb20f63eaa068c0d113fe00b44fe40d1804241ac076405380a603441324053840203a402989da82db00dc19e8091019a0bf40b68073031213d4152418998d64cb4634416d940605b450640cd85fa07bc49d86e9296e482c1bf821504e206240ee409185fa00dc19e804b01220ab430780cd049e371433f82e70d56462c8c1894918c20274319866d0cd2109c2d281cf03ce08a4118904f1f961cfc403884b227a1b345454231a2d22642114ca5f14b61ad4278918083cf2a3c1188994839f19a444281ef286a3d445208f6f039e08a45278987274e284a048c2fd03ce09cc048829903f20b1e25984b51515024654789951532024454a4299931e00b44c841e7927652dc1bf81e684e7296c4c48a5d096652f47e693ea8403305460689df180e10bc01084f527fe2b4a048c6b5012105b614c8a0881d3276c4f191ed1331024625885a920e64faa01bc091006e0e2c065c0511b1d00de17e80e9006e032c048804b02da2e945f3820106a609cc636916d03622c0c8d4894909fa3fe462a427380e60d4c373829504e60e040d88cc116061e6443d822b0c3610f462e4273994e14a43cc420184ee2f9a0fcc27320d905b65078a0b13c2459c1f385a91342281c4fb81b1232d03de1a9906d22ce07e46f640ed933e00b44ce40e9806e032c048804b01d203b40b684fb00a201cc3b6818b0292252478388611ca60b9c0b140ed8aa601441c681b100e62e9c5d18fed157503a64e2855300a203a46f682c903162522074c35313a902be1a890ef1bda1e047a087c522ca415c08080f703b633144968d24806f0244065804b006e2e948d28ac906a2274c88987831f964bf45f14037812246940658051009600dc221831d01d203b406686f106860e048f1919712921e6405791a9133503360e281c90c2209ea01bc0cd058e0e04165816d09f64694028851103de265c100894908ca12dc4308e53266e01cc3b681491e0e0b9c9ea83c3078200da165c05106a237b416491a912910b260288c8d0a2207bc25b88611ca64cdc6e481f7198a0f0c3cc42c7a34a01448f1838d12920d0c8d482c7040301cc10042c7933a267c2d4919e819b27145d1932f1741032e17e809101960ab41c58a4f23c625245288a4d0d12435c4c340cb8122012c06580cc83d739a44ca40cd8aa62904028838d036229445278a53108a284a065c0cb0122012c07481eb07024e2a065c0cb019a02420fcc86503f22d5a15fc995052a2a52048c083012109961328c0684ef41b425a8273907a2192132d32f180908c6278851a837b0d4c2a74091802e47340258231149606f412280e90c6e09945cf8bd9139a02445ed4265821209ca118d1f7046109864bb8a128463012c0e5823104a229448d18a528463012c0e5823103790946520835314a508c607481eb8212225437841bd809606f40f5818913e107ae0e580cb13e1079e0658d7a83bb35dc1658bd6837b012c0de81890ba506f60e580cb0ba506de20f842107723c92025d463009506264e6829517a9032e5268295130d019e38682e70505012e033804b03620cbc1ac8b1f0719019e17e804b00ce09dc4a4832f055606cc76d80cb03122f9c8498ac8831306248499195158d06268ad8be4819729445298a1304ee252452786dd0d123dc2033c2fd00ce012c0658165a96a2522065c067037a012c56d838b08da024e737844f0c2213fc31a4067837a2b6c17d81b71292019c4af8189029e46a45538aa880cf2b6c02582fb036e25240de838b07020cbc065816500e6053c73784ff010e1744049880d00ce32920b2c0cb00e612bc0b28a510e7e212c7ca8a4e8197032c4c341b787160e04025832f096e218472981b702c70fc441c40cb829e12bc06581630ed203bc82489d48197032c4ce409385aa3af41928093064106f60258adb070243642498b7d15b60e0486c86c309260cbc37a872900960e2c9078e870c5e0c842ef8ae28313213451a406783ce07940f5859f2456019c74740cb9346))))) (q (q (q (ReplayFast.packedGroup 6 0x25249c7814f1a99018e5ea8063053e06940f58b89158907ae0d880ca834b22a4028802d02c21bec0568c1109fe0a64580835902f206c412181a525d2339424a81eb2216474c4a44299915200b40b0818d0d8a1dcc07790970192316c7398c5280c72f5414c806317c200b40b084fb118241bc3b9406391522824031899c853f22a44e74299a3ee2f5401681b1060a014420c8be1060e1eca0fcc02d02c24cd47eb416780522cda042c02d11e600b4173801700161c343db808505aa0b9c0b34085805a0b9475482e71e8a005c0b081f90016010c3869335129202141c58d36810b35c46a28085049235042398dd883f300b447941919a8a021412b8d4b1c3a11cc718414b8bd601c2036c8a905fa2f5a011c06d115207e40a58023053206448ca89491e562b9214cc14b03222e240fc4191804607e40a586dd115228741ab8f711e9a19fc4a4847b14e9052e4548bd882130f9c0b484b50d6614341ab849b21823fec89691a709921b9437188410296122c36586cf0abe064201bc109006d0a0608483be84ff04248fd40098212002213dc10907e909de08483cc84e704247d24265821222920c2c109030905c6084817084c304247e4424f82121bc2123c109211908c60848696845b04247f1422b821216da114c1092605085608492d2841f0424775420782123e3a100c1091ec1069e08486f88283042442340d182123972038c1090ab101b6084806d035a07e48fb802109622944068908910ca2044895814100e1034608481f900da00848fb81ad14a2094444a8fd91086125406881a680db080400b8a13115226f44038fcb00da3ca2100d1ed03f32f9c4548bdb09e6472c4038fcb054e47948a081491292475c53e41eb98e2456c63741e79496294c526914f148d07762a393a880d336cc0348df283b7042410341d3805a35e40b041cf8a5e073c1248d0f18ea34220e7cdeb1a8611cc6f241cd821235b430c85550bbe3e920e5c01d112907060bc8cf2837b07240e29333230a05820d4c27b1b4e05820c5c1090bbe16646a485590cea1c3a0c4c53f23e5060626c91c482ff04240e4882282db1b74967416b90f209fc0b041638502479c0b0ca37003a2d4c17e8a3702c228dc715801d076e2d4a0b0c02116b5050e9b290c510ca19fc7e590a11e0d039614280e501d1046605e83e51a2d04367028e111c9a192c7244005800a2c3207bc0210e6503b60768dff1c0e18ec70440ed81da191431f8e0c81db05fc70040e99c7e190c3248e4a81cb19043258e4481a31b74a0240cd813e44bc74284ec817f0c7c89788b8817733ac78f8da681730b7415040af9d520bba054ce33023236da048cd651b3a09646744073a96a091a033c6451be5018e243810c80a713040b0404b949e284c52591ed14a500de2718d490b360fd2016c2fb005a2a8c01b802d067a0aac30b80c300cd00de025803703962c54029804b006e072c01682ab002e0bf45cf8bdb17ae154c07b4053809600dc0e5802d0556018c46c8b4511ba1ce4480800b017e005c0ed805280c7012c01b81cb17b200dc17e804b03962f5c039802d00c6012c01b81cb0352042448a81d280e700b400b8063035a012c01b81cb055624cc49a890103b602fc13c88272895018e02580370396005c5cf854f06a22b0a01bc02d006e06b4155806280e322544214053a656405201bc04b01720bf401b802d0556014c5468a9714420b1c87783510f064fe440887bf028601c2029c261149500de0258a40805b0bec01b805100e600b443093451ca6478c172838b02c500b60298337009600b4585407380a600dc016807301220bf40578949096e13f40548b4b02d62d3a054c051037a0bf45a680a9041d02be0c58b4f20e240b2048c07300a600dc01691a505fa02445558aa90316083c4a480a982923c1c33f81a881230bf40398053006e01440168351235225248f18381071602445a580af135d024601b807306a2014c8d4894923c60e2c01690ef0f063f2c3c087c51e8201448f281491e0e0b9c82b8b1a80e7014c01b802d00962cac0398b2d05fa2ca48ad8949096e13f48f0886516624222039c2fd009600b401b8053234a2a7c0b489a71652456c4a484fd096e4784590878326d64474591405385f600b45124037805a00dc17d8b14806f00dc0258053039500de52582fb006e00b40258a2700e60cf4307870d0cfe28ac0489435146a45a417e8a30812322444498a1101ca443c34e8a3080e7012c5138891112628cc05c8073058228d2039c2ad00960d7414f4053806e0cf46fb8270806f0bec01b802d0096014c17e8073164a2d0c5998091154a50d45a3906d10ca3f2c8f2902d017502461f38351168e46a43748215129101ce010827109ea12cc76c851f0292200c76980ef164243bc5504053806e00b40258985144e28b451784b319da251c4018a111ef650d48368a34806f00b4025803703960bec17e8b25168a2d0c5c18949276a2cca01bc02d05f60bf44c28a33145a28bc51884f3085e1ad48a0918112924ed4658402d809600dc19e8053019a0344054802d006e014c0c480730a020bf402580e901da2bf460681b106a60242076c03700a602a40c4802d00e603a4068850103de012c14a81cf05fa2b4c1a98e6f0ba21e64748816c81d30d5c82491a90f0625247e5907b2689034601b80530152) (ReplayFast.packedGroup 6 0x530c3558ebc80db141c16c806d25e6016e00b8c90807b00b401e807100b64c74036c0170615016e036800d0046008431881ad00b6001a038c00d00da18c40d68507000e008c010805b909e367a01ec00d00da22a401e80c900b6141c2818023129200840f3405b807a03740e2805b029a05c202dc05b00df0bec042405b801a00f402d806d005a008c0108631000e213c037405b805a0ac4088811f055e021420384050afa0f8c11b403d80da07140d6800d02ea05dc038849502b6091c0b88047007a04d41d68137050a0ac421380850046008401680071292213c02d4071835a23d2036c1ad001a10ec07083e118ca0eec0db817502ee061c2518f0880b706845284023804601b200ac1a502c1004607680e50c8e03a2006c01105420bbc00680cf1d79003600880c305420bbc006845302720e8c0b74011802a016c0e284530c1a046400681510022005c7ba807109d61bbc1b1827680e3005400b860d0a0e0b9c389405b8a0e183422982b5055e101c0c0932505be1c4a00ac453002a0ad4157805b00e236d4446813080e3005415b800d056a0abc229880b15a2198409b83d7035e01c400e834080e3005c6968e271c5a387c5608d0680b7005415a82af056e114c0e284a3094a056c0ac81db03ca15f42ff83470cc2195c12285a300e20a041814015801a114c0e28015035a05d409d813d00b601da00ad51701ee005203bc453001a05440e2807703460abc1a38130802b294422981c5001a005c05c8151002a043c43a82c114a605dc1238229035e082c5254177817a05dc9f74229827601dc0d1888d055e04c2105c4f3058a348c2f89512821f0714229800d021e06bc00a8a431496418c529410f82ea04ec09e92f100b7016c0b840b988a600340a8810f04a600340e2845302a2043c03b81ad017205e433685ff0afa145c20083ef045a16cc337407788a604ec05e80768173114c0e2800d02a2043c00a80b9041602f403b81af149629442798a411486294c97c84b3149e4f7c2e1909a8417114c0068139059619ba0a8c043007a04e205cc453001a02e41f280bd1cfa04e4165866b0bfe08f2087c34703be15dc33540b988a607140068077035e03da03bc1751fb5005622980b9002a19b405c8015017a188c02b806b802e544a00ac0c1017a003422981c50a2e15f4200834707de01ac31288fb049e0b0c234833709da00540cd8fda80d707141a3824708a6043c03582290cdd01ae0068453038a0cdc00a807700d643cc7ed410f88a6082c33740b9801a114c09c85170172043c0a8880b055e01f475e415185c20b5a087c2d908ca140c20485ff05ae1bd418340b988a6003400b8139007a05ac10f8346801b036405c8299062600340878017023610047eb410f81b202e414c8313001a100419d800d01720fec20082990afa13fc229831f027e399433083448173003428180b9002e0c5c087811b101605ac1578ebd057e054218bc0b9001a140c229831707fa0abc75e82b527110c5e22980b9002e101c088866d057e1ada0a9c01d004230d205cc0d901ba071417780490171003619e833f001a0d1c1a482a1065e030c27383e3002e05aca10822f0a42067c0a9816f062d0d2619e833f001a0d1c22982af03be101c2bb81110ce10d1e2be81df05310cfe06c80dd08a607142228171009200f4203833f056e19847f4834587ae000c1eb8a430683008460e433f88a6071406e817101b2111402482ef080e005c06c83131fad0cf606c80dd038a075c05c42499bda33e41248dd68677005c15a8fd68673005c7eb43378a2e11ac0c3c1c5088a05c40c34253843e04e2122c4e709b2010c0c3c049080902e60a68444804f071401380b9028d053617282d5028d05262b08587263d02ae0dc813a80c701942224007949a00bc03184f504e200b4122816922ea25e44bd91cb20a6094c4018805100e40047a088111f9644140c38149029a02aca4c8c6f06a2001a122c02f00c600845624241848a090219ac2451eb90cce1228eec839b09140e641dd848a0772066c245019902be12280ae817f091405f40bb848a02ea0b0c8ad02c10cc674b81608127024c0b0432f8be60582067c0cf02c100b6016816081030914040432d848a35b2195c245207d0c8e1228cb8812b091404a431f848a4ab218ec2450a850c6612290ca80130914004431788b6058218ace4102c10c4e12287b6862309147d8430fa37205820b7c16f02c10c361228f8a861709146f04309848a2e02183c2451be90be61228f2c85ef09147d342f5848a4aea179c24526690bc6122911485df51540b042ed848a35f2175d46302c10b8e122909e85c30914a1842db848a504a16cc245225d0b5e122881685a7091499042cf848a445a165c245255d0b2612292b8858f091495f42c1848a480215fc24521650af61228ea28577091488542b9848a3c9a157c2451d510ab61228e84855718140b0426f84de0582136c26d02c1099e133816084c7098c0b0425b84b6058211cc23902c107560ea816083bf09140ef42a9848a0ae2153c24505750a9612282bc8477091411d42a1855e058214fc2a902c10a66308816085070a0c0b042798c2a0582121c27902c108de122861883d708dc0b041a58c2e0582061c0c302c1018e5268bd500c622a44e78e6f18a200b40b08051115202b46838f2d2906)) (q (ReplayFast.packedGroup 6 0xee03d803b0056003c22780710dba01cc4c5811301421a247b8898280e7113c01d8071232a044a038c07b007600ac00780731112264c4f680a10212268201dc02b001e00ec27f94f100ee01c450687ef187901de007803b09fe01cc50787ef052101c6007803b089e01c44ca915b022501c6015803b09fe1fbc5378071011e05a4804816480e313fc7f4402b807602dca78808b00e653c401d809700e60074528802b2a1a0412015c01d130e003e8b6807100e6028414d800f089e2184737807129e2028403b8003129203bc531400f801e39bc03880a101e6014414f80870165003e049844f001e39bc02880f301ce020400f400f801e00ac14f809396fa00ec25b8092805701c422780a1001e0a6401580b8816702cc66640b99cde02cc0288ccc8057433c496400f80e2028407984ff089e0144a5a80b90576003c496802b1cde03cc15d90fd0d1a0f8c05f80b381e60db400e80b2817f015c092402b855e0d1c203400f81e601c405c82bb0332067ca5a84ff089e144400785271cde123486f90fd019a139c028832709fe113c293848d03de01c4050803b0c6e144405f8163024a198432b8ed1005502fe73781ef00e2028401d844f0c6e014410e8ebd080e195c666802b80a2057c43a80ad1a0633fc0158cfa801f03cc05c82bb00a2003c05d82f12309003e02880f300e202e415d8199033e52d427f844f001e149c73790fd09ce0c9405f8326801f03cc03880b9057606640cf94b5001e00ec050844f00a2017411180d7013e0afc072866881af03cc15d8249286621d40ab80ad1292053c66d40b980e2066400780f31abd003e227886100e2038c22783e10c4e03cc27f80b9001e035c1848319008a099423485130cf619dc10940d787c213fc22780511fba101418983a51d7a461432b820c81730f8427f844f057639bc87e40a1836245b2038c0f309fe113c03883e11cde02840168b7d10c2124474590a90171028607980a080ef01dc61040b9857643f2038c07300e213fc3fb4071a9e2113c4308e6f00e210544a484f701ae29e2038c0f300e245b401681b480e3113c737886112921a240388a44807745b403d80b906d606d405c801d29e2293c05c801d00e629445be849321b603b405c844f10c213fc7fc8051003a389c5398a570dc200ec11f885d020e40da076c0b906d601ec27f8ff9042102e605c807b29e2274405c84ff1ff253c461084ff1ff2110ca78844f02264694527841509f2035e0a7810b15d102e6227886109fe3fe403980b91292035c0768bbf01df1a2403840ed96fa113c43080b9129201ec24984ff00e600b407690db04d62ed206bcb7d089e218405c894900f6124c27f807301ae03b44f690db0d124b5c4eb40d7829e13e422191a522b626845e4810a817302e452184ff1ff2469450c40b980f62df4254849309fe3fe4221844f00e602e40898f5514f613dc34487f501ae0e6c23a87ed01de063c0b98a5681af2df427f8ff900f6124c7aa844f22da00b402880d7064603dc016840303020f9439383090706074a07bc6090702093a06bc86109fe01443468407080a139c393838303f102e60c6807b014306d48b6407b89fe1fbc03d8a4300e613fc3f78fe9089e218403d89490142456c0f140a1a9e201ec27f87ef176501eea78801d149e13fc7f480d701420c1403d40a1803a4f22026c04d19a2028405c40ed836a14b205cc0b91941025e00e8a1314a629445278143003a293c5288a531492506c509404d809a025a074cccb197e095465940e585e6099a015c02b0291034e10783288143028477c8cd081a350a467840a19df20282067c591029502f61788138807f15d401f40b981fe03e464d404d81fa013204bccd9020e025a051c80d000901de00e8a7880e3053c34c8e79125d013677c8cd901ea33da01ec00105da37e2013c00d002e009c01e843b01c20f8463283bb1f5e128c1dc81b70c5a05dc2ef85e7066e136c28181a31d7a101c06181272a2500f6013800d0c61009e01e9517001a001c013801d004230dc026806d802e38d2026c61b0c3a35ac6134027801a001c013861b1ad6213a01bc57d0665009e529803d1486009c36e800d000e545c01e804d006e128c6328a4b09e6291c25984291c790136a8b8a4b0dba05e443a871d10d23e849f84037806e001c026880327e1013636e8f7b0e3a0d0c0d580c901c2034c5234037aa2e292a013d517004e00f40a98a50804f545c01b800d000e009c14680171bf201b40268017001a2b44000404d802e141c0e287110e1a3694a8980711b6a02f40608246806f005c0264027804e00f43994027807a0084537806d0a0e005c01b8027009b0694061830f00e21c3201bc0170db61b9c3878a5505ba0702013c03d00420134535806d0a0e00340e2807703ae076405c843b01c24f841f08c6507761244250802707d200da013cc6509220f847d7843b0776005c0e280bd014605c40138ebc817329bc003825f14ca42e421488691f4244f44a4822b14c5028e28381c5087603849f083e118ca0eec478818b092200de01b833680ef141c1578a2900ee176c44688f080ef29bc003825f14ca42e4214886720660a22026c017007a0714350804d0e1a034417f82af04ea298a038c4e70a0e1c24355840b29863af2036c50700da0694061826305d61c3418780a30f2e) (ReplayFast.packedGroup 6 0x11c08281250215011e033802d05f60abca85894902ae021402381f1055e05ac05f82e3039d011e033802d05f60abca858157010a04f41528949005a0abc1088191008e48b40ef854100f50846042802d0b024c9c0ef800b00f507c601682fb054a055e0078067805a0bec0ab857d00cd055e016808300d607cc083407b80f605aa033c31f02ad00c6018835b0031012e042801905aa1bbc0f8915125ee141c17f8fbf0cfe2524808804a802f005c033420d802e25aa066c0170199082e00b8620803f005c00f4209802e16820fec0170a7900a600b802881a7005c069403d802e00f20fcc0170619064600b8190837b005c0de40bb802e02ea0f8c017238507b600b833080bb005c02e41e7802e0c920b5c01702d5079600b847c83c7005ca1f41dd802e3892015c0170055076e00b92128077005c01d41d9802e403a0ebc01719dd074e00b8da2839b005c64341cb802e33fa0e0c0171b9906de00b8cfa8367005c70f41b1802e37620d6c0171c3506ae00b8dca8353005c68141a5802e32120d1c0171b6d067600b8dae82c7005c0b1418f802e06a20c6c017064d062e00b8dc2830f005c64e4185802e33920c1c0171a39060600b8d6882f7005c65f4177802e34a20bac0171a3105ce00b8cd682e3005c194416f802e0c82091c0171979038e00b8e2c81af005c6e740b7802e34b2057c255014d00ce00b95130059006600b8033005a0064a8982f5015d006601980b701ae005c01681090032048c10d810481af005c05b802d050a0b1c0ec82b3007902de00b8033016e00b2019c083005a0b5c00b802d01ae3f5a000c0171b1e00041c580e28003005c0198f8d002e05bc0b480330002466c093920c82df005c0b480330d463e320b4c017006618347c040e3819e00ca000c01701c600020b3c017241900ce00b81a502ce378c00b86fb1a9a029c6db8569118e00cc7534167802e0694174870c82cb005c0004161879248d4a4c85d082bf005c301415b802e180c14c4159802e180c0164157802e00620a9c017015e2b54a894151802e37e20a7c017244a37cc0f88db282971bd42f6414986be09da06ac41101a9051ea17942c8287005c680413d801e22c2055c2bf015504d600b8da08263005c1e88d20824b00c4007800702620bf40924131802e39bc007802d0d8e174471689ab051e0a946fc41259cde059a08cc0171b0d044e15c866a8223005c7c0410f802e356a085c017199902a600b80a88213005c7fb4107802e02ba082d449065503960728a2481ff091c97840f982660a8a013c1b9004e06ea073c0e704dd006e00d82d901420ab40bd84ec81ef179411b40ef85b209a2057c0af1bf103b6166844480cf03b4324806681db38843238df081d314a475e40e382464832060c127054502be05780b9802e341a057c257014f005c7194063828e09dc031827a810f13dc368406f84021c92034c4c10db24c3c103405185d21b62020cdbd1bd209346864039903a1f6ca0040318062469404b808700de028c028803900810146043806f014600c4016805107161a4c6ad40419152021c03780a3006200b402880ba8073029c737800f005a01440608039008203a480d894905f617440b380691962060c74840a38086038a043ce6f09fe00c40288087005605ac0578ebd0126102a043c4ff006200b4028837f071602e4295933105820bec24981630e4e0abc3cb406f80de114427f8031005a0144051837f07161a4c9988d5b1cde0bec0438051199a0b5467080ee814701bc01880a3005a114402881f32a25028e2a08031005a01440d48241013a0af498b406f89fe00c40168051231214b4246849307160e047aa872709d6060438a858305a606a2018c02d00a2003c27f806f04120c7401881b307160e04076857b0afa2124051918909263d5439384e7080a0be4168938f0425028e01683f91b4100c6007802d00de082427f80510a564cc4296848d09260fe4051857d01ee1cac160803081ef00b428a837f016600ea037c4ff001e00b404b857901da478c29683f905c613fc295849305f64cc48cd800f005a01447fa830b1dee01ba076c02d296e0e040ee833304fd028e11b83330de61c9204bc00f1786025c051802d06020a92051cbc3012e003c7274097897e025c07b8e6f01da2f0c17f80870daa530405140f785ce025a076c00f0d7a12fc016913501da48cc0e640ed9eae025c02882e703a5025e5e182ff1cde22bc00784bf012e43d47a78ecf0a82483c317409781ee39bc457800f00a21bd437980f9097e13642938e8d0de61bd427180f71cde22bc07680510e460e0407f809706c103fe1c08515124e25a42ca40978a2a067404b85950aee09ca07cd45d1dde1c6c04b40f7915e003c11380f709b21f3474640f79dee40c2077c4c313b103b673782fd03962502073c21d054d039652682931485038e01682fb03bd01be037803a81af3f1c7c640cf802e3e32066c1ed19ad02fe2be804703bd02e63958729092625fa05bc0a905ea3e02059c2d906360282057c02d096e13f417d80ae81430b6416d8f150475025e91481a881270b6401640818392033a03dc057005901de32b821680e7127c0c24071909e001a01dcfd7048500ae675828280531364752400f8056003c27f94f1089e01ec01d89eb13223fe408980a1133e07f401482fb135d))) (q (q (ReplayFast.packedGroup 6 0x15401c809d023635ba027c01f009e05cc02a809d02360612027c055003e013c079809c80030004199404f803e00d404d810b0072010c0228055114e007c0608003009e0324018849d03de171c0eb807500ee1d0494881a8808b015408580430072229c00f80a7013201c4060841711a61f8c3a480a9016e0114105804f015a01d205bcf0f006202740eb81ef0f6902a605388d30fc61d2412c81030152082c787803103a607bc32d40a98ace02b40a340718072015400f80710139014602a8050813704cc0c24099836e09640ce4055807202a40218099003d00e6021801f0072015404cc6630cc2030202ac0b9003e042c04c803900aa039c021801f01820274079811f02ee34440c1405582160264021801f01ea00d402a80c10266060407a8d110231015601c80e7003d00e608580990086015400f80a7018200e404d81b7035606b404e80f31a21026e04e80f3023e026c6a987e30e9202dc0bb818303f6196a05bcd530fc61d24a1680ad83de00c204dc0d1039500e602180550182007c32e80a70132042c09e81b301c601b401c827c80ab04240538099003e15dc10e80ab0f46015433280b901ae01b40df8763026a02da02ac055003d026600f82051d6e02ac04c80f9003e010c16780c08133007c102804300620b3c33180c0812304cc048405d80ba0252048d19b02c9015610e8030808b03f408181728087010c00f800b0139010e00f800b0086007c0118091008a04ac093816501d201542ba83ed0325015605381dd00aa07f432282088123010c05481651cde1d9c75e407182660242025c071003a031a021c00307e2010c1fd804a80a3027400f404ba86e0592021c00b003f012c02183ff00a2007c0b2407b8136007453f401f803e010c02584012872000a028c01f0096000c22c80ad00f5007e021804b006a014400f80990612057a033ce6f0005014602183f90095010e0258067008601440f982bb014e02f40288035026203ec0a8405180060144737816480a30144025800900f602b400140bd82f6092c09140ad81824634164405188a60142025c04b020d0176280816480970ce402580bd00ba0144025405d80ba012c0948139057e19ba02ec04b05e204e432f805188a20592025c035009601740bd818705160a3c05680510287112c001413d81c6042c0fd80d6826b046c0444085829e02140e0412988b2000a074ce9f01d1044e25e800280d350dc00140338b82375435e84c1298200cc35280690a9209ca013c3b30005006600c802681cf0064073410580320972080c01909a1023e00c808e81df006412f40c7803207a205dc019129902ce00c817c8157006415440a1803206e204fc0190369026e00c8c2680a30064534404780322af200dc01906d1003600c8bb6801300342ff83ff0016002427584df09ca136c1838338801b002c083800b001a063c1f982b90cd900361f9800b02a619b2005c0090036011404d800d00160aba006c01b008a0034017810080370034004800f0466114c26f84e509b60424050817903c1003600483ff0bfe041426f84e509d6136c183816680170ad406340098036002402d81c71da1002600d800902be002c15a80468013006c2bd83f1001602ec0078047056a00340288bc7044616cc19c8139013e0022028c019056a02ac19c4047801e011a00dc00b0176006c10c8106803702ec054400b803202ec157800b08a60fc4154802a8017002c15780bb038e02a402d8ed080170abc05d8167003202ec38a80ef055219842bd84e309ba13642f081c906260b5c059801b0026002c0d380510223006418140538746000a028c261021e0144a4c810f0b5e43fc77f805320420572087c4c1076103be157807a81770ff41ff80ef0176070c08882af0252049c156810e822302ec1ff83f3056a04442c185750226063a094c2ad031d04461ff80bb07fa070c07783f3056a19c42d9800900d502ee05d81f307fe0444035412580322eaa088c0bb020b086415740bb87fe011405d83ff008a0406744811081df016c1f683fd038e13b2060c3d70005022e04580c081cb18c472440c587c2441c00140c180322eca05fc019046a2e5a051c01901c900d600c80348007000c05140afa2320d540b6401588a214040778014814700645d4409d80321a8a049c0190375001600c8004810b053c0c581ff03a5020e00c80f303760552025c151020202e2023c019018900f600c820c806737543128623040d00c600c82a6805f049c044402d80321cca014c0191485008e0178019815e020c16a80190046139c274809302e1008e05780830066012c01680230afa00a44588143007900a6023845305f6008c0578019010600cc16a802d055e07d40148404804700cc0168107010a00c405780830066012c023801906b200b414282b1056e0abc0038023080e102c213843b0a0625241388071034204a2042c0af0032020c01982d503ce05bc0ec804b005a02744588085081502760578019010600cc16a81e703b2011c0168453080a021617d82ae8067020c0168033013a015c2a080a28047008c0234033808e00b404280c1006602167e3808381060212057c8a9008d02160ac8067005901ee0af8066808f02241c58047005a04d4044838b008e00b40339177008e00b404180ce80cf054405781a2808f0bf401682fb00ce) (ReplayFast.packedGroup 6 0xa4019801f038a016c02481090112160c0ea82e505aa00a408780190d7a00bc05080330046053404780530186010491a807100a211141f280a5053a005a017c0a10176066405c806280530754088401f81a2059200dc02502c9004e00d810b0052004c00d801f03aa071c024858300b60714017810909fe032c0899051013e05e4123851309da0f8c1f6804501ce3c3403282612106000a017c3f30096020a014c01b03aa00a2009c01b03aa004c014c10b01c1004e0ea801b012a012403f805901d6004c0e280290046001414a802f0156001c31881051c0500be017809f019500be9479047000900a60e2800f0406024c07f401b805200bc06181d5009200a400d8347004a05ac0f580db001e007c0e28035007e111405d822e807f00a400d800f019203da014c08f005100e617382e51f5900a606181d50092071401c80dd008200a41a3800f02d607ac05080ab003100e6061801f004a09bc12d80290466063406f803909fe02841af8018807308cc06f803900320334059403983c600e200dc01b01ae022200dc0290186006c26d8179046609bc01a803980d2028200dc029003e071c024805b038a3b4401c803f00aa063406982cd01e6006a02ac0c304b607ac0bf8035045e00640cf80f0807f07540e380490b06016c0e280c900c2031c059825b0472041c2c98230807300a4061801f038e160c02d81c5007203240308065007e096c11c80350402028408984a6807f071c02d8ed1007d00e60e3805b003e3b4401480c3009200e401fc16b01aa022201cc0c304b607ac0bf8035059a08bc0f280f1017500a6017801f0052030c01c803f0092160c0e2807100aa534c0f580dd0156019c050405581a64fbc076403f80920714038820e805300a401cc0cf011100a601c8049038a00a4107805900bd00a60ea80c3038e00fc0e2805b0092007c01c850300aa3b44014810680bf030c119826f01ba218400c405581b2144c1f0805f041d00e600f81c70092016c0e29235011e01c410780550052041c075802f81620222014c0c3038a0344056825b01664fbc07f401f89b203d4017808f01861c54137802901fa160c0e281a700da1bdc37a84e7007208542cb8077083a001c7088cd3003e343201cc6f5005e00a404780c30e2a09bc011808f003200e2017c583038a069c0ea8049022a01cc1a3808d005e09b4338407389b203d42c1807b00e601d40b2407b804604542c181c5034e01b437b84e7042a10740df842f085a01ea039c02303aa01cc002808b0b52038a08ac143009602540b2407389d613640e28073278100a606180db005d008601180290aa604546fd821901c1007e010801e81470084051410180420402077c02101dd045601082508053008414b80288217003c084c0930111041e31880108043019c016802100790416011842727c210b400a410380da000a07ec57d0152099a07dc18f07fe00ea01fc03f02c103e6165800081ef030c01280db014200d203cc079013100be38a802f053103d6025806881d70f8407540f38172111204cc06d013103ae013841e80ff03cc03f40e781e603aa070c0f303a1024e0798092813f03cc04f4035827e00d206fc1370069037609d8034811f023c01a407d80fa00d2038c0710069030e061803481b7114c01a40d9887600d206bc11d0069035608d803481a304b401a40cf825e00d2066c1af0069032606e8034818f037c01a40bd81c200d205cc0d9006902de0908034816b036c01a40b1822a00d2056c117006900960128034815705e40a440a9801603da04ec00b062900de00580368137002c196400387b6000a04cc3d3000502561e1800281230e94001408f889a000a03ec07d000502362d8800280f316d400140778792000a03ac3c7000501c603c800280db0ed4001406b8982000a02ed27b0bd1013e003863100d901360018457006900ce17f8032809711240014017802e029a008c66b002101160268041827200d2003c04b000d002e00580410a0e52cc377804503f201aa022c04f0083071c022917700820002027c00b0a0e013c0b540558092083c7684051832e0152020c0410016033a022c00b0a0e016c04a83388017014401280ab008a0144005850702d20cd4a598663037d01560cc819b0281014600082250061013e19a94b28017000c0058025006201f4000400b884e0274055860d001617143eb840707ae0f94195404584360002021c10514a1007600e8a15028a023a020c21f111900ce0198002807335ec6cb864b1b3500460088022805f00244864025854202240968000803f009405a874f0e8a007c6e082871ba5007e0fb865a8003007c0008043005e03040958143013900be00f802f044e02aa017c001005e007a00aca47003a0492000c043021600e44538055008a013c0388015033a05d4028805d0182076c2b880010082023407a841101aa1d643ab875d1d5a1d343f5839f073a02c4218856b111d017600a803900a2013c085807102ea03d401a8075003d0146027810b00e200e400a817501ea00d402a801f012201142f28039002a06940e6804300aa030402e82f6802b014402a8043003e005404880c0802b01dc02280510bca015402182f7002a059203bc055003e02b4027810b00e200e4066824d008606c42b788a7028d01d60998d6e80e3011400f9253009e)) (q (ReplayFast.packedGroup 4 0x4400b82990736014c00189190c62002c04b810300fa003a001c0010012004400b83eb012200340028113019613fc14c927b04f20aac0de80eb004e031c05881ed0006083c2c8822c800b00240008011002e0a6400280eb017a00f2002c01100120004005800500fa0304006928b01f5001600080090016008c00880a3000a006c00684071232006482e808a80370004004800b002200ec8058084802b00b421480148023004406880888023019c00d400b8312152c2c88081123200742034009801200940148030801300040058009080e056c00580010012101c2ff860906720bc4009831080170004011800b021a000400580110136246401b85df01d600ec05a805680230004203802b02d6004415782bf0025002e011800b008617d40538571015203e401d40018186007c000402980fa0002010c4d509c2101200bc017080d007e05b8088803b00340b1401980d601e200bc00d0055004e03e8040801b07541cd8017022600e4025800d001f00a4002400d802e07540078013013a025c010800f004602fc00c8005008600341498787003900360078047001a00bc00f4029801e008c04585a929b2010c0148221129100be0578027032900a6045804312920404043401f808e03bc057800c8033013406680e8802f022400c8109038a) (q (ReplayFast.packedGroup 2 0x1b403b92990b45002e00380010012004400b800304f20aac0de806e800f002400180c50002004400b8299009d001600180c50012000400880170532008c13c82ab037a2434033806f000e005407240038012000400880170532001427f81130006008420284e907c2017400580988007001408980090002) (ReplayFast.packedGroup 1 0x80670211000604780110012001400680fb0006000400b8279055606f400382010016052c16180410026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31364 : (runProg 6 (evenMask 217) (s31364,get4 s31364 0) p31364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h27 h30 h36 h64 h78 h87 h90 h92 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s31364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,Z4896,Z1005,Z1005⟩,⟨(R u102 Z1989 102),Z5740,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2764,Z7674,Z2764,Z2764⟩⟩,⟨⟨(R Z189 u76 76),Z4012,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1146,(R Z5174 u78 78),Z1146,Z1146⟩,⟨Z2205,(R (R (R Z6291 u16 16) u64 64) u128 128),Z2205,Z2205⟩,Z2947⟩,⟨⟨Z365,(R (R Z4380 u23 23) u87 87),Z365,Z365⟩,⟨(R u92 Z1457 92),Z5309,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2358 109),(R Z7005 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4732,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u92 Z1657 92),Z5494,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2557 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1030 92),(R Z5071 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2046,(R Z5758 u36 36),Z2046,Z2046⟩,⟨(R Z2810 u23 23),(R Z7782 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4165 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1226 u23 23),(R Z5199 u36 36),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2238 107),Z6736,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2985 90)⟩,⟨⟨Z390,(R (R Z4410 u23 23) u87 87),Z390,Z390⟩,⟨Z1513,(R Z5364 u36 36),Z1513,Z1513⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7109 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3237⟩,⟨⟨Z767,Z4782,Z767,Z767⟩,⟨(R Z1756 u38 38),(R (R Z5538 u23 23) u87 87),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2617 113),Z7399,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1093,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1093,Z1093⟩,⟨Z2082,(R Z5799 u36 36),Z2082,Z2082⟩,⟨Z2847,Z7834,Z2847,Z2847⟩⟩,⟨⟨(R u102 Z286 102),Z4232,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1252 u87 87),(R (R Z5229 u23 23) u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2276 107),Z6821,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u1 Z414 1),(R Z4554 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1569 u78 78),Z5408,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u113 Z2507 113),(R Z7218 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4811,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1875,(R (R (R Z5558 u23 23) u36 36) u87 87),Z1875,Z1875⟩,⟨Z2671,(R (R Z7500 u64 64) u128 128),Z2671,Z2671⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1125,(R Z5147 u78 78),Z1125,Z1125⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5854,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2879⟩,⟨⟨Z335,Z4300,Z335,Z335⟩,⟨(R u92 (R u90 Z1345 90) 92),Z5276,(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u109 Z2322 109),(R Z6919 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z4676,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R (R Z1619 u87 87) u91 91),(R (R Z5429 u23 23) u87 87),(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨(R u49 Z2525 49),(R Z7303 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3395⟩,⟨⟨Z936,Z4857,Z936,Z936⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z5583 u23 23) u87 87),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2712 113),(R Z7603 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,Z4900,Z1018,Z1018⟩,⟨(R u102 Z1993 102),Z5745,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u102 Z2772 102),Z7679,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z193 u76 76),Z4041,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1214,(R Z5183 u78 78),Z1214,Z1214⟩,⟨(R u43 Z2222 43),Z6320,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2958⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4388 u23 23) u36 36) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1489 u30 30),(R (R Z5313 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3189⟩,⟨⟨(R Z696 u30 30),(R Z4757 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1665,Z5499,Z1665,Z1665⟩,⟨(R u49 Z2579 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1034,(R Z5078 u78 78),Z1034,Z1034⟩,⟨Z2057,Z5770,Z2057,Z2057⟩,⟨Z2821,(R Z7787 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z249,(R Z4172 u78 78),Z249,Z249⟩,⟨Z1240,Z5205,Z1240,Z1240⟩,⟨Z2242,(R (R Z6770 u16 16) u30 30),Z2242,Z2242⟩,(R u90 Z2990 90)⟩,⟨⟨Z394,(R (R Z4420 u23 23) u87 87),Z394,Z394⟩,⟨Z1517,Z5370,Z1517,Z1517⟩,⟨Z2483,(R Z7140 u30 30),Z2483,Z2483⟩,(R Z3261 u128 128)⟩,⟨⟨Z775,Z4789,Z775,Z775⟩,⟨Z1772,(R (R (R Z5542 u23 23) u36 36) u87 87),Z1772,Z1772⟩,⟨Z2646,(R (R Z7422 u64 64) u128 128),Z2646,Z2646⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1098,Z1098⟩,⟨(R u102 Z2086 102),(R Z5806 u36 36),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2856,(R (R Z7841 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z300,Z4248,Z300,Z300⟩,⟨(R u27 Z1267 27),(R (R Z5233 u23 23) u87 87),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u45 Z2307 45),(R Z6851 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z459,Z4567,Z459,Z459⟩,⟨Z1576,Z5413,Z1576,Z1576⟩,⟨(R u113 Z2511 113),(R Z7260 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4817 u23 23) u36 36) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1879,(R (R Z5570 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2675,(R Z7531 u30 30),Z2675,Z2675⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1130,(R Z5153 u78 78),Z1130,Z1130⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5865,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2888 u128 128)⟩,⟨⟨Z348,(R (R Z4316 u23 23) u87 87),Z348,Z348⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z5282 u36 36),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u109 Z2326 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u45 Z622 45),Z4692,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5459,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u49 Z2529 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3432⟩,⟨⟨(R Z985 u87 87),Z4864,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1931 109),(R Z5708 u36 36),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,(R Z5057 u78 78),Z1022,Z1022⟩,⟨Z2006,Z5749,Z2006,Z2006⟩,⟨(R u102 Z2776 102),(R (R Z7686 u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4126 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1218,(R Z5187 u78 78),Z1218,Z1218⟩,⟨(R u107 Z2228 107),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2971 u26 26)⟩,⟨⟨Z382,(R (R Z4400 u23 23) u87 87),Z382,Z382⟩,⟨Z1494,(R (R Z5333 u23 23) u87 87),Z1494,Z1494⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7052 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R Z4765 u78 78),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5503,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7370 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1063 u23 23),(R Z5085 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R (R Z2071 u36 36) u38 38),Z5778,(R (R Z2071 u36 36) u38 38),(R (R Z2071 u36 36) u38 38)⟩,⟨(R Z2837 u87 87),(R Z7792 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4188 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1244,Z5211,Z1244,Z1244⟩,⟨(R u43 Z2248 43),Z6781,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2999⟩,⟨⟨Z398,Z4532,Z398,Z398⟩,⟨Z1549,Z5377,Z1549,Z1549⟩,⟨(R u49 Z2490 49),(R Z7173 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3318⟩,⟨⟨Z813,Z4797,Z813,Z813⟩,⟨Z1781,(R (R Z5547 u23 23) u87 87),Z1781,Z1781⟩,⟨Z2660,(R Z7455 u30 30),Z2660,Z2660⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1105,Z1105⟩,⟨(R u102 Z2090 102),(R Z5812 u36 36),(R u102 Z2090 102),(R u102 Z2090 102)⟩,(R Z2865 u64 64)⟩,⟨⟨Z309,Z4272,Z309,Z309⟩,⟨(R Z1306 u91 91),Z5263,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 Z2312 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R Z484 u26 26),Z4576,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u27 Z1584 27),(R (R Z5420 u23 23) u87 87),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2515 113),Z7275,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3378⟩,⟨⟨(R Z907 u26 26),(R (R Z4823 u23 23) u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1883,(R (R Z5575 u23 23) u87 87),Z1883,Z1883⟩,⟨Z2679,(R (R Z7560 u64 64) u128 128),Z2679,Z2679⟩,Z3617⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3987,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1135,(R (R Z5158 u36 36) u78 78),Z1135,Z1135⟩,⟨Z2171,Z5871,Z2171,Z2171⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z352 u87 87),Z4346,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1358 90),Z5298,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2330 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z633 45),Z4703,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5475 u36 36),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),(R Z7328 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3439⟩,⟨⟨Z990,(R Z4869 u36 36),Z990,Z990⟩,⟨(R u102 Z1981 102),(R Z5719 u36 36),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2734,(R Z7654 u30 30),Z2734,Z2734⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1026 92),(R (R Z5064 u36 36) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2021,(R Z5754 u36 36),Z2021,Z2021⟩,⟨Z2782,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z221 65),(R Z4148 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1222 u23 23),(R Z5191 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2233 107),Z6713,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2978⟩,⟨⟨Z386,(R (R Z4404 u23 23) u87 87),Z386,Z386⟩,⟨Z1503,(R (R Z5337 u23 23) u87 87),Z1503,Z1503⟩,⟨Z2435,(R Z7073 u30 30),Z2435,Z2435⟩,(R Z3232 u64 64)⟩,⟨⟨Z752,Z4773,Z752,Z752⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5533 u23 23) u36 36) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7389 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R (R Z5093 u36 36) u78 78),Z1077,Z1077⟩,⟨(R u102 Z2078 102),Z5784,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2841,(R (R Z7802 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4200 u23 23) u87 87),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1248 u87 87),Z5221,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2270 107),Z6794,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z402,Z4540,Z402,Z402⟩,⟨(R u90 Z1556 90),(R Z5388 u36 36),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2497 49),(R Z7180 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3324⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4806,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u107 Z1827 107),(R (R (R Z5553 u23 23) u36 36) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2665,(R (R Z7478 u64 64) u128 128),Z2665,Z2665⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R Z5142 u78 78),Z1114,Z1114⟩,⟨Z2094,(R Z5816 u36 36),Z2094,Z2094⟩,Z2872⟩,⟨⟨Z328,Z4294,Z328,Z328⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5268 u36 36),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u109 Z2316 109),Z6895,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u107 Z551 107),(R Z4600 u36 36),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1601,(R (R Z5425 u23 23) u87 87),Z1601,Z1601⟩,⟨(R u113 Z2521 113),(R Z7295 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3385⟩,⟨⟨(R u90 Z924 90),(R Z4850 u36 36),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1887,(R (R Z5579 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u49 Z2688 49),(R Z7598 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3632⟩⟩,⟨⟨⟨Z174,(R (R Z3996 u23 23) u87 87),Z174,Z174⟩,⟨Z1142,(R (R Z5162 u36 36) u78 78),Z1142,Z1142⟩,⟨Z2178,(R Z6261 u16 16),Z2178,Z2178⟩,(R u113 Z2934 113)⟩,⟨⟨Z357,Z4360,Z357,Z357⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u28 28),Z5305,(R (R u27 (R Z1385 u11 11) 27) u28 28),(R (R u27 (R Z1385 u11 11) 27) u28 28)⟩,⟨(R u45 Z2336 45),(R Z7001 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z660 109),Z4717,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1652 92),(R Z5479 u36 36),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2553 113),(R Z7339 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3455⟩,⟨⟨Z996,(R Z4875 u36 36),Z996,Z996⟩,⟨(R u102 Z1985 102),(R Z5724 u36 36),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R Z2757 u38 38),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1008,Z4897,Z1008,Z1008⟩,⟨(R u102 Z1990 102),Z5742,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u102 Z2768 102),Z7675,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z190,(R Z4016 u36 36),Z190,Z190⟩,⟨Z1147,(R Z5175 u78 78),Z1147,Z1147⟩,⟨Z2206,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2206,Z2206⟩,Z2949⟩,⟨⟨Z366,(R (R Z4384 u23 23) u87 87),Z366,Z366⟩,⟨(R u92 (R (R Z1464 u76 76) u91 91) 92),Z5310,(R u92 (R (R Z1464 u76 76) u91 91) 92),(R u92 (R (R Z1464 u76 76) u91 91) 92)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7006 u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z693 u16 16),(R Z4751 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1659,Z5495,Z1659,Z1659⟩,⟨(R u113 Z2558 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,(R Z5072 u78 78),Z1031,Z1031⟩,⟨Z2047,(R Z5759 u36 36),Z2047,Z2047⟩,⟨Z2815,(R Z7783 u30 30),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z239 65),(R Z4166 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1227,Z5202,Z1227,Z1227⟩,⟨(R u107 Z2239 107),(R Z6739 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2986⟩,⟨⟨Z391,(R (R Z4412 u23 23) u87 87),Z391,Z391⟩,⟨Z1514,Z5366,Z1514,Z1514⟩,⟨(R (R Z2460 u16 16) u64 64),Z7112,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3252⟩,⟨⟨Z772,Z4783,Z772,Z772⟩,⟨(R u102 Z1768 102),(R (R Z5539 u23 23) u87 87),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2626,(R Z7402 u30 30),Z2626,Z2626⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1094 u87 87),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2083,(R Z5800 u36 36),Z2083,Z2083⟩,⟨Z2850,(R (R Z7836 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u102 Z289 102),Z4234,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1253,(R (R Z5230 u23 23) u87 87),Z1253,Z1253⟩,⟨(R u45 Z2299 45),Z6824,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u1 Z423 1),(R Z4556 u36 36),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1572,Z5409,Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4812,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1876,(R (R Z5566 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2672,(R Z7503 u30 30),Z2672,Z2672⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1126,(R (R Z5148 u36 36) u78 78),Z1126,Z1126⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5856,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2882⟩,⟨⟨Z341,Z4306,Z341,Z341⟩,⟨(R u92 (R u90 Z1346 90) 92),(R Z5279 u36 36),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u109 Z2323 109),(R Z6920 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),Z4680,(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28)⟩,⟨(R (R Z1620 u87 87) u91 91),(R (R Z5430 u23 23) u87 87),(R (R Z1620 u87 87) u91 91),(R (R Z1620 u87 87) u91 91)⟩,⟨(R u49 Z2526 49),(R Z7305 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3399⟩,⟨⟨(R Z959 u23 23),Z4858,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z5584 u23 23) u87 87),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2713 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,Z4901,Z1019,Z1019⟩,⟨(R u102 Z1994 102),Z5746,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2773,(R (R Z7681 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z194,Z4044,Z194,Z194⟩,⟨Z1215,(R Z5184 u78 78),Z1215,Z1215⟩,⟨(R u43 (R Z2225 u11 11) 43),Z6504,(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,Z2960⟩,⟨⟨(R Z378 u16 16),(R (R Z4396 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1490 u30 30),(R (R Z5329 u23 23) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7026 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4758 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u92 Z1668 92),Z5500,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2588 49),(R (R Z7367 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1035 92),(R (R Z5079 u36 36) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2058,Z5775,Z2058,Z2058⟩,⟨Z2834,(R Z7788 u30 30),Z2834,Z2834⟩⟩,⟨⟨Z255,(R Z4176 u78 78),Z255,Z255⟩,⟨Z1241,Z5206,Z1241,Z1241⟩,⟨(R u43 Z2243 43),(R Z6771 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u90 Z2991 90)⟩,⟨⟨Z395,Z4516,Z395,Z395⟩,⟨Z1518,Z5371,Z1518,Z1518⟩,⟨(R Z2484 u128 128),(R Z7141 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3262 u128 128)⟩,⟨⟨Z776,(R Z4790 u36 36),Z776,Z776⟩,⟨(R u102 Z1774 102),(R (R Z5544 u23 23) u87 87),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2650,(R Z7425 u30 30),Z2650,Z2650⟩,Z3546⟩⟩,⟨⟨⟨Z87,Z3864,Z87,Z87⟩,⟨Z1099,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1099,Z1099⟩,⟨(R u102 Z2087 102),(R Z5807 u36 36),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2859,Z7843,Z2859,Z2859⟩⟩,⟨⟨Z302,Z4252,Z302,Z302⟩,⟨(R Z1279 u26 26),(R (R Z5234 u23 23) u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 Z2309 45),(R Z6852 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u12 Z460 12),Z4568,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u27 Z1578 27),Z5415,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2512 113),(R Z7261 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4820 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1880,(R (R Z5572 u23 23) u87 87),Z1880,Z1880⟩,⟨Z2676,(R Z7532 u30 30),Z2676,Z2676⟩,Z3614⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨Z1131,(R Z5154 u78 78),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5867,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2889⟩,⟨⟨(R Z349 u87 87),Z4326,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u90 Z1350 90),(R Z5283 u36 36),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2327 109),(R Z6937 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 Z627 45),Z4696,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1625,Z5460,Z1625,Z1625⟩,⟨(R u49 Z2530 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3433⟩,⟨⟨(R Z986 u91 91),Z4865,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1975 102),Z5711,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2720 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1023 92),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2017,Z5750,Z2017,Z2017⟩,⟨(R u102 Z2777 102),(R (R Z7687 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4128 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1219,(R Z5188 u78 78),Z1219,Z1219⟩,⟨(R u107 Z2229 107),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2972 u26 26)⟩,⟨⟨Z383,(R (R Z4401 u23 23) u87 87),Z383,Z383⟩,⟨Z1497,(R (R Z5334 u23 23) u87 87),Z1497,Z1497⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7059 u16 16) u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3209⟩,⟨⟨(R Z748 u16 16),(R Z4766 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5505,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2603 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1064 u23 23),(R Z5086 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R (R Z2072 u36 36) u38 38),Z5779,(R (R Z2072 u36 36) u38 38),(R (R Z2072 u36 36) u38 38)⟩,⟨(R Z2838 u87 87),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4197 u23 23) u87 87),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1245,(R Z5213 u36 36),Z1245,Z1245⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6784 u30 30),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z399,Z4534,Z399,Z399⟩,⟨(R u90 Z1550 90),(R Z5385 u36 36),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u49 Z2491 49),(R Z7175 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3321⟩,⟨⟨Z823,(R (R Z4799 u23 23) u87 87),Z823,Z823⟩,⟨(R u107 Z1815 107),(R (R Z5548 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2661,(R Z7456 u30 30),Z2661,Z2661⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1107,Z1107⟩,⟨(R u102 Z2091 102),(R Z5813 u36 36),(R u102 Z2091 102),(R u102 Z2091 102)⟩,Z2867⟩,⟨⟨Z315,(R Z4280 u36 36),Z315,Z315⟩,⟨(R u92 (R u90 Z1334 90) 92),Z5265,(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u109 Z2313 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u90 Z495 90),Z4580,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u27 Z1585 27),(R (R Z5421 u23 23) u87 87),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2516 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3380⟩,⟨⟨(R Z908 u26 26),(R (R Z4824 u23 23) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1884,(R (R Z5576 u23 23) u87 87),Z1884,Z1884⟩,⟨Z2680,(R (R Z7565 u64 64) u128 128),Z2680,Z2680⟩,Z3618⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z3993 u23 23) u87 87),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1137,(R (R Z5159 u36 36) u78 78),Z1137,Z1137⟩,⟨Z2175,Z5872,Z2175,Z2175⟩,(R u49 Z2902 49)⟩,⟨⟨Z353,Z4348,Z353,Z353⟩,⟨(R u27 Z1371 27),Z5299,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2332 45),(R Z6962 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z634 45),Z4704,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5476 u36 36),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3451⟩,⟨⟨Z992,(R Z4872 u36 36),Z992,Z992⟩,⟨(R u102 Z1982 102),(R Z5720 u36 36),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2745,(R Z7655 u30 30),Z2745,Z2745⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R Z5067 u78 78),Z1027,Z1027⟩,⟨Z2032,(R Z5755 u36 36),Z2032,Z2032⟩,⟨Z2787,(R Z7777 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z225 65),(R Z4150 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1223 u23 23),(R Z5192 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2234 107),Z6719,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2979 90)⟩,⟨⟨Z387,(R (R Z4405 u23 23) u87 87),Z387,Z387⟩,⟨Z1506,(R (R Z5338 u23 23) u87 87),Z1506,Z1506⟩,⟨(R Z2456 u64 64),(R (R Z7081 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨Z753,(R Z4775 u36 36),Z753,Z753⟩,⟨Z1731,(R (R Z5535 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2613 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1089 u87 87),(R Z5098 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u102 Z2079 102),Z5786,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2843,(R (R Z7816 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z276,Z4210,Z276,Z276⟩,⟨(R Z1249 u87 87),(R (R Z5224 u23 23) u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2271 107),Z6801,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z403,Z4542,Z403,Z403⟩,⟨(R u90 Z1558 90),(R Z5389 u36 36),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u49 Z2503 49),(R Z7185 u16 16),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3325⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4808,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u107 Z1828 107),(R (R (R Z5554 u23 23) u36 36) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2666,(R (R Z7485 u64 64) u128 128),Z2666,Z2666⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1122,(R Z5143 u78 78),Z1122,Z1122⟩,⟨Z2095,Z5849,Z2095,Z2095⟩,Z2873⟩,⟨⟨Z330,Z4295,Z330,Z330⟩,⟨(R u90 Z1341 90),Z5271,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z2317 109),(R Z6908 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3105⟩,⟨⟨(R u107 Z556 107),(R Z4608 u36 36),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1602,(R (R Z5426 u23 23) u87 87),Z1602,Z1602⟩,⟨Z2522,(R (R Z7298 u16 16) u30 30),Z2522,Z2522⟩,Z3388⟩,⟨⟨(R u90 Z926 90),Z4854,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1888,(R (R Z5580 u23 23) u87 87),Z1888,Z1888⟩,⟨(R u49 Z2693 49),(R Z7599 u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3633⟩⟩,⟨⟨⟨Z179,Z4008,Z179,Z179⟩,⟨Z1143,(R (R Z5163 u36 36) u78 78),Z1143,Z1143⟩,⟨Z2202,(R Z6262 u16 16),Z2202,Z2202⟩,(R u113 Z2937 113)⟩,⟨⟨Z359,Z4368,Z359,Z359⟩,⟨(R u92 (R u90 Z1450 90) 92),Z5306,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u45 Z2339 45),(R Z7002 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3158⟩,⟨⟨(R u109 Z663 109),Z4719,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1653,(R Z5480 u36 36),Z1653,Z1653⟩,⟨(R u113 Z2554 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3456⟩,⟨⟨Z999,Z4886,Z999,Z999⟩,⟨(R u102 Z1986 102),Z5737,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R Z2759 u38 38),(R (R Z7666 u64 64) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1016,Z4898,Z1016,Z1016⟩,⟨(R u102 Z1991 102),Z5743,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u102 Z2770 102),(R (R Z7677 u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z191 u76 76),Z4032,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1201,(R Z5181 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2212 43),(R Z6314 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2952⟩,⟨⟨Z369,(R (R (R Z4385 u23 23) u36 36) u87 87),Z369,Z369⟩,⟨Z1466,Z5311,Z1466,Z1466⟩,⟨(R u109 Z2361 109),(R Z7007 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4752 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u92 Z1662 92),Z5496,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨Z2574,(R (R Z7363 u16 16) u30 30),Z2574,Z2574⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1032 92),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2048,(R Z5760 u36 36),Z2048,Z2048⟩,⟨Z2818,(R Z7784 u30 30),Z2818,Z2818⟩⟩,⟨⟨Z244,(R Z4167 u78 78),Z244,Z244⟩,⟨Z1238,Z5203,Z1238,Z1238⟩,⟨(R u107 Z2240 107),(R (R Z6763 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u90 Z2987 90)⟩,⟨⟨Z392,(R (R Z4414 u23 23) u87 87),Z392,Z392⟩,⟨Z1515,Z5368,Z1515,Z1515⟩,⟨Z2479,(R Z7137 u30 30),Z2479,Z2479⟩,(R Z3258 u128 128)⟩,⟨⟨Z773,(R (R Z4785 u23 23) u87 87),Z773,Z773⟩,⟨(R u102 Z1770 102),(R (R Z5540 u23 23) u87 87),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2628,Z7406,Z2628,Z2628⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R (R (R (R Z5106 u23 23) u36 36) u78 78) u87 87),Z1095,Z1095⟩,⟨Z2084,(R Z5802 u36 36),Z2084,Z2084⟩,⟨Z2852,Z7837,Z2852,Z2852⟩⟩,⟨⟨(R u102 Z292 102),Z4236,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1254,(R (R Z5231 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u45 Z2300 45),(R Z6848 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3047 u91 91)⟩,⟨⟨(R Z429 u11 11),Z4565,(R Z429 u11 11),(R Z429 u11 11)⟩,⟨(R u27 Z1573 27),Z5410,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2509 113),(R Z7229 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4815 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1877,(R (R Z5568 u23 23) u87 87),Z1877,Z1877⟩,⟨Z2673,Z7507,Z2673,Z2673⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R Z5150 u78 78),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5859,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2885⟩,⟨⟨Z344,Z4308,Z344,Z344⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z5280 u36 36),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u109 Z2324 109),(R (R Z6923 u16 16) u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),Z4684,(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28)⟩,⟨(R Z1621 u91 91),(R Z5455 u36 36),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2527 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3403⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z4859 u36 36),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z5585 u23 23) u87 87),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2714 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1020 92),Z4902,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u102 Z1995 102),Z5747,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u102 Z2774 102),Z7682,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u1 Z195 1),Z4048,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1216,(R Z5185 u78 78),Z1216,Z1216⟩,⟨(R u107 Z2226 107),(R Z6570 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2968 u26 26)⟩,⟨⟨Z380,(R (R Z4397 u23 23) u87 87),Z380,Z380⟩,⟨(R Z1491 u30 30),(R (R Z5330 u23 23) u87 87),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7035 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z724,(R (R Z4759 u36 36) u78 78),Z724,Z724⟩,⟨(R Z1675 u128 128),Z5501,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2590 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5083 u78 78),Z1038,Z1038⟩,⟨Z2059,Z5776,Z2059,Z2059⟩,⟨(R Z2835 u87 87),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z261,(R Z4180 u78 78),Z261,Z261⟩,⟨Z1242,Z5207,Z1242,Z1242⟩,⟨(R u43 Z2245 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u90 Z2992 90)⟩,⟨⟨Z396,(R Z4520 u36 36),Z396,Z396⟩,⟨(R u90 Z1546 90),Z5372,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R Z2485 u128 128),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3263⟩,⟨⟨Z811,Z4795,Z811,Z811⟩,⟨(R u102 Z1775 102),(R (R Z5545 u23 23) u87 87),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R Z2651 u36 36),Z7429,(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3547⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1101,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1101,Z1101⟩,⟨(R u102 Z2088 102),(R Z5809 u36 36),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2863,(R (R Z7847 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨Z304,(R (R Z4260 u23 23) u87 87),Z304,Z304⟩,⟨(R u90 Z1286 90),Z5258,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 Z2310 45),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u12 Z470 12),Z4572,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u27 Z1579 27),Z5416,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2513 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3373⟩,⟨⟨(R Z904 u26 26),(R (R Z4821 u23 23) u87 87),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1881,(R (R Z5573 u23 23) u87 87),Z1881,Z1881⟩,⟨Z2677,(R Z7534 u30 30),Z2677,Z2677⟩,Z3615⟩⟩,⟨⟨⟨Z141,(R Z3980 u78 78),Z141,Z141⟩,⟨Z1133,(R Z5155 u78 78),Z1133,Z1133⟩,⟨Z2155,Z5869,Z2155,Z2155⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z350 u87 87),(R Z4334 u36 36),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u90 Z1352 90),(R Z5284 u36 36),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2328 109),Z6939,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z628 45),Z4700,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5461,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2531 49),(R Z7320 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3434⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4866,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u102 Z1976 102),Z5714,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2725 113),(R Z7652 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1024 92),(R Z5062 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2018,Z5751,Z2018,Z2018⟩,⟨(R u102 Z2779 102),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1220,(R Z5189 u78 78),Z1220,Z1220⟩,⟨(R u107 Z2230 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2973⟩,⟨⟨Z384,(R (R Z4402 u23 23) u87 87),Z384,Z384⟩,⟨Z1500,(R (R Z5335 u23 23) u87 87),Z1500,Z1500⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7065 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R Z4767 u78 78),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5507,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2604 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1065 u23 23),(R Z5087 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u102 Z2076 102),Z5781,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z2839 u87 87),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4198 u23 23) u87 87),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1246,Z5219,Z1246,Z1246⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6786,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨Z400,Z4536,Z400,Z400⟩,⟨(R u90 Z1552 90),(R Z5386 u36 36),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u49 Z2495 49),(R Z7176 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3322⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4802,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u107 Z1818 107),(R (R Z5549 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2662,(R Z7457 u30 30),Z2662,Z2662⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,(R Z5138 u78 78),Z1108,Z1108⟩,⟨Z2092,(R Z5814 u36 36),Z2092,Z2092⟩,Z2869⟩,⟨⟨(R Z321 u23 23),Z4292,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z5266,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u109 Z2314 109),Z6889,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u90 Z505 90),Z4584,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1588,(R (R (R Z5422 u23 23) u36 36) u87 87),Z1588,Z1588⟩,⟨(R u113 Z2517 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3382⟩,⟨⟨(R u90 Z920 90),(R (R Z4825 u23 23) u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1885,(R (R Z5577 u23 23) u87 87),Z1885,Z1885⟩,⟨(R u49 Z2682 49),(R Z7569 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3619⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3994 u23 23) u87 87),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1140,(R (R Z5160 u36 36) u78 78),Z1140,Z1140⟩,⟨Z2176,(R Z6172 u16 16),Z2176,Z2176⟩,(R u113 Z2921 113)⟩,⟨⟨Z354,Z4352,Z354,Z354⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u28 28),Z5300,(R (R u27 (R Z1383 u11 11) 27) u28 28),(R (R u27 (R Z1383 u11 11) 27) u28 28)⟩,⟨(R u45 Z2333 45),(R Z6973 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z657 109),Z4708,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5477 u36 36),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3452⟩,⟨⟨Z993,(R Z4873 u36 36),Z993,Z993⟩,⟨(R u102 Z1983 102),(R Z5721 u36 36),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2749,(R Z7656 u30 30),Z2749,Z2749⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1028,(R Z5068 u78 78),Z1028,Z1028⟩,⟨Z2043,(R Z5756 u36 36),Z2043,Z2043⟩,⟨Z2795,(R Z7778 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z226 65),(R Z4152 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1224 u23 23),(R (R Z5194 u23 23) u87 87),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2235 107),(R Z6722 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2983⟩,⟨⟨Z388,(R (R Z4407 u23 23) u87 87),Z388,Z388⟩,⟨Z1507,(R (R Z5339 u23 23) u87 87),Z1507,Z1507⟩,⟨(R Z2457 u16 16),(R Z7086 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3235 u64 64)⟩,⟨⟨Z756,Z4780,Z756,Z756⟩,⟨(R (R Z1753 u36 36) u38 38),(R (R Z5536 u23 23) u87 87),(R (R Z1753 u36 36) u38 38),(R (R Z1753 u36 36) u38 38)⟩,⟨(R u113 Z2614 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1090 u87 87),(R Z5099 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2080,Z5787,Z2080,Z2080⟩,⟨Z2844,(R (R Z7831 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u102 Z277 102),(R Z4218 u36 36),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1250 u87 87),(R (R Z5225 u23 23) u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2273 107),(R Z6809 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z404,Z4548,Z404,Z404⟩,⟨Z1560,Z5399,Z1560,Z1560⟩,⟨(R u49 Z2505 49),(R Z7186 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4809,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,(R (R (R Z5556 u23 23) u36 36) u87 87),Z1866,Z1866⟩,⟨Z2667,(R (R Z7487 u64 64) u128 128),Z2667,Z2667⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1123,(R Z5144 u78 78),Z1123,Z1123⟩,⟨Z2100,Z5850,Z2100,Z2100⟩,Z2876⟩,⟨⟨Z331,Z4296,Z331,Z331⟩,⟨(R u90 Z1342 90),Z5274,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2320 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4616 u36 36),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1608,(R (R Z5427 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u49 Z2523 49),(R Z7299 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3390⟩,⟨⟨(R u90 Z927 90),Z4855,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1889,(R (R Z5581 u23 23) u87 87),Z1889,Z1889⟩,⟨(R u49 Z2694 49),(R Z7600 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3635⟩⟩,⟨⟨⟨Z186,Z4009,Z186,Z186⟩,⟨Z1144,(R (R Z5164 u36 36) u78 78),Z1144,Z1144⟩,⟨Z2203,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2203,Z2203⟩,Z2942⟩,⟨⟨Z360,(R (R Z4378 u23 23) u87 87),Z360,Z360⟩,⟨(R u92 (R u90 Z1452 90) 92),Z5307,(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u109 Z2356 109),(R Z7003 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3163⟩,⟨⟨(R u109 Z664 109),Z4720,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1654,Z5488,Z1654,Z1654⟩,⟨(R u113 Z2555 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3458⟩,⟨⟨Z1001,Z4894,Z1001,Z1001⟩,⟨(R u102 Z1987 102),Z5738,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2762,(R (R Z7672 u64 64) u128 128),Z2762,Z2762⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1017 92),Z4899,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u102 Z1992 102),Z5744,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2771,Z7678,Z2771,Z2771⟩⟩,⟨⟨(R Z192 u76 76),Z4036,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1212,(R Z5182 u78 78),Z1212,Z1212⟩,⟨(R u43 Z2213 43),(R Z6316 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2957⟩,⟨⟨Z372,(R (R (R Z4387 u23 23) u36 36) u87 87),Z372,Z372⟩,⟨Z1477,Z5312,Z1477,Z1477⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z4754 u23 23) u78 78) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u92 Z1663 92),Z5498,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u49 Z2576 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1033 92),(R Z5077 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2049,Z5769,Z2049,Z2049⟩,⟨Z2819,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z247,(R Z4168 u78 78),Z247,Z247⟩,⟨Z1239,Z5204,Z1239,Z1239⟩,⟨(R u107 Z2241 107),(R Z6767 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u90 Z2988 90)⟩,⟨⟨Z393,(R (R Z4416 u23 23) u87 87),Z393,Z393⟩,⟨Z1516,Z5369,Z1516,Z1516⟩,⟨(R Z2482 u128 128),(R Z7139 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3260 u128 128)⟩,⟨⟨Z774,Z4788,Z774,Z774⟩,⟨Z1771,(R (R Z5541 u23 23) u87 87),Z1771,Z1771⟩,⟨Z2633,(R Z7414 u30 30),Z2633,Z2633⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1096,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1096,Z1096⟩,⟨Z2085,(R Z5803 u36 36),Z2085,Z2085⟩,⟨Z2853,(R (R Z7839 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R Z294 u78 78),Z4240,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u27 Z1266 27),(R (R Z5232 u23 23) u87 87),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u45 Z2301 45),(R Z6850 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3052⟩,⟨⟨Z455,Z4566,Z455,Z455⟩,⟨Z1575,Z5411,Z1575,Z1575⟩,⟨(R u113 Z2510 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4816 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1878,(R (R Z5569 u23 23) u87 87),Z1878,Z1878⟩,⟨Z2674,(R (R Z7511 u64 64) u128 128),Z2674,Z2674⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,(R Z5151 u78 78),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5863,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2887 u128 128)⟩,⟨⟨(R Z347 u87 87),(R (R Z4314 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z5281 u36 36),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u109 Z2325 109),(R Z6924 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z618,Z4688,Z618,Z618⟩,⟨(R Z1622 u87 87),Z5458,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2528 49),(R Z7308 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3412⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4863,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u109 Z1930 109),(R (R Z5586 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1021,Z4903,Z1021,Z1021⟩,⟨Z1996,Z5748,Z1996,Z1996⟩,⟨Z2775,(R (R Z7684 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z200 1),(R Z4124 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1217,(R Z5186 u78 78),Z1217,Z1217⟩,⟨(R u107 Z2227 107),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2970 u26 26)⟩,⟨⟨Z381,(R (R Z4399 u23 23) u87 87),Z381,Z381⟩,⟨Z1492,(R (R (R Z5331 u23 23) u36 36) u87 87),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R Z4764 u78 78),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5502,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R Z5084 u78 78),Z1042,Z1042⟩,⟨Z2069,Z5777,Z2069,Z2069⟩,⟨(R Z2836 u87 87),(R Z7791 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z268,(R Z4184 u78 78),Z268,Z268⟩,⟨Z1243,(R (R Z5208 u23 23) u87 87),Z1243,Z1243⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6779,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z2993⟩,⟨⟨Z397,Z4530,Z397,Z397⟩,⟨Z1547,(R Z5373 u36 36),Z1547,Z1547⟩,⟨(R Z2486 u128 128),(R (R Z7171 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3317⟩,⟨⟨Z812,Z4796,Z812,Z812⟩,⟨(R u102 Z1776 102),(R (R Z5546 u23 23) u87 87),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨Z2659,(R Z7454 u30 30),Z2659,Z2659⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1102,Z1102⟩,⟨(R u102 Z2089 102),(R Z5811 u36 36),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R Z2864 u64 64),(R (R Z7852 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z307,Z4270,Z307,Z307⟩,⟨(R u90 Z1287 90),(R Z5259 u36 36),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 Z2311 45),Z6858,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u12 Z472 12),Z4575,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1582,Z5417,Z1582,Z1582⟩,⟨(R u113 Z2514 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3375⟩,⟨⟨Z906,(R (R Z4822 u23 23) u87 87),Z906,Z906⟩,⟨Z1882,(R (R Z5574 u23 23) u87 87),Z1882,Z1882⟩,⟨Z2678,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2678,Z2678⟩,Z3616⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3985,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1134,(R Z5156 u78 78),Z1134,Z1134⟩,⟨Z2169,Z5870,Z2169,Z2169⟩,(R Z2891 u128 128)⟩,⟨⟨(R Z351 u87 87),(R Z4336 u36 36),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1353 90),Z5295,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2329,(R Z6950 u30 30),Z2329,Z2329⟩,(R u109 Z3141 109)⟩,⟨⟨(R u45 Z631 45),Z4701,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5463,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3437⟩,⟨⟨Z989,Z4867,Z989,Z989⟩,⟨(R u102 Z1979 102),Z5715,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2726 113),(R Z7653 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R Z5063 u78 78),Z1025,Z1025⟩,⟨Z2020,Z5752,Z2020,Z2020⟩,⟨(R u102 Z2780 102),(R Z7770 u30 30),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1221,(R Z5190 u78 78),Z1221,Z1221⟩,⟨(R u107 Z2232 107),Z6624,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2976 90)⟩,⟨⟨Z385,(R (R Z4403 u23 23) u87 87),Z385,Z385⟩,⟨Z1501,(R (R Z5336 u23 23) u87 87),Z1501,Z1501⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3211⟩,⟨⟨Z751,(R (R Z4770 u23 23) u87 87),Z751,Z751⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5532 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1076,Z1076⟩,⟨(R u102 Z2077 102),Z5782,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2840,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4199 u23 23) u87 87),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1247,Z5220,Z1247,Z1247⟩,⟨(R u107 Z2269 107),Z6788,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z401,Z4538,Z401,Z401⟩,⟨Z1554,(R Z5387 u36 36),Z1554,Z1554⟩,⟨(R u49 Z2496 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3323⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4804 u36 36),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z5550 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2664,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2664,Z2664⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,(R (R Z5139 u36 36) u78 78),Z1111,Z1111⟩,⟨Z2093,(R Z5815 u36 36),Z2093,Z2093⟩,Z2870⟩,⟨⟨(R Z323 u23 23),Z4293,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z5267,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u109 Z2315 109),(R Z6892 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u92 Z3098 92)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4588,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u27 Z1591 27),(R (R Z5424 u23 23) u87 87),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2518 113),(R Z7294 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3384⟩,⟨⟨(R u90 Z923 90),Z4849,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1886,(R (R Z5578 u23 23) u87 87),Z1886,Z1886⟩,⟨(R u49 Z2687 49),(R Z7597 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3620⟩⟩,⟨⟨⟨Z173,(R (R Z3995 u23 23) u87 87),Z173,Z173⟩,⟨Z1141,(R (R Z5161 u36 36) u78 78),Z1141,Z1141⟩,⟨Z2177,Z6204,Z2177,Z2177⟩,(R u113 Z2924 113)⟩,⟨⟨Z356,Z4358,Z356,Z356⟩,⟨(R (R u27 (R Z1384 u11 11) 27) u28 28),Z5302,(R (R u27 (R Z1384 u11 11) 27) u28 28),(R (R u27 (R Z1384 u11 11) 27) u28 28)⟩,⟨(R u45 Z2335 45),Z6976,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z659 109),Z4716,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5478 u36 36),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R Z7338 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3454⟩,⟨⟨Z995,(R Z4874 u36 36),Z995,Z995⟩,⟨(R u102 Z1984 102),(R Z5723 u36 36),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R Z2755 u38 38),(R Z7658 u30 30),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3795,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1029 92),(R Z5070 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2044,(R Z5757 u36 36),Z2044,Z2044⟩,⟨(R Z2809 u23 23),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4156 u36 36) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1225 u23 23),Z5197,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u107 Z2236 107),Z6724,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2984⟩,⟨⟨Z389,(R (R Z4408 u23 23) u87 87),Z389,Z389⟩,⟨Z1509,Z5363,Z1509,Z1509⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7098 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3236 u64 64)⟩,⟨⟨Z758,Z4781,Z758,Z758⟩,⟨(R (R Z1754 u36 36) u38 38),(R (R Z5537 u23 23) u87 87),(R (R Z1754 u36 36) u38 38),(R (R Z1754 u36 36) u38 38)⟩,⟨(R u113 Z2616 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1091 u87 87),(R Z5101 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2081,Z5788,Z2081,Z2081⟩,⟨Z2846,Z7833,Z2846,Z2846⟩⟩,⟨⟨Z285,(R Z4220 u36 36),Z285,Z285⟩,⟨(R Z1251 u87 87),(R (R (R Z5226 u23 23) u36 36) u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2274 107),(R Z6820 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z405,Z4552,Z405,Z405⟩,⟨(R u90 Z1563 90),Z5405,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u113 Z2506 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4810,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1873,(R (R (R Z5557 u23 23) u36 36) u87 87),Z1873,Z1873⟩,⟨Z2670,(R Z7492 u30 30),Z2670,Z2670⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1124,(R Z5145 u78 78),Z1124,Z1124⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5851,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2878⟩,⟨⟨Z333,Z4299,Z333,Z333⟩,⟨(R u92 (R u90 Z1344 90) 92),Z5275,(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u109 Z2321 109),(R Z6917 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R Z4620 u36 36),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,⟨Z1614,(R (R Z5428 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u49 Z2524 49),(R Z7300 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3392⟩,⟨⟨Z932,Z4856,Z932,Z932⟩,⟨Z1890,(R (R Z5582 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R Z7601 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3637⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4011,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1145,(R Z5173 u78 78),Z1145,Z1145⟩,⟨Z2204,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2204,Z2204⟩,Z2946⟩,⟨⟨Z363,(R (R Z4379 u23 23) u87 87),Z363,Z363⟩,⟨(R u92 (R u90 Z1454 90) 92),Z5308,(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z7004 u30 30),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z665 u78 78),Z4724,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1656 92),Z5491,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2556 113),(R Z7345 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3460⟩,⟨⟨Z1002,Z4895,Z1002,Z1002⟩,⟨(R u102 Z1988 102),Z5739,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u102 Z2763 102),Z7673,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31364 ok31364)
