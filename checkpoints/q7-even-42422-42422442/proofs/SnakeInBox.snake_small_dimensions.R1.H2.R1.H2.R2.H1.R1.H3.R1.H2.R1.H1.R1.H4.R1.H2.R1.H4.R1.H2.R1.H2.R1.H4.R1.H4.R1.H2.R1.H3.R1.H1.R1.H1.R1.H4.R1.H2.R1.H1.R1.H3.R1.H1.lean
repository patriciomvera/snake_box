import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s18159 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 1315106069726666756) (lf 8707655917696434176020) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 46734143692805) (lf 15906676933)) (node (node (lf 110511187435657) (lf 1294366) (lf 110511187435657) (lf 110511187435657)) (node (lf 3959791659) (lf 8707628904894762926116) (lf 3959791659) (lf 3959791659)) (lf 130306155323533) (lf 16443662515)) (node (node (lf 10035244958226898321416) (lf 1736788) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 864788446778294416) (lf 1744981) (lf 9408965512754617893054)) (node (node (lf 12282159239) (lf 1044951123436044330) (lf 12282159239) (lf 12282159239)) (lf 12953542829) (lf 1663131) (lf 3408193))) (node (node (node (lf 4630585349) (lf 94567664025616) (lf 4630585349) (lf 4630585349)) (node (lf 126455112851590) (lf 855775199403425830) (lf 126455112851590) (lf 126455112851590)) (lf 12027736546106405347334) (lf 16040911047)) (node (node (lf 10403045515) (lf 8264961092519480180776) (lf 10403045515) (lf 10403045515)) (lf 59926672416781) (lf 100949364644899552838074382) (lf 7986896951)) (node (node (lf 114908697043081) (lf 109964048269376) (lf 114908697043081) (lf 114908697043081)) (lf 31339772796967) (lf 581655) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 1098966279136378888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4362592287) (lf 14832804045) (lf 3440975))) (node (node (node (lf 7231862348606289805445) (lf 9372080975723843518480) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 855780696961564720) (lf 57727649128485) (lf 57727649128485)) (lf 114912455614601) (lf 16846266603)) (node (node (lf 112709673787525) (lf 109962706092076) (lf 112709673787525) (lf 112709673787525)) (lf 4228259883) (lf 53331750412361) (lf 8389615675)) (node (node (lf 12013756563) (lf 116009886015530) (lf 12013756563) (lf 12013756563)) (lf 4362543159) (lf 5973385241) (lf 3424537)) (node (node (lf 1279072873453092876) (lf 855771899526365196) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 106115691372703) (lf 15101304993) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 102264782405656) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160359) (lf 1044939577892864062) (lf 128105521160359) (lf 128105521160359)) (lf 1053955576194228362) (lf 1135037413930598572)) (node (node (lf 113809185431687) (lf 1523770) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 123709085556937) (lf 16980549869)) (node (node (lf 1237015) (lf 116011228725310) (lf 1237015) (lf 1237015)) (lf 34638576115755) (lf 778267) (lf 3309861)) (node (node (lf 123705863954585) (lf 8781713105571002810380) (lf 123705863954585) (lf 123705863954585)) (lf 12953575585) (lf 1876069) (lf 3375481)))) (node (node (node (node (lf 1161938600137375748) (lf 83572547584016) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125355869667493) (lf 801730904363253796) (lf 125355869667493) (lf 125355869667493)) (lf 117111747322053) (lf 15369543845)) (node (node (lf 7379382255801213173892) (lf 102265185058846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128655344107691) (lf 8560118002699601379364) (lf 128655344107691) (lf 128655344107691)) (lf 8707854109071898132676) (lf 8389566549)) (node (node (lf 79724190736521) (lf 139653010145376) (lf 79724190736521) (lf 79724190736521)) (lf 1378164162030911539) (lf 102762974726248130400632852) (lf 16980385985)) (node (node (lf 10330573011789929414664) (lf 720652915320127496) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12886425772) (lf 6510321741) (lf 3547567))) (node (node (node (lf 4630683653) (lf 112159850332176) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 1098969579281874982) (lf 26940786663461) (lf 26940786663461)) (lf 13893165191) (lf 1908841)) (node (node (lf 7453250302387237781643) (lf 123156577386536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11611234445) (lf 131405532717255) (lf 17114783975)) (node (node (lf 114909770817673) (lf 112163608428616) (lf 114909770817673) (lf 114909770817673)) (lf 101717107957927) (lf 1777863) (lf 3244301)) (node (node (lf 253979) (lf 6494001586253917896712) (lf 253979) (lf 253979)) (lf 34638576148511) (lf 778319) (lf 3293521))) (node (node (node (lf 2617368583) (lf 7527028270378879615000) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061833) (lf 1062946279820984368) (lf 31339370061833) (lf 31339370061833)) (lf 8560262142083443769540) (lf 16040943819)) (node (node (lf 7527046280383705464964) (lf 105565330604086) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 3288653839) (lf 44535388905489) (lf 17114833147)) (node (node (lf 5704425491) (lf 1004399483054063624) (lf 5704425491) (lf 5704425491)) (lf 4362543145) (lf 729161) (lf 3440925)) (node (node (lf 10551960982613777399822) (lf 1062937482385784844) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 140200551866551) (lf 8302034753247350751392) (lf 3514795))) (node (node (node (lf 79790579942186610048679940) (lf 9298059816646293913624) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 1044942876427747396) (lf 128104984289445) (lf 128104984289445)) (lf 44535388872717) (lf 1957999)) (node (node (lf 927820697673220230) (lf 112163608428616) (lf 927820697673220230) (lf 927820697673220230)) (lf 4362477585) (lf 1008921229322191048) (lf 2072797)) (node (node (lf 3691192343) (lf 134155385176180) (lf 3691192343) (lf 3691192343)) (lf 11585104751532957909018) (lf 1007691) (lf 3162411)) (node (node (lf 106113677861009) (lf 792721504877281294) (lf 106113677861009) (lf 106113677861009)) (lf 12953575601) (lf 7047258149) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 86871082516496) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 936838893184614436) (lf 1368103) (lf 1368103)) (lf 125908377247941) (lf 7986815079)) (node (node (lf 7379454317793767399556) (lf 139648580960286) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055131685) (lf 9002866883166711824422) (lf 26941055131685) (lf 26941055131685)) (lf 8707854107422429315212) (lf 1135041812513980628)) (node (node (lf 88520417992841) (lf 8265096208204882935862) (lf 88520417992841) (lf 88520417992841)) (lf 133603213631667) (lf 8117540287063797563540) (lf 17047486656)) (node (node (lf 84122774184073) (lf 747685508200841224) (lf 84122774184073) (lf 84122774184073)) (lf 1564735) (lf 8389369941) (lf 3260741))) (node (node (node (lf 11074084997) (lf 9297978747454954586128) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061863) (lf 855777398426681386) (lf 31339370061863) (lf 31339370061863)) (lf 57729796874309) (lf 128108541542600)) (node (node (lf 3020038157) (lf 112161729380396) (lf 3020038157) (lf 3020038157)) (lf 11879686285) (lf 8781650092566125297862) (lf 7852597305)) (node (node (lf 7674566190327676371080) (lf 139651399532616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7010591510958326464662) (lf 2023635) (lf 3440913)) (node (node (lf 10671579275) (lf 720654015100207116) (lf 10671579275) (lf 10671579275)) (lf 69823216705567) (lf 1827023) (lf 3359063))) (node (node (node (lf 13355786375) (lf 94568200896536) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824421) (lf 1044932980823097394) (lf 97318121824421) (lf 97318121824421)) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 1171471) (lf 123157516910646) (lf 1171471) (lf 1171471)) (lf 4228210727) (lf 12396576851988690042896) (lf 16846315707)) (node (node (lf 117108257235091) (lf 950352989393338382) (lf 117108257235091) (lf 117108257235091)) (lf 106115288719529) (lf 14564368585) (lf 3359007)) (node (node (lf 105014032031887) (lf 6493992581253686394892) (lf 105014032031887) (lf 105014032031887)) (lf 1144019871287689374) (lf 1594336947366314084) (lf 3178857))) (node (node (node (lf 79791760605869320014209030) (lf 139648178307096) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101716705222793) (lf 1098992669026058320) (lf 101716705222793) (lf 101716705222793)) (lf 100344237589254090412032012) (lf 140203773452495)) (node (node (lf 1187857) (lf 1638472) (lf 1187857) (lf 1187857)) (lf 11215908654132547092496) (lf 1008921229187940496) (lf 14093884496544902398014)) (node (node (lf 10268893331) (lf 950352991003951142) (lf 10268893331) (lf 10268893331)) (lf 12819325083) (lf 1827037) (lf 3326259)) (node (node (lf 864779649745617040) (lf 747685509006147604) (lf 864779649745617040) (lf 864779649745617040)) (lf 12953460897) (lf 7852564549) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 7822176171160722800656) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 1098968479770247204) (lf 100616656707719) (lf 100616656707719)) (lf 1026932878649892996) (lf 16040927463)) (node (node (lf 9597722763) (lf 116559507521576) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 9002866889763781591090) (lf 59926403964965) (lf 59926403964965)) (lf 100949364644900102929465414) (lf 1135041812513980628)) (node (node (lf 114909770817679) (lf 109963645616186) (lf 114909770817679) (lf 114909770817679)) (lf 133053390676114) (lf 974937) (lf 3285391)) (node (node (lf 101715631349897) (lf 855771899257929736) (lf 101715631349897) (lf 101715631349897)) (lf 69823350956091) (lf 1024093) (lf 3424585))) (node (node (node (lf 13221601413) (lf 7822320286348798918672) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 1062942981286101034) (lf 57728185999399) (lf 57728185999399)) (lf 99135164195684672269221896) (lf 7449976939)) (node (node (lf 81000834017446539126980612) (lf 139649520484396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 15906218149) (lf 1712209) (lf 1693418338057388088)) (node (node (lf 3422724115) (lf 9298167931624653324364) (lf 3422724115) (lf 3422724115)) (lf 9076653869361651826838) (lf 9076798002143725928598) (lf 3277077)) (node (node (lf 156132396138508) (lf 747685508469276684) (lf 156132396138508) (lf 156132396138508)) (lf 8523341855) (lf 12986944728738600517712) (lf 3359067))) (node (node (node (lf 11208417415) (lf 116558433779736) (lf 11208417415) (lf 11208417415)) (node (lf 101716705222823) (lf 936849888300892216) (lf 101716705222823) (lf 101716705222823)) (lf 13893214411) (lf 13429720636300764741676)) (node (node (lf 2080497671) (lf 109963645616186) (lf 2080497671) (lf 2080497671)) (lf 7449600043) (lf 123709085573325) (lf 1711436586065756252)) (node (node (lf 116558434312338) (lf 116009886548010) (lf 116558434312338) (lf 116558434312338)) (lf 105565532897448) (lf 14564270233) (lf 3490079)) (node (node (lf 8191210140627843072142) (lf 8781415867995595816972) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 175926223028272) (lf 1925351) (lf 3309933))) (node (node (node (lf 84122371432581) (lf 100066161770526) (lf 84122371432581) (lf 84122371432581)) (node (lf 6789194545579406164104) (lf 6494001601647080685604) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 130305886871693) (lf 139654017630414)) (node (node (lf 44531361898505) (lf 1671244) (lf 44531361898505) (lf 44531361898505)) (lf 105564995944616) (lf 679955) (lf 17114816703)) (node (node (lf 10671546515) (lf 950360687853895722) (lf 10671546515) (lf 10671546515)) (lf 16845856947) (lf 1810587) (lf 3359035)) (node (node (lf 1351717) (lf 1044923084413141012) (lf 1351717) (lf 1351717)) (lf 12953526449) (lf 16443580645) (lf 3539325))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 90119) (lf 90119)) (node (lf 95119098552453) (lf 747687708834709540) (lf 95119098552453) (lf 95119098552453)) (lf 11953940561512800755716) (lf 15906676901)) (node (node (lf 110512261177481) (lf 138549069316126) (lf 110512261177481) (lf 110512261177481)) (node (lf 3020251147) (lf 6789194542823244169252) (lf 3020251147) (lf 3020251147)) (lf 121509793800333) (lf 16846315699)) (node (node (lf 10035389073414974177288) (lf 138552693194836) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1466419) (lf 64327135043605) (lf 17114833121)) (node (node (lf 1253401) (lf 1062965521945559082) (lf 1253401) (lf 1253401)) (lf 16980123835) (lf 2056347) (lf 3440961))) (node (node (node (lf 1409392645) (lf 100065222246416) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981128999046) (lf 1044926383753330726) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 13893181639) (lf 16040911015)) (node (node (lf 11476787339) (lf 7527172394363048755240) (lf 11476787339) (lf 11476787339)) (lf 59926403915789) (lf 114912858300559) (lf 8523800631)) (node (node (lf 97317584773261) (lf 112163071557696) (lf 97317584773261) (lf 97317584773261)) (lf 34638441930791) (lf 974871) (lf 3178761)) (node (node (lf 7969822190145161576584) (lf 6125057697579801018376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8523358271) (lf 16980353237) (lf 3457359))) (node (node (node (lf 1006706695) (lf 86871619387416) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 882802294725836848) (lf 31338833158153) (lf 31338833158153)) (lf 128107132035269) (lf 15906726091)) (node (node (lf 112711552868493) (lf 123156845821996) (lf 112711552868493) (lf 112711552868493)) (lf 3288686607) (lf 44535523123217) (lf 8523833459)) (node (node (lf 7748434236364146507923) (lf 1004392885984198664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772715033) (lf 6510288969) (lf 3490073)) (node (node (lf 156136825323532) (lf 882793497290637324) (lf 156136825323532) (lf 156136825323532)) (lf 140200686117047) (lf 15101272273) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402121) (lf 1062953976402378814) (lf 128104447402121) (lf 128104447402121)) (lf 1679437) (lf 1135037413930401964)) (node (node (lf 113810124972175) (lf 138550948364346) (lf 113810124972175) (lf 113810124972175)) (lf 4362477613) (lf 114912724066449) (lf 2072821)) (node (node (lf 1677910035) (lf 122608298491966) (lf 1677910035) (lf 1677910035)) (lf 67624193450035) (lf 680011) (lf 3326245)) (node (node (lf 106113677910161) (lf 738678309348737038) (lf 106113677910161) (lf 106113677910161)) (lf 1581247) (lf 7315726437) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 7822104113566684741648) (lf 1106053) (lf 1106053)) (node (lf 1026915284316102788) (lf 828752502127525924) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 112713432342661) (lf 9003074085041038983332)) (node (node (lf 7379454313395251101828) (lf 105563719991326) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128654404575370) (lf 6789194543922755797030) (lf 128654404575370) (lf 128654404575370)) (lf 8117504253868195217548) (lf 7852564565)) (node (node (lf 88520417992845) (lf 2064508) (lf 88520417992845) (lf 88520417992845)) (lf 1378164161762451474) (lf 121510330671253) (lf 17047716064)) (node (node (lf 10330573028832560988180) (lf 7674476113383164837896) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16913006778) (lf 8389402717) (lf 3178821))) (node (node (node (lf 4630814725) (lf 116557896908816) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 792727003643379754) (lf 31338833174565) (lf 31338833174565)) (lf 1035941177416278150) (lf 7047258153)) (node (node (lf 1155085) (lf 9298167911833444024360) (lf 1155085) (lf 1155085)) (lf 15906218155) (lf 113813078204559) (lf 17114783927)) (node (node (lf 114910844559497) (lf 113263120072776) (lf 114910844559497) (lf 114910844559497)) (lf 105015777091751) (lf 2023641) (lf 3293453)) (node (node (lf 483355) (lf 8560036922513145774088) (lf 483355) (lf 483355)) (lf 69823216705591) (lf 1040479) (lf 3391829))) (node (node (node (lf 9597689991) (lf 7822176175558769311768) (lf 9597689991) (lf 9597689991)) (node (lf 57728186064937) (lf 1071953479075741744) (lf 57728186064937) (lf 57728186064937)) (lf 7969930299079227113608) (lf 16040943787)) (node (node (lf 918828891648401546) (lf 109963377180726) (lf 918828891648401546) (lf 918828891648401546)) (lf 7449485351) (lf 53331750395921) (lf 16980598971)) (node (node (lf 5704458261) (lf 950352989259120652) (lf 5704458261) (lf 5704458261)) (lf 4362543129) (lf 5973286937) (lf 3473693)) (node (node (lf 10551960982613777367054) (lf 1071944681640542220) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 140200551866527) (lf 843877) (lf 3539297))) (node (node (node (lf 79791760533807327459983364) (lf 112160387203096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168319113) (lf 1062957274937262148) (lf 101716168319113) (lf 101716168319113)) (lf 59928820162573) (lf 8523735143)) (node (node (lf 927828394321764490) (lf 113263120072776) (lf 927828394321764490) (lf 927828394321764490)) (lf 35737416605737) (lf 941365585509941392) (lf 16980549869)) (node (node (lf 2080563219) (lf 1004393987374891044) (lf 2080563219) (lf 2080563219)) (lf 11585104751532957843482) (lf 614427) (lf 3211569)) (node (node (lf 123705863905425) (lf 855771899660582926) (lf 123705863905425) (lf 123705863905425)) (lf 12953526449) (lf 7852630117) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 9297870661063897497616) (lf 1204359) (lf 1204359)) (node (lf 3691323431) (lf 1044925284241702948) (lf 3691323431) (lf 3691323431)) (lf 117111747289221) (lf 7047274567)) (node (node (lf 1006739467) (lf 94569274638376) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131661) (lf 8707655929791062081578) (lf 26941055131661) (lf 26941055131661)) (lf 8707854109071898083468) (lf 138554908754148)) (node (node (lf 97316511015049) (lf 123157516910646) (lf 97316511015049) (lf 97316511015049)) (lf 133602945163411) (lf 9003002018649834406036) (lf 16913268928)) (node (node (lf 88520954912905) (lf 765699906710355976) (lf 88520954912905) (lf 88520954912905)) (lf 35738356244535) (lf 761941) (lf 3293509))) (node (node (node (lf 13221568645) (lf 102264245534736) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 882798996190953514) (lf 26940786663433) (lf 26940786663433)) (lf 44535120437257) (lf 128108541542568)) (node (node (lf 5167521805) (lf 113261241024556) (lf 5167521805) (lf 5167521805)) (lf 15906250925) (lf 8191291231262545068174) (lf 1693418338862825560)) (node (node (lf 7674638256168252850312) (lf 113263388508236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9076653869361651925158) (lf 1728663) (lf 3457297)) (node (node (lf 12550660251) (lf 720657313635139596) (lf 12550660251) (lf 12550660251)) (lf 4228309023) (lf 2089183) (lf 3424599))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335525) (lf 1062947379332612146) (lf 101716168335525) (lf 101716168335525)) (lf 8560262142083443753096) (lf 68726792233005)) (node (node (lf 2080514063) (lf 1490998) (lf 2080514063) (lf 2080514063)) (lf 2886000655) (lf 12396644407632502259728) (lf 16846250171)) (node (node (lf 117108257235077) (lf 950352989795991572) (lf 117108257235077) (lf 117108257235077)) (lf 106115288719513) (lf 14564368537) (lf 3408159)) (node (node (lf 8191075032088930599054) (lf 8707601870102859120652) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1581121) (lf 1892581) (lf 3211625))) (node (node (node (lf 79791760605869320014209028) (lf 94568603549726) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521225897) (lf 1062977066146562152) (lf 128105521225897) (lf 128105521225897)) (lf 114912724082885) (lf 1144045712696983758)) (node (node (lf 9346855575561) (lf 138551887888456) (lf 9346855575561) (lf 9346855575561)) (lf 106114751766673) (lf 1728595) (lf 14093884496544365527102)) (node (node (lf 10671562903) (lf 1004399485067329574) (lf 10671562903) (lf 10671562903)) (lf 16845889723) (lf 1810643) (lf 3359031)) (node (node (lf 1008894837821472912) (lf 765699907515662356) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1581233) (lf 7852564517) (lf 3416479)))) (node (node (node (node (lf 872488965) (lf 94567664025616) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 765703206855852070) (lf 127005875314855) (lf 127005875314855)) (lf 1026937276696404100) (lf 16577798375)) (node (node (lf 10403029131) (lf 123156577386536) (lf 10403029131) (lf 10403029131)) (lf 59926403964941) (lf 100948774286038799349235726) (lf 138554908639444)) (node (node (lf 114910844559503) (lf 138550948364346) (lf 114910844559503) (lf 114910844559503)) (lf 1089973376620322962) (lf 729111) (lf 3293443)) (node (node (lf 6789122479188201341064) (lf 936836692550746120) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4362592311) (lf 15101305045) (lf 3391821))) (node (node (node (lf 11074183301) (lf 116557896908816) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 1071950180540858410) (lf 57727112241161) (lf 57727112241161)) (lf 99135754527527676485877768) (lf 7315742763)) (node (node (lf 95117487743115) (lf 105564659515436) (lf 95117487743115) (lf 95117487743115)) (lf 130303739076749) (lf 44535523156041) (lf 1693417238545760312)) (node (node (lf 82814444134824463330082835) (lf 138552156323916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 9076653868811560468630) (lf 1777753) (lf 3293461)) (node (node (lf 1279072873453092876) (lf 765699906978791436) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 106115691405495) (lf 1585320401457348696) (lf 3391835))) (node (node (node (lf 13356032135) (lf 1245208) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 1044936279357980728) (lf 97318121824393) (lf 97318121824393)) (lf 15772262603) (lf 130307900154029)) (node (node (lf 5301854223) (lf 112162668904506) (lf 5301854223) (lf 5301854223)) (lf 7449436175) (lf 123709085573321) (lf 1711436586065690716)) (node (node (lf 954846693886673028) (lf 122606956314666) (lf 954846693886673028) (lf 954846693886673028)) (lf 105565532897432) (lf 1008925627771322520) (lf 3522847)) (node (node (lf 8191210140077751713934) (lf 6789194529629104635916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1441187619047669808) (lf 1990887) (lf 3342701))) (node (node (node (lf 92919001325701) (lf 102265185058846) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034123428) (lf 6789149506826970382372) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 130306155323589) (lf 7852679219)) (node (node (lf 26939175837705) (lf 138552156323916) (lf 26939175837705) (lf 26939175837705)) (lf 97318323159184) (lf 1745107) (lf 17114783935)) (node (node (lf 12282159251) (lf 950363986388828202) (lf 12282159251) (lf 12282159251)) (lf 12550758555) (lf 1728715) (lf 3391803)) (node (node (lf 1315075283132653572) (lf 1062937482922655764) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 1613893) (lf 15638241477) (lf 3359103))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 765702107344224292) (lf 125905692598437) (lf 125905692598437)) (lf 11953940565910847266820) (lf 16443547845)) (node (node (lf 110512261243017) (lf 139648580960286) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736881380184383498) (lf 8560081973902582349860) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 130305886822541) (lf 9224480056519836713138)) (node (node (lf 10035389090457605750796) (lf 1835104) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 63225610002451) (lf 102762974726248130400632900) (lf 17114833089)) (node (node (lf 31337759285257) (lf 1071972721200316458) (lf 31337759285257) (lf 31337759285257)) (lf 16980074669) (lf 9224371956932425629850) (lf 3506497))) (node (node (node (lf 2483134469) (lf 102264245534736) (lf 2483134469) (lf 2483134469)) (node (lf 126456052375686) (lf 1062940782262845478) (lf 126456052375686) (lf 126456052375686)) (lf 15503794375) (lf 16577781927)) (node (node (lf 13624270987) (lf 7822320299542938452008) (lf 13624270987) (lf 13624270987)) (lf 11879686315) (lf 131405666967751) (lf 17114783987)) (node (node (lf 114910844559501) (lf 113262583201856) (lf 114910844559501) (lf 114910844559501)) (lf 93696104730989123407855638) (lf 103367511432038938879508502) (lf 3293449)) (node (node (lf 7969822190145161560200) (lf 6493992579054663139336) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 69823350956063) (lf 16980353229) (lf 3539279))) (node (node (node (lf 2617319431) (lf 9297870665461944008728) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999397) (lf 936845490254381104) (lf 57728185999397) (lf 57728185999397)) (lf 114912455598217) (lf 15906726059)) (node (node (lf 774698310208405636) (lf 138550008840236) (lf 774698310208405636) (lf 774698310208405636)) (lf 7449485355) (lf 53331750412305) (lf 8523833403)) (node (node (lf 1220629) (lf 1004393985495842824) (lf 1220629) (lf 1220629)) (lf 3825655849) (lf 794713) (lf 3375389)) (node (node (lf 10551960965571011592206) (lf 936836692819181580) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 140200686117023) (lf 15101272225) (lf 3473761))) (node (node (node (lf 40134926016521) (lf 7822320290746845429784) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716705222821) (lf 1071961175657136190) (lf 101716705222821) (lf 101716705222821)) (lf 59928551710789) (lf 9298226494919463764140)) (node (node (lf 711647915559436422) (lf 139650460008506) (lf 711647915559436422) (lf 711647915559436422)) (lf 4362477609) (lf 123709085556881) (lf 16980484317)) (node (node (lf 2080579607) (lf 129756533358700) (lf 2080579607) (lf 2080579607)) (lf 11584834533905444192282) (lf 1007699) (lf 3162407)) (node (node (lf 123705863954577) (lf 747685508603494414) (lf 123705863954577) (lf 123705863954577)) (lf 12953575609) (lf 7852597349) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 83572547584016) (lf 1138821) (lf 1138821)) (node (lf 125355601207428) (lf 855774099891798052) (lf 125355601207428) (lf 125355601207428)) (lf 125908377215173) (lf 1892455)) (node (node (lf 7379454317793297612932) (lf 123155906297886) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128655344099466) (lf 8560081975002093977638) (lf 128655344099466) (lf 128655344099466)) (lf 8707800064226900869260) (lf 139104664576213)) (node (node (lf 97316511015053) (lf 2080894) (lf 97316511015053) (lf 97316511015053)) (lf 1378164162030886930) (lf 134704470204565) (lf 17047716032)) (node (node (lf 10330573028832560988168) (lf 720654014831771656) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16912957612) (lf 794717) (lf 3195205))) (node (node (node (lf 9463472261) (lf 1179664) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 801734202898137130) (lf 22542605918217) (lf 22542605918217)) (lf 1646665) (lf 7047028777)) (node (node (lf 1140957195) (lf 138549740404776) (lf 1140957195) (lf 1140957195)) (lf 130303739125901) (lf 131405532717199) (lf 16577781943)) (node (node (lf 114910844690577) (lf 123158724870216) (lf 114910844690577) (lf 114910844690577)) (lf 101717107859607) (lf 1777815) (lf 3375377)) (node (node (lf 3959676955) (lf 8560081958509419560968) (lf 3959676955) (lf 3959676955)) (lf 4228341791) (lf 778271) (lf 3424597))) (node (node (node (lf 10134560903) (lf 94568200896536) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128457) (lf 1098975076840013872) (lf 57727649128457) (lf 57727649128457)) (lf 8560226109437932765320) (lf 16846250155)) (node (node (lf 918828891447050372) (lf 112162400469046) (lf 918828891447050372) (lf 918828891447050372)) (lf 7449600049) (lf 53331750363153) (lf 17114816747)) (node (node (lf 5704425477) (lf 950356287794053132) (lf 5704425477) (lf 5704425477)) (lf 3825541145) (lf 729113) (lf 3490077)) (node (node (lf 86441664369572064459407374) (lf 1098966279404814348) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 140200551833759) (lf 876647) (lf 3162467))) (node (node (node (lf 79791760605864921497911300) (lf 9298086838244058185752) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160357) (lf 1098986071956291652) (lf 128105521160357) (lf 128105521160357)) (lf 59928551661581) (lf 8523735119)) (node (node (lf 927828394321764486) (lf 116561655005256) (lf 927828394321764486) (lf 927828394321764486)) (lf 35737416605713) (lf 1008921229322190992) (lf 16980549853)) (node (node (lf 2080563207) (lf 950352990869733412) (lf 2080563207) (lf 2080563207)) (lf 12819325107) (lf 1007643) (lf 3162419)) (node (node (lf 123708011454617) (lf 1071944681774759950) (lf 123708011454617) (lf 123708011454617)) (lf 12953526433) (lf 7315693637) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 92368640737296) (lf 1204363) (lf 1204363)) (node (lf 6912663591) (lf 1062939682751217700) (lf 6912663591) (lf 6912663591)) (lf 1026937276964864197) (lf 7047274535)) (node (node (lf 2885787659) (lf 109962437656616) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416811) (lf 8560118009296671146032) (lf 59926672416811) (lf 59926672416811)) (lf 1695823) (lf 138554908754132)) (node (node (lf 114908697059465) (lf 9298167919530025418806) (lf 114908697059465) (lf 114908697059465)) (lf 102266796662930) (lf 9002984002601856041108) (lf 3162371)) (node (node (lf 101715631349909) (lf 792721504474628104) (lf 101715631349909) (lf 101715631349909)) (lf 4362592315) (lf 8389369933) (lf 3342661))) (node (node (node (lf 10000375941) (lf 7527136352371890192400) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 936842191719497770) (lf 57727649128487) (lf 57727649128487)) (lf 57729259970569) (lf 128108541313192)) (node (node (lf 42334217707533) (lf 123156845821996) (lf 42334217707533) (lf 42334217707533)) (lf 130304007577741) (lf 8781650092566125297806) (lf 1693418338862825528)) (node (node (lf 7674638256168252833928) (lf 116561923440716) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076653869361651925142) (lf 1630359) (lf 3522833)) (node (node (lf 12550627475) (lf 6493920523659648335884) (lf 12550627475) (lf 12550627475)) (lf 8523341879) (lf 1826975) (lf 3473751))) (node (node (node (lf 11208351879) (lf 109961363914776) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 855785095008075832) (lf 92919941079177) (lf 92919941079177)) (lf 1663051) (lf 13429788191944845590604)) (node (node (lf 43432789811215) (lf 138550679928886) (lf 43432789811215) (lf 43432789811215)) (lf 7449436199) (lf 12396644407632368042000) (lf 2072701)) (node (node (lf 83572884127876) (lf 116009483894820) (lf 83572884127876) (lf 83572884127876)) (lf 101717107875993) (lf 15101272265) (lf 3440927)) (node (node (lf 8191210140627843104918) (lf 6494019602851450667020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441187619047669808) (lf 1925349) (lf 3309929))) (node (node (node (lf 84122371432583) (lf 7527046288075924013086) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289417) (lf 1099005863165591656) (lf 128104984289417) (lf 128104984289417)) (lf 114912724082829) (lf 131407344877774)) (node (node (lf 26939175854093) (lf 139651399532616) (lf 26939175854093) (lf 26939175854093)) (lf 106114751733905) (lf 696403) (lf 14093884494345342271550)) (node (node (lf 10268893319) (lf 950356289807319082) (lf 10268893319) (lf 10268893319)) (lf 12550824107) (lf 1810635) (lf 3506487)) (node (node (lf 1008911880453079184) (lf 792721505279934484) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1581217) (lf 6778560549) (lf 3441021)))) (node (node (node (node (lf 1409359877) (lf 7379472327789397770256) (lf 1409359877) (lf 1409359877)) (node (lf 100066833784966) (lf 792724804620124198) (lf 100066833784966) (lf 100066833784966)) (lf 1026937276964839556) (lf 15638257863)) (node (node (lf 11476770955) (lf 1376296) (lf 11476770955) (lf 11476770955)) (lf 26941055082509) (lf 100949364644900102929465358) (lf 1040503)) (node (node (lf 88520417976457) (lf 139650460008506) (lf 88520417976457) (lf 88520417976457)) (lf 1499191) (lf 680007) (lf 3318163)) (node (node (lf 7969714099905612644488) (lf 1044923083607834632) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356211743) (lf 15101305037) (lf 3457357))) (node (node (node (lf 13221666949) (lf 138548129792016) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061861) (lf 1098971778305130538) (lf 31339370061861) (lf 31339370061861)) (lf 99135754527527676485861384) (lf 8255299691)) (node (node (lf 112709673787531) (lf 7527172396562072010796) (lf 112709673787531) (lf 112709673787531)) (lf 15906218125) (lf 53331750412365) (lf 2056315)) (node (node (lf 10403094675) (lf 123159127523406) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 6510288981) (lf 3375385)) (node (node (lf 156136825372692) (lf 792721504743063564) (lf 156136825372692) (lf 156136825372692)) (lf 106115691405471) (lf 1585320401457348688) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 138548666662936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289447) (lf 1062950677867495480) (lf 128104984289447) (lf 128104984289447)) (lf 13758980235) (lf 130307497500845)) (node (node (lf 87420906365067) (lf 116560715481146) (lf 87420906365067) (lf 87420906365067)) (lf 4228177935) (lf 114912858284177) (lf 2072827)) (node (node (lf 116558232961156) (lf 122607358967856) (lf 116558232961156) (lf 116558232961156)) (lf 105565532782744) (lf 1007709) (lf 3178789)) (node (node (lf 88521357598865) (lf 8707655913298387664908) (lf 88521357598865) (lf 88521357598865)) (lf 175926222979120) (lf 1990891) (lf 3482023))) (node (node (node (lf 110511187370117) (lf 116558836432926) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560081976655523119240) (lf 8560036937906308562980) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 114912724033677) (lf 16577896691)) (node (node (lf 44531361882121) (lf 1687630) (lf 44531361882121) (lf 44531361882121)) (lf 105564995944592) (lf 1990867) (lf 17114718399)) (node (node (lf 10671546503) (lf 950367284923760682) (lf 10671546503) (lf 10671546503)) (lf 16845856939) (lf 2056403) (lf 3350935)) (node (node (lf 10773348923201055662084) (lf 1098966279941685268) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 46734412161093) (lf 15638241445) (lf 3383707))))) (node (node (node (node (node (lf 155659) (lf 3539327) (lf 155659) (lf 155659)) (node (lf 94569275629700) (lf 792723705108496420) (lf 94569275629700) (lf 94569275629700)) (lf 11953940565911115702276) (lf 16443547813)) (node (node (lf 6198790635083801870468) (lf 9297978755151535980574) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102266125508746) (lf 8707655926492527198244) (lf 102266125508746) (lf 102266125508746)) (lf 130306960629901) (lf 2007157)) (node (node (lf 10035389090457605750792) (lf 138553498501216) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1378133375436873746) (lf 102762089264516544363790356) (lf 17114603713)) (node (node (lf 10330428896601853558792) (lf 1098994318964588586) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16980123821) (lf 6510321749) (lf 3522881))) (node (node (node (lf 2483200005) (lf 109960827043856) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 1071947981517602854) (lf 1384489) (lf 1384489)) (lf 13490512007) (lf 15503777959)) (node (node (lf 13624500363) (lf 8265069178910537269288) (lf 13624500363) (lf 13624500363)) (lf 130303739125925) (lf 131405666967695) (lf 16577880247)) (node (node (lf 97317584773257) (lf 7822338331533634011208) (lf 97317584773257) (lf 97317584773257)) (lf 93696104730989123407757334) (lf 1777875) (lf 3326217)) (node (node (lf 1269787) (lf 8560027915313891016712) (lf 1269787) (lf 1269787)) (lf 4228341815) (lf 794719) (lf 3244369))) (node (node (node (lf 4764803079) (lf 92369177608216) (lf 4764803079) (lf 4764803079)) (node (lf 57727112224777) (lf 1044931881311469616) (lf 57727112224777) (lf 57727112224777)) (lf 128106595131529) (lf 16846282987)) (node (node (lf 918813498284261508) (lf 102266795671606) (lf 918813498284261508) (lf 918813498284261508)) (lf 4228259879) (lf 53331750395977) (lf 8255332411)) (node (node (lf 46730922074131) (lf 950352988990685192) (lf 46730922074131) (lf 46730922074131)) (lf 3825655833) (lf 6510288921) (lf 3391773)) (node (node (lf 10551960982613777399830) (lf 1044923083876270092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 105015911309471) (lf 15101206689) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121808009) (lf 1098982773421408318) (lf 97318121808009) (lf 97318121808009)) (lf 59928820162629) (lf 1135037413527748780)) (node (node (lf 7600770206283894702214) (lf 1572928) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3288670225) (lf 123709085524113) (lf 2072813)) (node (node (lf 1677910023) (lf 134154579869812) (lf 1677910023) (lf 1677910023)) (lf 11585104751532957909034) (lf 679963) (lf 3211559)) (node (node (lf 123708011454623) (lf 765699907113009166) (lf 123708011454623) (lf 123708011454623)) (lf 106115691323553) (lf 7047258181) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 9297843639466133225488) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 882795697656070180) (lf 125355869642884) (lf 125355869642884)) (lf 117111478853765) (lf 7449944167)) (node (node (lf 7379454317793767399558) (lf 138549069316126) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 8560118003799113007142) (lf 1417261) (lf 1417261)) (lf 8707854109071898132620) (lf 139104664461525)) (node (node (lf 114908697059469) (lf 8265060179407863906358) (lf 114908697059469) (lf 114908697059469)) (lf 102816619585683) (lf 9003002018649834406084) (lf 139654889996480)) (node (node (lf 10330573028832560971784) (lf 738678308946083848) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 16913006764) (lf 6241820749) (lf 3227973))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 828755800662409258) (lf 57727112241189) (lf 57727112241189)) (lf 57729259986953) (lf 13282128667113555558440)) (node (node (lf 1140957189) (lf 102266124582956) (lf 1140957189) (lf 1140957189)) (lf 11879686309) (lf 131405532684431) (lf 1144050111280365750)) (node (node (lf 6493974569610265067656) (lf 138551887888456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 135802102669479) (lf 1728711) (lf 3408145)) (node (node (lf 10671579283) (lf 8560117987306438590472) (lf 10671579283) (lf 10671579283)) (lf 8523341883) (lf 1843423) (lf 3490133))) (node (node (node (lf 11208302727) (lf 7379472332187444281368) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 828760198708920370) (lf 57728185999369) (lf 57728185999369)) (lf 8560262138234951729288) (lf 15772246187)) (node (node (lf 918828891648401540) (lf 113261912113206) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485327) (lf 12396644407632502292552) (lf 17114816699)) (node (node (lf 10182981044251920580612) (lf 1062965519932293132) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11511056563710617518104) (lf 15101272277) (lf 3522845)) (node (node (lf 105014166282383) (lf 6272631652368769122316) (lf 105014166282383) (lf 105014166282383)) (lf 864796144299327646) (lf 942183) (lf 3309923))) (node (node (node (lf 79791760605869319544422404) (lf 138548666662936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 1044949473497514064) (lf 128104447385737) (lf 128104447385737)) (lf 100344827939109294114947140) (lf 140203773485263)) (node (node (lf 927828394254614662) (lf 123158724870216) (lf 927828394254614662) (lf 927828394254614662)) (lf 35737416572945) (lf 1008921229322158224) (lf 2089087)) (node (node (lf 3691241495) (lf 1004399484933111844) (lf 3691241495) (lf 3691241495)) (lf 12819325099) (lf 104576584825608356753915930) (lf 3309875)) (node (node (lf 123708011454609) (lf 738678309751390228) (lf 123708011454609) (lf 123708011454609)) (lf 1581241) (lf 7315693605) (lf 3375485)))) (node (node (node (node (lf 80273610948740) (lf 7379454313390888255504) (lf 80273610948740) (lf 80273610948740)) (node (lf 10847144912192706764806) (lf 1071946882005975076) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 954875284611965060) (lf 7449927719)) (node (node (lf 2885804043) (lf 112161460944936) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 9002866888664269963312) (lf 24741897609229) (lf 24741897609229)) (lf 61028331806735) (lf 134706416615636)) (node (node (lf 97317584773263) (lf 139650191573046) (lf 97317584773263) (lf 97317584773263)) (lf 133053122240658) (lf 9003002017000365523092) (lf 3187075)) (node (node (lf 101715094446217) (lf 828750301493657608) (lf 101715094446217) (lf 101715094446217)) (lf 35738356244511) (lf 761933) (lf 3293511))) (node (node (node (lf 11074117765) (lf 105562780467216) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174537) (lf 1044928582776586282) (lf 31338833174537) (lf 31338833174537)) (lf 57729796874249) (lf 128108407095464)) (node (node (lf 5167751181) (lf 1409068) (lf 5167751181) (lf 5167751181)) (lf 11611185293) (lf 8781650092016033906830) (lf 1693418338862694456)) (node (node (lf 1204243) (lf 123158993305676) (lf 1204243) (lf 1204243)) (lf 9076626847213796245654) (lf 2023575) (lf 3358995)) (node (node (lf 12550627467) (lf 738678309214519308) (lf 12550627467) (lf 12550627467)) (lf 69823216672799) (lf 1843297) (lf 3490135))) (node (node (node (lf 13355835527) (lf 112160387203096) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 882806692772347960) (lf 128104447402149) (lf 128104447402149)) (lf 5302231115) (lf 13429788191944845590572)) (node (node (lf 2080497675) (lf 139650191573046) (lf 2080497675) (lf 2080497675)) (lf 4228210703) (lf 114912858317001) (lf 68727732084845)) (node (node (lf 954846693886673028) (lf 122606553661476) (lf 954846693886673028) (lf 954846693886673028)) (lf 106115288604825) (lf 15101272217) (lf 3473695)) (node (node (lf 8191210140627843104910) (lf 8707628891700623392780) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 175926223028280) (lf 1990885) (lf 3342697))) (node (node (node (lf 110511187370119) (lf 94568603549726) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160329) (lf 1099008062188847212) (lf 128105521160329) (lf 128105521160329)) (lf 112713566560397) (lf 139654017663182)) (node (node (lf 26939175854089) (lf 116561923440716) (lf 26939175854089) (lf 26939175854089)) (lf 864788446778294416) (lf 942163) (lf 17114816751)) (node (node (lf 12282175639) (lf 950357389318963242) (lf 12282175639) (lf 12282175639)) (lf 12550824091) (lf 2056413) (lf 3178809)) (node (node (lf 1008911880453030032) (lf 828750302298963988) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 106115288670369) (lf 15906709733) (lf 3506557)))) (node (node (node (node (lf 2483101701) (lf 7527046280379342618640) (lf 2483101701) (lf 2483101701)) (node (lf 126456052383911) (lf 828753601639153702) (lf 126456052383911) (lf 126456052383911)) (lf 5302198343) (lf 15638257831)) (node (node (lf 13624254603) (lf 138549740404776) (lf 13624254603) (lf 13624254603)) (lf 59926672416805) (lf 100949364644900102929432590) (lf 974903)) (node (node (lf 97316510998665) (lf 7822320312737077985344) (lf 97316510998665) (lf 97316510998665)) (lf 34638441930803) (lf 974919) (lf 3326211)) (node (node (lf 7969822190145161576596) (lf 1062937482117349384) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 69823350956087) (lf 16980386013) (lf 3359055))) (node (node (node (lf 13221798021) (lf 139647641436176) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 828759099197292592) (lf 26940786647049) (lf 26940786647049)) (lf 110514274869385) (lf 16040960235)) (node (node (lf 95117487743109) (lf 7822320301741961707564) (lf 95117487743109) (lf 95117487743109)) (lf 8707655931444491223180) (lf 44535523155985) (lf 8523849851)) (node (node (lf 12013707411) (lf 138552290541646) (lf 12013707411) (lf 12013707411)) (lf 35737953558553) (lf 729173) (lf 3408153)) (node (node (lf 156136825372684) (lf 828750301762093068) (lf 156136825372684) (lf 156136825372684)) (lf 140200686117051) (lf 1585320401457315920) (lf 3375457))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 1098979474886524984) (lf 101716168335497) (lf 101716168335497)) (lf 13893197963) (lf 1135037413930598604)) (node (node (lf 87420906365063) (lf 123157785346106) (lf 87420906365063) (lf 87420906365063)) (lf 7449403407) (lf 123709085573265) (lf 16980599029)) (node (node (lf 116558434312324) (lf 101165807853624) (lf 116558434312324) (lf 116558434312324)) (lf 1531963) (lf 761883) (lf 3195173)) (node (node (lf 106113677910169) (lf 8781442889593360089100) (lf 106113677910169) (lf 106113677910169)) (lf 12953575601) (lf 133056612319460) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 123155906297886) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034107016) (lf 6494019616045590200356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 121510062301325) (lf 16846332147)) (node (node (lf 44533509398537) (lf 123159530176596) (lf 44533509398537) (lf 44533509398537)) (lf 105564995911824) (lf 1728659) (lf 140204578824383)) (node (node (lf 12282224791) (lf 950373881993625642) (lf 12282224791) (lf 12282224791)) (lf 9224227823600260169882) (lf 1728667) (lf 3375425)) (node (node (lf 1315106069458231300) (lf 6494019607249497178132) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 55531042054213) (lf 16443613413) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p18159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ff43cf418f80c201944274187831e146c0c34bc78ee61dfa5e2c18b0e821e0a5bcc4fb16f12c9627d8b24887718b42a48065083e130c21d4bc38f961e1c1ee4b5b8b4e2d6a287c40d0a1d2e762a08b9c97830d245e0421384260c9a5adcb5b17292f0617283da977f052c0de4bbd82ca2d261d08b318b5a2cc2599c39702ca0f5c5998b4896ef16b417480d316ee0f625ddc7f10f012ace2d58ab2866715341994ba5974a1ada5d7c4f502962eba5dcc5b502fe06cc0ed4bb7875e1bc25dac0b303752c7622c85848667062c58e86b686630cc429b833297671d343e487f695672acc0e34bb182ee154c0cf4baf8d1214225a8c5b516a12dae2cc854d0d122daa5a6c69d07322d325d6c1c717572ccc1ed4ba9894e03aa5b0c7fb07b115c62bc857116c12e9e0408ac6974b2b0c3f1407580f201d400b4b438d3a2d0a59dc5a70a8a162c59d477b8fe61dea3b9c7fd0ee52e8e3f186b68f631ff43d885248d4b1a9435485de96b72d6c1ed4b538ada2d4a3c3c7890f0d2e8640187a38fba1e8a5cfc39b07ad2e760a5818a966b16b41db8b34973706a42d685450b1a16ec3df87fd0ea22e661d98aa0972f02cc4e44b958a8a16342dd4b9387260f5a555c5b507962aaa5c8c4fd0b092e3e2fe820896db16d45b64b8d8b6a0f045c5804b03b12e2e2da83c116c62ca40d78016966b1afc59a8aa096db0ef45554b4f8b1a2d3a3e3c77f0f0a1ff43e487510f8e2db40e34b0f89f62c3a5c4cb4f02ca1f2c0e3875b8f121d6a5c3c59d09ca17225c2c58d0a8e2d3c0c58b838f861d063f38740966b20145a94b31966a071a3fdcb310ff52d962d381ad0b721efc3fe8165075a2d925b3cb670ea12e06253867496ff00d40aa801501992df62d986cf07961c02289c4fb0b42144a5bdc4fb0a252de6204850e96ef1e143ac81c896eb06fc055812e96e713ec2874b718f921f1a596c1ab03792ade0d48165165a071a048cab70315023e047800b01212dbe2d680d303952db628d85ba96d7052c3a4c4f50e912da636086d88f5b16ac3d64b678ffa1efa5b2c751038d2d8e2da83c116c305fc0ea47ad8b761efc3fe87510ff61eb259ec59916792d7e0d880dd03a52cfe2a084f5167d2d761eb8b5b8f8e1f243c24b598f7e2d5e3fe87fa96ab16ac351839f0de12d4e2d586a3076e1bc25a8c3c702fe2aaa59ec3a516792d3e2a385ba969b1bc43fd87fd16971dfc1eb47f18fe61fc25a4c5ad072e06b40e34b478f5e1f243fb86d8968b13d429e8509158a2a8a5a1c5ab0d7e2cbc3788b418fe21fcc3ff4b3f8a12062c3d5c7ab0fe61cfa59ec5ab0d7e2cbc3f887f30ea61ffc3d6c1c70a461bc23a4c5090f5a1f9c3a481bc96771b642dd8abd957a1fc259cc6870db11d663e487588e8f1fcc3a347e98f8e1f243f44b37873a2a9c59ac3d716671d44598c7fd0efd2cbe35f86d8965b06f43a887fd0e892cae0b98aaa95b316bc56c4b2983620752593c02b03f92c962d084090a212c8e1a5854d0319189e04e864a8c4b189c312853895f7189c57d432f86b20cbc586c5390c4e2c32590c5dd02820c6258fc03501992c763f487438f921d0a58dc7390eb92c662fb8632962f17e431940cf821a0312065c0cb001a033a58ac6050d252c4e30f825d0fb52c4605284ab01ca014c29c43e987d20bfa1e7c1cf079d2c3e2cd8512961b016c1104b0b81460a2a584c27305fd2c1e2c2809f08ee03323b4c7690eb92c16373838e8f271ef43c946e58dca198a23cc479090e1612581c03502a92c0623b858495ff109c00b46578a06101231cc6390cad2bf62a8853895f7016c1114649807a192257cc63f0cc12bde0db81b5002d1c5638a800886130c8418447918c061982326c64d0b091216242841c8edb17c428184068e731fac3b6471991e218b444e471780b614e20a7c1390cf61e2c3c887170e321db439c830b068e053a57ac037056e081a3edc05504411c8639087da8ecb1fac3b24af3807e18241064af18c3218ca321c057095e188421546418c82190c2c24aef83020ce2576c6070d02083c007831695d71b8c3494ae98c3e18ca573c60704112b96322828a95c704e41834ae187d20be256fc03f0c1210623efc03f0e77182420d471d829e1c7439d47698fd61da2249c52d06711236249857509191cae3de872a8e531ca43c7c7df0f1d2b76340831895b700fc304820a8c97192c1454ad98b36153c2e44667857a198e33185d50ccd2b5e3968ad58ffa1d42569c6190c6103b62fd863081d703ac00880ec95a30f6c567c7e50fce1e0a31bc5af0aaa139c2e446358c6e174c31a4acd8b5e13ec2a78538959708d411489a69593192c33a46d38da61b442ef44538362005a226c4530a521132324c50d0c0a1072323c6490c8e1612563c55903452b163e08ac38fe61eaa560c58d037616e455fc747157b1fcc3e04abb941e09945214ab9936e09944de46798c960a3233bc6790bb219da55bc7510ffa1cf255ac5ad035a1b140e48ab38de220163ac87c910092ac629c86ad0bbd0da60d58368834b193c2c2419b834a14b40cd4aaf82f206bc0ed4aad8bf218c2553c5ad03522a9a555c1b303a92aa62a683470d6d2a9e1ce8aa0954b06740cf807f06b12a8e2d3853d0b0e16ea550c16f038d11c62c484cb08e1027e04d809f0b092a7e2ea8a9d8076083a54dc13f062d) (ReplayFast.packedGroup 6 0x322e25e8c8988ae1272199c6870665321e0a5885a990b11842c24b478b221a245a384f4990703bc26f80e499031a2447f4c7f80761876303820e812305940488bdc8c37187430d85388577180c15d820e965f05a40c547af8f5e2cba572c00d05150ab61568ae498fb157c2ae8ab298f71a2446a4c79835616640df4c779362263407d89e898eb16343db8abf187d2dbe042835502ee2b1a5a0c6bf07622bbc5a086f082bf05bc5b7415982be003c0ac47dd82961f72639c6890d6d31c606987bc801302cc05684030f2a0022637c4a709dd1e46322879098db06a44278ad518d71efc5a74aa195421efa634c4cb099a22f2633cad507512dbe1d98b6e98cb193c053828a98c70eb40e44c61806e083a62fc69d176d317631f85de98b706b41d68bdc98b3082c00582208ce31e543b1466f8ce219bc2ef4c578352071a62ac42b0a71200639b880098a71d1456a879f17db2fb40e24c51813e0312627c0d303912ab62fc8aad189b176c3494c4b987e312655f85ba988f19fc3494c4581320312621c6cf0e0131060bb81a2987f06a40de4c3d88ae15ba61dc039082d30e629b819e986f181420d4c35883e12625cac5870a7a131c1fe8b9497472e8c27a4c33883618042474c3180aa0892617c6b114b930b603f819a985701fc0d14c2986221a12613c5290a6a0682612c6090839308e29b81a28f8b1e8c3e24bed8a42126a1d4c3a9035a2fb2610c42309d9307e027827a983b1d1c0dd4b9d82d20d1c5ce4c1b879a07525d2cba509e9301e55b827e81930264064443d82fe1aac1e683348873152c343851707f610f4603843898331aac1e68700982f012c04447ed81aa1fb260ac0891827004c0aa4c11894e1c02607c5230d6d2d4e2b686f095432b545ab8b53154130360d981da981700540aa4c098146192a603c5210d620632602c69d0de12f663438bd8895b191c256846097a70d1c5e94c0387fa2b12600c169068e06325ffc033082d1fce2ff8660830306043f94bcb96f210245e54bf787722f225f7c16503520712562c5870d122a8c562850497cb16342dd81a90f7e2b540e24ba395861f042dd4ba1893e2e843794b958a0e2b0c5c6c7c10b712e2e34e86bf0de12e1605480168833181420c469b8cd2116425846958d36175c34a4b3f8a821a242c884f5167e2b0c2918ba296cb0e440ed47ab8b2e052c5ce83fd0f551ece38d87b2968b17ec20c47318e821ed42a6873117392bbe2cc8b68843308645774b278d3a1afc5f24acb807e1824107449988ae1262560c03d08311eae3d585068a2705142894ab7805e00cc2884ab58d0e051428a47fd807614523f9c17b002d1fb62d48bf68fd7154c5f741078986041a3f3c17f17151f960bf8b8c8fbb169c5c247d78b5a2ada3e3c5a70f8d1f3e2d38ac08f9b151c5b247c98b0e2d123dec3b115691eee2fa8b268f73166459747b78b4e2e5231cc5e30c7116fe1198aca839316b40e445098b4e16fa24dc5a9093513d627a85088a0b13d428245bd8b4e16f2378c5ab0de107362d681cc838b16b40e241cb8b5a072a379c5ab0de512862d484a0893f16a424f44998b52126224ec5a909391c7e3e4871e8e9b1f243a6478d8fda1e323afc7ed0ebd1e763ee879c8e671f7439947378fce1cda3dac7e70fc91e5e3f987968f371fcc3cd456f8ffa15ba09dc7fd02751de63fe87788efb1df43eb47958efa1e52210c7bd08411ea63de87a88e4b1ef439245d18fd6174238ac7eb0e2917463e685d08f671f3c2e8456f8f7215ba3cbc7bb0add14963da85248e6f1ecc292471f8f6e1492210c797084104ee39b813a80131c7c0044bfd8c2a085a575c5f915d52fb60b781c78b5a071a2dcc5a70b712de62a885a116f11bd62d586f495531a7c554450f8b46143a5c3c5af170d2ca62da8b28965716d4595476d80521db2564c62315911a1627e8684828713fc0a145c98b5e172228bc4fb0a2d144627d85108a2b13ec28a44b38b6212ca25ac5b1096912c62d884b0896f16c425b47018b661c020ecc5b503b1074e2da81d283ab16d40ea41d78b6a075a2aac55517d92ee61e38bb8955f16d45574bfb82e206720edc5b503b52fe6212853897ef07142b5849a97eb11642474bf3879a15c2287c4fb0d1e143a5f8c5b1084614e25f7c19f0346054403a4b5f8b6a2d7a5f6c5af0b3a13842e44beb8b322cb259ac1a916691ebe3d787f6969f169c5a74be981ba037c00b4baf8a9a16645d74be782e62aaa2ddc5a70b752cee3608b3a97cb0ee45594be383c22d425f0c5af03c22caa5efc7e30d652f762d68165038d2f6e1ca83d897b305145bd47998fce1e623c4cb83030d1d3e3c4874e969b16ac3628b4c87571b142d583ab0d461bc25ebc58d0d8a06ac1d887ad8f5a146c28c8ab297ab02cc4e2410780ca041a5e9c69f0d712ede36285ab176d2f4606080168a0f13d42834bcf816606fa5e2cbc507b92eb62d68bac8ea316b41ed877f0f061ff43f387510fca071c398c5230d7110ee3a38780820f10ec08387990fce1cc2460c62d1181276e05989da976b165c5da4bcd83d618da3a4c5930e912f2e370848c8e3700243de871a979316340d48b898b5a2e22550c5ad076e2a825ccc19b033a05dc1ac484f8b5a2e62066c559010204d40998099019a00e401a844b0a6a06723d7c7c90f5d1cd63c487348f3f)) (q (ReplayFast.packedGroup 6 0x110421f8a7114da119c2348a77057a2732387c3d30e1d353e1a0834b10a535361e985b70e251c3e3878d4b87920e845334bf98d5a2fe2677c0d3077233ba6a4c6ab0792310a6a3c601082934f60688d3c9a8b05dc4684d4386aa30b2568cad10d6d2eee1cb8b6917760f5a327c64f08c1350617481049a7f1ed46074d3d85c204ba69dc54f161d34e6682890a9a6f10bc39b4d358a9e2fa420c451d87721472699c78307b52d4e1a5854d0d3a0e945a9498b9316171c4c44d3189be2b62697c69f06821ada696c5f70c6133c617188c291530b944544bab8d121b625c5c3b9171515be1748baa8a3b2b545ab8cf08933115c3cf856f0a3a1262695c28d057d31362e98c4c96670d2c5994ba58a7e2e92693c0991a4d34a60bb83389a4f012c072480b86720cc4353831880cb212c032880a984b00fc6124d25882e105456f80330bf609fa691c34711a9348601d820c96a71adc3f08ad516ae2d4c5ee4d1f8076343268ec13f063119f656f89a2843f19f434985d30d5d087610e821f00b2189220cc54f161e10645ac4427884e2bf2638cb5718092d1634e8c708887110c5a244a38946161268dc60304193466295852d0669345e26f84609a2b17542ee86928cbf197c6504d138096021a688cd1114b91a462ea85dd0d21245e34f89169a2327ec0c2899e9a1f1a04683465f8bae177432f4d0d8c06083a070c0e10265342e303820c99532b540af4a59831a10dc52c44238b62108c57e4421884232a2044c08904fd307e55e8b68892714ac2494089983e022248bc69d122d342607181d69843113c610844c9a0f181c349443980c610e2682c6891201340e5ab8bb69a03216c1a388d299ff2adc0ce4cfd8696215267dc1ad16ed33e65dd83d899ef002c00680e49757034c1d08bab03952f1e1ed8bc706492d2e1d28b4b19e72b545ab8cf299eb0c6419d4b4b86962d2a679c3a519e330142b68bdc99df2b545ab81c90ada301261cc54d06961ae25fdc0bb017e005a5a3c55302a22fea0a1c17102851aee2938533033d1ad62958c3880bb05d402e441d82ee2d1c0d1407388a2112c2fd841c80e301c400080728a331ad428c86ba80ff05dc03f8355034533b60ba8077033914a626f85c90a5214b4259858103a5300e2c68756979f165c5e745438a86300a5bbc3a116ed30fe2fc8af0958b14f45624bd38a9a2f4a600c54d180113e62c68c3e827713e409d4b3d83522cf21b3c60506cd32ce0188cb299d7028c1434c1b82fe306a673c17319cd2d662a78b588a1f15442874ce98d8a0e64602492986a605dc4944b3786822cda673c1df16d92bf627d8afc99cb12a433a44ad8b0a02942564ce3836616d436585a50b09337e0d981d280eb07740b981a316be01d2625c5870a7a312a5a3c52b066d26ae29e8b469347153c2cd8b728b7f268c66f85bf14fa08fc4d546f197462b1a1d8c3b10de2338629181c6994b1aac6524cdf934626b4542822d1519082e134820a994b05dc29c4b89869632925acc59b0a210d9e286841a86cb0d9c2b6836487572d3c5ac83aa8abb15742b68b88890b00e4300848498b3187c12885fd18b10ab604e82ac99bb047c17b4cdb809e021a66cc3db0ff61bd24aec95d12ad335e04e828692bb2574148895a841717f401b820a99ab045c075430d8cf60c32669c61f0656087a58dcb1b03fd25ce2fe826f0062082a4b7c7610e4a01a24b5c06d0e4a1d824a4c275060122f623688bc928b19ec09c830a9287188c10f4233846625cc4a4822d12dd08ce4a282290466250a4a2c945047e25aa668c04f0c3e0882453c0db114d333e021806c999b03cc02180689997096c0278623044133260228216998f183c3174cc58daa1c2a65fc1a90b1a06ea451c4671145324e31187da83f700940fd4b878c1e17a46498658970318fc3118b808cb300940fe45cd8b96173432c493380da1e54393492b8aae07ac5c349298aae07b40cf44c1925624a42608932925712f4263892a809b01340c88cbe888f111c2fd80330835330e09e80a1002d32d602a8224935305fc1e081e303b101e62a9807902a606724d2c58d16ba16ea4d1c9a5048208d412689a2934b2694123822f1351269665a89a49983181c34b48c19182224a65fc02f011932f639a87ca997700dc1034cb98e8e06e25c6c747171932de14c89fa996b08ec53c4cb384ce081a658c09f17d20312657c0e30ce930c630182088387188c61841b98372157c0e14cad889209dc2254cab8a8a16ea2dcc5890b712e0e1e284528a13151c26680630a122e0c6004ca98faa18ba653c03b0a2d328e01d803f0a21089611286a90c461c0263ec727183b1df43174aa182de1a7c2a283b718fa1d5e55085ba8ac71ed43a08ca289371d5c3d187550b5a035420f87370ac6126a3a9cc1d0ea532962a6818a994715345548bd9031532762a7859b19361a0454d8c9c994317fc3494c9996e632645bd4c9f8b42145a64ec6930c0a144264dcb7b16e604fc64cc03d02a92c962a88b24944f0b245134be9806a00e4288445382f22fa40bc81d903ae05f422942bb806e0aea64bc09901d132562a385ba992718bc3be8762992306cc0eb4ba38a5a14d422747e995521fa45a74179835e05e40ea47598b0e2e8a338c671080502be3ba8759039900260578008991f1f045a744ed894e13b2646c02d018d) (ReplayFast.packedGroup 6 0x16b434e83a519e6072c3f0873d0ace15b421386b888df0a8c524442796463014217880085cb0b9444e44258b6e1c421cec14516590d6601d820685cb04c42a4862d069206a41d082e50ea1072e1a581650a9216b434e8cf3074a2acc3f0873d17ba159435c8b231a6e1d52098c131175a167c31b88f082631c440e5886711e204c45b78b37122504c60d481cb10ce23c42ac8081175a04c4365889506b2226c454839d11a205dc1e48ba7033a109c0ae803b0742258423740ef825e04d426e80ee86b32eb4287842506b22cdc450446f92c611bc4cc41cb90ce23c42c78081067a072c0cd458f8f6e1efc56a87c10e8e06a4040858f028a32fc05583a116b634f40e4458f835215642c7819c808315640a9804086b313ec2d985590102089c1a48359132e066c0a9820d141608b410e8a1e88df2834197822d1441109e35584ff027a04fc5f88ac8884b05dc1e486ab188615642d986cb09f6143c2d18afd084e01e45f8842515ee191c56483110bbd04c6433846f0f8e237c0408131112a2cdc1cb81ad0ab22cc41eb81610f021e0c0ce87470f6a051459685190b26165c343891116f2243a098c8df072e06b42ac808102ee067444a814507ae1dfc3c08ad50e8e072459681b901a2165c055813109c624da3e3c46f10ce020447085450b1a0e5c0d685bb0f8e1efc3e08ad50e8e07240688b74912b0cf41a08d45174d11be43380f111ea0d041a488ef11b222544658d4308de0514476858715461f043a38b2c91eb2364496854514cd219e52f8bad0b3e18dc4338a5f175a167c31b8703169623d25b8c6871a75297e52f8904829b05343d9468d8d1a30a252fca5f10b51e161eb878516e21eda5bac58d16ea0f622b7c4e30add2dd61708b7497ff0ee40e44bc98bf618ca564c6ab0792310c19d8ac906fd2ef65a38016842705bc1d98212977718042ff8b72976b00d40ab4bad8106239a5bbc6870a292d262ec8660967b012c00b4b158a7e31ca587c3d9087710ec0df4acf803e07fa538cc3309151dbe23e8c3a873b0e740b78bac8d8f139456c44018802141a1b2c71b06d60d943b786c70615163e0b0858e94cf0e5c4d24a618b221a245b444eb89d60f5a38ec1390e39297e1d08bc893ef104428b471d8e3a1dba4e6c6ef10a5259e05881be91bb2fa40634041881e2adc5f48ca3008120a625d8c348e9f0ba4406473f8a8a1b5a041c3d301061c322b7c0c30269020e48580830579072e0a28c748107020c0e5874f11f215bc34488dd16662164495873e8adf020c0e5874f0ade23e2413c6c119f21b622b7c8e10ade2404495859110b60d2c5dd474f95b2020c0e588f909ca15be4708cfb1059072e0e582bc88df22544138cfd0aa601fa0e5c46f039615bc3a78d048ff30ba4416456f88de020c59b88cc8397020c237856f0ff21a543f181ca893313642e441cb8b3a15541e98a5f06b6155c49585c9093212e426c81ca8ff3020c237856f0e9f155456c84e509b21d3c3f1c34111a51d3e56c84b9039612664658499104d15be466834102de15bc414874f0a7e152447b88e90f4b139c56c41cb91a623f40e5882c88df0e8436785b301060f243558c4308de1a1c34488f90aaa16743d28a5506961ac453086190c6217543ce867510b213642ab85c88f4b0f4c682859d0d0e258456c854f161e268c272803d08e611f423d8585036a05541aa838f06f60bfc57982be88df0f243558c430742020c5338695189a345456c867509b2137c253846f10511e7620889a28e9f0e746978acf07ad1b5e2c585ba8a3709cc31a41cb81aa152434f839d02de126c0e542ef89ca345a083c0d505de041a28cc51b181d13ae4b38b30894b16cc35581771886129429c44db8a222c545bd40838e1e020c429449982de15ba237c0d313d5020e4858083057a2cdc0d485950b5a2b642a784b909b61a1c58789a3028a0fec0de87450e961d3c3ce87f908de1b5c46983c90d56310c334849911fa137c3f1834b13ed11be2ca86db0ad211ba26dcad90972153c59b851906920d2c4e684eb09b6234c2ca83c90d56310c33487a489d72cdc0d4846309d6234c4fbc3c90d56310c2528acd02ee2ddc40449cd91a6273442d451995b212e459b81a90b2a118c28c88d307921aac621866913ee136c3d2c1a911fa1e9441649f789d61f8e1e486ab1886129456681611691146659b81a911a62ef456c84e70a9e165423189f70a321f8c3a381bd028a106442d817700f127de478885b0c5a273603f889c92d3035422b8c53037d1e9605980d5037e1e9464449678f06146c69f485387a61c323d2c74f0f4920be0d48b7690570f643d5c2c306d51cfe67d882a8107020c387c3d30715163e1d081c68107353404142bd87a61c4a041c90101061a5415e81590b1e1a2464389fc8b1f14fc479885d069605943d542bd8a7e020c34a890b0d1206a459e8b370e92051415e85570b1e352c469458f88c623d446b83fd02ee29b45ff819c857b1c3c4684083857a020c42c81c583520d2c5de4083857a056404186890d2a27f40a58b3d166e217c6a588528107163c1e9890710ba052c0d4834b02ca2e244fb873d0e7e0d7456a8747038a2ed40dd80d1105e02ac273808302610af6480890b0d2a0af421fcb3711a50af6344896712d214fc2ac83d302ee1c34355853903521d241c78145033a))) (q (q (ReplayFast.packedGroup 6 0x2d3a0c4c0f30311126e0a28d3a839b126c0e6487d810620423f9c7f31105219605280e8907326f4079899490331e54393806a8fe71a2443e47cf8b6632923e3c6fb0a711a463488a068f570a6c53f47538ba62d22348ca2b052e26f233dc6910fe5110622080510855199e2f98ace8903120433344a383a2128a33bc0e31351186e1348b8e895f12bc07545b9839e33520d7c265035d08761578cb28383070410e45a982e6078466f44998b3a12621b4c6c106d115be28f84a089f32b543bc81ad8f5606b226ec341173d13462568700833f07842ab8b31033e0752259c3411725062e0b483470315125e2cd8ab708310cbe25e85b90b521efa033c6fd0ced019630f87da80c3019440c806700c220e2032c06510c90cb62fd841a85e7119c2198402850b278c50682d7140908ce24b84d084270fac17c420d824a032a0e0c32d065d06be157820882eb18ec142405995f6088c02c85388117022c5258a2713d9022e04582cf05be2872045c9e905962792008c011001a022a09ac67b061504ce2f9802703fd04562f481fe81df0c8429540e1845607fa05fc33f165d01de2ac8aff002e01dc225407582e6068c03a8115035e074a05dc4df096502be009801501d101761f782f303d20204563817102ea2fec5c8819b00ba03bc006815c80bb0e1c0f482f3010215bc5a3813501562fec4fb814500ba02bc05d87a5017e165c2cc8938817f07a404082f30f4a04d40558b4717f627dc0a28175174e0d4c07080af06ae017405d81a9122607043a28ad50ee605bc1d981cd0426229a05dc54503521f3a057c05d010207a41798b47026a2fec2ac89f7017e02ec57f8175174e0d5c1068353028a02ac3d284b90266114422580d100aa103405785450f8d02be119891511560ecc109816f035202ba119c233114205bc1d981a90b321d4c0e6423389f608cc30d405d810207a45a3813517f6156405f80bb15fe05d45d3835706a613ec02e888081c31374070405d8b6a037c10e805c826b0fbc09a420d95e608342fe844e826b02040f482f3026a139c25c819b1722051444089050a8a16345c684f88c6f079431b48d9997a0412405cb391a751fd65d68bdc8a571d9439c8cc90b9e0c2a1b0cabf17d5070e52a8a2f06c2293a03ec07d0a56077c0b983c503aa0fbc0cf407d8e0a242c1e2870510161a5403e81df02e607542c187010386339c0bc83150e0e236446888ff19021a7c57783a70fea2a4454c87b506422c5246cc80b1a0a2cea405c1df02e60f140ea85830e0215fc2bc8b2902f216d42a98c230a722bfc321419f8346067c025802f19851f9e01885fd04191ad627f84fb02b901f60ef8b63035e339c0b98353078206c40ec880b00aa005c35a802f0346155c4828ce703be2d8c0b98353078206c40d781d9101601543f380170d6a00bc1a281a30aae00f401a814500fa160c2c0857911b2236c47c86e70921236e4808b9511e1236661488db186623b446c89ab11e530ce5ca890091b723dc47d88db13571b044d54c29891612445c087010e151ad60ef8b63036206bc0b983c103b2339c1a9880b00aa005c35a819b066a01ec18c85db0fb51f9e0b981df078207645b181af19ce0d4c40580550af21f9c611c55302a633fa2cac59501662e3463c4c1f8bc6185421b862e981f09c40cc8086844b028c14641db844a32d40be81da980b15341a586b697e316643a387f117d62dc45b44bed8e8a1fbc5f58aef16e305145b844b5896212d421480e49507192c0088220846b2a0c544823514f52f765038a0b0496284a5d6cbad048208f452d4bad948e091451f4a19943227bc2818a0e9747189462a4b978d460c9a5c8c17303be2b1a433c79f15aa219a5bac589099616f22d4c5a90b1230f25b0cb6119d1269609e81548d3313ec27e86988aeb0e544d245298d561c02259c0e30a5207942ba8579096614d40e94b5b86a62e9a5a5c66d07460ba466c4b3182e607840ec4b238036178c2368b1d886a100a57ec14b012101fe0f4807e957b0ea45b3873e8fcb1a2459d407d83be05dc1a98ac700fa1f92559c58d0b75299e0658b96835b06b41cb81c894bf0fbc1ad452983ca14a20a1c1b50285141629e850494431a9c61449f78ab233b22b1c3470ac5266627d8cb08937130c24d49638b16307c36b43b1835a2d5c56a86c50761229656a8b570de61bd42b68ce09033206403188a492230db419c47578c3a27dc107455f89fe13f418b434380c20d0a2aec54702ca0edc35187570aba157c559434386860632042c085122125860698d40922315645d181a0921f0b8c1ec4143861e050a2c3cabd0db514162c3850491eb017c0d048ef8b622c72262c4c501aa1e7c56a856d0ad22fb246fc4130a210cce5928b79028a0cca454c78d0fa520ae0d6882a913732a43df48958bbe1b4c5c8486781aa2fb2415c0d318c52006208848c85cb0b943ff47c78b1a312465f461b8c3618ca3dec53500e600f422547518e8e13e21a2c52b1845084e34f8345042504c609888e68d732dec28b855115bd16b6209851685cb1dec1b541cb803e17bc0ff4131966e234c172813100fe350c2ab81ca8acf00ec0ae41cb828a31d44824131884e159c098885b039624322c7c1a919d21b143de87ff100e1dec3c3882a8acf2eb43818a5e884f0d2c42d4367807a0d9a0e5c1650a92) (ReplayFast.packedGroup 6 0x27cc0e98a3315be1cec241875683a70074113828f013628143288b2f163a00dc30e8a3d0bd6074c3c987950faa1c9c18f8a2f030a27ec21a8a3706e717f4630431f844e094c1368a1b146e185421a862e83a70074147809b140a19445978b1d006e187451e85eb0cae10d451b85fd041d02d604d8a050ca20a3c01880b5165e28ac58e81d304aa286c16489e705bf042462241d3851e06460188206816b026c502828f1965026e147829f05320a8c51589bb016a264c08f809b07d605c613882f6829f1b7c3768c50813707e404a86510bde0a6414f8a2b054626ec05a89930136053c08f802d12b6259414780cb018a05c4241809f0dba2e220b8c299054626ec147829f145602d44c9811f019600b4062845d0ca212242d28b88829f2d1c013811f005a256c4b281f9051e05c453b80cb018a118c23e847f002a027c4cf85030eda053c51683790d0505c608f802d168e009c4ad8965051e032c062847f013e19fc36f838f071a1a4c1ef835f06f217e45188a2d16720c7c1228b1b15c5026e14f829914560a8c4dd80b51326047c016895b0ca2259414780cb018a311400a809b02ba05542d085530322027c0e9817108fa2dcc36f8b8882e30a6415189bb016a264c016828f053e28ac08f8651018a25944ad80cb0b42027c62289e708ba229c008825b14360b7c16e8a3b14620dcc1ef86ff07a102d614c82a313760a7c51585ef0ca207e4147801f02e2267c05a8095048626cc4f98667146a19241794667806a049406580c508c600540ae8501080e19263c9876103fd0d3e190834f07a60bf2286c3f3060102d614f829914560fac14780b508ef09cc17c40b58ca207e40b8899f003e0a6415189bb053e28ac2f78b39048e10d423b8a770a1a192423180b48c9310d4123801f0bde100c3c987610ccd1436078810d024a279c51a804312660bca23bc29f053228ac1f5828f0a1505c61478651053e0a6423b8a25145605c45a38185145e0fac2858a7702661d7439c8299054626ec01c895b0ca22594147838f07120d7c365830d145a0ddc3748b06861b04e4186450b8dc60e3a0b8c28f0ca2259414f8299054626ec23b8a25030600e400f805f1456256c2f781f903fe1d7428580950a1a05c451e450d8e72060c0aa8137027e28b41a381348a1700e41f5838f071205644d28b7f0d96142c5804477844e091c1168a37143617ec5744171807219242868367090611dc0ae815902e204f4563858507d61b7c1c74a2585320a8c4dd829f145617bc01c801f051e07fc3b08725144a01a407880390196311423e89e701f228d2512c04313ce033e04c80ce936707e44d949fb80de01c402180f1188a279a4d9c095030a051402f819b10b5267e5358a0e812b282c14c8a2e807f0a3c5738c7f0c0e18746308227003200fc01889b3165e267c30d825104ca2e6451c89fb172a29cc6888a25012a1854022806f0e461d9438a8cc902720c745768a5297330a6c4f98a33146e28bc50d8435164606140228b938f2a1c9c03749b3844e0a3c4d98b1d1392270c4c4861b04a209942f689c7137226fc21a8615008a061463e806e94ef28f414c8a7692cb256414c896494d729ac14c8a32968f32dc4f94b39946e0a6453940b5816a0a3c59c8299051e032c5a389c89673032c4dd40b5851e02d45cc8297172502d605a8b31051e2ce4659899f933e0a6c4c94b99940a0a3c14d8ba0816b0a3c05a8b9905360a5c5d0cb4714292e6605a828f140a2e4e1518b4714712c861bb8b2097231ac451e40b5967202d25a3c6e70cc502d65988b91173e017c147861b174218245c98b4704ca0fac1ae8b990ab202d414d89f3147a28dc519850308da10d449340b594ee29ac5ca89fb0a06249c05a883a97430a3c30d81af168d2e7e371869497232cc41478b910dc62e225caca73086a29aa5c8cb3117222e4e1478b9300762a742fe8603040e09945a44b9380760a3c14d8a3d153a17f41038a3704ca2d725c8cb31051e1ae45c6c5a317130fcc1c74b4796920a6c5a38a3c96bb1ac45174b4994ee30bc5394b478dca28ba59fcb3f13760a444db4b3f853a0a4c5024b3196622ce6373828f0cc51b963588a368ccb2ce4598828f14561b9433249f58d6228fa332c9bd052e281c301828f13ea1bac34985dd0cc927d61478603153a27d46868a4d159e00fc5218503016220ea59cc28f01952cc61478b2f01962c72341c68306312cbe59782a1053628aa597ca390526292258ec9bd13920a544dd4b1583d604c257fc14b167d2bee0f28b508ac705a42b14ad780aa03a2567c03f194d2a661f98a408d47306c2c18c18876f07dc0fa8173181907361a986ab067105be0b786a3076e07322b7c66d174115a62b4856e91b3163405882ed11b1141e0a58506952332ac68187be94ff0b8c1ee4a4b8d121d62268caab07961b3c29b84d103ad289e1a58519171127de65c87c093db05140dc41bb8b26052c0dd49ab8b4616124b4c1b302e607740ea496182e6077466f493987a61c4248ac0d317fd0d263db83491785236646c85bc92271b5438948ff91b62b5c4b044bf835202cc25f896891b70e84627440b8e8234ca060c5810af2138c20580c10915067e0b9819e8bcf181c690430b8bce2c72003c00700060c8418585cf042d22ae34e86f4914f168420484888f131e242dd48a196ba)) (q (ReplayFast.packedGroup 6 0xdc30e8a6d04161ac4534406b824a01aa01fc021016a0a6c14a809b051e00fc04a89c315722b6a04acc6115ea182455d403f940e00fc4db406b88fa032a01fc03f07d60bf201fc10d13c60b4c50182590425008605a829b052a026c147803f004201ac04a89bd06e6291a04ac2650c362bd44e3406b940e284c1f584768043032402f803f016a0a6c14a809b051e04dc50389b7012a284c03589ef0336061404b8a0304ba2c4c4f18021142204942864021808600842f6843305e603e440c409793de061414d89b7052a281c01085ed07f6011411b8097142210cc5c982f2812f27bc0c2895712aa0a3c0928097141203bc50c81d310b103be2fc80cb0d0211d423f86930dbe053c2c2800f06ee2b7204bc237030a04e404b8777051e0d3a04bc09713c62c4c501823701dd01ae01f809b026e284c04a80b501920a3c14a8a07053626dc01a80cf13c6010c035850d04ba0b4c501406b804217b40788125142210cc17987950e4e01ac1a6806c812f025c0218714826f0324010805f007e17b405a829b052a0a3c09d8a47138e296c01b861d02e22a742eb8af5044e0944511813f14a20c84106815916fe05542808463026e101c295878a841b288c52d8a510642017c1fd86f1083a232c2198a6f024a032c062847f002a051c0ae413f827e2a6c68e815506da0d146944171851e00dc30e8a7514b6017c1fd89f9033606142818859171a145a09dc0b505361944147813b0c362c7209dc28f06e5032601f80b505360a5414780c9027626544c4820b133904ee1478973043a291a064c09b131e026c01f8a13051e02d414a8a07053626dc13a811f0a1900fe05a829b052a026c14780c9086a10c401f813b02e22bd41038031131105c6132826b132904ee50389b7131e0fac09d8170828f154c5b9403f813602d401f80c9086210d414d89b7051e0a54503813b065100fe0648435016a0a54328803f028e27d40a3821d0d62265a0e9c5170b42032a0a3ca4d043a268209dc11f024a266a064c0b505360a5404d80c90276281c57a89bc8277032405a813b05360a3c57a814715c227020a3c2d105b20b5c4dc89cb192626c209dc0c90c520fec05a829b01360a3c4db813b1406051c4f181d305b60a1450b83df12860bdc195811f024a02544c78a11089a093c45141d388c602d404d828f01920a6c4db813b1406051c4f181d301e2047c092898f14220084021830b0f2a1e3c39387a700da08cc1278a171416250c195828483a70a3c064850c828f0434286413b816a0a6c31d8295013618540a381d3131e08ec169828305aa04ea0e9c09b016a0a6c4db811f053626dc016828f0419051e04d80b5053626dc14780190042088a064c0b50536026c14780c9003200840a3830503a626dc111c98f023e083662282d313c5074e0a3830505360a5413382d30445051e14d8295140e265412a82df05a62872064c0b505360a5404d828f0192185420280c90c2a02d414d828f063e026c05a82950c760a6c06481470c2a0c140218097044e17b414789b71406096404a81d308060bcc231820d1421074e3c587950e2a1c9c09b806f0306061458189ee828f183c30a85ed03a60c140a389b713c6280c50b810d00aa325c24a84a71422119c17987930f1e1f643d38655099e1b542db83f30e25051e30a828f04a226e40a389e483a718541478404819302d414d829501360a3c0648405019202d414d828f063e026c0e980b505360a3c4db89e3021a0ca20e9c2270bda02d414d809b051e0b4c0e987d30faa1e34392840308c61194182804300da03c42418251019626da241c0cb1371119611380b5052a026c5038a1d0cca09540788ccf1329074e11381d2880b281c4de8a1d006e094c30e8a3f0d622932194c3f305f90c7e1328251143e26e435880370c3a28a2182c305132209444c7430584b6099c50142df851e281c4de89e900620b7a064c2270bda02d414d863b052a026c147828305a60b5409d82230c5e1f4c3c6840308c6119c0648665137a048452240c984ce26dc4f1802d023e0322111c28f131e26544c4898d028f00dc067413b8bda01140e987d10fa61f543b285d10e2a1e343928cc909ee0bcc185840500de01b40b483050d4211942a08147020a1cb4399879f027612742b084210a49074e2f6862e816b17ac51785a5146617b405a809b140a1944147803f044609ac132826d13262cbc51b81d3163a120c18f4223947a17b4216820715ea0824005803b006226ec2e985fd13e6264c2368a370a0600a43c58739147a192411d8a1b04460c7419489451459192644b8b79113117ae04d8a050ca20a3c2f5803f0c361b9451e44838fa627cc01b84828bd7026c5028651051e2cbc58e80370c3a28f463085fd0dc900a601486568b4b026c5028489851e2b2a1bcc13901dd02d6328809b140a0de405a826504d228dc517803f1721120e3c68482816b0de404d8a05051e02d430d8a36816b026c502828f06b202d44c9809b140a0a3c56d8a33086a27cc65d89bb08da081c5738a3d0a0623b447485a1159d0de604d8a050ca20a3c5978b1d006e081c147809b140a19445978b1d006e187451e85eb016a264c1bc8a9d0bfa182451b8a3309061e4c3ea831f16b9120e0108435080a0c2c280846302ba005458f4379851e026c5028651165e2c7401b80b51326) (q (ReplayFast.packedGroup 6 0x90c01e897d0bea00d44a5802503fe0fd43b087250e562c14244895109f60a3c159897501f601a40388003086602e44bf83fd01e500d601a86b480331bac258400789fa2baa000c001045613ec00c87610e4a001c2fa85ef0be617a44be8983130e260424284471296251c0128045007e01b4034842d030a0d9c4a94049823a2562003c001000e0c844bb84fd063a13fc1b6831a800f001c4a5801901c225f401587610e4a1d743b280010456084419e81f9009204544a380451992185c4c280fd12a20b244ba83df05620bf4078812502ad03f64a3897d0326047c07e8974823f0b8413c81cf023e2ea20e7c94712fa14bc293897f089610cc07f8816832703c4087815780da10cc4bf4115822a25d4164895108ea047e0e78958822b0f7c158811f129101264c0861517fa3324024894709ee254207ec3df05620bf2003c01901c225f401587610eba1ce43b28001045603f44ac83e1022a254c0ab8211067a14c4299833712ee0c84003813915c61c6c1af8049079e25420abc4fd09fe0db418c411589f613fc017819281fb0064070897d00561d843928001045613ec4a38045007e0f9c034895303060562079c119107503863b08725022a252c16384fb01fa03cc4a38447088a03844c040f3804a000411584fb09fe011401f83e700d2254c0c18156807f03cc01f42c7800208ac019803d128e254c022818507ce122401fc0fb12a2256401f897481fb04544a58025045625fc1638033007a251c4a9804501fa0f9a163c97f12961d8c3be87610e4a15ec27d8573058e260430a862f085a29c420b42c789f6111c1968947085a011425f41158ec61df43b08725045613ec01c81151302111c1968947085a007c022806f0472060c265895283f71ac44c3411589f600e430a862f085a03863588c37130d006600c822b09f60452000c22b09f600043b3875f01c204562fa85ef0be625f44c18987090a252c0fd828f0dd619ea070c0010ece1d7c00cc0e10032007c013894712a600162738958800325ec191822b09f6001439c875d00022ff410b89810b960384015801f12fa111c4a34001845613ec000804501c204544a385f51302111c4be400592f60c1c1638975000a2562183c97b064614c419e853304220ce42e7830712ee0c24163839512ea0fcc46443078a620cf429982110672157a002c3f112f60c8c298833d0a66084419c822b09fa13fc10b8005060e0c5c4bb430792f60c8c298833d0a66084419c8307072a232227bc02d09fe026459e44e789f613fc0c9c19302ad132e27d84ff17690f9e116801f030a25bc07043d187a20a74150829315010f461e889d30522275a1e8c295053e273a0facadf0bce2dca01fc1cf07ce00fc08b82fd07a20e1438640538a922b4201fc3e7022e073c0fa85c70b8207c42ab85b90df600fc2d8857b162100fe08b86fd007e014a258c5ff0d31014e2dc86f909561bf408b81cf0b8e12c42bd805289932d9c41544ab8b6214bc255858481cb23e447884c91059014e029845f01c9014e02980570b8a132a267c5f90d2d132e2d887c6898f006c25fc0fd00d912d659f8690894b0acc17e449d8132043c2538ad6892f078c5c144958996165211ac02b0469122600d8ccc869b14f41a6418b8a9a062a0e6c1770399120e2a0850688ff153c24b42f38bda0bca23bc127181d0a9e153879088eb042469340298be200a2233c26119a5100e368840281071b5404140a7814e193a232c7db0bb22c2a221c54b14b110763678ac8880f0f2425244058b421d5a201c6a70d190ef62cd8d34876f00ec0aa427d84f6066413e424b8352259a03cc17300f2114a122c6d1144108e60c2806e846b17d433887ba82830ddc0a08adc84672c843234231853e0a844db42298b42237a075c0eb045208d41188239150903ae11980eb047a0914546423394f629e41258a7c845308a4117823286e72aac29b8b7c869f0ef40718c9086930bb41ec42eb85d60d22086c35302ee154c086430b861620141a2434d82961d621a2c66d07461bd21a1c3b719210cae5548ab50315040e02f8102839306a40e443298042292218fc14511e90c2e06d8bfe860b052c05f42f78f82325216fc06313150b6e2c68bbe85b3079436342d796b231fc4d142d58db21fc45ef42d38a8a292a168c69d152109be13787e6850b2fa462242838b462dca13ac3830702198a133c5e5086a00a207ac0f5131108ee40187a3105106360b480630a960cfc205818c846708ac54a4223801a083a10ec2e917b5084e3538311066904fe09f8b74841b02cc4fb8b7484170d4c62041d3816623fa066cbe70e1902063d285550aae139c066808107f2068c3de819a83a30e645b041a586962bfa0b7c0d502dd02266038088831f328c30e40c9869603220b8c7171745056e0788a66829f31a440f84c7103904fe55f8bce827706941bf4137805e3052086c1e9185503be1e1833881d72a3c1208a8a819f00bc0ad40c98352150457e40b582d20d0a050c18f1339026e0f38b50812f165c25f403f83a2028425a80ea80430a3c04d80b5052a00fc50380211711025623e84428043026c05a803f052a281c1f9809b016a0a6c01f89b70042283c14a8a07051e00e44ab8955019e0e2436580950dd200e4583409586e20a1201fc03f004202d414d8295051e122452189c314ae) (ReplayFast.packedGroup 6 0x4600880b3191a252a002c003005e0012021c1571a2500fe001803f09f6111c4be895903f200044bc80fd0006033c4a9894b01e200ac1478129024e04444bf82bf12a211a400c8093130e02e4394876c807f01240014039824e256200fc12b02420afa001c03f12fe251c031895101f2010c00f8065085a000c4b581a2800700e401f800312ea00044bc8273024901960018975000225e428d803880c7000c4ba82110072000c4ba806300022c244bc40638006073c4ba403f800625d40008979039600e40018975000225e413982ff000603844ba4039800625d408f8947003e00044bc8981048e068c3b08725007203c4032842d086e0094031897f1296122401f895107d615f42988711182213ba032c00312ea260401c80f1128e007c12381a30ec21c943ae8765000225e41f582ff04b225c40228bfd00de0c740c1835a8073251c00f824703461d8c3be87610e4a1cac2f4800312ea047c07e828f000225e4032897f00722614038806d008601144a8897104b2324a038c947085a00944a5807108c602e40498951023631ba038c42d01c213c201cc00112f2251c00f800312ea17a412381a30ec21c943b1877d00ca25fc390811f01fa0a3c01c81fb13060fac489863880cb10dc01cc06d008601144a8897104b21f6c306862e8007251c00f800112f208fc0d187630efa000c4bf8039130a0b2c4b882cd12f6119c4c085e9086e331a01cc947000625fc07f801f047e068c3b1877d0ec21ea4392894109e600e44c085e9086e07f4317806d00e2151c309861102ce1ec463540398c3204544a3800312fe03fc00f823f03461d7c3b587610e4a1e4c170811f01fa0a3c0fc84fb0a5e149c4c182bf05e625f417885fb007202541e9841b00e6060c06181f712b1000e4a382e1000610b411a898100ca2544164822b12e101960018065085a047c253813309dd01964a382e1000608d44c081ff1309000e4a3801f047e068c3b0872505c203f4000897903f2000c4a8806512960afc07d806d008a25c412e89810bee09845744065928e08fc00f81a30ec21c940018951023e043c131822d09da26040008979130a0b2c032422d81fa0a3c1164263847e007c0d187610e4a000c4a887630efa17a46638985093a05744b8425d81fa0a3c0fc894b057e2e045c38984846b03f40fc802503f60afa099c11912b1047e099811f128d08b6231847d046a25f20cbcc931309047e4ba8197023d08ae000897904c218d20ffc00112f20b2c4b882610c3e0b3c3ed8950823f007c11f81a30ec61df43b087a90e4a16dc4a0857b09e613ec2b9897f03fa26040ff842d086625f42fd832d082a00e42478d2d0c3e186408f897083ff00044bc80ff003e08fc0d187610e4a000c0368951008a01964b8826100c907f607f823f003e17a421b80030c5e134c036807109aa183c30986110a9a115c0b387370f421282099c947003e03f4000897907f204cc113827304b2068c4c089710ec21d8c02287250efa065c4bf8437183e131c4c182b5129507ee27d842d086a25f423d8d46826704cc17f41a381fa0a3c0fe85f30bd2261c0038980826704cc0cbc5c712b104ce00089790ae6149c2e481eb06b904964a3852f0a4e091c116898112e218d430f8bc9089503f60fd838f01fa04cc45b82631296065c2b98527024a048c2e4419783f60bf4099402589f6009207ec00112f204cc0cb825912e209cc4c0822b128e068c2f9801f04ba07fc3b08725008a07ec17e80f100da10dc07e422b84ba08ac0fd8133000225e4138889304c633744a5426385461b9c4c1425d844e065e0fd82f90265033e27d84ff032e033a12dc47712b108ae0fd87128423045c4ac41fb8266073e000897903970fdc4ac41a3930e00044bc813307d6142a0c9c14b1201057630a862e82af06644ac413389f604cc5cf8986826725d445b829d053e252c4c1800112f204cc1f68958826704cc36a838e826713ec242897d006a254c28186e71205047e1658984822b13f42fb8c5c81fb25fc070c12d12b10266016852f0a4e02340438121089100962168435086e25f43b7897e8007010c07b806c800300944a3800312a600044b884fd09f602644ba823d01c2098c223889912fa140c267898681c326040fd84fb173d02660128947000225c427d8099173e01aa04cc25b19a100960018953000225c419e84fd09f614cc293805f048606140d0884710b200944c381330a061d844be872500d6187c12e85fb12ea02542ef8099129603ec14e8071109a10b432d8d24813325d40fc8983053e0afc426409589f600e41968095085a25fc07f807080d7261c02ac6b1130100962938003067a14cc02f81a112a606141218847004e00044b881f90032260c0e587610e4a00944a5805512a2010c037806901f203dc4bf8975056209740358981086a25f202ac05f09fe14bc29380550132005c01c897d01c22c4c4c080f3889e10d442a40e189fa13ec267827e804b090c00c898303961d84392800312a60614055848912a2038430286e30d31000e27d84ff006a252c012815d02b200bc01e8183128e25f412185f503fe1d84392848912a2000c070c97d0bea252c012824303fe1d843c9800112e207e42bd857313061244151846d164622c44c08b13057d000e27d815903060cf4299852709fe057401781a3128e))))) (q (q (q (ReplayFast.packedGroup 6 0x23640d380d116c9030e0f786c681731b3c1bf40a387a22a1c549829713b90266174839b178d024e21d83d4810f2cbc58e4039872600e2035c9a3158234ea02ac0a301d1012e522899b01f62712021c5a111dd00961e281e31a11006e04380250e0e0f1400d804300aa06ac2cc857710b624145a787c10f861d1c3f887990e8206f45b4814503261a1c035804b0aa2078c478882d099a10e2043c02507ea1be404380550d9a1b3c37b8881075a024c5204095874e0eb443c409394ca0b141678a31044a27aa043c3f3004901ce2a78c9880e331140058c9680df002c609401b808601540128707120a06ac364806f0aa6006c39f406f9a722cea00dc01b0f8101b610d833880d7006c6474069801a302a032cd070cf9018e0b8833a80c3189419d40558d9e2382027c84f118d012e2c1857703aa05e42968c988033006419d40498bf617e45b9404583d205dc5ad40438d92242a01fc34b10b900e61a08784805f04e4011871d026900b61ca88e080570b141ea40298d921c4a013c54f09b5009636486cf071500762a984da8037166435e85770e8e1fc40de8bd90db100661aa81c080231e041ec4007872e209a002c27b01d6224a001c63f0bfe1b843304001800225b4001826f000225b400180310af613ec2b9800712fa00144a58011130e0064067826b12a6346c2818983092211b447b4019800225b400e801189fa13ec6604005800225b40018031056e18744c3898115ea09ac0024007800225b4304802709f600044b687df00061114612857b0ae6123c15c8aca800b1ac44bc4003800225b400289790af613ec2b980030bfa001c136898715ea2e3c5798d2112960ae44be849112a6260c236850311ed000e000896d128e000c4ba8981049a00444a580fb00320a3c15c89830bc6006c4be8435164611b43c987d90faa1734317401b800225b42bd84fb0ae630943ef848f09c620b200cc981002200044b689470a5e149c565897d089e10d401280191a3e261c00d8952804b25f44a5800312ea15ec2b9898309220a8445e401b928e00044b6800512f22b2c4be8435000625d427d8503117e0fbc171891e8023000c4ba8947049a00044b6800512f200dc15b802515ea00d4107861d1596094c4a985e1130e25f44b882670c2a22a43174005928e00044b685330a4e0cf400289530342061400d89810052252c008802510a900a600d8947000225b419e800512a6061429385330342000c4ba84fb0a5e03ec0148c250fbe1144271880c8053251c00d8981000225b419e800512a606142938533034214bc079897c8037251c000896d067a00144a981850a4e14cc0d0800312ea0924014894b0036095c4a5800112da15ec2b98b8f15e60ae44be8491130611b4424401b92e2011400d800312ea03ec124833d030a01a4391802b06f225da015c4fd09fe14c4299831912220c5a014c00112da17f4013c037056e083a00ec06b12f1004627d852f0a4e113c228847d1849001627d84ff0acd000e000896d055e00044b6800515ce000c4a3800112da001463f8953003a089c128826504d225c44bc8981008a1854008897d086a08e43918765042e0c741908aed12ed00460008acb12d90016000896d130e0014008826504d201544bc401180020d644b64005800225b40028979002226042fe81ae8023254c000896d000a25e41328adb12fa140c00189470a5e14cc2938629086a113c008819d07ee009c65d894a804f13ec45f857b0ae602ac05b8927091604b418040118a5e149c0018629089e251c4be84350af613ec2b9806112b2048c096894b12fe122c2348926800b000c4a9800112da14cc293833d034200141348054800b000c4a38185000225b427d8adb12fa140c4258237049e25c462c8980800700044b68cb300020abc4b64001800200144a9400192b2000c0008979002209c4093803e802300044bc80030332009c4a88011130e03f40fc8975005200b408e82c912e2097c66d40278022261c013802b130217a400180fd000225e40fc852f0a4e012c01c802f12b2066402189750482068c3b1877d005200b404c8c17085a32b4663822d130a171c2764043800225e400181f901fa00e4138803f87ee0bfa017c00112f2000c00889870096009c27d8033186e10b412d802b130217a4001800112f225d412081a30ec600bc3be8971198e097c0cb403982260424014c019057d00460018011005204444ac4029802203f41478027005626042f482010ec21e4c0018039007e25f4014843112fe04a44ac403f800603f42bf857b09fe00cc0178971009e2fec5c24039802200e4001401181fa0a3c013802b130217a41008003000225e4008897d007e25c40178271008500be0158981000600cc3b1877d01fa07e427d897505922544024841b085a00ba024c60109ee0afa021c04312a20b244ba82dd07d225ea021c003006600040218978807f000c019800112f2097c0278157010d00be2f4822f02b9004607e828f004e00ac4c085e904021d843c98003000225e427d85030eda00a441d842d002209c412f897512e20b244a8802f182e00b4059894a805f00044bc800304be09c401581f904fa2562008c46309f6004441d402b800603f4147800112f213ec13b844712fa00ac2fa803f000a254c00389870a0620ec10087610f261db40148463085a) (ReplayFast.packedGroup 6 0x4600888d3166e029c0f088808023029c1e9801903d60784008882f01862222008c833102206ac360801117d906564098b371061016e1a0882280331b3c2cd854f0b5e13ec6a483c90d561f3c0bb862100320c4426d8153032a0ce402d8af70b0a191c6724121843a246a05fc59b0a9e02fa053c0a70e1d02fe2b187830965004656a877900220e5c0d640b99666246a053c3d3014e1c32057c09911a5029e1e9819701e207c4057854f0b3603c42d784fb03661b3c2c280a708be23741e9812107960d7c1ad8c9d1a9e02e41c782a511a6026443582e913b5029e27d85af0b3604840d986cf0b0a029c64e80be84372b2c16b4197832e20b2090c1b30d9e2ee42568d48815f07c41e586cf036616bc2cd84fb0b0a23bc22d8121193a02fc057838f05520aac0398c4d0cea2df42e388010d49048636781b30b36153c2d784fb17721aac0bf812083cb166c2a785630eaa2a9c4474197832e071442d419783ca220204fc66d04760d1203bc1b309a101062cd84fb0b5e102402084e11796027c03b414382a2050a008c39717e200420c2c18508522bda0c6c5990e8e1fc44f6880a82bb057422d868f156100660bb8019066903763678197017d00a60d985b509f605fc5a88bb90052037c06e80e30232042c256841d061e005c209818d091904ee369813b0bbd085e0f58d30842b1a1c289421182a608a2107c8d1166a2422061cbf1018502be0578aae827f2dd4106813f04021f040a2856d07f61fc45bb86d8840302cc5ba813f0f8215ac3cd847083ff12f464587c50b7907f656587fc83f7103428a41f98c8219820fac31f020107561b783750669073e472839311ad072e1d1866d03960d120e6c21d0ff62eda0e5c5690de5036e06d88b6835f06bc19f840a803f007c45b41c18f5e13d20d7c5410609068e0f08be6833b0774616419989b22fd20cbc38518c90636373871280531aac1e680290e0102fe1e581b306fd02d634e83a10b1d0266174854d06960e6c0b4869f031a0f6c04c8ad10efe1e0c3b987b50e820c9c61c80bf016a08542f2830d183a1dc2040c59d010217220c9c1ab037d063e1e583428243057429c4081879a05fc35585b309c2171c60d86a303b215fc32185c30a71017602e808081ff2cd446940e1922a20145c540db81620bb458740c38f02087203ec3c500fa076205ec4c90f6d02360d5896681171edc03cc3ad001f1efc3e087790e8e1fc400740759736234a032c3f516a101662db870a80a30ee43eb404d817a2f4201ec1e3069d00be1cd8324803f02c40dc401387660272007c36915de2fac0178c78800b07bc3d2854f0b36030c00f807907e607bc3d2859b003e030c384854f007a004c0068ab717d204bc002859b07de003c1c0818f1a2a34aa007c6350cc611940518893118203844d689af047a269a002c59b0a9e004c55b81ef17d204bc007803d0f4a007c31a870701861c241f783e300a2198c00280a319d60dd4026405187c60fbc383870907022b74026c33100b1004e0f787a50186106401e801f00ea1c1c384801300ca01340468051043e2b32032c01303de1e9401e801f0e0e1c2402cc6350a9e13ec2d78c4d043e016407f401383de1e940618419007a01d42cd8ad909be1c2427d85af00d6004c68a8064802707bc56c84df0e0e174c2ea86730f4a030c20c801f00ea01a40aa801319060884045406b8782114a01ec0db0a9e166c06181ef0f4a01ac2e98b731a7600f400f863500ea0554009822101ff16fc44e40db83de166c3d2854f16e634ec01e801f00ea02340098c98803f07bc3d2859b05ea0fbc03a8ad909be030c384854f09f616bc0cb81990832007c06d4065988e03fa00fc1ef0f4a030c2a7859b07de0bd43848197033210640c7807515b2137c27d85af0242019403489a503260e0400f80a70c9a0a320c9c59b0e12063c09288b680cb07bc56c87a50186153c2cd83ef05ea1c240cb8199083201d426f84fb0b5e019206dc27f00cb2b7c0c9806480eb07bc3d2854f15b21c1c384807509be12e448688fd12162204478841f0d7e036a0cccca3180d065e2cd854f155a012403540db8772036c2b741939346177433f80fe80f3328c0fa8d0b0d7101d603c83e500e9063e2a7865f177601aa0c2c59d11dd057602b852f0b0a12ac43241578a8e1e2209cc1e906ae30b209ac4fb135504ce353801706261a12096c5db0d5a33d2095c8b9115e2f5c439411f87e60fbc37386e307ea0e0c1c3812b023e021a095ccd70042049c63085fd1691049e0108129024e2922094c0211471049e1488a14823f047c66b8125824a08c450a829d13910496503846f1379028e1e880a282471b1414083af05ca2eda08fc289050e1754111411d831e2dca051c0a3023a0a8c3d5411d93a20a644ea4115875e0ed446340c58d6a161200ac015001e0312089c60718c104261f7827e81ff01a44d28c84813b02741c088b681fb0efc3198af10d52310a04ec705077e027453180fd054e03f41df809d14c628c415d89c105262a6207ec3bf141a03f45188291153103f61df8a0d013a298c15689c1053a2a6204ec3bf15320084147829f054228344e0809d0516175463040fb8786073207cc89b0e7d03ce355817f06721a8c64981d881d70d1c1da8a5481c3038412182491509038654a823f1511033e2c689670692)) (q (ReplayFast.packedGroup 6 0x7c416402b8b26165c49a401f905e001e0298881003e00ac49580070176167c31b869d00ad00ae01587f903a22382015c007003e167c34e802b0c6e02ec495805791e223f404f88f8805720b400f800717c20e4400889010b260e1402b401f803e216c1a580a6803f0044480885b00562bec00f4057916e036c1a4856d18e21dfa015c6ef10b60d2c05c80111202216c02b88b7105a0bb40154057870a001a029c097000d011e29f86890381001e4e68006803f234c5ce873d0e822d5c3c18046800f242c00f805701220f4c0298b15012606a434485930742001c41940938122015c00f809300a6155c1e98b150a7e06a43448749028a00441d084eb067a10fc3558177079235240d086950ff20ce46658a9680a7014c00f409387a6024c58a883e800f1b04530800709f21fba049c1a510bd02464178057121501861cd81ae80af007c429805311020f4c0d1838a80a7069442d402b8696052c2c9853f178a0f74291816302ce1e043c18ba50e8e2b0c3a087310d1606e403b8187086a002200fc90100230f4c00f80530022015c0158b15016a2092015c01f00ae0044029859b11c206ac3628ce907321ffc40188070ef61e8c3c3836b00c2220441688f902e607845e6821716be23c447e87eb10520cf4015405780221a7402981cd11c1014e00f859b00ae2f34416882f00a5015e00f83d300ae014c58a882c80af015c0788053035223e407281d280a7014c4404011812e0042037c385116d015e02b801f00c324ac416405780ae1a7400f806f0022014c36584fb110206a41d288db06161d6c47e8807030a136434d88aa80af007c00887031256014c41f882f1121014e00f81e10b3613ec2d780110d9606cc2c285a9014a2f8456c80550a9e05cc5f181a31846015c029846080af13ec2ec85dd0d5e14e402b84411779014e00f8be30022166c46983410346245c27d8be10d96078456c85a900aa0e442d781b30b0a153c495855508e60a0c343805311fa2d2c4164053907e24c41748052803f004400f870310b62204486834b0121007e42d834b0b36018431b801f11f220b42cb80b3013223840d5802d0ff2024a04cc59b00c218dc416885b06be02bc2cd801109f616bc0d980610a1e153c0bf83c708062fe409d86e31935018642d834b002201844408091012f1c0c48640618022007c381890d0d3a23c447c885b00c202ec04f88fc80c323c447c8097013220b407280b305bd007e2138011003e1c0c42d890d0122220200fc01f05b220b200fc54f07a603c400f81f100222b642cd84fb0b5e02b45b98b7b00e611cc09e86dd0b09007e00f80110e06216c1a580610173029c48640ad8dc60042030c17f01e200442a7859b09f616bc0d986cb17720f1c2018ce302ba018200fc0111a9e1c0c42d80ad003e0042056c0a7015a1e0c0e783d6815b153c2cd856311a5029e5a688e0803f0e140088703116e0bb448b801e813304dc23f40978a9e166c5f480c700d20ef201cc03911a5020e1e680f281031aac07740778b26120a037c5530421018e2a6832a80bb118c0ad40558b62128a01fc599049500660f7805c80231c3c008803f16a200641e9813111010066008803f16a2006443e403f87a6015401f806300de2c54447406f80320652031c055007e00441e980630262221c0f2884480c700644188813014e203a02ac03f0022020a01fc01107a60334008859b0b5e13ec1e9803f00ee1c3201fcad90a9e126427280550e19006638783d300221c3400c8be701322b642a784fb00de02042038063007d02061e980110e1a00645f3843f007d01be2a78011093215541e9870d00322f9c04c85af09f600fc59b88d302ee1aac1e4817106720d54497893f020e22b200cc06f0032026449d891b0b2e02cc0c987470f020482037c01907a60044386854f00de025c0408099017200fa04bc09911a602fc48d406f813221ba00cc3d300221c342cd85af09f6006403b882f007d018e49f8097127500fe04c888e8033166c2a783d300221c3404c80f10aaa126402a803f00c61aac1e4806100323134034806f026e039c2158acd03022fa463b883901ee03d2031c8d3166e223a01fc2e107a60044078870d0a9e126402a8555013200fc1af8ad909720f743bf878315aa1e7c3da8741015a0f2403080190d0e05140318519144e147c43687ed108902b6170803f07a60d6c05640558d9e06cc5a88aab0796075c64e817d00aa0dfa04cc0990e1d05d63f183dc8133026400883d30e1a2f9c04140c3846619d2041c083110102b651f80ad071d02661af8011010602645a88880813300441e9835b1a9e0e3c0568a3f0132234a056c28f01e20bfc25282b1055e0a941138a5d137e282c51785ef015a19643b48174813303c404c874e803f0d2c1ee87810f061d1c3da801f16e23012023cb550aca1a741cf86f506960f6c0b485ab0a9a2f041a2866b05962e5c3ba87730e861c7c3f08c01008e30e4602842f0bca1082053c59b0a9e158c3aa8aa6812315340d48b53074a1a1c24d809080c3166c2a785af09f6326c03982450f3a06d40bd806080c7301435b854910d100662cd85af16b234ec00c8411189a3454031406182761ab40304063836e117444a40198b36153c2d784fb1a76009c11486a70d020604031401187a61c3405381e10022223c0f5882f1079) (q (ReplayFast.packedGroup 6 0x13044968937097624f2017c6231505005601b801502aa1012005c00b005d01062d08048806300c466d402f8ba60882011c5d70bba1982002cbbb0cc100060118001023e00a2000c00100460014147838f0d2a0fd4480814b0306056469c89fc800b008c147838d071e0fd40178b5100020014484887f02ca06a45938906805f008c023802f000b0a3c1c783f507e60e342d7859b0a9e001410d8ad90082014c240837d024d011e0118001008e2424468828f071e0fd41f183ef01d5011e147838f07ea0e345b6852d07c632442da83f30b36001410d8285008313ec14784b5024a0dec01dcbbb03f100e623c8662805f00e443f402b8322081c01d819a804f2b9c0fe82068033078c5a840018002006408f80228003000438540198e220006486802300021c24020885b004e00bc480802b00a20064023890a80a3242c0f6828f0cc623e4416865300b9009e495890b105a014469c802680a307b42ab859d0b9212e424c8555125606a448588f1105a23f435f8549016203540b7818d11a61cbc081820a805f07b414780050436032c331802e80831c2442d828f1102339c1c6402f87e60492000c90d004600040208051162a00ba028c007106e06a40038076808301040d489010b26001c017806d016201cc0df4041800e0104495886280831c34017828f0436153c2d7800707121b2c02986e7106e02c402886cb035216bc0038041124a035426180550e8a1d2c433873308aa041409a837b07a1015605881b9028a1b8c69d40518b3e1b9c0cc402780c200fa000c0071116008c486802f00ce0244013800102e62d7c2cf85570b9216bc14783890dba2bec4b081b3154a046c0878051153e00ec17780c480030a3c06580570b3e155c2e4828f07121b743738b2b0b520dbc17e805b00aa00044a68295129d015e003805680cf02440138007111624ac2ab8499000e20dc058805b851e001c1c486e7165616a41b7806705fa016c03889e113be0a544ec4091851e0e3a02bc0b1016e20d2028c28f07121b9c595836f0145009e0f080568047009c0118029121a24140288709121501462cc8051028a052c4808d3b0d0e1ee428e87ee8047008c4824039841e241a011c039004501de03b892280db2c5441b4041924201040a88b248047009c386890d0046009c03688b71202024c49481450122242a049c0931215011e35f869d008e14fc344814505aa04e438c409392022cd463d869d16820e04463406d804e001403688c5107a0e045a2891a80db0014013806d166a234c4948093104101b60028097070201b4412409781fe24a4049c1450b3206a403981bc80471c3442e809312021a241dc8022812721740d4800501c22022048c593008d01de5e7807399de1d12037c37106ee0cd2036c3b117d901865d987b8804f009c014870900c1016e3368924805b11644534027805a1c3438588811216079c02d8b63034e009c5b58900804f079c5b1857f034e0f040bc8571013605fc0c180730d0e2b742a785990b5e24343dc87f70e9a06f40a280270d4e0cd419d83511619016e48688b70b32016c480814b008d016e0c1838107c6079c2cd817900e61a1c08a8022805b00b401c805b00c30e1c461405b805a00e43884057800e222a01cc709005100762a98177003a2dec3538681066900be0038862805b2414386885b11020fbc1f1819e8053001c47340238b322d0a003c023038a001a008c6ad00d9001e008802f000e1edc3e5878700b6008c1a58a7f10e5001e01687b70f822b0c3a387bf0f3e1f0c2c6805b00460d2c0c1800707a6024c6a48bb916a219a406881f702220464071802912021f740a582db00ee1cc429081570ad60fec21a862909421134475402980360e3c3748028805f00440178023069622841d18038805f00443db87cb0f0e016c0178885012e21ca017c02306961edc3e5878700b61efc3cf8b5701262ee4068800707a6060c5a881f701c629fc45c81cb1165004600883d300b60e22008c057000e00444468d490036016c0118183000e0f4c5dc8b51181207dc1c786e90dce045c0858cf1005224040ac814b140226d44ff829b1169004602b8007005e004443f402f8046016c003890111a233c40304011803606cc00885b300b6008c1a58007026a33c406e83dd06061dfc3b988d30d3e05a4017405b802202641c2802d80460d2c01688a08073008c2a6834b0aea2392011c0390352016c18e80990f6e1f2c3c387c10e8e1efc3bc8ad50b1a0e840e381c902d605b406b806f03262cb45ed802305860d92037c8e100720e8400880990f6e1f2c3c3890f00dd00e601c888080b7024c04c40398122216c01c8099013e1edc3e5878700b625a41c8890e80b70f4c0528007121a063c068805b06aa20b43db87cb0e6a1e1c3e0874702e6033c17680a7099a1564478405b8f6e1f2c3c380ad00b629fa056c7b70f961e1c1768174814f02c40fa81b8814b0bac44e409f87a60a3c1c44053819616844cc40398132014c02b80390f6e1f043a3858d10b623845968145013e15142ba833d105a07740ce8082807300e4470409f8f6e1f2c3c3821d11c1014e02988b68133001c48240978746243a049c7b70f961e1c26e88d281231bbc02bc0071271014e1c28010803f16842d64011857a001e00883d3000e007c58a890100a60e94064885a803f) (ReplayFast.packedGroup 6 0x16dc0f9858b009e011429d84930dae00bc3e080210e8e1fc436d856d012220541f98048808b013c02982fb0077013c09284b504ea0dec2d0803a802f011400b83f516dd005e36a800f07760d4c0bb80450aa601fc0a1804f09f601342d9801b0d561f3c07d8d4900a605c410c84af0952005c0db81d50151011636a804480a316840a3404f870e013a016c4d70059005e27d8553002e1f3c03d8153184d013e02a8381001e2412024c7191426015c120823f133901162db855309f61c2c0bb85b30d562c3407d40438c6a03f42e980fd162e017200ecc650c9612da007c00f004a223c022804300390116019801d0b1a01641a987b70f821d1c596814507ea2ec200ec91b001f012400e818311c200cc2808025008a1cfc55e8095001d011601981830a020c74045401d91c2007439f87bf15aa011462d8856808b238439f87c10e8e31e436080610b1a11ac3e6885a803b238400e802500b621ea00ec0bd0039010e3db80710f7d0076022801d00b220cc021854515661efc56a81a9009d010e019855309f616dc021404580a2007601980590aa615142c6805b17ae2acc02287bf0f822b543a383a900be1684420883107860d4c1ce801c80bf151455987bf15aa0ea4019855309f616dc469804380861c2a02dc025111e00cc02c85530a8a011202cc8e10a8a012455987bf15aa316c43780490a8a2acc3df8ad5075200cc2808c5b00f10116039821512c5010e2d9817701f61aac03f8b0c8067002438289010a7a163401985bb0f7e009402f88808013242c480853d0b1a00cc02d85bb0f961cd43e187b50f821d1c3df8ad5008a012401f804300b21a5445b8d3901a6057c1698ac517ca234c0a2814907f6148c0b6851906a6352412286b3001219bc314889d040a021430588f10cba150c47c405f99de2432021c9010a7a163401985bb00921efc47e84c50085016e01989010a7a00942c685bb0f7e2b5402d88e31056220a02dc8e1120214f42c680330b761efc56a882b120214f42c685bb0f821fc401280510fe62bba004c2e70c5618b41278008808b240429e8033008a2a8c42d87c30e821f043a387bf15aa06a40a5816517de06240dd4045804a240442187f3069900ce41680331202012455187bf15aa06a442788d2806700cc1c1805b008a017c4808c4b0091017e0f48695028a04e469c86350e3229d202dc90100b634e43e4405b990e2402026c5b7198900ce47080330e0a24043f2890a8067013448e8901009a016c29e8c031066234c0198919008a2fdc43040338a7a2a8c3e08ac30f7e2b540d4858d07722ffc3d688a518ae036406b863d0d8619ac0b580330d160ffc28240338f6600cc200405b809a01460128888809b01345eb890c809b16341688025110901260128880808716342dd87c10fe2012201bc58d027d00ce0a4814c804b00a400cc0250032339c47040258032077c0b9807d0032339c2c685450b761efc5ab809a803300a4012803710b62d3c01987c30e821ed438280190b6e013446a805102d22f4c5ce8c010d3e0d1c314890100be0ccc2a88c21008623ea026c02510b62d3c01987c30e821ed43e08ac3003216dc5d7890111a634040b4850917a6300434f88f10c52017c1998551184223e4021c3fb040100ce032885b006e1c1400c882d0066010c026890080a31424479404d8a8e242c47088d3092a05a434f85091a0223e419988f080872d3c3e18741069a2e7463d40338032216c01b8705105a2d3c3e087470b1a010c026801b0d5605fc1e283f507de0fcc2b88b63010605e40ec8b29087a08640d38011063203a40a081bd0bae04cc2118145040618c428b8033021101365a787c10e8e1634470808d116d010e4808d39069900de01b803d8706016201bc09f10b5009600c882c803f13ec02140198052006404b83c514be216c0f181790e0a006c2da85b7169e1efc3e1879f0f6a1d0400f81b306e62aac01e8c91013a076c334852d02c214cc0688497004a013402d8bd3068e018c207803709d2014422188ea80b7233404988ce804b24040ac834d02961f744f8832318f5007e00c8097078a297c0f18179062a007c01280e30b0206c40ec8535096e19e44708d010385007e00f801903c6025c1e28179062a216c5a787c114be151c38288fd00b6238447c8d0103561b044af832e80b7297c2c685a711c623ec02d81ab08ae293c52a895f06c61e5a00fc09710b62d3c3e187410f822b0c00c87051216234c5d787e90316007c24b4019812e0f1438281e3003616dc3558c1b17e61a8c4d486770cd2006406888fd012623e2028c093093e107c474404d8b42191c0288c98803305fc03589a901be16042bf801903c605e42da804d0182190c29c855b08261244614863f025a32ba04bc42500b202641c1885b012e234a04dc09b121902660f18b510132027e4868b4f0f7e2d5c04dcc5f11c102660f18b63034e01645a8887110c21a74091838710a1025e48683ab11c101862c580608063095401840938b1207fa048c59912cd0026004810080ef0fcc25a406b83c601aa039c3610dad01c663388d280db1d4c58c401f828a1a1c00f890080cf015446140618b0e1cfa02ec55103f5016e691885c80af26545238247140d00ee27d803a80ab001c47380018b6e1c1c0004051989a19d2024c5911755011e5bf8514806f)))) (q (q (ReplayFast.packedGroup 5 0xd4c027870505f6006a002c6d5000a002200dcd4900361aac2d9804f01f600bc0bb804f07ea00ac00f84b5006a1aea00ac015019500b6565837b06fa0dd40058d190a2a01a454f828a804f2bd404340058daa013c1c680650009008e1fa81d5024d005e1fa8022800b013c45b83f50009002e68a8d0f0c3a2b941bf40058016001417a83510daa003c1dd85b70e1616cc355801b1a92005c2968d190022075403780410daa013c331800f013a04a41608328802f1b5400780050016005c2db8023809e0eec1a8802305ea1c2c6a48027159600b42d080370226011a01bc08706ea30241988255025d00c62fe8ad2805b2b2c08e40278e1635242d9804f0076189c0934005800a013c45b400587ea0012011c6630b42008c3a98ca11776326c64c85df0da606d4322837e800b0fbc36a800f0776002c2c5804f009a16cc6a480050a76124c36b802f19261f0401087470fe21b6c2b681bf015601dc0c883f3025d001602780270daa003c1f983bb009e00ec006812704ea121c31f8004801b0dd40178330801700b402780170016206c36a800f00860d4402683c3003614a435585b30b6e07cc1f9800d0a5a154468c8493002201bc01880410196053c278804a801b013c01680170016206c36a800f00860d4402683c3003614a435585b3006e00344588011066a01260378040805b013c00b800b10361b54007804d0786010c1a8801b0a521aac2d985b703e60fcc016852d0aa23464008806f0082032c0a784f117aa22c2020c4fb0b4223bc061402d903616dc0f986d500a600dc45885a100822de46268d15000600b433a4041811216dc30c80ed0c622ab40208515029e13c409b804a8087002c00b85b703e6013c449881b0086009c0c88b8f0aa2230405040438016013c02680170daa003c40d83ef0786006c29485b703e6013c44983f30fea30fc021863516f205143db820d0f821d4443a40458a5a007e02780490719007602780450719002e02686ab0786005c2db81f30daa013c007800b06a20154565801d0a5a3464249830f1a1e09440ea83b7193e2cc200ec5b703e6003c02783510786006c29486ab07e6003410981d5003e341c5bc8b30801b2b2c29a817b076e14542888c4d1a2a187468785790cea003467b801d06fd007e35585b309f602040b881d500de007c598405580160d4436a800f009a006c35585b3002e16dc0f984fb008a14b4024c3f303aa01bc0938b3108f212d2022c5b3009e014c1f9803a80170fbc36a800f009a0f0c00d85b3002e16dc0f9804f001601142a880488017009c10382090016124a024c017011e18d436a800f009a0f0c00d85290b66) (ReplayFast.packedGroup 3 0x1b3c6a485b3077616dc27d810d002e14b42a88d19002201bc0ea8009009200c400580210cc62d22006c03d07e60fd402780050e0a23146a4800d113d00260ea806f009e008c4ae80390969000e002804f0b6e00f438288c50006006c00483f306a201940f986cf1a92013c38283bb003a005401680870c062be200ec3510d5616cc27d80450039006e01e80650b6e000c0f980050e0a227c1f7804f0e0a23146a482fb001b0eec027800d003630c4013401b824e01b43fa400387e6001401e87050d563524001804f118a006c07d835302ee008c12a80330aa60fd41054003809e198c001863f0cc2180402880328037)) (q (ReplayFast.packedGroup 2 0x242c2c58003007e234c3a382f700150036382890d0006234c2ae800b90b6002c485800711ce1c14673890d15422202005c85b0052339c07c88808013013c08f800580ce009443b8007117601d4001c019009e00143828003023e04aa002c00f00070fbc019803d0d560fd4001800d05ea013c0028705118a) (q (ReplayFast.packedGroup 1 0x2412001c029001200940078881000e239c00188d3000a31b442d4005800e239c002882d001207a4485800311a62cd4009890c800b00a40278005001a) (ReplayFast.packedGroup 0 0x1c47380030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18159 : (runProg 6 (evenMask 217) (s18159,get4 s18159 0) p18159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  intro h16 h23 h26 h56 h60 h64 h78 h87 h90 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4453 u26 26) u56 56) u90 90) u120 120)
  have u81 := (R (R (R (R Z4454 u26 26) u56 56) u90 90) u120 120)
  have u33 := (R (R (R (R Z4455 u26 26) u56 56) u90 90) u120 120)
  have u97 := (R (R (R (R Z4456 u26 26) u56 56) u90 90) u120 120)
  have u14 := (R (R (R (R (R Z5123 u26 26) u56 56) u78 78) u90 90) u120 120)
  have good : Claims4 f s18159 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z908 u17 17) u26 26),Z7234,(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,Z1746,(R u113 Z2554 113)⟩,⟨⟨Z185,(R (R (R (R Z5243 u26 26) u56 56) u90 90) u120 120),Z185,Z185⟩,⟨(R u23 Z1044 23),Z7419,(R u23 Z1044 23),(R u23 Z1044 23)⟩,Z1985,(R u113 Z2928 113)⟩,⟨⟨(R Z374 u16 16),(R (R (R (R Z5639 u26 26) u56 56) u90 90) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1253 u120 120),Z2155,Z3263⟩,⟨⟨(R u107 Z558 107),Z6430,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u94 Z1547 94),(R u109 Z2326 109),Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4809 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z985 u81 81) u87 87),(R Z7312 u16 16),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,(R Z1807 u33 33),(R u113 Z2613 113)⟩,⟨⟨(R u65 Z231 65),Z5358,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1111,Z2022,(R u43 Z3015 43)⟩,⟨⟨Z392,(R (R Z5757 u56 56) u120 120),Z392,Z392⟩,Z1362,(R u43 Z2223 43),Z3328⟩,⟨⟨Z615,(R Z6777 u16 16),Z615,Z615⟩,(R u23 Z1580 23),(R u109 Z2360 109),Z3683⟩⟩,⟨⟨⟨Z87,Z4903,Z87,Z87⟩,⟨Z1002,(R Z7335 u16 16),Z1002,Z1002⟩,Z1870,(R u113 Z2712 113)⟩,⟨⟨Z286,(R (R Z5477 u56 56) u120 120),Z286,Z286⟩,(R u23 Z1150 23),Z2054,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z449 65),Z5903,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u60 Z1420 60),(R u43 Z2246 43),Z3434⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R Z6924 u16 16),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,Z1604,(R u128 Z2477 128),Z3759⟩⟩,⟨⟨⟨Z158,(R (R Z5008 u56 56) u120 120),Z158,Z158⟩,⟨Z1024,(R Z7372 u16 16),Z1024,Z1024⟩,(R Z1939 u97 97),(R Z2782 u120 120)⟩,⟨⟨Z333,(R (R (R (R Z5604 u26 26) u56 56) u90 90) u120 120),Z333,Z333⟩,Z1201,Z2086,(R u128 Z3195 128)⟩,⟨⟨Z512,(R Z6262 u16 16),Z512,Z512⟩,Z1477,(R u45 Z2305 45),Z3495⟩,⟨⟨Z810,Z7031,Z810,Z810⟩,(R u94 Z1654 94),Z2522,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4738 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z931 u81 81) u90 90),(R Z7296 u16 16),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,Z1768,(R u113 Z2558 113)⟩,⟨⟨Z189,(R (R Z5264 u56 56) u120 120),Z189,Z189⟩,⟨(R (R Z1090 u81 81) u87 87),Z7448,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,Z1990,(R u60 Z2958 60)⟩,⟨⟨Z380,(R (R Z5646 u26 26) u90 90),Z380,Z380⟩,(R (R Z1276 u17 17) u26 26),Z2178,(R u128 Z3306 128)⟩,⟨⟨(R Z587 u16 16),(R Z6715 u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u45 Z2331 45),Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4830 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R Z7318 u16 16),Z990,Z990⟩,(R u107 Z1828 107),Z2628⟩,⟨⟨Z244,(R (R Z5408 u56 56) u120 120),Z244,Z244⟩,(R u94 Z1129 94),Z2034,(R u107 Z3042 107)⟩,⟨⟨Z397,(R (R Z5792 u56 56) u120 120),Z397,Z397⟩,Z1388,(R u107 Z2228 107),Z3375⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z6794,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1584,(R u45 (R u43 Z2393 43) 45),Z3694⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4944,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1006,(R Z7339 u16 16),Z1006,Z1006⟩,Z1884,(R u113 Z2719 113)⟩,⟨⟨Z296,(R (R Z5588 u26 26) u90 90),Z296,Z296⟩,(R u23 Z1154 23),Z2062,(R u109 Z3134 109)⟩,⟨⟨(R u14 Z466 14),Z5984,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u60 Z1431 60),(R u60 (R u43 Z2250 43) 60),Z3454⟩,⟨⟨(R Z748 u16 16),(R Z6928 u16 16),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1611,Z2483,Z3763⟩⟩,⟨⟨⟨Z162,Z5027,Z162,Z162⟩,⟨Z1028,(R Z7378 u16 16),Z1028,Z1028⟩,Z1956,Z2787⟩,⟨⟨(R Z349 u87 87),(R (R Z5617 u26 26) u90 90),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u23 Z1209 23),(R Z2096 u120 120),(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨(R u43 Z522 43),(R Z6288 u16 16),(R u43 Z522 43),(R u43 Z522 43)⟩,(R Z1489 u30 30),(R u45 Z2309 45),Z3517⟩,⟨⟨Z820,(R Z7056 u16 16),Z820,Z820⟩,(R u128 Z1660 128),(R u49 Z2526 49),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4780 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,(R Z7301 u16 16),Z936,Z936⟩,Z1774,(R u49 Z2577 49)⟩,⟨⟨Z193,(R (R Z5309 u56 56) u120 120),Z193,Z193⟩,⟨Z1096,Z7544,Z1096,Z1096⟩,Z1994,(R Z2993 u124 124)⟩,⟨⟨Z384,Z5693,Z384,Z384⟩,Z1293,Z2203,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z593,(R Z6765 u16 16),Z593,Z593⟩,Z1572,(R u45 Z2335 45),Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z994,(R Z7324 u16 16),Z994,Z994⟩,Z1849,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u14 Z261 14),(R (R Z5435 u26 26) u90 90),(R u14 Z261 14),(R u14 Z261 14)⟩,(R u94 Z1135 94),Z2043,(R u60 Z3067 60)⟩,⟨⟨Z401,(R (R Z5813 u56 56) u120 120),Z401,Z401⟩,Z1407,(R u107 Z2233 107),Z3394⟩,⟨⟨(R u109 Z659 109),(R Z6885 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1588,(R u109 (R u107 Z2419 107) 109),Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4962 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,(R Z7348 u16 16),Z1016,Z1016⟩,Z1888,Z2734⟩,⟨⟨Z300,(R (R Z5593 u26 26) u90 90),Z300,Z300⟩,(R u23 Z1159 23),(R Z2072 u56 56),(R u109 Z3150 109)⟩,⟨⟨Z489,Z6118,Z489,Z489⟩,Z1444,(R u107 Z2270 107),Z3460⟩,⟨⟨Z764,Z6934,Z764,Z764⟩,(R Z1622 u87 87),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3793⟩⟩,⟨⟨⟨Z166,(R (R Z5053 u56 56) u120 120),Z166,Z166⟩,⟨Z1032,(R Z7386 u16 16),Z1032,Z1032⟩,Z1965,Z2830⟩,⟨⟨Z353,(R (R (R (R Z5621 u26 26) u56 56) u90 90) u120 120),Z353,Z353⟩,(R Z1227 u56 56),(R Z2101 u120 120),(R Z3234 u64 64)⟩,⟨⟨(R u107 Z542 107),Z6350,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u94 Z1495 94),(R u109 Z2313 109),Z3561⟩,⟨⟨(R Z824 u78 78),(R Z7174 u16 16),(R Z824 u78 78),(R Z824 u78 78)⟩,(R u94 Z1665 94),(R u49 Z2530 49),Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z4793,Z35,Z35⟩,⟨Z970,(R Z7305 u16 16),Z970,Z970⟩,(R Z1780 u97 97),(R u113 Z2602 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z5346 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,Z7710,Z1102,Z1102⟩,Z2017,(R Z2997 u90 90)⟩,⟨⟨Z388,(R (R Z5721 u56 56) u120 120),Z388,Z388⟩,(R (R Z1305 u81 81) u90 90),(R u43 Z2213 43),Z3324⟩,⟨⟨Z608,(R Z6771 u16 16),Z608,Z608⟩,Z1576,(R u45 (R u14 Z2339 14) 45),Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4870,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z998,(R Z7328 u16 16),Z998,Z998⟩,Z1859,(R u49 Z2682 49)⟩,⟨⟨Z270,(R (R Z5442 u26 26) u90 90),Z270,Z270⟩,(R u94 Z1139 94),Z2049,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u1 Z414 1),Z5830,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1411,(R u107 Z2241 107),Z3417⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R Z6918 u16 16),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,(R u23 Z1592 23),(R Z2457 u16 16),Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4985 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1020,(R Z7356 u16 16),Z1020,Z1020⟩,(R u109 Z1918 109),(R Z2757 u56 56)⟩,⟨⟨(R u23 Z317 23),(R (R Z5599 u26 26) u90 90),(R u23 Z317 23),(R u23 Z317 23)⟩,(R u23 Z1163 23),Z2077,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z6242 u16 16),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,(R (R Z1461 u90 90) u124 124),(R u107 Z2277 107),Z3465⟩,⟨⟨Z775,Z6968,Z775,Z775⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2511 113),Z3816⟩⟩,⟨⟨⟨Z178,(R (R Z5235 u26 26) u90 90),Z178,Z178⟩,⟨Z1036,Z7399,Z1036,Z1036⟩,Z1979,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z360,(R (R (R (R Z5628 u26 26) u56 56) u90 90) u120 120),Z360,Z360⟩,(R (R Z1249 u87 87) u120 120),(R u45 (R u43 Z2115 43) 45),(R u128 Z3241 128)⟩,⟨⟨(R u107 Z551 107),Z6410,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u94 Z1499 94),(R u109 Z2317 109),Z3589⟩,⟨⟨Z883,(R Z7183 u16 16),Z883,Z883⟩,(R u128 Z1669 128),(R u113 Z2550 113),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z921,(R Z7293 u16 16),Z921,Z921⟩,(R Z1754 u33 33),(R u113 Z2555 113)⟩,⟨⟨Z186,(R (R Z5245 u26 26) u90 90),Z186,Z186⟩,⟨(R u23 Z1045 23),Z7424,(R u23 Z1045 23),(R u23 Z1045 23)⟩,Z1987,(R u113 Z2937 113)⟩,⟨⟨(R Z375 u16 16),(R (R Z5641 u26 26) u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1254,Z2175,(R u128 Z3293 128)⟩,⟨⟨Z565,Z6434,Z565,Z565⟩,(R u94 Z1549 94),(R u109 Z2327 109),Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4826 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z986 u81 81),(R Z7315 u16 16),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u107 Z1815 107),(R u113 Z2614 113)⟩,⟨⟨(R u65 Z232 65),Z5382,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1114,Z2026,(R u43 Z3018 43)⟩,⟨⟨Z393,(R (R Z5764 u56 56) u120 120),Z393,Z393⟩,Z1365,(R u43 Z2224 43),Z3351⟩,⟨⟨Z616,Z6779,Z616,Z616⟩,(R u23 Z1581 23),(R u109 Z2361 109),Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4924 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,(R Z7336 u16 16),Z1003,Z1003⟩,Z1875,(R u113 Z2713 113)⟩,⟨⟨Z289,(R (R Z5499 u56 56) u120 120),Z289,Z289⟩,(R u23 Z1151 23),Z2056,(R u45 Z3117 45)⟩,⟨⟨Z455,Z5972,Z455,Z455⟩,Z1421,(R u43 Z2247 43),Z3437⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z6925 u16 16),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,Z1605,(R u128 Z2478 128),Z3760⟩⟩,⟨⟨⟨Z159,(R (R Z5017 u56 56) u120 120),Z159,Z159⟩,⟨Z1025,(R Z7373 u16 16),Z1025,Z1025⟩,Z1943,(R Z2784 u120 120)⟩,⟨⟨Z335,(R (R Z5606 u26 26) u90 90),Z335,Z335⟩,(R u23 Z1203 23),Z2088,(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨(R u43 Z516 43),(R Z6264 u16 16),(R u43 Z516 43),(R u43 Z516 43)⟩,Z1479,(R u45 Z2306 45),Z3496⟩,⟨⟨Z811,(R Z7053 u16 16),Z811,Z811⟩,(R u128 (R u94 Z1655 94) 128),(R u49 Z2523 49),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z932 u81 81),(R Z7297 u16 16),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1770,Z2574⟩,⟨⟨Z190,(R (R Z5273 u56 56) u120 120),Z190,Z190⟩,⟨(R (R Z1091 u81 81) u87 87),Z7502,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z1991,(R u60 Z2960 60)⟩,⟨⟨Z381,(R (R (R (R Z5648 u26 26) u56 56) u90 90) u120 120),Z381,Z381⟩,(R (R Z1278 u17 17) u26 26),Z2199,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R Z588 u16 16),Z6725,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u45 Z2332 45),Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4832 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,(R Z7320 u16 16),Z991,Z991⟩,(R Z1833 u97 97),(R u60 Z2643 60)⟩,⟨⟨Z247,Z5410,Z247,Z247⟩,(R u94 Z1130 94),Z2035,(R u107 Z3044 107)⟩,⟨⟨Z398,(R (R Z5798 u56 56) u120 120),Z398,Z398⟩,Z1391,(R u107 Z2229 107),Z3378⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z6801,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,Z1585,(R u45 (R u43 Z2394 43) 45),Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4946,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1007,(R Z7340 u16 16),Z1007,Z1007⟩,Z1885,(R u113 Z2720 113)⟩,⟨⟨(R Z297 u78 78),(R (R Z5589 u26 26) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u23 Z1155 23),Z2064,(R u109 Z3141 109)⟩,⟨⟨(R u14 Z472 14),Z6050,(R u14 Z472 14),(R u14 Z472 14)⟩,(R u60 Z1432 60),(R u43 Z2251 43),Z3455⟩,⟨⟨(R Z749 u16 16),(R Z6929 u16 16),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1614,(R u49 Z2490 49),Z3764⟩⟩,⟨⟨⟨Z163,(R (R Z5032 u56 56) u120 120),Z163,Z163⟩,⟨Z1029,(R Z7379 u16 16),Z1029,Z1029⟩,Z1959,(R u23 Z2805 23)⟩,⟨⟨(R Z350 u87 87),(R (R Z5618 u26 26) u90 90),(R Z350 u87 87),(R Z350 u87 87)⟩,Z1212,(R Z2098 u120 120),(R u94 Z3202 94)⟩,⟨⟨(R u43 Z525 43),Z6296,(R u43 Z525 43),(R u43 Z525 43)⟩,(R Z1490 u30 30),(R u45 Z2310 45),Z3546⟩,⟨⟨Z821,(R Z7060 u16 16),Z821,Z821⟩,(R u94 Z1662 94),(R u49 Z2527 49),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z941 23),(R Z7302 u16 16),(R u23 Z941 23),(R u23 Z941 23)⟩,Z1775,(R u49 Z2578 49)⟩,⟨⟨(R u1 Z195 1),(R (R Z5323 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1098,Z7574,Z1098,Z1098⟩,Z1995,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨Z385,(R (R Z5698 u56 56) u120 120),Z385,Z385⟩,Z1296,Z2204,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z602,(R Z6766 u16 16),Z602,Z602⟩,Z1573,(R u45 (R u14 Z2336 14) 45),Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4855 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,(R Z7325 u16 16),Z995,Z995⟩,Z1850,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u14 Z262 14),(R (R Z5436 u26 26) u90 90),(R u14 Z262 14),(R u14 Z262 14)⟩,(R u94 Z1136 94),Z2044,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z404,(R (R Z5819 u56 56) u120 120),Z404,Z404⟩,Z1408,(R u107 Z2234 107),Z3395⟩,⟨⟨(R u109 Z660 109),(R Z6901 u16 16),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u23 Z1589 23),(R u109 (R u107 Z2420 107) 109),Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4979 u26 26) u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1017,(R Z7349 u16 16),Z1017,Z1017⟩,Z1889,Z2754⟩,⟨⟨(R u23 Z308 23),(R (R (R (R Z5594 u26 26) u56 56) u90 90) u120 120),(R u23 Z308 23),(R u23 Z308 23)⟩,(R u23 Z1160 23),(R Z2074 u56 56),(R u109 Z3151 109)⟩,⟨⟨Z500,Z6182,Z500,Z500⟩,Z1445,(R u107 Z2272 107),Z3462⟩,⟨⟨Z772,Z6942,Z772,Z772⟩,Z1625,(R u113 Z2506 113),Z3794⟩⟩,⟨⟨⟨Z167,(R (R Z5209 u26 26) u90 90),Z167,Z167⟩,⟨Z1033,(R Z7388 u16 16),Z1033,Z1033⟩,Z1970,(R Z2834 u120 120)⟩,⟨⟨Z354,(R (R Z5623 u26 26) u90 90),Z354,Z354⟩,Z1241,Z2102,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z545 107),Z6356,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u94 Z1496 94),(R u109 Z2314 109),Z3572⟩,⟨⟨(R Z825 u78 78),(R Z7175 u16 16),(R Z825 u78 78),(R Z825 u78 78)⟩,(R u128 (R u94 Z1666 94) 128),(R u49 Z2531 49),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4800 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z7307 u16 16),Z971,Z971⟩,(R Z1781 u97 97),(R u113 Z2603 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z5347 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1105,Z2018,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z389,(R (R Z5748 u56 56) u120 120),Z389,Z389⟩,(R Z1306 u81 81),(R u43 Z2214 43),Z3325⟩,⟨⟨Z612,(R Z6773 u16 16),Z612,Z612⟩,(R u23 Z1577 23),(R u109 Z2356 109),Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4890 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R Z7329 u16 16),Z999,Z999⟩,Z1862,(R u49 Z2688 49)⟩,⟨⟨Z276,(R (R Z5469 u56 56) u120 120),Z276,Z276⟩,Z1140,Z2050,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z429,(R (R Z5833 u56 56) u120 120),Z429,Z429⟩,Z1412,Z2242,Z3418⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z6919 u16 16),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z1599,(R (R Z2458 u16 16) u64 64),Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4987 u26 26) u56 56) u90 90) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,(R Z7357 u16 16),Z1021,Z1021⟩,(R u109 Z1924 109),Z2770⟩,⟨⟨(R u23 Z320 23),(R (R Z5600 u26 26) u90 90),(R u23 Z320 23),(R u23 Z320 23)⟩,(R u23 Z1164 23),Z2080,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z509 u90 90),(R Z6244 u16 16),(R Z509 u90 90),(R Z509 u90 90)⟩,(R (R Z1462 u90 90) u124 124),(R Z2294 u124 124),Z3467⟩,⟨⟨Z776,Z6972,Z776,Z776⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2512 113),Z3817⟩⟩,⟨⟨⟨Z181,(R (R Z5236 u26 26) u90 90),Z181,Z181⟩,⟨Z1037,Z7401,Z1037,Z1037⟩,Z1981,(R u49 Z2902 49)⟩,⟨⟨Z365,(R (R Z5630 u26 26) u90 90),Z365,Z365⟩,(R (R Z1250 u87 87) u120 120),(R u109 (R u107 Z2129 107) 109),(R u128 Z3244 128)⟩,⟨⟨(R u107 Z554 107),Z6418,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u94 Z1500 94),(R u109 Z2322 109),Z3591⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R Z7184 u16 16),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,Z1731,(R u113 Z2551 113),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R Z7294 u16 16),Z922,Z922⟩,(R Z1755 u33 33),(R u113 Z2556 113)⟩,⟨⟨Z187,(R (R Z5246 u26 26) u90 90),Z187,Z187⟩,⟨(R Z1067 u17 17),Z7429,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1988,Z2942⟩,⟨⟨(R Z377 u16 16),(R (R (R (R Z5643 u26 26) u56 56) u90 90) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1270,Z2176,(R u128 Z3294 128)⟩,⟨⟨Z579,Z6438,Z579,Z579⟩,(R u94 Z1554 94),(R u109 Z2328 109),Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4827 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z988 u81 81) u87 87),(R Z7316 u16 16),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,(R u107 Z1818 107),(R u113 Z2616 113)⟩,⟨⟨(R u65 Z233 65),Z5384,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u94 Z1123 94),Z2028,(R u107 Z3037 107)⟩,⟨⟨Z395,(R (R Z5770 u56 56) u120 120),Z395,Z395⟩,Z1383,(R u43 Z2225 43),Z3357⟩,⟨⟨Z617,Z6781,Z617,Z617⟩,Z1582,(R u109 Z2363 109),Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4935,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,(R Z7337 u16 16),Z1004,Z1004⟩,Z1876,(R u113 Z2714 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z5504 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u23 Z1152 23),Z2058,(R u45 Z3121 45)⟩,⟨⟨Z459,Z5976,Z459,Z459⟩,(R u60 Z1422 60),(R u60 (R u43 Z2248 43) 60),Z3451⟩,⟨⟨(R Z746 u16 16),(R Z6926 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1608,(R u128 Z2480 128),Z3761⟩⟩,⟨⟨⟨Z160,Z5023,Z160,Z160⟩,⟨Z1026,(R Z7374 u16 16),Z1026,Z1026⟩,Z1949,Z2785⟩,⟨⟨(R Z347 u87 87),(R (R Z5607 u26 26) u90 90),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u23 Z1206 23),Z2090,(R u128 Z3198 128)⟩,⟨⟨(R u43 Z519 43),(R Z6278 u16 16),(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1487 u30 30),(R u45 Z2307 45),Z3498⟩,⟨⟨Z812,(R Z7054 u16 16),Z812,Z812⟩,(R u128 Z1658 128),(R u49 Z2524 49),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4747 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z933 u81 81) u90 90),(R Z7299 u16 16),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,Z1771,Z2575⟩,⟨⟨Z191,(R (R Z5303 u56 56) u120 120),Z191,Z191⟩,⟨(R (R Z1094 u81 81) u87 87),Z7507,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,Z1992,Z2978⟩,⟨⟨Z382,(R (R (R (R Z5649 u26 26) u56 56) u90 90) u120 120),Z382,Z382⟩,(R (R Z1279 u17 17) u26 26),Z2201,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R Z590 u16 16),(R Z6732 u16 16),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u45 (R u14 Z2333 14) 45),Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4834 u26 26) u56 56) u90 90) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,(R Z7321 u16 16),Z992,Z992⟩,Z1837,(R u60 Z2648 60)⟩,⟨⟨(R u14 Z249 14),(R (R Z5413 u56 56) u120 120),(R u14 Z249 14),(R u14 Z249 14)⟩,Z1131,Z2038,(R u107 Z3045 107)⟩,⟨⟨Z399,(R (R Z5807 u56 56) u120 120),Z399,Z399⟩,Z1394,(R u107 Z2230 107),Z3392⟩,⟨⟨(R u45 Z634 45),Z6824,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u23 Z1586 23),(R u45 (R u43 Z2395 43) 45),Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4953 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1008,(R Z7341 u16 16),Z1008,Z1008⟩,Z1886,(R u113 Z2725 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z5590 u26 26) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u23 Z1157 23),Z2067,(R u109 Z3145 109)⟩,⟨⟨(R u14 Z477 14),Z6054,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u60 Z1433 60),(R u60 (R u43 Z2252 43) 60),Z3456⟩,⟨⟨Z750,(R Z6930 u16 16),Z750,Z750⟩,Z1617,(R u49 Z2495 49),Z3765⟩⟩,⟨⟨⟨Z164,Z5040,Z164,Z164⟩,⟨Z1030,(R Z7381 u16 16),Z1030,Z1030⟩,Z1962,(R u23 Z2807 23)⟩,⟨⟨(R Z351 u87 87),(R (R Z5619 u26 26) u90 90),(R Z351 u87 87),(R Z351 u87 87)⟩,Z1215,(R Z2099 u120 120),(R u94 Z3203 94)⟩,⟨⟨(R u43 Z530 43),Z6298,(R u43 Z530 43),(R u43 Z530 43)⟩,(R u94 Z1493 94),(R u45 Z2311 45),Z3553⟩,⟨⟨Z822,(R Z7065 u16 16),Z822,Z822⟩,(R u94 Z1663 94),(R u49 Z2528 49),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4786 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z954 23),(R Z7303 u16 16),(R u23 Z954 23),(R u23 Z954 23)⟩,(R Z1778 u97 97),(R u49 Z2579 49)⟩,⟨⟨(R u1 Z200 1),(R (R Z5343 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1099,Z7647,Z1099,Z1099⟩,Z1996,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨Z386,Z5700,Z386,Z386⟩,(R (R Z1301 u81 81) u90 90),Z2205,Z3317⟩,⟨⟨Z603,(R Z6767 u16 16),Z603,Z603⟩,(R u23 Z1574 23),(R u45 Z2337 45),Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z996,(R Z7326 u16 16),Z996,Z996⟩,Z1853,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z263,(R (R Z5438 u26 26) u90 90),Z263,Z263⟩,Z1137,Z2046,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z405,(R (R Z5824 u56 56) u120 120),Z405,Z405⟩,Z1409,(R u107 Z2239 107),Z3399⟩,⟨⟨(R u109 Z663 109),Z6905,(R u109 Z663 109),(R u109 Z663 109)⟩,(R u23 Z1590 23),(R u109 (R u107 Z2421 107) 109),Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4982 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,(R Z7354 u16 16),Z1018,Z1018⟩,Z1890,(R Z2755 u56 56)⟩,⟨⟨Z309,(R (R Z5596 u26 26) u90 90),Z309,Z309⟩,(R u23 Z1161 23),(R Z2075 u56 56),Z3158⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z6234 u16 16),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,Z1447,(R u107 Z2273 107),Z3463⟩,⟨⟨Z773,Z6959,Z773,Z773⟩,(R (R Z1646 u16 16) u30 30),(R u113 Z2507 113),Z3799⟩⟩,⟨⟨⟨Z172,Z5214,Z172,Z172⟩,⟨Z1034,(R Z7390 u16 16),Z1034,Z1034⟩,Z1973,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z356,(R (R Z5624 u26 26) u90 90),Z356,Z356⟩,Z1244,(R u45 (R u43 Z2103 43) 45),(R Z3236 u64 64)⟩,⟨⟨(R u107 Z547 107),Z6402,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u94 Z1497 94),(R u109 Z2315 109),Z3578⟩,⟨⟨(R Z827 u78 78),(R Z7176 u16 16),(R Z827 u78 78),(R Z827 u78 78)⟩,(R u128 (R u94 Z1667 94) 128),(R u49 Z2532 49),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4804,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z983 u81 81) u87 87),(R Z7308 u16 16),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R Z1782 u97 97),(R u113 Z2604 113)⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5348 u26 26) u56 56) u90 90) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1107,Z2020,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z390,(R (R Z5749 u56 56) u120 120),Z390,Z390⟩,Z1360,(R u43 Z2216 43),Z3326⟩,⟨⟨Z613,(R Z6774 u16 16),Z613,Z613⟩,Z1578,(R u109 Z2357 109),Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4899 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1000,(R Z7330 u16 16),Z1000,Z1000⟩,Z1863,(R u49 Z2692 49)⟩,⟨⟨Z277,Z5473,Z277,Z277⟩,(R u94 Z1141 94),Z2051,Z3105⟩,⟨⟨(R u65 Z437 65),(R (R Z5843 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1413,(R u43 Z2243 43),Z3432⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R Z6920 u16 16),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,Z1601,(R (R Z2459 u16 16) u64 64),Z3756⟩⟩,⟨⟨⟨Z139,(R (R Z4989 u26 26) u90 90),Z139,Z139⟩,⟨Z1022,(R Z7358 u16 16),Z1022,Z1022⟩,(R u109 Z1925 109),Z2779⟩,⟨⟨Z328,(R (R Z5602 u26 26) u90 90),Z328,Z328⟩,(R u23 Z1165 23),Z2082,(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z6248 u16 16),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,(R (R Z1465 u90 90) u124 124),(R u45 Z2300 45),Z3488⟩,⟨⟨Z808,Z6978,Z808,Z808⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2515 113),Z3830⟩⟩,⟨⟨⟨Z182,(R (R Z5241 u26 26) u90 90),Z182,Z182⟩,⟨Z1038,Z7406,Z1038,Z1038⟩,Z1982,(R u113 Z2921 113)⟩,⟨⟨Z366,(R (R (R (R Z5634 u26 26) u56 56) u90 90) u120 120),Z366,Z366⟩,(R (R Z1251 u87 87) u120 120),(R u109 (R u107 Z2140 107) 109),(R u128 Z3246 128)⟩,⟨⟨(R u107 Z556 107),Z6422,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u94 Z1501 94),(R u109 Z2323 109),Z3613⟩,⟨⟨(R Z906 u17 17),(R Z7186 u16 16),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1742,(R u113 Z2552 113),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z930 u81 81) u90 90),(R Z7295 u16 16),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,(R Z1756 u33 33),(R u113 Z2557 113)⟩,⟨⟨Z188,Z5256,Z188,Z188⟩,⟨(R (R Z1089 u81 81) u87 87),Z7430,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,Z1989,Z2946⟩,⟨⟨(R Z378 u16 16),(R (R Z5645 u26 26) u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1275 u17 17) u26 26),Z2177,(R u128 Z3300 128)⟩,⟨⟨(R Z586 u16 16),Z6442,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u94 Z1560 94),(R u45 Z2330 45),Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4829 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R Z7317 u16 16),Z989,Z989⟩,(R u107 Z1819 107),(R u113 Z2617 113)⟩,⟨⟨(R u65 Z239 65),Z5398,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1128,Z2032,(R u107 Z3041 107)⟩,⟨⟨Z396,Z5790,Z396,Z396⟩,Z1385,(R u107 Z2226 107),Z3359⟩,⟨⟨Z618,Z6788,Z618,Z618⟩,(R u23 Z1583 23),(R u45 (R u43 Z2383 43) 45),Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4939 u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1005,(R Z7338 u16 16),Z1005,Z1005⟩,Z1879,(R u113 Z2718 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z5587 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u23 Z1153 23),Z2060,(R u45 Z3124 45)⟩,⟨⟨Z463,Z5978,Z463,Z463⟩,(R u60 Z1423 60),(R u43 Z2249 43),Z3452⟩,⟨⟨(R Z747 u16 16),(R Z6927 u16 16),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1610,(R u128 Z2481 128),Z3762⟩⟩,⟨⟨⟨Z161,(R (R Z5025 u56 56) u120 120),Z161,Z161⟩,⟨Z1027,(R Z7375 u16 16),Z1027,Z1027⟩,Z1955,(R Z2786 u120 120)⟩,⟨⟨Z348,(R (R (R (R Z5613 u26 26) u56 56) u90 90) u120 120),Z348,Z348⟩,(R u23 Z1207 23),Z2093,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨(R u43 Z521 43),(R Z6286 u16 16),(R u43 Z521 43),(R u43 Z521 43)⟩,(R Z1488 u30 30),(R u45 Z2308 45),Z3500⟩,⟨⟨Z813,(R Z7055 u16 16),Z813,Z813⟩,Z1659,(R u49 Z2525 49),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z934 u81 81) u90 90),(R Z7300 u16 16),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,Z1772,(R u49 Z2576 49)⟩,⟨⟨Z192,(R (R Z5308 u56 56) u120 120),Z192,Z192⟩,⟨Z1095,Z7526,Z1095,Z1095⟩,Z1993,Z2989⟩,⟨⟨Z383,Z5682,Z383,Z383⟩,Z1292,Z2202,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R Z591 u16 16),(R Z6764 u16 16),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u45 Z2334 45),Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4836 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,(R Z7322 u16 16),Z993,Z993⟩,Z1847,(R Z2651 u56 56)⟩,⟨⟨(R u14 Z258 14),(R (R Z5432 u26 26) u90 90),(R u14 Z258 14),(R u14 Z258 14)⟩,(R u94 Z1132 94),Z2041,(R Z3047 u124 124)⟩,⟨⟨Z400,(R (R Z5812 u56 56) u120 120),Z400,Z400⟩,Z1395,(R u107 Z2232 107),Z3393⟩,⟨⟨(R u109 Z657 109),Z6843,(R u109 Z657 109),(R u109 Z657 109)⟩,(R u23 Z1587 23),(R u109 (R u107 Z2409 107) 109),Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4957,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,(R Z7343 u16 16),Z1009,Z1009⟩,Z1887,(R u113 Z2726 113)⟩,⟨⟨(R Z299 u78 78),(R (R Z5591 u26 26) u90 90),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u23 Z1158 23),(R Z2070 u56 56),(R u109 Z3147 109)⟩,⟨⟨(R Z483 u26 26),Z6086,(R Z483 u26 26),(R Z483 u26 26)⟩,(R Z1434 u26 26),(R u107 Z2269 107),Z3458⟩,⟨⟨Z758,Z6933,Z758,Z758⟩,(R Z1619 u87 87),(R u49 Z2496 49),Z3773⟩⟩,⟨⟨⟨Z165,(R (R Z5052 u56 56) u120 120),Z165,Z165⟩,⟨Z1031,(R Z7383 u16 16),Z1031,Z1031⟩,Z1964,Z2827⟩,⟨⟨(R Z352 u87 87),(R (R Z5620 u26 26) u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,Z1218,(R Z2100 u120 120),Z3211⟩,⟨⟨(R u43 Z531 43),Z6304,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u94 Z1494 94),(R u45 Z2312 45),Z3560⟩,⟨⟨Z823,(R Z7173 u16 16),Z823,Z823⟩,(R u128 (R u94 Z1664 94) 128),(R u49 Z2529 49),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4790,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z960 u17 17),(R Z7304 u16 16),(R Z960 u17 17),(R Z960 u17 17)⟩,(R Z1779 u97 97),(R u49 Z2588 49)⟩,⟨⟨(R u1 Z206 1),(R (R Z5344 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1101,Z7665,Z1101,Z1101⟩,Z2006,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z387,(R (R Z5704 u56 56) u120 120),Z387,Z387⟩,(R (R Z1304 u81 81) u90 90),Z2206,Z3318⟩,⟨⟨Z605,(R Z6769 u16 16),Z605,Z605⟩,Z1575,(R u45 (R u14 Z2338 14) 45),Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4864 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,(R Z7327 u16 16),Z997,Z997⟩,Z1856,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u14 Z267 14),(R (R (R (R Z5439 u26 26) u56 56) u90 90) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,(R u94 Z1138 94),Z2048,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z406,(R (R Z5828 u56 56) u120 120),Z406,Z406⟩,Z1410,(R u107 Z2240 107),Z3401⟩,⟨⟨(R u109 Z664 109),(R Z6917 u16 16),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1591,Z2435,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4983 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,(R Z7355 u16 16),Z1019,Z1019⟩,(R u45 Z1892 45),(R Z2756 u56 56)⟩,⟨⟨(R u23 Z314 23),(R (R Z5597 u26 26) u90 90),(R u23 Z314 23),(R u23 Z314 23)⟩,(R u23 Z1162 23),Z2076,Z3163⟩,⟨⟨(R Z507 u78 78),(R Z6236 u16 16),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1456,(R u107 Z2275 107),Z3464⟩,⟨⟨Z774,Z6967,Z774,Z774⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2508 113),Z3800⟩⟩,⟨⟨⟨Z176,(R (R Z5218 u56 56) u120 120),Z176,Z176⟩,⟨Z1035,(R Z7393 u16 16),Z1035,Z1035⟩,Z1976,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨Z359,(R (R Z5626 u26 26) u90 90),Z359,Z359⟩,(R Z1248 u87 87),(R u45 (R u43 Z2114 43) 45),(R u128 Z3239 128)⟩,⟨⟨(R u107 Z548 107),Z6406,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u94 Z1498 94),(R u109 Z2316 109),Z3581⟩,⟨⟨(R Z829 u78 78),(R Z7178 u16 16),(R Z829 u78 78),(R Z829 u78 78)⟩,Z1668,(R u113 Z2549 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4805,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z984 u81 81) u87 87),(R Z7310 u16 16),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,(R u43 Z1789 43),(R u113 Z2605 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z5350 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1108,Z2021,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z391,Z5755,Z391,Z391⟩,Z1361,(R u43 Z2222 43),Z3327⟩,⟨⟨Z614,(R Z6775 u16 16),Z614,Z614⟩,Z1579,(R u109 Z2358 109),Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4900 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,(R Z7333 u16 16),Z1001,Z1001⟩,Z1867,(R u113 Z2708 113)⟩,⟨⟨Z285,Z5475,Z285,Z285⟩,Z1144,Z2053,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z440 65),(R (R Z5848 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1419,(R u60 (R u43 Z2245 43) 60),Z3433⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z6922 u16 16),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,Z1602,(R (R Z2460 u16 16) u64 64),Z3758⟩⟩,⟨⟨⟨Z141,(R (R Z4990 u26 26) u90 90),Z141,Z141⟩,⟨Z1023,(R Z7360 u16 16),Z1023,Z1023⟩,(R u109 Z1931 109),(R Z2781 u120 120)⟩,⟨⟨Z331,(R (R Z5603 u26 26) u90 90),Z331,Z331⟩,(R u23 Z1167 23),Z2084,(R u94 Z3191 94)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z6253 u16 16),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,Z1466,(R u45 Z2301 45),Z3489⟩,⟨⟨Z809,Z6979,Z809,Z809⟩,(R u94 Z1653 94),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3854⟩⟩,⟨⟨⟨Z184,(R (R Z5242 u26 26) u90 90),Z184,Z184⟩,⟨Z1041,Z7411,Z1041,Z1041⟩,Z1984,(R u113 Z2924 113)⟩,⟨⟨Z372,(R (R Z5638 u26 26) u90 90),Z372,Z372⟩,(R (R Z1252 u87 87) u120 120),(R u109 (R u107 Z2141 107) 109),Z3252⟩,⟨⟨(R u107 Z557 107),Z6426,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1518,(R u109 Z2324 109),Z3614⟩,⟨⟨(R (R Z907 u17 17) u26 26),Z7215,(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,Z1745,(R u113 Z2553 113),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18159 ok18159)
