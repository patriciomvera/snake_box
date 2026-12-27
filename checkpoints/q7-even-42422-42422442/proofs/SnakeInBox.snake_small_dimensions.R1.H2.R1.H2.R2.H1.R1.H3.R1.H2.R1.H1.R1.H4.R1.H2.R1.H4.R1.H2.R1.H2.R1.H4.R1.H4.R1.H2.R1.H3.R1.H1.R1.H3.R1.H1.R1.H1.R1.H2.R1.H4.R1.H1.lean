import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s35188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211583) (lf 129755526299716) (lf 90117)) (node (lf 1342130966965346338) (lf 756691601501437980) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 100344827939109294114947084) (lf 131952938975308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 7010429355525432049672) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 3342703) (lf 2885804043) (lf 2885804043)) (node (lf 7583703081) (lf 900825483422728220) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726246480931749908) (lf 139650460008506) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488242360368) (lf 96766418878476) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46732801187861) (lf 900827138461597726) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393267) (lf 7600869293167915466782) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728667) (lf 8855392020763685584954) (lf 1728667) (lf 1728667)) (node (lf 8523800691) (lf 936838893184614436) (lf 8523800691) (lf 8523800691))) (node (node (lf 15101075617) (lf 17046986878) (lf 15101075617) (lf 15101075617)) (node (lf 117111478853765) (lf 9297969753449839362088) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 8855446078252865290324) (lf 7315693637) (lf 7315693637)) (node (lf 140204578824383) (lf 129753378816036) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597587) (lf 3424585) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 11274616860) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 102266661453876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408036) (lf 8781388844198808289288) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5167620109) (lf 3506553) (lf 5167620109) (lf 5167620109)) (node (lf 133603213615283) (lf 116553870311452) (lf 133603213615283) (lf 133603213615283)) (node (lf 974919) (lf 13825065036) (lf 974919) (lf 974919)) (node (lf 16577896691) (lf 792721504877281294) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546503) (lf 1409187) (lf 10671546503) (lf 10671546503)) (node (lf 139100905971885) (lf 138549069316126) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101305045) (lf 9298059838636526469184) (lf 15101305045) (lf 15101305045)) (node (lf 16712130805) (lf 936846589766008882) (lf 16712130805) (lf 16712130805))) (node (node (lf 125905692598437) (lf 105558217089088) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893165191) (lf 8855301938875533361192) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 1004399483054063624) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 96768432144426) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 139649520484380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 7379562419573154644020) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574823) (lf 1044938476770623496) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13892706443) (lf 3506559) (lf 13892706443) (lf 13892706443)) (node (lf 12148170901) (lf 1144030862041055260) (lf 12148170901) (lf 12148170901)) (node (lf 6510288981) (lf 138552693194836) (lf 6510288981) (lf 6510288981)) (node (lf 66528306045013) (lf 130851414065166) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1946378251) (lf 1080962877555081268) (lf 1946378251) (lf 1946378251)) (node (lf 140200686117023) (lf 8855301933377975222302) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457315920) (lf 9150539929242110165056) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16980598971) (lf 15570567272) (lf 16980598971) (lf 16980598971))) (node (node (lf 1384489) (lf 109964249628744) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 98967589847092) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 1004399484933111844) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 107763951239216) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 16040419495) (lf 13825064988) (lf 16040419495) (lf 16040419495)) (node (lf 131955422773448) (lf 8855446060660679245876) (lf 131955422773448) (lf 131955422773448)) (node (lf 17114718439) (lf 7010429357724455305228) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225023082331226124) (lf 116561319460892) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16711688373) (lf 9371702681051725103134) (lf 16711688373) (lf 16711688373)) (node (lf 761931) (lf 8265006138411358617658) (lf 761931) (lf 761931)) (node (lf 139104933028021) (lf 7010564470111323176980) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551960965571011592206) (lf 15033172003) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559201) (lf 8265096195010743402526) (lf 12953559201) (lf 12953559201)) (node (lf 1990887) (lf 8265096218100487585864) (lf 1990887) (lf 1990887)) (node (lf 139105067180221) (lf 846774597486788644) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 128104984289447) (lf 1080980471888609364) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302231115) (lf 17047060606) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 15571083368) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309863) (lf 13154877508) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 130855843250256) (lf 1138821)) (node (lf 12550774955) (lf 837756396002066460) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465414) (lf 1080977171810222158) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 747685508200841224) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 12953460909) (lf 1008911876090232860) (lf 12953460909) (lf 12953460909)) (node (lf 8117540287063797563540) (lf 116561118134336) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 936852085981970444) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408787) (lf 1080971123556745246) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150619963546) (lf 9150395795362336374814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956932425629850) (lf 8855446063959214129210) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130791) (lf 103365234393126) (lf 16712130791) (lf 16712130791))) (node (node (lf 352291) (lf 102265520750650) (lf 352291) (lf 352291)) (node (lf 1026930679425286276) (lf 11274911784) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 9298239993616737894484) (lf 6778560549) (lf 6778560549)) (node (lf 1148555359906676926) (lf 96768163708966) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 927833887449874460) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092016033906830) (lf 113261777895476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 6567788562548890320904) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 94567463469188) (lf 3375485) (lf 94567463469188) (lf 94567463469188)) (node (lf 1089970077883973778) (lf 138546787221532) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1827033) (lf 16643981388) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 10738581518) (lf 16846315699) (lf 16846315699))) (node (node (lf 1319063) (lf 139649520787582) (lf 1319063) (lf 1319063)) (node (lf 1135012671898681516) (lf 837756397210255390) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 794719) (lf 1080969471202000960) (lf 794719) (lf 794719)) (node (lf 16712016089) (lf 127555966599272) (lf 16712016089) (lf 16712016089))) (node (node (lf 8412526040113757855906) (lf 954870336271843392) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 7822320299542938452008) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 14966390792) (lf 15638257863) (lf 15638257863)) (node (lf 3408145) (lf 114360618450986) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (node (lf 11879669927) (lf 900818886352863260) (lf 11879669927) (lf 11879669927)) (node (lf 6510223437) (lf 8855301945472603127860) (lf 6510223437) (lf 6510223437)) (node (lf 69826438291535) (lf 9002866866674037407752) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13892837519) (lf 98966985670684) (lf 13892837519) (lf 13892837519)) (node (lf 99517816152213) (lf 1144037459110920220) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967257) (lf 138553498501216) (lf 8120967257) (lf 8120967257)) (node (lf 68727329169461) (lf 936836693356052500) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671579283) (lf 12483584058) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 900806791993557022) (lf 17114325151) (lf 17114325151)) (node (lf 8302034753247350751392) (lf 9150593972437638709312) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 16846315707) (lf 6494001601647080685604) (lf 16846315707) (lf 16846315707))) (node (node (lf 26940786663433) (lf 1117002671837872200) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 1116991675178090548) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 14161313828) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408159) (lf 130853695766576) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 12819161231) (lf 16643981340) (lf 12819161231) (lf 12819161231)) (node (lf 696403) (lf 9298239976024551850036) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 855771899526365196) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 131954482479132) (lf 1543675923) (lf 1543675923)) (node (lf 2040001) (lf 864785697058848798) (lf 2040001) (lf 2040001)) (node (lf 614427) (lf 9371810782835944980538) (lf 614427) (lf 614427)) (node (lf 139104664461525) (lf 12617678868) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88521357615247) (lf 16107044899) (lf 88521357615247) (lf 88521357615247)) (node (lf 614467) (lf 9371900839435329765406) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1008919572671742028) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 1044938478649671716) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11879653541) (lf 1080987068958376032) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 954865387127341114) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 6493884492663606050824) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244331) (lf 15839232108) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 134155988795496) (lf 1138823)) (node (lf 15772115115) (lf 927828389891653660) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644899552838074382) (lf 1117009267364134996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943787) (lf 936836692550746120) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3277173) (lf 13624270987) (lf 13624270987)) (node (lf 16174817457) (lf 1144019866924613660) (lf 16174817457) (lf 16174817457)) (node (lf 729171) (lf 138551351017536) (lf 729171) (lf 729171)) (node (lf 132507057660081) (lf 104463000387596) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 954862087049461892) (lf 1134996726899245086) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115557187757) (lf 105563719991326) (lf 106115557187757) (lf 106115557187757)) (node (lf 8389402717) (lf 9372026955618059157562) (lf 8389402717) (lf 8389402717)) (node (lf 2039929) (lf 11409817642) (lf 2039929) (lf 2039929))) (node (node (lf 1400995) (lf 1080971125435793466) (lf 1400995) (lf 1400995)) (node (lf 6912811079) (lf 131952670539816) (lf 6912811079) (lf 6912811079)) (node (lf 15638241445) (lf 9372081013107238862932) (lf 15638241445) (lf 15638241445)) (node (lf 3227907) (lf 1044938478783889446) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 130304812916909) (lf 1134999473395925020) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434573) (lf 136351522422836) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091565) (lf 91268592222216) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 1080977167783411740) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023635) (lf 123159127523406) (lf 2023635) (lf 2023635)) (node (lf 66528306159701) (lf 96766553096206) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1777813) (lf 12080144436) (lf 1777813) (lf 1777813)) (node (lf 69823350956063) (lf 8855274911780210950174) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843423) (lf 7822347334334842257472) (lf 1843423) (lf 1843423)) (node (lf 8389615723) (lf 1098982773421408318) (lf 8389615723) (lf 8389615723))) (node (node (lf 1324080283297005574) (lf 1135012667535654947) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 99135754527527676485861384) (lf 8855392010868080934952) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 9395920908) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 7010564485504485965872) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 12819243175) (lf 1080962874132037660) (lf 12819243175) (lf 12819243175)) (node (lf 7583965257) (lf 8855337974269622157364) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735787) (lf 8781695088973470040072) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5435940877) (lf 1597468) (lf 5435940877) (lf 5435940877)) (node (lf 16443220149) (lf 1135043453861691420) (lf 16443220149) (lf 16443220149)) (node (lf 16711885013) (lf 139654083887216) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028083) (lf 90169885884436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550627467) (lf 13423370312) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028272) (lf 9371846796239801221150) (lf 175926223028272) (lf 175926223028272)) (node (lf 876647) (lf 9372026958916594040896) (lf 876647) (lf 876647)) (node (lf 68727732084845) (lf 8560036937906308562980) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 57727649128485) (lf 116561319460940) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906121) (lf 13423181896) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 1044957720908464176) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 12617924658) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11342520455) (lf 3309929) (lf 11342520455) (lf 11342520455)) (node (lf 855780697633505422) (lf 900822184887795740) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728707) (lf 109963645616186) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 7010501415318493364236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 139651063988252) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 1080958479173025822) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 927843783054819386) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 114359142055956) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8191075032088930599054) (lf 16643981347) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 9372062969021915398174) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 1144052852273938508) (lf 1597603) (lf 1597603)) (node (lf 9335178535360133824700) (lf 9002866882067200196644) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637749925) (lf 1144037463741677664) (lf 15637749925) (lf 15637749925)) (node (lf 59928820162629) (lf 1144016571477246010) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 8781280757807751200776) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244337) (lf 9002947961154144174142) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 1116979577059786780) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858267791) (lf 1144037462198173792) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722712141) (lf 6493992579054663139336) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5167489035) (lf 3408249) (lf 5167489035) (lf 5167489035)) (node (lf 1466419) (lf 1008916274136809500) (lf 1466419) (lf 1466419)) (node (lf 680007) (lf 123158724870216) (lf 680007) (lf 680007)) (node (lf 1085498367919390896) (lf 127552744914956) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237139) (lf 13087604776) (lf 1237139) (lf 1237139)) (node (lf 139100906021037) (lf 116558836432926) (lf 139100906021037) (lf 139100906021037)) (node (lf 6241820701) (lf 7600959383852160712768) (lf 6241820701) (lf 6241820701)) (node (lf 13872496543863466164312) (lf 1044931881311469616) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10773348921001831055364) (lf 900825489529700416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181639) (lf 864783492532666408) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 9372063005305799114848) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 8781695105466144456742) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 116559775957020) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 8264979113515059462196) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399415980) (lf 96766150443016) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5301723143) (lf 3383707) (lf 5301723143) (lf 5301723143)) (node (lf 1387172460461703188) (lf 1008922871206674460) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1630359) (lf 139651802185806) (lf 1630359) (lf 1630359)) (node (lf 64329148440629) (lf 7674728318260832927758) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 972865490509791368) (lf 864790088998453300) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691405471) (lf 7379562407478526738462) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 9298086860234290741312) (lf 1843297) (lf 1843297)) (node (lf 8523833403) (lf 1044949473497514064) (lf 8523833403) (lf 8523833403))) (node (node (lf 11342766215) (lf 1144019869408149568) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035271) (lf 9372026945722454507560) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 127558315409512) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 1044938479454978096) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 16040583345) (lf 12482723868) (lf 16040583345) (lf 16040583345)) (node (lf 132506252353743) (lf 8265069185507607035956) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735759) (lf 720654015100207116) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435924489) (lf 105557613084700) (lf 5435924489) (lf 5435924489)) (node (lf 134702859460773) (lf 6862945487022662680606) (lf 134702859460773) (lf 134702859460773)) (node (lf 1843417) (lf 7379562422871689527354) (lf 1843417) (lf 1843417)) (node (lf 139104664576181) (lf 7010555462912068419604) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1279072873654468628) (lf 13826023502) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 21475369008) (lf 1144001175227039774) (lf 21475369008) (lf 21475369008)) (node (lf 1990885) (lf 927851479636213832) (lf 1990885) (lf 1990885)) (node (lf 1711436586065690716) (lf 846773497975144484) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 11342766245) (lf 139648916504652) (lf 11342766245) (lf 11342766245)) (node (lf 8560262138234951729288) (lf 15033794656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 1728700) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326245) (lf 8560226096787239862322) (lf 3326245) (lf 3326245)))) (node (node (node (lf 900812293645844612) (lf 3309933) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176731336846) (lf 1008908577555300380) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 64327135043605) (lf 123157785346106) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 8560036924712169029644) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 6862999530218191224862) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056415) (lf 7822347331036307374138) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 792723705108496420) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8191210140077751713934) (lf 16912449571) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 7379508369780556333096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 9298167932724164952142) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902398014) (lf 8707800041680603316260) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15637749897) (lf 1135043458626453624) (lf 15637749897) (lf 15637749897)) (node (lf 59928551661581) (lf 1080973873275338824) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 78074452492296) (lf 7449976939) (lf 7449976939)) (node (lf 3375413) (lf 134153170223166) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 134153572876356) (lf 90119)) (node (lf 1342130965958639626) (lf 94568603435036) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100344827939107644646129676) (lf 136350985551948) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7181262891) (lf 9002677715489687502856) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033517067) (lf 3375473) (lf 5033517067) (lf 5033517067)) (node (lf 7583834161) (lf 105558217064476) (lf 7583834161) (lf 7583834161)) (node (lf 134704738771093) (lf 109964048269376) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312604388730732592) (lf 7010564465713276665868) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10182981046450943836164) (lf 107212987531294) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010609527555859234970) (lf 7822230222052832739358) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056395) (lf 9150539925943575281722) (lf 2056395) (lf 2056395)) (node (lf 8523800679) (lf 1044925284241702948) (lf 8523800679) (lf 8523800679))) (node (node (lf 123158188531870) (lf 17047249022) (lf 123158188531870) (lf 123158188531870)) (node (lf 125908377182341) (lf 102265856147496) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 9150593983432754987092) (lf 7315693605) (lf 7315693605)) (node (lf 140204310388927) (lf 134151425392676) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 864783491727163420) (lf 103915460059277) (lf 103915460059277)) (node (lf 8191291231262545068174) (lf 105565196386356) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144652) (lf 9002749773083725561864) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797112474035109892) (lf 3539321) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 133603213598867) (lf 123151745384476) (lf 133603213598867) (lf 133603213598867)) (node (lf 581655) (lf 14227767372) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 103364831592462) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805764245) (lf 1597612) (lf 10805764245) (lf 10805764245)) (node (lf 864795044787683500) (lf 139648580960286) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 16980386013) (lf 9371846814931498893376) (lf 16980386013) (lf 16980386013)) (node (lf 16712130793) (lf 11946688562) (lf 16712130793) (lf 16712130793))) (node (node (lf 99517413499013) (lf 107215269232704) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 9298023796645367906344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 1044951121154342920) (lf 7449927719) (lf 7449927719)) (node (lf 3244301) (lf 97867943788586) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 12080021532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 864790089602433076) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897103) (lf 1098981672299167752) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10671480967) (lf 3539327) (lf 10671480967) (lf 10671480967)) (node (lf 16443154611) (lf 1080987063388209180) (lf 16443154611) (lf 16443154611)) (node (lf 5973385289) (lf 139652204838996) (lf 5973385289) (lf 5973385289)) (node (lf 66528306044981) (lf 134149948997646) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3959660571) (lf 1080971125033140276) (lf 3959660571) (lf 3959660571)) (node (lf 12819325087) (lf 9150449838557864919070) (lf 12819325087) (lf 12819325087)) (node (lf 123709890896033) (lf 9298113881832055013440) (lf 123709890896033) (lf 123709890896033)) (node (lf 17114816755) (lf 15839002732) (lf 17114816755) (lf 17114816755))) (node (node (lf 26940786663461) (lf 927851487487967304) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 954862088592457780) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 950373881590972452) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 114361021104176) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 12819193999) (lf 14227767324) (lf 12819193999) (lf 12819193999)) (node (lf 131956429430990) (lf 9298167918430513791028) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040911055) (lf 81373255860236) (lf 16040911055) (lf 16040911055))) (node (node (lf 1225023082331226120) (lf 123151745048604) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1482921) (lf 810742501530304542) (lf 1482921) (lf 1482921)) (node (lf 1007709) (lf 8855301948771138011194) (lf 1007709) (lf 1007709)) (node (lf 136905641205973) (lf 97866467393556) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960982613777399830) (lf 15033720928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953460897) (lf 8855392005370522796062) (lf 12953460897) (lf 12953460897)) (node (lf 1892547) (lf 8855446071655795523656) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 7010564478907416199204) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11342766217) (lf 1117009268907638868) (lf 11342766217) (lf 11342766217)) (node (lf 5167996939) (lf 900822191598796858) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803273) (lf 16376291444) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326247) (lf 1044949475376562256) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 134154378182736) (lf 1204357)) (node (lf 11611234443) (lf 864777994168942620) (lf 11611234443) (lf 11611234443)) (node (lf 100948774286038799349235726) (lf 1117005968829251662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 792721504474628104) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 1080969471201902620) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 123158187999296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507191877809) (lf 1098981672567603212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925125) (lf 1116979577059827742) (lf 12147925125) (lf 12147925125)) (node (lf 9224218816401005428890) (lf 9297969747952281223198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810525) (lf 9150593969139103825978) (lf 1810525) (lf 1810525)) (node (lf 17114783987) (lf 1044926383753330726) (lf 17114783987) (lf 17114783987))) (node (node (lf 417827) (lf 107214866579514) (lf 417827) (lf 417827)) (node (lf 1026937276495052932) (lf 113260972589096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906709733) (lf 9372026969911710318676) (lf 15906709733) (lf 15906709733)) (node (lf 1148553160883421374) (lf 846774597621006374) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 954855485616750620) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 116560312827956) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 846767998537875464) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11543879818) (lf 3391869) (lf 11543879818) (lf 11543879818)) (node (lf 8929061900174174208146) (lf 139646433067036) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777863) (lf 16912449612) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 90169483231246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237129) (lf 139651064365182) (lf 1237129) (lf 1237129)) (node (lf 1564735) (lf 7600896314765679738910) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 1116998268757835840) (lf 778319) (lf 778319)) (node (lf 1121531563521933528) (lf 130854501482606) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8412490009117514285188) (lf 1080969474624847936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 1080956277062467624) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 87970326142988) (lf 15638257831) (lf 15638257831)) (node (lf 3440913) (lf 127554758180906) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 12819243179) (lf 98961147199516) (lf 12819243179) (lf 12819243179)) (node (lf 7583965261) (lf 9150449850652492824628) (lf 7583965261) (lf 7583965261)) (node (lf 110621361578709332567834702) (lf 104462731952136) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 927828394254614662) (lf 286748) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573477) (lf 1117024657037197340) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901705) (lf 139653010145376) (lf 8120901705) (lf 8120901705)) (node (lf 64328208916533) (lf 10738630676) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10671579275) (lf 13087752250) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287689374) (lf 7600959365160463040542) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1013431976714764448) (lf 9298167925027583557696) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16846250171) (lf 6567788577942053109796) (lf 16846250171) (lf 16846250171))) (node (node (lf 57727649128487) (lf 1135017070347386952) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668971721) (lf 1144013272942362676) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803303) (lf 14966620196) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 134152230699056) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899020805) (lf 3342691) (lf 4899020805) (lf 4899020805)) (node (lf 16040583335) (lf 16912449564) (lf 16040583335) (lf 16040583335)) (node (lf 942163) (lf 9298276004821570879540) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 936836692819181580) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 136352529055772) (lf 3422724115) (lf 3422724115)) (node (lf 2039977) (lf 900814494077878302) (lf 2039977) (lf 2039977)) (node (lf 1007643) (lf 900822185156345914) (lf 1007643) (lf 1007643)) (node (lf 139104664461493) (lf 7674701299961603538964) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 105014166282395) (lf 16107462768) (lf 105014166282395) (lf 105014166282395)) (node (lf 1614019) (lf 9150666011339979096094) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1080977167783411788) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703804) (lf 1098981674178215972) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 97318121808009) (lf 1117015865977405536) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772246155) (lf 1008908582655885370) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579048063176) (lf 846753704886501384) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309867) (lf 15973449838) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 130857722298476) (lf 1204359)) (node (lf 8633913990596238000266) (lf 954849988058529820) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858300615) (lf 1144030865128407124) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 1044923083607834632) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3309941) (lf 13624500363) (lf 13624500363)) (node (lf 106114751766697) (lf 109956263641116) (lf 106114751766697) (lf 106114751766697)) (node (lf 729159) (lf 139650862661696) (lf 729159) (lf 729159)) (node (lf 132506789224625) (lf 7674728317161321299980) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 1135014319085289502) (lf 1237015) (lf 1237015)) (node (lf 139101174472891) (lf 109961766567966) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510321693) (lf 9298276008120105762874) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466164312) (lf 103365905481776) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1466531) (lf 1116994973108994106) (lf 1466531) (lf 1466531)) (node (lf 4899528711) (lf 136350717116456) (lf 4899528711) (lf 4899528711)) (node (lf 16443613413) (lf 9150666047623862812768) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 12617826342) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 1144006672784883740) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465229) (lf 138550545711156) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590573) (lf 846773496096096264) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080497675) (lf 3506557) (lf 2080497675) (lf 2080497675)) (node (lf 64324987412517) (lf 1117005965339246620) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728663) (lf 131955220676686) (lf 1728663) (lf 1728663)) (node (lf 66528306159669) (lf 97866064740366) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1319049) (lf 13087703092) (lf 1319049) (lf 1319049)) (node (lf 69823216705567) (lf 9150422816960100646942) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 8265069192104676802624) (lf 1827023) (lf 1827023)) (node (lf 8389615675) (lf 12751994942) (lf 8389615675) (lf 8389615675))) (node (node (lf 1324114368224616482) (lf 1135012670153392192) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 114912455614661) (lf 9371900844932887904296) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 122606553661476) (lf 16577781927) (lf 16577781927)) (node (lf 3195157) (lf 7674647272159237783600) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 11879637135) (lf 1116991671687872540) (lf 11879637135) (lf 11879637135)) (node (lf 7584096337) (lf 1008905279020564532) (lf 7584096337) (lf 7584096337)) (node (lf 16175194347) (lf 127552476479496) (lf 16175194347) (lf 16175194347))) (node (node (lf 3288457225) (lf 102265520603164) (lf 3288457225) (lf 3288457225)) (node (lf 12148056213) (lf 1144050653250650140) (lf 12148056213) (lf 12148056213)) (node (lf 1777877) (lf 138555109113976) (lf 1777877) (lf 1777877)) (node (lf 136905641320661) (lf 846767999343181844) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 837756402512576650) (lf 1335372) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 21475369022) (lf 1080950779504328734) (lf 21475369022) (lf 21475369022)) (node (lf 106994141370981130044981282) (lf 9298276011418640646208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675347548) (lf 8781397866791225835556) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727112224777) (lf 131954482479180) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 1409100) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 14161412144) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195173) (lf 7674701316454277955634) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490004103) (lf 3342697) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176731369638) (lf 102259682131996) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1990867) (lf 12482871354) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 7674584201973245181964) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 107213927727134) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 1116987276192055326) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810635) (lf 1008908577555447866) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 127553281785876) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191210140627843104918) (lf 16644333688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 9372080983420424912926) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 8855392031758801862734) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139544861982818492) (lf 104464611000356) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 128104447385737) (lf 1117024662070427760) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 109962706124872) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 76974940848136) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162419) (lf 114361960628286) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 130304007577771) (lf 1134993975837704220) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967695) (lf 1117024660526923888) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792478797) (lf 846766899026231304) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42333143932939) (lf 3424633) (lf 42333143932939) (lf 42333143932939)) (node (lf 11289668610479358230546) (lf 1135017065582231580) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 974931) (lf 131954818023496) (lf 974931) (lf 974931)) (node (lf 1085498367650955440) (lf 129751768203276) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1302679) (lf 1080956277062393896) (lf 1302679) (lf 1302679)) (node (lf 106115557138605) (lf 123155906297886) (lf 106115557138605) (lf 106115557138605)) (node (lf 8389369933) (lf 7822320312737077985344) (lf 8389369933) (lf 8389369933)) (node (lf 1693419988264484952) (lf 11812470832) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10773348927598900822020) (lf 900827140743299136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503794375) (lf 7600923341861002149928) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 9372081019704308629600) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 127554489745446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 123156845821980) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192783) (lf 8855274923874838855732) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399366828) (lf 7010564463514253410312) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5301854223) (lf 3408255) (lf 5301854223) (lf 5301854223)) (node (lf 1387172460461588500) (lf 1080980466318344220) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2023575) (lf 123159530176596) (lf 2023575) (lf 2023575)) (node (lf 68727597867109) (lf 107761669537806) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1269787) (lf 900827139937992756) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 864777994974527518) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 9371873836529263165504) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833147) (lf 1071971071261786192) (lf 17114833147) (lf 17114833147))) (node (node (lf 15503532199) (lf 1144019866924638272) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614601) (lf 9372080988917983051816) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454243881) (lf 1310803) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375389) (lf 12617908272) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 16040468623) (lf 12885426204) (lf 16040468623) (lf 16040468623)) (node (lf 132506252353737) (lf 8855364995867386429492) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 7010402336126691033100) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219405) (lf 109964249595932) (lf 5436219405) (lf 5436219405)) (node (lf 134702322458773) (lf 7379454321087469649950) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711885001) (lf 864793388137316410) (lf 16711885001) (lf 16711885001)) (node (lf 134706483601589) (lf 7674638249566820237332) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1279072873654468620) (lf 14227767331) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953575613) (lf 8265069173412979130398) (lf 12953575613) (lf 12953575613)) (node (lf 1876163) (lf 1008916274136842312) (lf 1876163) (lf 1876163)) (node (lf 1711436585663037532) (lf 7674638258362913259556) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 92919941079177) (lf 139651063988300) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 16107536496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388457) (lf 1827004) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162407) (lf 114361155321906) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 1080966172666970140) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 131953878499386) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 846773496364531724) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46731190509587) (lf 878304192522305566) (lf 46731190509587) (lf 46731190509587)) (node (lf 105016045559987) (lf 7084360459103108497438) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826971) (lf 8265069188806141919290) (lf 1826971) (lf 1826971)) (node (lf 9298276040562678857908) (lf 801730904363253796) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12953329823) (lf 16912769148) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115941660810297348) (lf 8264952085320225423400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 9371954909019137376334) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544365527102) (lf 114360215797796) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8560081976655523119240) (lf 1144050655733727352) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114947140) (lf 1117002670294368328) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742795) (lf 6051198663690790535176) (lf 7315742795) (lf 7315742795)) (node (lf 3391797) (lf 8560226106682844512324) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 127557308317776) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 810734797835190300) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827939109294114897932) (lf 139649520484428) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 81372987424776) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 1369155863667154984) (lf 927847081589604380) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 134704470204565) (lf 12885524544) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 97865930522636) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981059645083369476) (lf 954870333990141982) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150620029098) (lf 8264952079822667284510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1663131) (lf 9298113878533520130106) (lf 1663131) (lf 1663131)) (node (lf 16712130803) (lf 11007164452) (lf 16712130803) (lf 16712130803))) (node (node (lf 303139) (lf 864793393975787578) (lf 303139) (lf 303139)) (node (lf 1026937276696404162) (lf 105564391079976) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 9298167936022699835476) (lf 7852564549) (lf 7852564549)) (node (lf 1148555360443678942) (lf 846773498109362214) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1089541) (lf 3539273) (lf 1089541) (lf 1089541)) (node (lf 130304812884139) (lf 900812289282998300) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297806) (lf 109963242962996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845590604) (lf 90169080578056) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 94567463469188) (lf 3187075) (lf 94567463469188) (lf 94567463469188)) (node (lf 837768498751226002) (lf 131948912148508) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 974871) (lf 15033172044) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 855771899660582926) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237141) (lf 13087637580) (lf 1237141) (lf 1237141)) (node (lf 1135012671898730676) (lf 7084387480700872769566) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16980353237) (lf 927847081589702720) (lf 16980353237) (lf 16980353237)) (node (lf 16712114409) (lf 104466222415934) (lf 16712114409) (lf 16712114409))) (node (node (lf 125906229502117) (lf 927847087293972544) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 9371810772940340330536) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1044957718224109576) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 12617859114) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 837768490630152220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448841) (lf 7600923348458071916596) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574799) (lf 12617580552) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955783) (lf 107212987154460) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915996995749) (lf 1117015860944044060) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901717) (lf 131956428636256) (lf 8120901717) (lf 8120901717)) (node (lf 66528305913909) (lf 103364831641620) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959676955) (lf 1116991671687872547) (lf 3959676955) (lf 3959676955)) (node (lf 17114325179) (lf 9298023791147809767454) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 9371900858127027437632) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114816747) (lf 15973220462) (lf 17114816747) (lf 17114816747))) (node (node (lf 22542605918217) (lf 1008916280780783688) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 1008905284121002036) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820872) (lf 1004417077119418404) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522845) (lf 127555160834096) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 16040583339) (lf 15033171996) (lf 16040583339) (lf 16040583339)) (node (lf 1080987069898670280) (lf 9371954894725486215220) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718415) (lf 792721504743063564) (lf 17114718415) (lf 17114718415))) (node (node (lf 1225023082331209736) (lf 123151745310748) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 2039989) (lf 11544018974) (lf 2039989) (lf 2039989)) (node (lf 761883) (lf 9150449853951027707962) (lf 761883) (lf 761883)) (node (lf 136905641205941) (lf 1044938477575929876) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960982613777399822) (lf 15033172035) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 869299194305052832) (lf 9150539910550412492830) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892515) (lf 9298276015816687157320) (lf 1892515) (lf 1892515)) (node (lf 139104664395965) (lf 7674647265562168016932) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15637749927) (lf 1135023667417153620) (lf 15637749927) (lf 15637749927)) (node (lf 99740291179273090748661770) (lf 102266124730426) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803241) (lf 720652915320127496) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 13960183888) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 129757942218856) (lf 1335429)) (node (lf 15772000427) (lf 900806791724777500) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465358) (lf 1144027566593523790) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 103364831543304) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403045515) (lf 3506545) (lf 10403045515) (lf 10403045515)) (node (lf 12953460905) (lf 1116998268757737500) (lf 12953460905) (lf 12953460905)) (node (lf 9002984002601856041108) (lf 131954281152576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 12617613324) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295408773) (lf 1116979577060089886) (lf 14295408773) (lf 14295408773)) (node (lf 9224227823600260169882) (lf 9371756724247253647390) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321749) (lf 9298167921729048674362) (lf 6510321749) (lf 6510321749)) (node (lf 17114783975) (lf 11141382182) (lf 17114783975) (lf 17114783975))) (node (node (lf 1351843) (lf 954870335869190202) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 116559507521576) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 9298276022413756923988) (lf 16443580645) (lf 16443580645)) (node (lf 9408965512754617893054) (lf 7674647266661679644710) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 1008898681950502940) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523156041) (lf 123157382692916) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 8560036922513145774088) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 94567463469188) (lf 3416479) (lf 94567463469188) (lf 94567463469188)) (node (lf 1089973376418857106) (lf 954876376337989660) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023641) (lf 17046683724) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 91268994875406) (lf 2007157) (lf 2007157))) (node (node (lf 1319061) (lf 12080021539) (lf 1319061) (lf 1319061)) (node (lf 35738356244511) (lf 7822257243650597011486) (lf 35738356244511) (lf 35738356244511)) (node (lf 1040479) (lf 1135012667535753280) (lf 1040479) (lf 1040479)) (node (lf 2056315) (lf 134153036365940) (lf 2056315) (lf 2056315))) (node (node (lf 8412526037914533249156) (lf 1080969471201927232) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135164195684672269221896) (lf 8855364989270316662824) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 122606285062156) (lf 16577847527) (lf 16577847527)) (node (lf 3457297) (lf 134151828045866) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 11879669903) (lf 927840484519739420) (lf 11879669903) (lf 11879669903)) (node (lf 62128917192777) (lf 9298023803242437673012) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573222) (lf 8560226073697495678984) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1006739465) (lf 1335324) (lf 1006739465) (lf 1006739465)) (node (lf 134702322573461) (lf 1135039055815114780) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272277) (lf 136355548954736) (lf 15101272277) (lf 15101272277)) (node (lf 112434676543674628493180980) (lf 846766899831537684) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550660251) (lf 12886237248) (lf 12550660251) (lf 12550660251)) (node (lf 1581121) (lf 8855337962174994251806) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 9150666030031676768320) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9372081034555501134010) (lf 846768000416923684) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 57727112241161) (lf 1144024269602144328) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013001) (lf 12483657786) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404873) (lf 14161330214) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490079) (lf 1044938479589195826) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899282953) (lf 3178857) (lf 4899282953) (lf 4899282953)) (node (lf 16040386703) (lf 17046683676) (lf 16040386703) (lf 16040386703)) (node (lf 679955) (lf 9372062981116543303732) (lf 679955) (lf 679955)) (node (lf 62129856946257) (lf 1098966279404814348) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 138551552344092) (lf 10134659219) (lf 10134659219)) (node (lf 136352328220840) (lf 94568603811870) (lf 136352328220840) (lf 136352328220840)) (node (lf 104576584825608356753915930) (lf 8265042167208377647162) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664330421) (lf 9002866873271107174420) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 105014166282383) (lf 16107044931) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 9372026940224896368670) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1117009263874179148) (lf 1990851) (lf 1990851)) (node (lf 1139548161054572732) (lf 12617809956) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 128104984289445) (lf 1135030264486920288) (lf 128104984289445) (lf 128104984289445)) (node (lf 1053955576127045770) (lf 1080966176693944378) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579048063144) (lf 7010393326728413020168) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326251) (lf 16376103028) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 134156257230956) (lf 1335431)) (node (lf 97318390292645) (lf 1008893184392282140) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300559) (lf 1080987067414872160) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023324234301610) (lf 10738532360) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 927851479636181020) (lf 132504104607917) (lf 132504104607917)) (node (lf 974937) (lf 13422395464) (lf 974937) (lf 974937)) (node (lf 1085498367919587504) (lf 107761535320076) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2080563219) (lf 1144021518340046878) (lf 2080563219) (lf 2080563219)) (node (lf 103916399665325) (lf 10603823134) (lf 103916399665325) (lf 103916399665325)) (node (lf 6241820749) (lf 9372062984415078187066) (lf 6241820749) (lf 6241820749)) (node (lf 1693419988264583272) (lf 855780696961564720) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1351717) (lf 1116999922454822970) (lf 1351717) (lf 1351717)) (node (lf 6912860231) (lf 138549740404776) (lf 6912860231) (lf 6912860231)) (node (lf 15906676933) (lf 9298240000213807661152) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 104464745218086) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 1409052) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 139650057355316) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399416036) (lf 7010555456314998652936) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723147) (lf 3539325) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412501) (lf 1135020364117164060) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826967) (lf 136353267253326) (lf 1826967) (lf 1826967)) (node (lf 68727329415253) (lf 12617629710) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1777825) (lf 864790088797028387) (lf 1777825) (lf 1777825)) (node (lf 11732696719620923932702) (lf 9297996769550045495326) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 2089183) (lf 8855365002464456196160) (lf 2089183) (lf 2089183)) (node (lf 8523833459) (lf 936856485370658884) (lf 8523833459) (lf 8523833459))) (node (node (lf 10847144904496058220550) (lf 1135012667535679552) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147973) (lf 8855446054063609479208) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 122606687879206) (lf 15503777959) (lf 15503777959)) (node (lf 3227925) (lf 97868346441776) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 2617368583) (lf 2617368583)) (node (lf 16040468647) (lf 1135006070465789980) (lf 16040468647) (lf 16040468647)) (node (lf 123709085573321) (lf 1116991671688069172) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 129751499767816) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436219407) (lf 107214866432028) (lf 5436219407) (lf 5436219407)) (node (lf 16443154597) (lf 1144052852273938460) (lf 16443154597) (lf 16443154597)) (node (lf 15101272265) (lf 139654620758136) (lf 15101272265) (lf 15101272265)) (node (lf 136905641320629) (lf 8560036929110215540756) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1279038238836817932) (lf 1597516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 1116979577060163614) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 9372062987713613070400) (lf 1892581) (lf 1892581)) (node (lf 1711436586065756268) (lf 91270471270436) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 57727649128457) (lf 136352529055820) (lf 57727649128457) (lf 57727649128457)) (node (lf 7969930299079227113608) (lf 13825835086) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 950373882530496562) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227941) (lf 9002866889763781591090) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490004101) (lf 3178861) (lf 13490004101) (lf 13490004101)) (node (lf 1071953479747289230) (lf 927843783054671900) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728659) (lf 113262180548666) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 90169349013516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 878300893987373086) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 1144008873956327454) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056413) (lf 1080966172667117626) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618382004) (lf 134150351650836) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8191210140627843104910) (lf 16643981379) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 55530505183301) (lf 11544100904) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 9371900865823608832078) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 7674728330355460833316) (lf 2089087) (lf 2089087))) (node (node (lf 11879653513) (lf 1135039060579942512) (lf 11879653513) (lf 11879653513)) (node (lf 59928820162573) (lf 927851485944463432) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 720654014831771656) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227955) (lf 127556100358206) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597579) (lf 3375433) (lf 1597579) (lf 1597579)) (node (lf 103915460059301) (lf 1144001175226662940) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532717199) (lf 1144046258291196016) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930637) (lf 7010501413119470108680) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1946263557) (lf 3449251) (lf 1946263557) (lf 1946263557)) (node (lf 11289920812058490978322) (lf 1144024264971190300) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 679959) (lf 138551887888456) (lf 679959) (lf 679959)) (node (lf 1085497268139327664) (lf 134149814779916) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1237127) (lf 1080971124227833896) (lf 1237127) (lf 1237127)) (node (lf 139101174472885) (lf 131951999451166) (lf 139101174472885) (lf 139101174472885)) (node (lf 6241755165) (lf 8855337980866691924032) (lf 6241755165) (lf 6241755165)) (node (lf 1693419988130267224) (lf 103366039699506) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 99517413531813) (lf 105558217064483) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 7822284270745919422504) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 9372081032898448162936) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 134151559610406) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 131952938975260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223439) (lf 9150422829054728552500) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 8560090965708674318344) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 3441023) (lf 10671480971) (lf 10671480971)) (node (lf 12685058227) (lf 1117009263874179100) (lf 12685058227) (lf 12685058227)) (node (lf 9076798002143725928598) (lf 131955623329876) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867093) (lf 8707800029585975410702) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2080612379) (lf 927840490224205876) (lf 2080612379) (lf 2080612379)) (node (lf 12953575583) (lf 7600923336363444011038) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 8265096213702441074752) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599027) (lf 13959954512) (lf 16980599027) (lf 16980599027))) (node (node (lf 15503515783) (lf 1144021520621748288) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 12081004596) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 1728672) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 9002866888664269963312) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 12819194023) (lf 13422362652) (lf 12819194023) (lf 12819194023)) (node (lf 1080987069898670280) (lf 8265096207105371308084) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194319) (lf 7674485122781442850828) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436219401) (lf 10939367452) (lf 5436219401) (lf 5436219401)) (node (lf 9002857884217955877012) (lf 8855193846986918133790) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777865) (lf 7600923351756606799930) (lf 1777865) (lf 1777865)) (node (lf 139104933028069) (lf 96766955749396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1279072873654419468) (lf 14228414548) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953575585) (lf 9150512888952648220702) (lf 12953575585) (lf 12953575585)) (node (lf 1876131) (lf 1080973869248512072) (lf 1876131) (lf 1876131)) (node (lf 139105067245805) (lf 8560081973902582349860) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 128104447402149) (lf 1008919579315667022) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 16644407416) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 1098994321514725456) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211559) (lf 134152364916786) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006739467) (lf 3162479) (lf 1006739467) (lf 1006739467)) (node (lf 4362477609) (lf 1116994970222805020) (lf 4362477609) (lf 4362477609)) (node (lf 102762089264516544363790356) (lf 136351925076026) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225344864161882050265136) (lf 7010555458514021908492) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 29139004465157) (lf 864780749256523806) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916399648939) (lf 7379508364282998194206) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728715) (lf 9150512904345811009594) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 103365100175396) (lf 2023543) (lf 2023543))) (node (node (lf 15100813471) (lf 16912449603) (lf 15100813471) (lf 15100813471)) (node (lf 97926681115943859833552900) (lf 8855247895680004816936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 9298276019115222040654) (lf 7047258149) (lf 7047258149)) (node (lf 14093884494345342271550) (lf 8781695104366632828964) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1400875) (lf 1144050657881211000) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 1144024268058640456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 6124985639985762959368) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 8707800059272789360708) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 1106053) (lf 3408193) (lf 129756331606096) (lf 1106053)) (node (lf 10994736881380117200906) (lf 10603446300) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 954876382243618894) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 738678308946083848) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 11879686313) (lf 954868679756480540) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406084) (lf 113262583201856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 855787292689154060) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12147925139) (lf 1008913529518686238) (lf 12147925139) (lf 12147925139)) (node (lf 9224227824150620029082) (lf 8855247890182446678046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056347) (lf 9371900854828492554298) (lf 2056347) (lf 2056347)) (node (lf 17114800375) (lf 792724804620124198) (lf 17114800375) (lf 17114800375))) (node (node (lf 319523) (lf 878307492936286266) (lf 319523) (lf 319523)) (node (lf 954873085387358340) (lf 109962437656616) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564517) (lf 9371954912317672259668) (lf 7852564517) (lf 7852564517)) (node (lf 1148555360443547838) (lf 8560081975002093977638) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 92364077334556) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125265038) (lf 12080218164) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 6494001586253917896712) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9463480452) (lf 3219847) (lf 9463480452) (lf 9463480452)) (node (lf 1089973376486105250) (lf 136347495530524) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1777875) (lf 16107044940) (lf 1777875) (lf 1777875)) (node (lf 16577880243) (lf 936836692953399310) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805764233) (lf 136350985551907) (lf 10805764233) (lf 10805764233)) (node (lf 1135012671898730668) (lf 7379535385880762466334) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 138553499295956) (lf 1008911876090331200) (lf 138553499295956) (lf 138553499295956)) (node (lf 16712114393) (lf 114361827065936) (lf 16712114393) (lf 16712114393))) (node (node (lf 6641602578041397330052) (lf 954868685058244672) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 900812289551695912) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 14161084424) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 104465013653546) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 864790088797028380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192781) (lf 7822284277342989189172) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324303) (lf 7231979435594699227144) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13892706439) (lf 13087637532) (lf 13892706439) (lf 13892706439)) (node (lf 103915996995733) (lf 1135030259721961500) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288969) (lf 136354475212896) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300565) (lf 855771900063236116) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3959644179) (lf 1116991671687995444) (lf 3959644179) (lf 3959644179)) (node (lf 140200551866527) (lf 9371810767442782191646) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976714764496) (lf 8855446067257749012544) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17114816699) (lf 16375873652) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727112241189) (lf 1080973874818842696) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 1080962878159061044) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820840) (lf 1044957720103157796) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 129754184122416) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040419471) (lf 16107044892) (lf 16040419471) (lf 16040419471)) (node (lf 131956429430984) (lf 9150666023434607001652) (lf 131956429430984) (lf 131956429430984)) (node (lf 9372026984762366017742) (lf 103364831576076) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1204243) (lf 123158389325852) (lf 1204243) (lf 1204243)) (node (lf 1581225) (lf 837764099294576670) (lf 1581225) (lf 1581225)) (node (lf 1007691) (lf 9298023806540972556346) (lf 1007691) (lf 1007691)) (node (lf 136905641074869) (lf 1098981673104474132) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613777367054) (lf 15033983072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 9298113863140357341214) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9372081006510169096264) (lf 1990891) (lf 1990891)) (node (lf 139104127525053) (lf 97867541135396) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 128104447402121) (lf 1144030866671910996) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772278987) (lf 927843789363068986) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 6124949611188743929864) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195179) (lf 15570796648) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 130857453863016) (lf 1597573)) (node (lf 102815948431499) (lf 86866519113756) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 1080980470345105492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 855771899257929736) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3539313) (lf 11476787339) (lf 11476787339)) (node (lf 16174686377) (lf 1135012667535654940) (lf 16174686377) (lf 16174686377)) (node (lf 9003002017000365523092) (lf 136352327729216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 9002866868873060663308) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295670933) (lf 1116999920575774750) (lf 14295670933) (lf 14295670933)) (node (lf 106115557187765) (lf 102265185058846) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321741) (lf 9150666026733141884986) (lf 6510321741) (lf 6510321741)) (node (lf 1144050661371822310) (lf 103365502828586) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1368227) (lf 1008913531397734458) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 123156577386536) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 9372062998708729348180) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 8560090982201348735014) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 1080956277062172700) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 131953475846196) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 8781397851398063046664) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11543879812) (lf 3441021) (lf 11543879812) (lf 11543879812)) (node (lf 1482805) (lf 1008919572671741980) (lf 1482805) (lf 1482805)) (node (lf 1777815) (lf 116562057658446) (lf 1777815) (lf 1777815)) (node (lf 68727597867123) (lf 7010555459613533536270) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220745) (lf 12080930868) (lf 1220745) (lf 1220745)) (node (lf 69823350956091) (lf 8264979101420431556638) (lf 69823350956091) (lf 69823350956091)) (node (lf 778271) (lf 1144019866924712000) (lf 778271) (lf 778271)) (node (lf 8523849851) (lf 1540256) (lf 8523849851) (lf 8523849851))) (node (node (lf 8412526040113556504708) (lf 1080971125838446656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877768) (lf 8265096200508301541416) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 1062926485121818636) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 846774598292095024) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7231862348606289805445) (lf 3473755) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040468651) (lf 954862082686615580) (lf 16040468651) (lf 16040468651)) (node (lf 6510223433) (lf 9371810779537410097204) (lf 6510223433) (lf 6510223433)) (node (lf 13503521126143666995278) (lf 114358336749576) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3288457229) (lf 548892) (lf 3288457229) (lf 3288457229)) (node (lf 12685058197) (lf 1144046255204073500) (lf 12685058197) (lf 12685058197)) (node (lf 14564368585) (lf 138554572243056) (lf 14564368585) (lf 14564368585)) (node (lf 112434676557187076642734132) (lf 7010501419716539875348) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12550627475) (lf 13087801408) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028272) (lf 9150485867354883948574) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976446263456) (lf 9298239982621621616704) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2072701) (lf 7674593222366639472676) (lf 2072701) (lf 2072701))) (node (node (lf 26940786647049) (lf 113262784528460) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 12886310976) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 14161362986) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522847) (lf 1098981675117740082) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152082650513412) (lf 3211625) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583311) (lf 864793387331960860) (lf 16040583311) (lf 16040583311)) (node (lf 1745107) (lf 105565599039546) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 10738565132) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 139648916504604) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 927836091842150430) (lf 1531963) (lf 1531963)) (node (lf 1827037) (lf 9150485882748046737466) (lf 1827037) (lf 1827037)) (node (lf 134705544077493) (lf 104463537258516) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 105014032031887) (lf 16107724912) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663171) (lf 9298275992726942973982) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1080987063388209228) (lf 1990819) (lf 1990819)) (node (lf 1139548160517701820) (lf 7674701308757696561188) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11342749833) (lf 1144037461594194016) (lf 11342749833) (lf 11342749833)) (node (lf 59928551710733) (lf 1116994973712973882) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855486620552901755048) (lf 8559919828922833928200) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178801) (lf 107764890763326) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 103915728511147) (lf 1080950779503951900) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967751) (lf 1117015864433901664) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 6125057697579801018376) (lf 1941613) (lf 1941613))) (node (node (lf 1946263563) (lf 3375481) (lf 1946263563) (lf 1946263563)) (node (lf 1080969475564863656) (lf 954873077803057180) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 729111) (lf 113263120072776) (lf 729111) (lf 729111)) (node (lf 8892402629997261095088) (lf 114358605185036) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080563207) (lf 810740302842593320) (lf 2080563207) (lf 2080563207)) (node (lf 139100906021045) (lf 113260301500446) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389369941) (lf 900825483691229248) (lf 8389369941) (lf 8389369941)) (node (lf 1693419988264583256) (lf 936845490254381104) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10773132748219717271556) (lf 1135014320964337722) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5302181895) (lf 139649252048936) (lf 5302181895) (lf 5302181895)) (node (lf 15906676901) (lf 9372026976508780085344) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 8560226090190170095654) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884133) (lf 11543347228) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434569) (lf 7084387492795500675124) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218402152620) (lf 8560081958509419560968) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2080497671) (lf 3359103) (lf 2080497671) (lf 2080497671)) (node (lf 64324987297813) (lf 1144027563506122780) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023623) (lf 138552290541646) (lf 2023623) (lf 2023623)) (node (lf 68727329415221) (lf 104463134605326) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1777801) (lf 864790095440904244) (lf 1777801) (lf 1777801)) (node (lf 12953575611) (lf 9371783745845017919518) (lf 12953575611) (lf 12953575611)) (node (lf 1826975) (lf 9150512907644345892928) (lf 1826975) (lf 1826975)) (node (lf 8523833451) (lf 13154648132) (lf 8523833451) (lf 8523833451))) (node (node (lf 10847144904496058220550) (lf 1144019866924613667) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 110514274869385) (lf 9298239969427482083368) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 14966816928) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 936852088397889584) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 12819243151) (lf 1144013269854748700) (lf 12819243151) (lf 12819243151)) (node (lf 132505178595529) (lf 1135006070465986612) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 134149546344456) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288440841) (lf 105557411520540) (lf 3288440841) (lf 3288440841)) (node (lf 16443154581) (lf 92369580261406) (lf 16443154581) (lf 16443154581)) (node (lf 16711950553) (lf 139654889193596) (lf 16711950553) (lf 16711950553)) (node (lf 139104664576213) (lf 93468420816916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164980977407000588) (lf 13825761358) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 1134993975838081054) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 9372081002112122585152) (lf 1925349) (lf 1925349)) (node (lf 1711436586065756252) (lf 93469494558756) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 97318121824421) (lf 138551552344140) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560226109437932765320) (lf 14228488276) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803301) (lf 14161428530) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 104465550524466) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13490266249) (lf 3244397) (lf 13490266249) (lf 13490266249)) (node (lf 1071961176731369614) (lf 954865381221548060) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1744981) (lf 116560715481146) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 6494001588452941152268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 10940039198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 98966650126366) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810587) (lf 1116994970222952506) (lf 1810587) (lf 1810587)) (node (lf 9150688575524852891828) (lf 747687708834709540) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8191210140627843072142) (lf 16644595832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 42336097181701) (lf 98967321215016) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315726437) (lf 8855446074954330406990) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902529118) (lf 8560226089090658467876) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15637815465) (lf 1144046259834699888) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 1008916279237279816) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925227) (lf 7010402333927667777544) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 129755123646526) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335443) (lf 3408201) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 810740295393411100) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 1144050656337707128) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824881924623630630988) (lf 8560027915313891016712) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5167489029) (lf 3473785) (lf 5167489029) (lf 5167489029)) (node (lf 102816485367955) (lf 113254932774940) (lf 102816485367955) (lf 102816485367955)) (node (lf 778263) (lf 139651399532616) (lf 778263) (lf 778263)) (node (lf 7852679219) (lf 81373390077966) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546515) (lf 1144021519011135528) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472877) (lf 136350046027806) (lf 139101174472877) (lf 139101174472877)) (node (lf 8389369885) (lf 9150485886046581620800) (lf 8389369885) (lf 8389369885)) (node (lf 136905775554793) (lf 855781796473192498) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 95119098552453) (lf 105564055633984) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 8265006128515753967656) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 1004392885984198664) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 8560081977201117233194) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 136350985551900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7583965263) (lf 9371783757939645825076) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574827) (lf 97865662087176) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113810124955787) (lf 3473791) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148170917) (lf 1135023662652096540) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 136353669906516) (lf 1777753) (lf 1777753)) (node (lf 68727597867061) (lf 114358739402766) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1946378259) (lf 954870335466537012) (lf 1946378259) (lf 1946378259)) (node (lf 17114341567) (lf 7822284265248361283614) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 8855392024062220468288) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16980599019) (lf 1099005863165591656) (lf 16980599019) (lf 16980599019))) (node (node (lf 1035920284480454790) (lf 109956263641123) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 119311039013061) (lf 837768498280611892) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642281) (lf 1826976) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 104465416306736) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 11476983951) (lf 622620) (lf 11476983951) (lf 11476983951)) (node (lf 123159329751240) (lf 9371900851529957670964) (lf 123159329751240) (lf 123159329751240)) (node (lf 17114718443) (lf 78074720927756) (lf 17114718443) (lf 17114718443))) (node (node (lf 1225023080049508360) (lf 116559171977244) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1581237) (lf 9150341752166807830558) (lf 1581237) (lf 1581237)) (node (lf 2040025) (lf 7822284280641524072506) (lf 2040025) (lf 2040025)) (node (lf 139104933028053) (lf 846774596413046804) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 12953559217) (lf 9371873817837565493278) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 8855365006862502707272) (lf 1925351) (lf 1925351)) (node (lf 139105067245757) (lf 96768029491236) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 97318121824393) (lf 1008922877850550356) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 16912842876) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 13959323728) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227943) (lf 12752224318) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2885787659) (lf 3285391) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446953) (lf 1144016568389681180) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 138550948364346) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 8560081960708442816524) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46731190509573) (lf 878307491057238046) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399648923) (lf 810734799445983262) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056403) (lf 8265096210403906191418) (lf 2056403) (lf 2056403)) (node (lf 8523817079) (lf 855774099891798052) (lf 8523817079) (lf 8523817079))) (node (node (lf 123708011454623) (lf 16913031292) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377215173) (lf 9150395800859894513704) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 9372081009808703979598) (lf 7852630117) (lf 7852630117)) (node (lf 115457101795695841518534718) (lf 127554355527716) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1342104577679573002) (lf 1144052856904466556) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 100344827885064449117683724) (lf 123156845822028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960523) (lf 846758102933078024) (lf 7449960523) (lf 7449960523)) (node (lf 3391803) (lf 114362363281476) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p35188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1324289853ca3231de4898853ca04f14dc1a39026a31f043c245518d8996462e2de871aa31311cc2845187a03a008a8c2c73d0ed9460e313873f0ed1440e2c881a8a1af056486b9102a303435c45b43398a6e0ce28bfc4c7089e14ea19cc339204d45f6292848aa28f201440688b910be1f1c42e914702c542ee23790ba8f9f20443e7517b8a0e1db28bcc7090e0a15ca8bbc5230e821db28bac805101a22e442f87c710ba058c272853ca1bf437c0b150dda1ba22da8b9c5370686409a8b8c53722df0d0c86a516d8a6a0d040b985070f0d45ae3a287430ae545a623987430d5541ee237907aa2cf14d43a383470f194596237848aa2c720343e68164a2c311bc243515f90be21728aec0f10549456e0a18158a2b30cac1aa51578a6a0d248aac65b0f15454e29a83490f0d4546291876ca1e7175c879514f8f8e453645c914b900a0d52850c5a50b1642828a4c0ab01423a328a3c4970a7945160968ee8a2871b4c37191418cbe19842b9513f8cb61e1287cc46921f144f63998756a277194432a8572a27314b489c51038a5a440a89cc53d10aa22e4881c7c7116e440a890c52d2241441628f9104a25314c48945137a04244d61a9913390ba217c406513190aa44be45c88b6a25b0404886512b842215ca882c331220944560ac91150f8544a626885210a95449e3bc88b7117244964028352a2470cc429791218a22436c88488ab092a22b442b853ca23f14c487d511d87320f6a88dc8ad11554466297832d028a058a88bc8af108611fa88ac85f222722cc3ab484190824446456881ea21f1d5c825902090872274421510d8a32442e23484c108fe416481051098a5a1cbc86d8779220f22ac45688baa20b14b439790db115622b43e488bb2207058c2528778a2030d143c350ff8e8e1c1c87ec53506761e1a87dc4d721c943e623f8843113a1efc0ac50f78b4a1e1287ac7570a7a412e82588aaa1e71c1c29a85cb0ae61d143288784a1e311bc371860d0ae543be2758756a1db1ab43ab50eb8da21b742b947cd90be1f32874d04d02b1439e45687bca1cb148c2a550e38e2e438642e885f1141437e1a987c721bb22e440250db8e5e1d5a86cc7c721af22e43dd50d58236409a31dc5310c75434e0a58172833300e40cc50d18b6a16cc25e50cfa16a1a94010857280cb063c2da8064a19b08342b950cb84120ca2864c599090a1bea863c1e505d943162c585eca18716342f640af8c1602241138212815702ac00480aea153064c35390a9037d430635384bca17f16643794545895612b42a250bd8102080a85dc521091542e61b383f906f942de83c87d0a16b064c16186a5055120664298818a1670e6c1ed50b18bfa1892857c39d004542b603f80a2a1570d9c23c837aa153004c15650a7865a2bda80dc1932035429626784bca147012c2428110a1431a142f7406580ca06fa307c04b0c1d427e0a8814f0045427619b8302a1371fa43c981b49127167c33985c68fe722943f947978f2e224a3b9c7f5112a1fa23b5c76b09ea1dca84cc06109790e2e1b5838aa12f019425e50958b4a17ba849c5a50bd9224640b887f112121ee0c68045046a069a3c7c5fd03121e3a3f2c7e5114a204a3c7c07f07f2188c43a878f0fca080a3cdc79b10f51f6e45287da840b01fc1fc906d040942460c6804d0b3a06b23efc8750c451e4e3c987dea11f422c2fe87ed10d7154c3cd886aa11b0db4030841f0b5e0e8a845c5fd0401422631a90878c0e18242845085850a420e3ed88a50fdd420603f81fea0ff0634352859b035e002c15447dd8fba1f9e45387e6853703ac14d507d86d601342ce8388a0f7134424641b3830e06ca3dcc1050f2f1e5c3dc5079914a1f9283bc8790f4b214c3d250758f46205644a8814a0e71a941555071831a01342ce81aaa0df21dc3eac8950fa9219e3c988670aa541b6311906b8fca229443a463b8a4213342a446398c72155c31d41b5831201540da50698f4e419e45c87c696d716543b44b4d8d4a0b2c37b4b07960e2d346ae84331abd2d36225843f1ab12c1e2288445087235aa1eec05107b92b7e37f871b15b70d5c44d889d1011151629885450f0a140c21045f58bea2b6c5a785bf1699208e445882295bb2bf458485bd160d17d62fa8adf0b7a2b722fac5c10b862daa2f9c5f50aaa17ca832c53108de133425e4e238396070c70f4e038a62135c2a54dfb9bf6380c1588e229bf70ad41598dfaa0c714cc81f506181120864052505f878a0ed425e474b8e961d242b9505da05e05e482dc14b00450f762d081b687af0f7425583d68c1f0dac242859907151836307860d0a11416642b9057915a210282ac51908fa414e0ab9051908622743df504f8a26055c29d904d8f7a412e4568856a093331430e8cc8a08f0f841fe483b87d210a23cec79d107541160c08a0a893f129424f8778a0871d041048319061141062988455207f0e64213503d873214c422a8422a0771d1c3c450398e821dc281bc267061140d629781450e720594819c77920631f3442f88c0860b050c1794303860a141c18146218bfa1882817c11f029205e2816c58d0bd540ae141844b01420382814c62b0c6615ca813c14d02e5409625b84ad204701dc1ec50218a521304286853ca03f143c22483fca03b021c0458508a03703c41545019830a066280bc043014d) (ReplayFast.packedGroup 6 0x490e9398bea981b2dd45e88bcf24ea050c93985310a46151c603842b08b22ba4297832d248614bc60691c38e72470a606cc0d04fa02ec923527597de2fc493585c309960cc413e8adea4e7305c60c85c309961bfc39c832f24e31c6c44b926f917214b445b8778a4db14c4872526b97d6301c57352678a52499c29a873b24d62fec903d19310ba217c406920706a549ae29484c724d21bf45ee91930b86498287dc5350cb643ea934c535227d499e9338bfb17fa2f8c2649264a4cf14a42639263241349949048c1ea4cb144c294832f226a14f23fac8950fe9498e263852917de2fc48c985c30dfe4986870871aa4bf1cec92ec5350e0e44fa92dc2e50645496603284bca4af144c39c925582860ccc89cd13924a7125c24a9032a4a30284735524d915a1ef48dd524780da491a925c5b90e3148d62e1806d06e60ec28c7c4d3231d489e04a8400a1f70d243c4503f8a6e13dc1a48172903b20d440e4e2f8a6e032481f447d88d211f2603c5370a4613640be854a890f121c1bf863697a32f3c9138c071c5e2f445ba8741249614c4291827d09b2151c87d827d069e10ac3a0880b11161eb491a8c0597fa301403680e4a4970cac8fd8be097a3489c29884d90a46151c5e78c0716ea0cc413e8bd121f711549254bd196ea2f3c9138e2f0a6243ec603924d052e09f40998bd1249f01b471c524d8662136429185310a8e116413e924b827a14bc8a588b90f8e059405d8bd4a38314bc8e052458a5e0d5c4028809117222743e3889b02c6129438d523fa1ce201a90dc27f243538be7178bdca45b18148d54e2fa44e148c916829716ea2f3c13e8e2f0e82131417683170eda1dbc37686eb0c6e303c2af85ed247d48b6603813d179e38bc925922d180e04f45e78e2f2496132c922524b892e14bc5ba833102c61f1c45c880523b309f41ab4e2fa44e136429885230a8e38bc8ec829716ea2f3c13e874124960bb418b876d0ede1bac31b8605068a40ea925c0ab180a3a025fccb7504fa17cc91f8bf90b8601b40998e36a47f16fc7e251d98856301c5e792270a4614bc5ba91a508b247645fd8c0b180609f405d838f07c248fc21c51d9a44e148c8d28c07179e2dd48ec924984fa01b45ea80bb248f0ebc07187ab904222743d55245a44e148c8d291d9a4522ff2717cc07179e489c5ba833123b209f414b80ab248a38bc6015245815609f456f8e810b7e028460051d98662148c2988547027a14bc8d2845923b2490e6058c03248309f405d816520d210e28ecc3310a5e09f456f83570b8620145fa88b923b1458e13e80bb22c60d3a91fc40b247b20d43d3523b8d06226c44e8886a47313448be50f98a3243e291bc373075548d61a291faa46704040ac5231820243e23cac00510a61e52917c1831e6548b660f92298e8248a28c7c6ed231d122e2378525091548ae1988352a44f301c0af8183244d48a61a2920ca40f0cac9035227815648947374c0581423012912c0a117a5488e42b88ad0f7a056a910c32b2419481687387a8a407226c44e91fc980f301c8b78ae495df14749014aed8e361914902889e908f217c4234ae995e62ba42988b7509b2151c13e8aef052e2bb490fc0ab1c5f02847404aef8856469422c8aeb15de2bb403683af0142209407287af90221eba710ce511c42071c7174835917220d290ec741062e1b843b6521b8b7e2b7a8b7c53102fa45ba603cc0715c94866395916921e5483629a9206980f48346038bd8a42f13ac2718158980f301c5e75215856a0562603c5130a522dd40a685370236137c1a18179019202f4061827d06b2203442f885d0a7e4084603846f0dbe1494243917d06d6012c08489210045301e21e8c06a2fb11bc8be5213887a144c29483e108721e9c3d688b9111620d442d840b092614ea908c469098a0404362851908fd10e6050843301c10ebe2e184cb00da0e3c21c83aea41f14a489a9192a41b2f3c5ec91f996ea14a428991f9241714a4904d19310ba217c40691f2a40f196c3c452058d0222264458888a40702840ae52018e12172c39551ff8bae18b434a51ef8a5247ba8fec80906b147ee29a87070f0d45f636f917ca3f309f41ac880d10be217429f84491805463e2378525231d47de8c991f590ba217c4068358a3e709f41ac51f1901e0d5a8f7d1a72325437e29790dea3db11bc8c751eba1b647a638b91cfa39e22aa8f3d11b100d479619990338a5a40ca8f1d1b90e2d449e2969126a3c31ab43b651df8e5e477635f91b2a3b71ab43b551d98f8e02ec0b243bb877612f28ebc6d70ae5475626490210d8a438a8c8c5290a221cbc8c851d38f76056a8e8c1010a321b1487c51cf915a226288ac6bf222947363e1885f1165472e39991c98d7e1d5a819d03302c5467629a919ca38f13d427b8306a38b11a435e847ea3871bfc1979126a383453c0b150dda1ba0d528dfc0cf06a946f607c8158a37702840ad50e98a5243a48c951b9a0ae22628dbc6c50e2d46d637f9108a36714a4264851121e91ffe45687fea36311a41b9847aa35f197c8d551ada25e225a8d5c70b0e1a15ca8d4c76d0ede18142c98636a34f44cc1ab448b89a6122a8d2c53108b613542a3480f9022203a8d1c8bf1073222c41c51a1a03e467e274815aa33b1cec3c3519b8dda14943b6519985060d628cbc0a11cdd465635f8716a327)) (q (ReplayFast.packedGroup 6 0x80a0ffc18903fd08060c48200840f0624103437986ce0de21bdc36706f50df61b3837c833706140cd440b8a56102a23fc46908fd11ee234847a890311a4240453f8a5214fa3bcc52d0ef10586297816082cf14bc0b3477b8a5a1dea3bbc52d0eed1dfe296877e882314ac208440f8a56103a204c52b08111036295840c832f06140cb484b90be212a3e1c85f0f851e4644a87908f6b22543da484d914e21323d9c8a70f651f4e45387d29063222c41847ad91161eb2417c89d113520a64568828905722b441747fb915a1fea401c8b910551ff645c87fc8f33200c3cc486390062202429c80310e5206e401881a87cb214c1f247a190a61e823dbc87f0f6d154e452855290a3229443e455390c6154a427c8690aa52136432855289db213c276484b90a213b2415c84b09d920a642684ec87cb20a41f24827904e0f923ccc82b07c900163cc80048f231e4400251e58e7205148f241b7830e06da0b1c52f02c514ee294853aa46b0b0c35280f30551487e08d81728efb14b43be50f78a6a43da904c4572491481e39d920ca1a714dc869515d8326457286ac53721a9439629a90e4a15316cc8544b4d8b362d32839c19320e541fe165907ea07714d481d483b8a6620ea0d7c18d035d06b60c681ac870b0dac1c246ab88e61aaa07bc47501ed06a60c681a8835706340d541a7831a069a0dfc18f037d1536298854c8a9714c42a545498a6215222a3c5310a8d123e237848e891311bc244448d88de12321f6c36f07d90e1e1b58386a3f3021c80b438986d60e22211c5330845153e298854e87470db41d142138322084a212c533084910862998420884f14cc21344298a6610a23c6c5350f191e1629a87848f1314d43c442ab83260aaa156c19305590aa60c982a8854b064c15242a783260a9a0bbc53702ed05c629b817082e714dc0b941758a6e05d23c3c5350f0d1e2e29a878aa3ef1cec8fd51698e1645a2057c191015d40be29b902ea35b046409c517d888a48d20bcc53702f1455629a832b22a94536223861d200d44fe26d85e30e55445e8d68716a223163437891038ac217b287bc70d21ed440637486d72275189e31391aaa1eb169c2f850278a660e6425e4e878ffe1f225f8c6c917e1307629884db08b6153a60bc2810d01305628f8c009827147c8ad4beb8d922faa607c8b31067217c4194bf188d2147c5f84c0d908e22ca604c38f208e0eb4888882e980304f40ac4bfb8b2217ba5fcc70717d92fde397851f0ead2fd629490f497e31d5c080911697db14d43a3910097d7147c9184be98236409a29ec5290a792ba62648ae897cb1ccc8d94be38a6205f486a4bd18dfe1cbc28f8af58d7e2ba2575c6ff0e5e147c26286bd15d31c5c44c88ab915a22ac3ab47bd91321c4a33ec72b0ed216e430b867c897f2bac5e787bd097e137c26c8bd916ea14a42898ae904fe47d429e4ae9a416306a3e3c18d22051ef63de873b0f8e47ec29a87070f0a09645e78b7517a2496c574827f1f752ba65758bda8f8f2f3c57a81430f7a47e429a8b7517c609fc5ec852321ca05f4574832d069e201445c87c72232125c5ee85bf24892f8e5e78af515d61ef48fc853516ea306c60a852321ca05f42a38ae904fa0a5c215832d17f20d3c22a880b1802302444580a101761eb40704af597a22f3c5758b7517da09fc14b921f17c92b9e29491f6916f03e48b247bd8f7a2bac5e78bd116ea2b9c5ec8c0704fa0a5c5f0832f116d2b9e5ba8bed17e22fac13f8c0715ce0a5c19888b786963efa42ec32d21be125c92247bd95d62f3c5e88b750f7a137c26984dd17c6217457a8c1e90bb14a439c832f24ca12542608779181e22dc13f914c8e7f1cfc39e85728f7b144c5e7853915d62f445ba8af5182e2fd46068c1d04fe0d64403880d115a217c3de885d22b6408407c8be897eb144c2948bed04fe0d64406885f10ba14fc2238be495eb14a4264919310ba217c40688a115ea30341ac827f18392bd65f68bf10b7e1bfc38d4aeb95d6137c57a4821913a208257acaeb24be2bd25f3c62d24cd2bd657a916315d62f3c5e88bd905ca0c8c5fb8be697d345f46094be7977e3cbc096917d1dd204045f44af596ea2f445e78bfb17ce3a1c60c85310a46151c603842b15ea0cb45fa4e8796ea2f445e78aeb17f62f9c197913f01560d2c912925b1d0d44fe5e78bd117f6301c5ec4be797e22fac935852d0a62148c2a3813d066211645f3924117c92fee5e68bf797f62fdc5f04bfb865e2f825fbc73917f52bae5e78bd116ea2bac25484ad17ee1cec89f4c05a47e0d3a5fbc4dd17ed2046430915b0f8b20443e24bf7897e13645fb852924122f8a5fbd24317ed2fd613e834f1016222c3d68c0497c7498c5f14aeb979e2f445758bf5240e458c5ec5207a40e2f72933c6270ae5481e294873b0a6a481a5facbf516e9492632e8e2e97eb2fd48b1c52323492fd65fa8c17982e2fbc60f8c0d8e720cbc5fdd265092a449a5fad20b17d6470c60c4aeb979e2f445ba926717f614d46068bf717c6148c2a38c07028611645758bf50a5e0cb48b14c0d97f614d45e78bd116ea30342918547180e1164574852f027a49245f78c0b18060cb4920524988564922910c73b2441491e39d9268981b2dd45e88bcf24ce2f625fec73b21f52fee5ba8bd1179e499c6068bfb17fa2f8c8e1c52d2385) (q (ReplayFast.packedGroup 6 0x106c23153ed8076029a9f5c42f27d30f8420653e784c208fa8cfd19f08014a9626292a4a3c704048f153e58c621dba9f1c4c523a14f861048302a7bf140c3c453dd8c8a1df29edc52326854f660a782a8a687467439d870b0eda4d0c3b7528382424a0a9ebccd30d9230c29eac37301424c9a9e9c6ff14d94f469e7854b095a12bc8b653cf89ee13d41a092c306821e1a9bec5b926f94f3619e8176a6fb185c9be51db8c620c7c8ed53cb8cb61a529cac31127294f26318876aa78b18749e253c7814214740ad53c58e661d629e1c4d508b6153a9e0c3730d7a400a9dfc3ed0a114a1e28a8373250d4ef635f8be4a77714448f453b9909622ca9dbd00b1fb60acc7bd47a38faa1e8a9dacb0708ca3f6a8f4c6bf23d1317635f86bd18b94ece3188246a76318c411f53af80960e2a9d6c4e30a794eae1e583b909794ea62d485a709794e9e4158400a6d716349b55397a72e3cb29d2c37308f94e8e60690daa22f1afc39791170ef14e8638b939fa1c214ea9cec6ff19954e6e1b99326a72f4e5c78e539988b215329cbc2b31df94e5619b939384120c229c8c4d50a954e3e61886bd186547a68f491caa71b050c28f815a9beb39646fa80d71d414e2e1cc845707b54e26229853ea70f13244534c018a2630029b1c51326c622029aed35d07a54e163c387890e16189c89d93838dd61daa9c0d06b04054dfe0a1815aa20f1cbc1999175220e1de29bec63d0d294dee9378854a6f3112405088a6a6ef1af438b537589b6178c1e953738a324d8c81053718d7a1d5a8c9c6ad2325206e18e8bbc800b028404b8379103600129b7c08f00454db64338826a6d7162c3b55369819210a29b3c7ed04054d963978bf0a6c7215c8738c00a6c3116432e869aa6bf13cc2a3535d80820e2a9adc36f0a114d6635e91b2a6af196c3c5535586764d4e32d903aa6a3143429d51a98e760d741b091a90f114d3e364913ca69b16e4340534b8b4a45aa9a4c4bb02f14d1e0a283330e7244e29a2c6ff0e2d17562ea85e10ae54d0e2c986f6a6830cfc3c3484f909e20641bc533f8e5e1bfc3a987130cd61dda96dc0bb25b6103299ec0bb01bd4cee05d8160a673187451b53378b56001c0df533590361f62999d16522c21da408693318b2a0e22456c373020222b205fc14b017e05c2997c6450e5e44bc96a877b01620cac0bb532d827a058a995c3a309794ca605d9294a50f11ec9438404a64f1454823928708f54c963998802a64720bc38d5321829602f40b8531f8f76419c41a92e5a5ca058298ec4390cde100298dc58d205a4c662b086f2a62f16641c250f9898a1af487c5315898a2faa989cc01209a14f2988d15f0a794c3e35186f2a61b1ebc45a530b81763a9a984c82f0e2d4c1e3a3878ca60b0e6421052a9a552215a93dd0e7223649ea981c4e708014c06417882122154bfe459915f0a7d189e3168626a5fb0f8440152fb895a12ec09c52f9808e0e1a97bc0bb02c94bd60bc92f3817a030c01147df8e820c5c3b845538aa61f7a978c5fb10054bbe39d92ed8e0e1e12975c6170ed13a4e0508e92a5d316741c552e79072216a972c4a308154b8e21790bca5c30dc41ec52df8c8a4b76207840d09464b6e2748160a5b30a047e152d78732118a96ad12f106a1cbc32287770942103a969c32b0c7a1e32968c6610cbe43aa967c6050c6d4b361b886ad22c14b2e25b8428a553028495452c9817622528f1d1e308fd4b1e0238388a58b196c3c652c3897605ca960c37101f2122295fc4cf0dc60dfc8b052bd816205e295dc401257320c43e051538e76454a95bc72f25571bfc95552b586924ace3a38786a56320e43e552af8e5e1dda956c4a50e2d4aae3228776a5531474873882b02ae4a9e27483fca54b484436291e2a547139c3bb52a189d61de2840c4cd21014a7e39786ff0eed4a760a68178a5370ec4420c84108f51e763ce88b2a5331ce445bc6ff0ef1183635688b6883b183420e83eca52f480439f876ca3231bfc8c85295871e102a426c5c7109a21ba949c041070d4a4626b854ea51f135c2a3528d8cba109282cd05908f54a2e289853d027a21548338160a51344c429e528790622112920c50d0d8a4902942c8570a7549d693a878ca507047c01152818dfe49fe3978778a4fb1414214527ba42e1d5a93cc61d0cfd49de1a491f6a4eb18f4207527390a6171a935c5990711499e8dc847a8df70e3c20746f58df6156437a5263871e496e1f0840aa49313a420552438afa4062920c53b20b211fa918c11f01ed464e30b876aa2ff1cec3c447958f2a213a8bec58f071145d628f913ca217442c3895147809a16740d7510fa1c21502885c4a10755440683388550a8143c639d8784a19f44043c250bd87c2102285cc3fb09ce1d62847c04b0711422e2c78384807b00f4020848880b7016c25e50818a42151a82ec6d321e1121e2378486a0ab062484742058b020812574c51115d1413e28c9230a08b144488750358a5245d2711c529228d22e629b905c915b11a482a48a78a52413a452c4c322f92276286910a9137064c8674895866640d2445c52922fd06662c48198910314a48c9487f830e42f243ec581217121ce0e48e228537062c14d43dd839a0f72434c189210121960c4908a90bf05f482241658a5e05920d8c187036115062948540853b062c14e42038312) (ReplayFast.packedGroup 6 0x467439d881b0eda15a42ad870d1136229c40d8fd0849f093c4904f038a4a0e2a127c191031a003400d881b1e96206c8ce870d23ee0a4c14a94531036229c1278191031a003400d8f0304f63d245ba8f4b814e08f27a4c18d031e064c0e881cb1e953c0e40d88a7032606347a48f031ec13d2640d8193114e2dd41448fae9e07093c0c78193038e3e2a127c1931f99069e40d919d0e1a1c2c39d878923ee093c1b282e71f1e46bc32d86652352148c71381a71c3211745838fe29c3312dc2568e189c4f16542cc876a834f206c12783652352148c39d87890cca196c8fb919d0e161c341738f8f096e12b40d38e1988c60f4a0d3c1a71c312ea622093fe834f1cec40d87890cb6093c1b291a90a46142c8fb919d1e060b9c7c681a70dfa0b9c16f81331c2e2de45d48e2714412ea65d78ba9221e2ec2713c4c523c52de65be85bd16f1386639d881b0f12093c8fb919d1e060b9c7c681a7172638647af81c71f0938660e881cb1e99385e70c81d10396075470b4e199c32074c0e38e269c333d2470c4f8fa6d644eca294f8d8e1a1c2c7b2876b0c0a40a4a2f4f658b360b5437b4f0b8016029a781c81b0e7614948cd94509c7b196422f869c849f0a241274e299c263c2c0e28f02851b0a340e981c71c510a367c781c51c79093e0d391af240e1cec8ce84ad10364dac45384b70f12093c14686eb0eda1dac2918f64851b206c903873b233a12b45b5936b114e12dc3c491f727b63e342cc859b05193e3639d919d095a2dac8fb881b27b64dac45384b70f121dac7b2c5970b2a0a36332828d08c62dd41e98b071f1a3f640e38f64849f093c40d919d0e160b7ca289413054d46be8ce873b235d069e39d87890cbe206c8ce870d0e161cec3c491ab034e40a43b5859b05124f9a0d3c73b0f12095439d919d095a206c9b588a70e1a1c2c25b878906ca0b9c13081bf000e004c02c865b0cca46a42919413055a519c0d382d50b2e1daaa33c2e716ea118c1ed8b071eca393c0e98fd8a8cb25244a591aaa8c71a14862546193d616f44e2545f8b2e05740d552258b2e06aa453c2df114d27764ee9225138e111c4e05225889a11044e949dd93d2271421b89dc914f1cec3c4865b05ce229a61dd2251469229e453881b1fbd229e61d881b114e51561788fa4a6871ebc4304c3b90360a649a191c70a461494a30945f28aa206c61d546190360a649a191c70a4614948fb8cc714d2518461e545fa3ee4674386881b28a63f9aa26c17b02e5229e40d93430a461494285919d0e1a1bf439d878923ee093c1b282e702f6196ca29945f114e51347f348a7994e299c66288a719795136a2685bf171a2e2451088a7171d51366638b1f14d204f4a268cbea8c333dc4538d02a8bf47dc6178c3116ee4984616424f8e76093c3c4545d98622ddc2df8c2ea8b30284072534390364674256873b0f1247dc9a19459032251441b58489049e206ca2dc12d06c9516614c881b0606467439d87890ede181425691f726862daca2384b1097614d4a2c9451003a0dbc284815302f60d9412d8176a8b3206c8fb9343233a12b439d87890ede18145b5815d1242063400d80a7051208f2a2bc5bd1fcd33d60c0926c8353166c0d44c3b987629ec6848d0119ea229e08088a6a8ab16fc5c15453a6d617b2a28c81b233a12b439d878923ee4d0c3b78b6b2459513628984c10202056487388570a76111c6544b6b8a4a1ba45b591609037513418f881b03022f62a07c143209d206e18f91f710362f72942d0e72509206e18f8a350992206c189831f0a2614f442b90e720ae4844a0781431799503e18f815901f2248c490940f17ad206e18f881a9deb0acc77a544f85e23c429cfd39f0e355136189831f289a2f327a4c1cd1e915136a26831f233a12b4936873b0f120c745ec84c9146a050c289892112462ef438586fd05ce2dd49308bdb227650fc8e88bd6a4c313242df92610a79513618f91f717b907ae0f581a6a89700640885449a2c20442a23c01f004246aaa22c04302210576006800f235505560aa84e502b9510e2d3870ea883132429e543f8a4a18b43748768a87b1034270853aa8771e243c5870d22d550e6287853aa86f02ac7375435808e50c2a19c0d31d5150c604280a6a343215c41590e70a264682a17c45f285b1a7420d8694a857063c0c681faa85301240268488a84f0cac31e903aa3171dbc82d876ca21f1324226910f2315509683c8200a74f4e9c42b54238a2214eaa10c6652075507e26685210a9550762738408a837164c379541981924efa8d4d207233a1cec8d4870b0e1a505e814876ea82b0a9c35486a70f0d504e27a84f706115046104823ea81f14948ce873b095a1e248b2865f0dd246aa987c73f261d503632d878b0f1212b438684f5091245942cc916a87d30fa401150cf8086011c244505b8e76189c86741758cae09d2090d3f502ee05d4090905aa81746ac3c55409a2d6501e3c391afa35e1e22a02c559054d43f63a390fca8071724a00c8530fb14ffe1b9850d208e4ff64159284a7f705340ba53f98ace1bda1aec35d1e5d4fde78e8ec505623bf2743ce8705e54fd60a4811f02e54fce364889ca7e34cd41bc5231829248c2871d0e30a79464e1048242914f130428c8449014214ec453885709d220ac82b8401232611fa002c09d0009478e36291e2a7df)))) (q (q (ReplayFast.packedGroup 6 0x164c37855318e761dbaa97c0b1041209daa96c20904e554ae06380228883132428786c5088154a6825913caa4f529c9ab55258d7a1afc61555238c5215ca71ece3d0d29548619f9356aa3f0ccc94c551d89e6115aa8dc29106c9532e19581a688af115ca655519885e34d296bc96b12de008a82cc3d925ae0f5a220c44106e6416429d55178b361bcaa8ac42508520e6423353f98aae4fe2243c4cf090d544e01e8138a39f473c38a55119112202aa35c32d19015136a35944d166d543e1a990df100e13ac88d91c8a78b146c9e2950da3ce0d52a85c4d508aa447256fc33129fe125c56f485d828a2172a84c3e101760584958840aa47748ec38d550784fe2dd2a82c33121be13ac8935503a6061d62a80c883110a44bc41587792607138c98154ff8dfe0cc41ab91c1100a13ac93754fd8d7e53ee30e8754a9f30cbca7bd0dd296953d6833912f02ca13ac45b54f3828a53c6196914ea9df1a0c419888ca9db173c2ed916aa9d71bfc6494c47a9d61afc35e8c46a9d731343628d42a9d30db423884bca9cf14d423785250e7640728d6c4d3021246b2933c4c524cd539614f94e0894f129c2598138a9c7155c2af85f0a9c3046407b54df823a019aa6ece4b1fea074c7b954db88f23fb2a6cc39d00cd5136196944ca9af0f6c1ea858f0715535602b803b00f1534e26e813900ee0bb2a68c27d171d46de26291b6a99f11a428a882891bf237c4708022a99b2344466802295db1bfc57648418996146c1b986bd10820eaa38ac715092a1c72a65c65d2609532637f851b0d7e4422933d2670e394c960a29324a98f030441d54c591ee23e401149119222244c01154c3823a01cc09c53fb86864fea8a9d26d095a454aa5dc32f2975530637f8331221152fe39d8787280e12b45b554bd8e160aa2a5dc6ff0a2a1af488454b989aa11542a454b7865e29b29d2c515274952762b2818f032215ac3338272a89b0cbc59153d18a364f12920c4c92481411636490449abf182ca4e4d599ab2357a1f2c36907c9209e1b488268f330da43cc5105827a44127ccc5351f3107ae08d944c815b02240564199807e07aa0c2c185033121f6019887c8673046c19c475b899a1d6a67ac4d919e905fe0bf93d0a51f148c94754b58e720cbc45b54b38e820c5c8cd54b1854245a2162c29905ee07f412182c5048152be26294a2a83b1914a0e877aa6e704049b954ad8e5e0cc489c514fa29e05921f4c427084a0e841f454ab91121a0aa54c181283d0ce60bd8338a94f1c34385916b22761e22852c46f21495296833852f0e6644640a2849d100510762848091083947ae37f91ea9ebb11242028f5d26a1528e5f584eb17e151861f091a89f3311c41b684df0e0e12f27bec33f034d3d4e370876a9ea3133429091609c5b1af48084e219c5a38840e681d31ea539461b5856d0ab6134c2449161021e1bca71bc5070edd38b67288f99038a3df270bd46113d121ce70b8e3710e63d440e78e2ca74f0ccc97bc779204712940b145e789ba0dac1b685e72045273e19992f6938710ac9ba8435886a10bc22089c2886b273c21a89c09f0f143c21783e1274e4d427aec83110b538de70b8e371eba07147c3537586d60db49ba54a18a1a488c9a8548783da521aa4fc4d10911527610d8636a937046c25e49a993460dcc4d4549993b627341b989e6a92f3f3431a86070f0949e622592788eb7148424447558eaa138c3ad549589b24392a49c01101515246023948f8b2a0e2aa46c6570ca615caa45c19303220c2aa44c6150ae50f760c383dc9b430d342988537030636fa6cfcd9f1b41084e0c882130ad2008a912c0452449521e2c88045035552168fa9020a9071804100548183a22dd25d4c4cb175151ce0f394729b8f0cbc5944da58abe18da27dc4fb09f24e4a6cfcd9f1b4a073c6e34d9f83a2367a6e8c5b1037d37061e780789b4337046d081d31ba151fe2d581bea8fb06fc13a547b962251e6649833318dd51de3f9829c8f1f16043c754758ee60a72a39c5ab00b206faa38c5fd0405367e0ea8d9ea8df17e4311546d898e346aa34c53728d251ae198832f161d51a629a853719020cb459141b3850a1fc43c981b28feb1a7c3fa829ca4ab147c3999254a8cf0144a0154638102080a85bc6010405065e85b8196a8bf19cca28c59f0b914ebe24293aea84b0154a0154238bfa50943e854038b4606da9ffc08501952eb621e845317594f9e29f854109c2124c205535189824d429edc5310a6e060a5cdcb9f173610bc5cc53b590a61f8a99ec4d90a954c060159018a0df41bc31152878b3e15f4a0191e3806240628d7c3c320f9440605d843d220205928d4c38f086a102a887c6a505513f6601d94309abf357c6ae84351ad53566223843b089a35626afc42f0882357a7e6c6050c693ebe26885250dbe45827c7c43326793e3626192869f17162c2c9872a9f0b131ca114f4b898e15027a4c4cb0b7a4c0270cc43b0c8a229c3bb8495094214ec9738408914f22fc460883922be1024249853a9137144c89a853c903701042c783c9071102b610f80450159093e47485bd11b5069e8ce870b23ee206c44d876b049e069c2ad873b0ede149416f86f691370b9c44d824f034e156c2b492070c6e467427b852306d60084453870d0e161cec3c491f728c6199482182ad1c324ed244dc24f034e) (ReplayFast.packedGroup 6 0x3834762829b01d600a4afdc7b90fed273e0a289cea37f04f428f815b237e0592afcc5170d7a5302a78c283017653c2afac32d2be557a680e83ecabbf0c549f055dda19e029aadac3fb2b161d4a027c381007a433ca14804e8a8b151432c845909e613d421084b70f0956ae30e851f0142112c0ad95038f821f1441888b52a053a1e7439118ab1f0f8495c83fca3771324af1471dabd2563c8dd83310e3a577c1988f3323861bfc6868ac7027a0d4c79795b5224e201c17d84e321ce485479151bba376335c38ec6bf23760d34ac7871d1e5e56ac19283292bea1324af191b310ae21644308731223620bc40787550e2a0d642bb86790c4621d483c82012bb957de1458f1aabeb560ca8751178662445aa01c79328052b6e56d87149757145c89e4ba7974e35742e18baa974f16fc2de8ba6abe71ccca868756abe30a0c8a7c0bb229d57be89a95e2a613216437e9308abdb07bc43d55eb901e46628ddd1bb2bd31c7461355dfa41e29aa8ddd1bb2bbd579e39691b2a3771c74ac786bf2b5646eaaf2c4e709c24722af1c5110a79578628893a0a37731cc65284c90a2246ea9d0c4c92741563eac795df8e3a32aaae8c80f1091543e35f8353101220bc956950f09ca437a956c4972559563e35f8711283e57428fed58f21bd1b0e361828323f9573636188088ee70a743b98202a64712949915049869a4122926c32d18fd42fe24490bf22c91c761a6871d20930c94797471d8e3a4124521471da0921c7428d95cd027a507c9268c2ca173146c85c557ba39a056a824d0490e3a146c35f94c12af646cc275924d14d957761048f10a49b132429e924d10ad55ee38e957b20925734a0f9582abb73c6c70a81cf1e09412638e86bf0a36412426491bb8a7a216441795b70e2d41263a3871d0d7e146cabd832b2bb6299409e8bed0dfa412432d91bb0f761efc8739067105e201c38b8359092e09ec5ec952faa5e0582824c96312ce4124a038f470b263d0aaedd41f2b994c7e05d83e1263e056a970c38d25c156661048240aaf71afcabd83532b1f202424b95988e3b1c7428784c90a7a215c8738a6b027a46ea38ed5cd283e3322361c5bd099620bc38e84a123191ace35f8f2c81fb09fc1ac409b8a3a04f437f83312b6a563c1a991270d661b0c08a8117100a201c4048737225e439c417877d02b2056c38d859f01fa026a422c4431089026e04d8794ab9f131436295ceabb329543628f46a577028495d93c6abaf0dc41eb55cdab9a30acaeb87110dea1afc7a355d7ab9a3302aeac61d15855736ae686bd0e22574637a8f46ab9b1c44ae695d0aba70824a0955d19866131453595cf827a413aae6c6c5271d572e1968352ab931bfc93055c7885e496aae2ccc1195e126463b55c3865a3082ae0c3732b7d567e198959e908b14541b985bd1089564e1f09592ab7f131428a847aab7b228cad7c80f06a5554e08e95529d633a0471c80cd1d61567e37f94ff092e567a62ed5af18ba318a885c0bb07c2442a5dac27d176956ee05d8cb08153087c05455b984fe16fc42e55118b2a0e12422c4cb10890d46a888350ab6f1bf45f655b586621bfca828353092e4c2440455b3869656c67eb8eef05623dcaad7c2af18ba1b146c255ad8dd61b642b955ab828a0cb4ad5849721bd56ae196814506a6437cacc8808a6bb116484052cd8732115426a935d07a616649668770ab5321cc5ba5237888648daad3c4d508aa151aad2c0d72b39489e11f823d0c2e489a885c1672562564a422c47b108a415c41188992215568e41795a18b7e1c52acfcadb0e2d479e196913d23ce0d4a309c61307d956762199046ab370cc4940449981760f8428d852f028a0cb4399816509321f2424e8828ab3320bc956559783fa0bd2acac63d260d22164429278ab2710cc2054403ab16100a994c44507c24ca29a9c34526a542ee26690baab2313541cc845507a942be1b690aeab1f1bfca82535d88aa0e6426a935d2a154b362ca858b07a51c7641788210e3a4b341d5558d8f5a038aa84c28f08b2197434b5069a0d203829ccc287179d151632c8459273215142a344998a5e0f8405d84332a12058424c88290f91562e1b886ad1ea15626397873319d117ae2c585eaab0f196c13a558587c2533aac1c331199556061968c78aaff1bac36c9140aafb1ba48b2557b8a36543aabcc73b27c913b641c84ecaaef0f8441a8803093242f2abac55d0ade1bcaab9c0452a694c662aa9318aae343440df556f8ab6158c2f655478aaa551aab6c5630ada1c3ca74556b8ab6158c2f55569a75217aaab3c5bf1e814ba602692e8aacb389c1c255638dfe1ce41999270aac30b4caafc04903590be60c4818b05f155762998666aab71a8437985550e1d5566353870e80cf031c0335557899a42ec935875aaaab0f0c01e8388aaa70e748524405831a064411e43ff87fe1384202555198f20ccc665554f850216fc34154aba95622c2aa6c6690b7e2de28bec3c122f9552e07882c10551471626291c4882b105428455498b2e06b2305c60b0c69551e2af8634a8673854a198f1aaa8b02ec2055543aa7a506aaa0c22d0c7154fe2cc80470715545e3529516aa7b15642b38634a64b14bc9924d61898a132c6b0553b885e50e2054c0890151438e35f90e2aa73083c18455378c2e090aa9ac59b0359445e37f9116aa67)) (q (ReplayFast.packedGroup 6 0x22b626188ac981310b4604420583120812965c7072a410eb6965878a80d701ac1d655298a2254a4af156858a2259729d3c145225e419c39c93a6ad070d148fb55458662330a958c0bb087a59dc2a084e509c2124c0b292b12a895a0624b94e4acff139429f54e581765394206567d8cca4eb296dc0bb087a59dc29f832b10aa1e3483388350c7a4b6ab3dc43d249159e60b2816709d6127ab3bc43d0a7e492442a5675a49220129d6c345260d22ae4558806a4df49bc402477da0ce44bc3bd877d09d6408a81ac331100a203481a912f22be4eb424f54c7873e531ab39c06d0b82394ab38c8550a7d59be2c986f8acdb1cbc3ac566b88ea11cc154541d8efa1284a0e5249906a419c05d816702ca128c924471d89921c72b34c3df08ae321ab33c5ad0e1d599628891caa6b711c49ad566388a61502b30c43d1a31597e28890daacbb412c3ac4817aa4a33043628c328f6f1edc40b447b8a1a11eab2dc28317b55966229843d196506e60dc94deacab09f45ba52df81764b7aa95c3e30f290306060952aa5b7595421e92daacaf02ec96e56558946103a435c6af10d5594e1a29406aca310f4287853b10aa419c41a964ca31315cc3a59188ac9f139429d564d87c24b9605d92e4a87b1f2c833883910aa50f28dccb950b7e333a7cbc6c5242246e438a4f7786322f3a726ce4d1eee07147cb5637ac6e22eab25c6c51089461e259811d230d59269d485eca62703e49895519888e5462b23c153277d59168b4913a820f04640838138ac871914542564186422f3ab1fc73b287e529ab1ec6ad268958ee8b2848f099e41f2a53d4a70f0d58e61cb8794a5a71bf496956378ffe0bd2b1acf0503863c32b0ed1272c3a0d4a9f0c049022140b687b85eb205a1da2841c31927c1113622685408e3b225c38e88a08363420c0d852e3891249ac8b24f4b871e3d2c42a883525c54c8e9918352ac674c444065323a1be4c8c40452718dfe49c2b18c32d066229fab17c32d14b158b64038358ac57385478281c51e192176083885cac53573c6165627866229b2b10c4c92c41589626e810d009d588e8de9164ac432014406871da25e457c38e561f8dfe4752b0ec80721ce485aa35c33128d5586e13f85bf15bd58667118352ac2f04f486f56158dda42eab09c6ad217558460e49466ac1f419c88c560d8b7e09fc340560b8326064418156099c4e0e2ab03c6652609580e27a8786ac03568444c911b29f957f61c7842d075957ee13b95b780be06faac0c5950b264582a72c83d0f9e0582a68c3770f2952060ce8209062a08fa91fd1cd0eb147f6356848ca3cf22cc8af91baa38b1af45f251bf8d7a211287cc0a120d30d5491f815a9df7033c0ad47b9957e2a6c1b98aa88e3b4eb445b40e981d21ee438e8775069a057c1988f330696580c5ef485d829e53923dcc71d05c641a477d87b901d221745ca85bf0b86333c9e18c9ca0d31c74171903d81d209f45ca4efb8f7203a466b8efb01d21c745ef960526793bee0748c7e9d0f13cc81e47b98f72228e0748cc88f731ee44408861101e03a438e82e323e62e523dcc0e914d51dce196889a8c7741a40b240e98c7603a4acd88c122be46ec532959b1186203c46087cd1176439c19891be8537145c35e913c81d318ec14d8ccb053618ec38e8773027a03a407c810f21f232ea074c71d055e18ec14d877301d21ee465d95b705c61af426287171146203c3fbd4d106b11ee638e82af0c760a6c3b980e912ce258c26987b90e3a1bbc3fb4c15a3fa0d4a3fbcbed068a46ac16182d104220c0a3dcd1652c0a2f62074d58118f204f43999601182a03a428f815b005e3a1c8f387f70d7a1ee23b9c29b0c76299214dc71d055e1dcc14d8c811e5e0c545f0429b8a22471409e84c92bc6215c873815b26c657f438e82af0ee621844078859105e0d6414d8bed0dfa1c5c17186bd04fa2e3214dc02f01f2132438e82af08ee0a6c2698bed0dfa1c5c38d82e30d5a4594246960520e2520477d82bd1df90a6e14d955581d657ea8e2c71d0992578c42b90570a22555407c810f238a298aaaad5552bfa1324af18859105e2fb437e87170d7a298aaaad5fd0992578c430880f10b220bcaaa5605868a5432aaac71d09a60d4c1958bed0dfa1c5c3569554abfb1c74157877314b2144409e84c92bc6215c873815b014231caae9c55b004555568b28a352a1b0c54ae947738992578c42b911b10aa1ff48338511028a1dca743c13d0e66580460a80e90a3e572c8f388050d5e1ff414e82f281d303a40758e86a7ab15f40cd5377898a4dda31dd3d52c0a18ec52c86bd0a2e479a31dd3d50c761c749ea950d028a0cb453184d90a42043c3ad91650b32555409c95c58226437aa86d60527aa296231dc63b14c54f56b0284d92a1a571426286bd2bfa4f0c2a7842b08b24f52afec51f23cd4f566398c7127aa31d2ae2d60509b2153ca86871d08b257f4ae28ca2ac031f1445a87bb0ffa419c28f813d0ee70cb4399913d294a446417a816505e61d6435785fb022a02043b9550d8a3e04f4b0086bd2a1a1af428f91e718f55436ad58c73065a44f4141950cac0304f438e96010c7657f628f84d9055e1484087875b22ca166435686db2aaa46b415682d123ce57f2b02c71d2c0630ee0558c3b1cdd580e18a8f2eac03328cad58cbcabff0d14aef55fd9e3a) (q (ReplayFast.packedGroup 6 0x145c35e91b4adf71cbc86e88b6adf3507cb7bc12d21755bd6b35901b0d521422b79d2f304c64fd260bc5bf182d5bc621f8aecaddf03e485d5177862e45dab76c087014d5b8e1968c7c96cb2d94b714b03832606441864afd95fa0dcc58156eb88e60aaa1fdc3fb0cd60eaab74c11b02e135b63648d6cadcf2d9458456e3adc62c2a5b2d6e716de1b245b256e78d7e1b145b34e659cca033470556e5865a31ea83ad07501455b8e35e8b0280b7047402d55e9abd21422623cc471aa635043648c4aadc3063c0c88274a30f04648c351b78dfe46da20ac16f08295b7e198813d0e5e449cb6ec4a521bd052e0a581708f8f07b43e356db8676069aa9cc07300ea008c84f9538a53711141b9929aa70718b49c1560f827a2fac91984972c1e1eea919c51924655b6621f9688adaf05f485556d58d125b327fec1e528fd3de609a81290979066611481989eeb3ff47bc85811ee93ff62c485831ff9467e28f80a12cda22cc3e18833233d42f641a912f217a12843bb551b867a546ab69c73306095b3e0a696ce911b18c4446519189924642b19d63306a94c4624a9310a45b1ab45fb519da2a2148c3a0876f0b264674916903aaaf30c84abc56d182fa40fe08d903f26795b3e1a19042ad9b43cc3a192ecad97095c137869aa5435a7442a528989924a24a5a5035900a40d4711912f092a4a82929d253274e2152b64c74106321dbab63d15f110150e601e92e2a84b10bca1c950b10a9213e1b3884e8f270a143f887932849426e84d887ea9131c1c3c5447188e211cc27e84ff29111b3e2c286cea8c717f4a3156c587e20e9c1bc56c3a0f22192855c4d90a9d22462f9858d246a0b0c35285ed2752133c37b46cf88f242ac44886ce895f12bc03156c18abe17ba3f9c7f305395ade2fe8206a18b16ac031c065037e018c25e4fcf866e577a7b5c68f21893d861e496b69dbf004400480789d9b3b7c7668f6b056a3d8276fcfcf1dbe0acc7734fcf856e0ac47e740d181a239923dbc0370f6d5afe336946ead7b1a8435382dc820b03ac08256bb8e520f2c2f9429d8d3e0a723f1c7e30fda000e0db800304055ae62838178ad6f163c2f856b589aa151ab59c341034d5ac60a48170ad5f060499e544f906a419c09e964c8f2f3ccca278f228d9b03ac23c869f020a1e5c36647b7820a1edc1be4f89838a073c7c456ad9d960ac479156aba0b2119ab54cf6d1dd20ac47e856019c8a0ea47f042cd859a406a38fc58d0e3e1bcaaf0d1ab07cf0f9c21450138ce619e480954a7854a45740798138a73f03bc0a95343aa8e43128b6c6452d392a86286850f0a262a82876c6c9281d31a6264939e98c7439c42b853e970342440d6859107b12dfe35f960095d31afcaf0494189c203869a180e0927f43b485d49178dfe30d233ac17b023605fc1a081a702e6141cae98b7f22da1bf4521867518c6144c1738b81241a4984634467582fe30b4521851f22da1bf4ae98b7f294e19d44a082e724c2245a33ac73322da1bf4ae98b7f02f6046c1a0817309ee069c57486bd0cea394449f4675aba62dfc521916d05ce0d04a53851f02f6046c0b9813b21a64fd426486fd0a7a215c42c90e7105e056438d80f90cea4beca6180750045529e521873322da1bf425695d316fe05ec08d834102e6141c27b81a702fe02c43c48659126624bc61494a715d21ab440b91610b2a0dfc2c78e3d184e09ec909516d82f6046c8b655d382f6046c383916c96ff046c0bd834102e6141c9068c672ba60a041738b7eaba72f241448f1a9feb0634ae981ac9f2b3efc7ca81cb0392070c7fa8e4b1ee6553601f8c518b2206b25bcc47508de044233ad54d16f2170c62846718cea3f143388fc28ceb19d43399004ad4f046c0bd93ccaa27134c0869512aabf1a9415352858a360284942938ca3af1494a1f91d70ed10b6e16d955ead4b10f4b4356a3a422040442487c502a94d2620e9348a06f05343a3903722cd47b626991ec809f133c0274dd7acd6375ab50d69f226252d2937c72f066204f48e08355094a49bab4fc4c90a815a7641a912f2545584e28f90e72236304cb09913cad371eec4548c1322ea584e07c9612a09740848259174ad031964977567f8df2527c379567b85aa54d2b27c1d123c54b96868932aa2a31cec8a84f538516523434a488d86423d4a441c83520ce4b92270c50f089214fa204c883111a20d48af853f0a8213842498408aa1714ac28792fca47b48f421c54e58a4a1cec3b4543d8bd201dca8552a3881e103425092a2a34710f4b4488552cfe5a020b3c16702ca128c25284e909d610448d1877ea63b10f4b3d943d10aa593a0b0c3e1086602ec28e80a1027a0584a7287c90f9620ac3d6931cad33046c0be8176ad2f002c00382a90ac206fab4ac0270aee0fe41d48378ad2704f48e05691850647d49c4568f892a44229ddc4c927755a36289853cad1705141968164acf30cc4b3c53678bba17448b55253828a1ce492985408f331e649b35679a25e419cb3c564f82ce059424b964ead1320d48339656a87b1f2ca1e88390926103ab40c53f0a821384b4056878a2214fa96ec0bb20ce20d4924832b0f1618f496e5521a356491a958d24910aa4ac2a26d46b2899483619f920c88f7130423d4d61899235829d2c4c32749530e26e94c2a667149499954ad8a2252b294dc4c32535) (ReplayFast.packedGroup 6 0x20c445a87590eaa139c2014c7b8a4648721d6d3df075930be050944f0f4e3e3a58ec13d278d299e058931492db0044053496b8a3a0284ace46fb8e0e4ad205bc143278d026e292850880d7299c0358cd10df602dc617809b199e147c64d8cc512da31ec0a1832f224225ac29f885510ae1ff487392152da525b6533806b19a21bec04d8ccf193633146538b1d016e30bc1a6811b0a3e25b41778cbd253a02c40648cb32cb25a9442a88572d3a446c324966d21b615fc35b84631fca0ca410490551f5132f6533806b19a21bec04d8ccf1936331465383431639329e09e94ac9937326c65e941f0136333c37d806b19a2299c0be96df1639326e0358cd10136333c39786fb14ce147c05b8c2f17e21b2424a910522122c74195832f17c631ea5edd1cd17ed026e64d86fb00d633445ed8cc5223e026c6668b1d23864aa25edcbdb09c2329a5edd64d197a299c2898c9b10ae439c5ed923901f230048ad8b1d255345c463d4bdb99361bec0358cd1199a470c7978c7b06322f6a64dc6fb00d6334464d92a9199a470cb848c7aa553326c0be8cc52c9a32f45338faf24720dc407c8ca709c21124954564d94ce02dc61790210202215c873970d02a9326e37d834d163a026c0c149698dbe5be204dc6fb00d63344198912509b2299c09e86fb00d6334419880b7185e25b44b490670efa4e9c0b181650c7a31ec24b80b101761d046599041194e326c04d80a1115a333465e86df2665581e19895e1a06a0d4a97cd06726592e463dd90e7225e215c3bc84950a7902de37d8b9118f601ac668832f25f23314b038ccf2bc24a0489780b6ac0f581c37d8a67172231ec0358cd102864be4662918f223e32f46668519296a5c4445d5607972231ec97c8cc50df60d340358cd102fa2c741a5964d199e581caf0564d8df6299c03596df19a1581e19794f71fbe0c84b2d4b918df6581c13e82e31721581e37d806b19a2299cb038b1d066204f49378ccf231e329c0508cbd14ce14648345607a5f245bc66252f98df60b9497c55e185ca3332a52c11b262b0d0c94e52f9999a0b8c98a827d1721444e09e833102b61eec833912f265a129493f4f35874a0dcc2228e6b25f23cd237dd5e1199a1bec64d84cb294a3232425c4332c991bee6468bab198a0604653806b19a233d466795e1199a1cbc533851f09b21bec29694a90a9e32f422a84690d7a32cc1f0884b222557861748c8ca94b2eac6628a6719ea333c0358cd105be2f44617539baaf6436a8f3c4cb0d7a4e6a5d5cc8d1756439c53385130df65c3a8cec6e723d92eae533851310ae14fc4b5c449194d1bee533813d02862c7419c8c7a8c070c0c184814f221d01ae035811b0c0632340bd833906825acc0bf95d302e631ec6678cc5199a13dc8f38baa8c0701ac08d8a670c0633148ce8c7b029a0d1c95a817920761c1c058863d199a220442a883512d6326c22780c90df632ca98acae714cd25ae5338603198a01ac8ce8c7b256a1c1c6668ae700d6046c8ce8c7b068e05340bc903b04da1d1c4b5896f04f609f4b2d9653172206842f0807703f546765338603198a144c0a1919d2e26299c3018cc511020bac666519d972209f453381430c06331428983592e22201a070c0e10a7d456605880cf22b205e25d5ca670a3e45d48e586ad0d7a5c646174603ada201aa1bbc73308d21af442588b3175501aeb828cc509b201ac215854709e6329c21984451966581c64d406b94ce4c54646919d163a5b94b828cc509b204f40358ca70a3a02840ad931f0f7632cc833866502ca02c49af8424816f299c454969b22ea1af465e406b94ce5c345339315191a467463d8b1d2dca5c1466284d9027a2f6c0358ccf016e32cc92487bb02b6147465340b78a461cec533813d12d625bc332845525de43c46538c9b199a12dc386870b0a3a40a40ad87690f761efc3569067108657040b28cbd01622dacaf0406b94ce04f44b689690a3e1ccc9c687bb0f7e419c3fe9249294a20840b2911905ea32cc0418603016e125c2518115040611543f48ca719361e441bb806aa33b299c58e9705198a13644b5896f0e8e5c6c6678bed2ca60d143838b6b233a333465e83172b9e30bab8dd71b16394c7e09e80a108664c7ab8dc7472e3632cc1a29714ae375c6c2198ca6ae37299c28f8747027a0d143c4863d2d121eecb875315ae0a33145338b1d027a33d40c08ccf29524cf48558cbd09ea329c16f8c2f2e3631ec87f931519995c6e2158a6701424e343dd944f067e32ccb8ac6650f115c1658e97152e0a0cfc0d38ccf05d2333416f8c2f277a31ec983863d0cca468c6595719a3da32f2968d2d125dd5c5e23c8756ae0b32345339715163a144c09e961914ce144c19596e5260e1d1cb825715963a1c1c66684c914ce144c09e968d2e27215cb88d0e72e1f056cb86c0a1194d5c2e30a95acae135b3c5ed57078d5a597ab82d2db0cca32ca992c3e1264a20fab81c58f0e55580e26d902685b7166c16d830328260b2c35290912cfd4ed62c896489e9f166c16d487f8e0e580c7014551829a1d1c1a383088007168c3008002836b1f6c83c81b50aa221fa0fbc1f70bdd39369da8f4f039a39329dac19503a639320dbc1b7276a171a91ec3e1247a102ab80c6312d915bfe1a391f68973162c31a4429869203243c685030a0e10a425c8178adfb))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c1f0837307f63d2a21ac49d12ed093e44d843700d612744ac824f13d627244fc843b1f0a215c88d93d113a9093e1278143093a55ac4ac845d13ba377c8028e170b7a272c4e087332a15093e24e956b11ce093c21a845d200910de24e889b2ad610dc03582ef0ada156c05c97470de21f344bb47cb8e6614ac1f087ca8f9b25442de87cd1c5a257a3e6c2ef017225fa21bc49d1136253c4ac843713e627dca5a88c10f9a52644e78908886f127421b8976a93314c4a68490fa5ca53c448a4437929e226c24e956b12b2243c4e684370b7a118480253c1823655b2487c32f050653da44dc94f093a256444d8951121e5d3a1bbc51507c20dda6d8c8ed11d60dac2b6855b11c21bc49e0490f921e003c00e80a712aa5264ba3851d07c2050c29580a1278e1eec3e08db1106227941b9896aa93314c41779756921f243ca4c91c313b5526628e8143278e4c7c3dd87c1225e20c4a5a896b122a5264266974702fa49b2487c00f003a050c4ea89fd0a3a4c7c39c890f02fa36aaa12c74f2e5136c63998db11005226e4a8894f093a25644b384c712aa5d3c0a19425130625dc1b5889b0656481c4bf873317ca47748e286ad126650744af489b898e226aa12d53b10aa44bc39c832f0ef2126ca12575d81763afabacc4d30a4a1222a68c11b0f7b1364ab643758eae446c3de40b98a6a148c39d8c072e0902d605a80b906ea5342babc73b0a462ff4b8255c592b215a42b186690c8a199c2319008a98b0dac0078021003a005c4828faf12214dee12c8786a5cb05140a188c4a4a7141c3b4449d893a0ba44a74eb781764b924e1c33d03d5127624e89c30a62494cbaf832d069a0bbc4ac801d002e25fc291970501961cec75b449da4a65d7c4ac8145065a003c010801d002e533428f849d2b8a3e6224ec733028a14ac4c1849d07c225524e1c9c312cd494e4e1895912ce003c010801d002e5334bad817d223e44e40a1800f003a25546d5c52b07c214749e380a1014e1eec6d58802a2731ce439989fea2331f04418896a93874dec0078021003a005ca62937b2272270c4c18f9902264464833885520425d74289975493870cb44ac937b2272494c9a3843b13861434bac51398e661444bab975f065a051489c8982aebf003c010801d002e5312babcf990226003c010801d002e5314196814521bd4deebad937aaa1710bca8588552d0d4dee4ac937b0e6614dc26f811b29d25a9442a912f2ead4dee9bd897eaebb256421e853ea6f7137c29b811b29d21bf41b58faf1306257c39c832f26f64082badc11b1f315d661b589e11f5e27d224fc45b26e91276197849f093a20a275bc0bb06963adababc6fd13060cbc3bc575586d6003c010801d002e237c7d788ecaea7119472757518e0e455aba7c00f0042007400b94ccae9b1d04ba4574b89a61222ba4c537029a4d6aba3c5211ca15076269941ca1d303e40a1851321d155360f9954cae8b130c5f54b1da1ce2c72ba1c4ff09f212f271bc4f71c6d4af60ad80df02764af23d3c0bb0f4e10e2688c32d1a2106a611481a8ae8314948b055238c5e548ab9fc5230a8d5cf643187ecae77135c395573983de59eab9bc7bb278d5cd629583e110064ee2051c03301455cce1699017047937960678de4903b0e3c1b983e12bfa20742055441a2be5a1a898c739116e44c4a204e279c4e0dac7d75731a1ce4e32b97d5e3092a49fa713c4d11c4d5016a0281acae5b10ec3228cd0ae5716f4938572997a6301c5ef4bd397be33d45728bdf09b2148c51a972900d6151c5e984590a3a4c7c5ea5729946a2f3c09e9199100e439c9e38bd2ae4f0d14a5f572589b249b2816c73b20595c8e058902aa3034f1c8c094b4ae431bfcb0e571f8e724372b8ec37112d55c6e16c84e0ae330284270904d02a95076087848c82cf10fc0b3523d8dce42ea733d12f106a191421f941c985f10cc61744a3864e399a0b0c0bb05060584251923c82cf0cc40b3571388621874397966d0c8a42f445453b9905a10023e5d3b927a1059e32287cb0176059a8cfc61d0896467a997d32f1151437686e877aae230cbc1aa51e78142479a972c0a11cb1005600a801b01965b8284bd09725c921fe0c0833f10fd436609e8c0121b2058a16cd04d278d0b3635282cc83530b640d4512ba25609dab87c085202d4d2e32886148ddb1bb4a7252978e0e52249a58786a0bb41743954c0986e630221c3c04b070d389e7d786df0a4a389c94b52c3868248348ab850725855c36098812509795c26269853702365a9ca89956d25e55c1600e802102a64d6ab72c13d17d54a6e036851525355a8628e931ea317149439d918aacb7116c840565985f60af4153564d8b1e4b1aa56c059026e55c29efc8510c9d4cd62699160836f168402a81b6a62b1d043b4530588f23cda954c5a1036d4a8e25b872aa5431cac38282a8a1631aa4155506b8b0641ac8585283821e42ea819c2870479230e198877c893b127424d90328f971f3c46187cb107202ec32292a2a43b135422a935f2609127e45d87c90e72127c88c52198b120dec8e6d3350309452e0c1811b2539448694184bc9f1f0cc49d3914a99a34a849a84ccf8e0e4862666c43d2d41331609e91c106aa12944028807225e439c90b8778997b149491c86df1f5e1da4025933099671c1c9594c9b981e1d62201c7c10f8a) (ReplayFast.packedGroup 6 0x10f41278903298a143c26088c50a76028443087af01bd093e1b58faf0e9e10f42269351086a215443096890f5e18f4071827b049e2492226d755185e274221acc2f087a4d4442a88612d121ebc31e80e304f6093c4634409887a4dd420480bb1d4e14e421a44098e9e0dac007801d120653144808373014e3a4c46243fb92b210f429c80b706d60db4231889b08121d3c22680bb120623ec48488ff298a5a0c14183fb26a22454480885b0c8a136c1e988892699113629c8463002e0074065888312b1102644d853908c6005c00e80cb12b210f405b85690ab618d4460844d0e0e1d1c2048ebd0bce24244e9850f25b5179e21e85e72562468c19595948bcf240c30e8912881310f405d89031212244c47f93ad050618f42049278889b156c2b486350a72118c00b801d0196256421e844d0bce453475f80bb121123062ad85690c6a262c4cb88fb132202ec30e8ebc913714e42318017003a032c4ac843d016e226cbae88fa913714e42318017003a032c4ac843d21fe220c05d89092b8a2452441c43d1d7d1f368a593fa87ef0ddc1fb86f1ad9e248a1fbc97707ee25fa2f3c9ff2b8a27d2226c9d32b8a276a1fbc74f0ab615a41fb86350a72118c4ac843d06d6003c00e8fff200e029c74b83f912a90fde4ac80b707ee144421e853f10aa20d42268954893b136c1ec444d92b210f42b180170236299ca3093e90c7a0d0c491895104120a2c2f381bf04e50fde288898b07ee215c873882b223623541b580a112d64f1c0aa84eb01f21d5c356847920f6263221ac2e903050fde21e836b2d4a4d444cb8faf13190dde05b894a81731d1cba48347029a15b4010950d04120aa418640b7886a5d3c05b83770a26256426483f7087614ec42b90e7093a050c05c8e51278e275c8e289d0817314e429384d30a26050c0ac80f9089902de05c8f7d12b202e405b837707ee144c264843b0a76215489786f10a721274495831f0f9a55ac23289cd0b7a3f8a3e6c0b706ee14e424e846309ba0dac1b683d307aa01dcab746f18e724aaa1fbc0b700d50dde4b380b700d602e424e895906ee33d4ba388e113ca050c28f8cf513ca06046dd87cb13a10dde05c837719ea25fa1bbc4770ada12742ad80b919ea1bc40d7c6bd03023d1a05bc9550f9a256405b8145035e1324b2841afad42239a05bc377035e1374007801d014e1f3405c849d0ada156c05b88e7120e028429b888309ee23a472886f113da277c35e8e6c816f06bc26e800f003a25641f080b9093a14ac0108017099254ec42b90e7016e231429b83f7110613dc09d94cf11be23047284883a7821d361a081ea87ef1ce439988f12d6623b21bbc9590f9a02e40bd92e5118a241c26482d92a7506be3e680b912b2007400b845f035e05ec97280cb06ee23144808907014210cc26592851752244c460890486ef003c00e80a707c20dac21980bb1106397475c885507ee028446d888b11cd06be3e6845f12b2007400b88eb113611dc3e6845f035e231448080a11e6906be1bb80b9001e12742b1855b002e23a4148951b05be0c7c1738137035e17c40df95a886ef02e43e6889b12b2243c219847707c20bbc29585690ada149c1bb91390e9a14dc08d935b0276533c41b93cd0f9a02e44ac80b1081612841c782df138a272c9dd893a921f25642198f7d25860dda44dc7cd08be226c4ac801d002e23ae0af80cb08664c2a44dc9590f9a117c47580b9093a230444d48eb801e007405389df11c210bc92848c18f9a25641b584d30a4a122407c88e908662302474c0b9093a14dc08d96b32ad9230697288c5120e02849c3489b9136394426988c11202244c483843309964a1446248c189de4f3c9e0489b9ac2277c47089e5085e4a123e6c0b912b2003c00e818119ea52a49e180a712aa1f3447089e502861ccc6d547cd81720604855842b295233d426c8531093a25643e6837702fe4f023e6c959093a007400b815f01963adc6d888da86ef231448091e71225093e3188694817310d4127894f093a256405c84dd06ee5d3c0a188810a26215c873815901f211343e6895e889b0dac244848d0a4a1ab45f2897e86ef003c010801d002e53344b3844d0a3213741b5800f00420db400e801708b6458c1e985b906ee469427a96d724d21bf444d89d7263e244244dc4c50e661af41ba444d92ce458cba3895e86ef050c8e185e7089a14ac4f891632e8e27fc656837713cd113622685132512482c48f444d999a23c205cc435049e253c24e8959089a259c035974f001e15a400e855b0172255444d897e8173135414194f90a620bbc05c93c1121d226e28f874f0286028430e87cb014e18d46d7444d886a5d3c0a1851308991f362868143089b220442b90e702b602844aa44418a3e304c3e288b5227910de39c832f0c8a4372127c49d113610dc12784410a4a1f3446089eb1392131c1b584d311d6122428980f910221132460c49d113610dc12784410f9a14941b584d322c21ab446088e90e2a16f44a848e9801e008400e80171142457c44094cc918310dc4b347cd8a4a27cc4f4836b09a623a48748488888310dc44d89dd08ba10d424e956b06d61f344e389e913c2274c1b984411ff6250c2e182e312391f3621b889b13ba117421a849d2ad625441b585bd1ff625541b9895e87f710ec9a888591042215c415850d098e)) (q (ReplayFast.packedGroup 6 0x193479449e98392072c0e18e0d1e52553477e45e78bce1cec4f48b210e761d1c92649e98e76334c4ed85e713d2483c39d8cc92b9e1cec66089eb09b21d0c39d84f513cd27b6b508cb693d713d499e49e98e762c824f3c12d217d279639d85e71641278678e8ec5056a3cb24efc80706a9179e4ee89db13be05f439d87431992144c0a184f5026a04b4b48806b2ea2334c26491d1217e179a4efc7470e7631fa2d7c4d10e0e141c27a85350b5e41724eec7470e7641224edc73b14d5275e3fe880493ab074c7a649d388ea5baa4e8c9d50d5a27445fc8c3b2e5205f451a8ae5179a147c19695f305d659524e8cbe113a20bac5ba49d183825954b9489d313a1275617597292caa274451a926f17c22fe41728bcd2df22ef4b078bd693a749bc51a49d195ca05f461d49cd8c3a52ac9e849cb8662408c93f49c986864bd24e3c739065e0d4c8939311101927166e68dc9038a369a4e0c16d030526be2c8857293530c545e748638d0e3f323fac7f50fd1193630090b70ce6167c3f688630c99266e3e8907903fd265e23c807f10fa204c83c9470932307c4628498f88de11d49f0498d8082523a4b7c57d038e16842e449598d124fba4a8c58b0d1a17ba4a1c6930a8d25062c783d4927f1b2435f8c1092772f2435e8bc29257010c5bc492592ca1e52491c44f08a6357248fcf9d2022073472b491d898646c248ac44b08a6356a1f9c3f31d2a3ffc1fa900087e7245480383f31d3524561f883f91d2d1f7630094670fba080a2a0d6850a81244e1c293172e05244635e95c0921f1a2c9f74909866240d2367c0370d9d12be25d84ae920f1d1cb294905868e40da462c449250900e601c88c49207147cb3641b98e8a4d2a038c0710371240601c921891ff1604b62437d8b120df247dc7072e751c7e350871e81d31d3c07448f3807e5ce2478c22b290d184e11c92248127024c30948ed8a464b32002c367000923ae295957691d3143c7ae48e789a64cca102c5fd0409238628b934e91bf148c9f2437d80720df246dc13303f52356224894089cf147446a84e909ce48fc9e348d58a3a028420092bb106213ac458875891a3028428d90e722364f1c0aa84eb01f224fa463c1f12cf523162c493f1030923068068f8103a63952453c5832031220e15882b51f05084e0c893f51106084c00b80c30241226e77a8ed091070644004801d011e048243bc6bf1ad920f62c193008fe7137403a81388f9f3d1479e866d1e851ef65a28b3f0d7a2d0a3dac55922051ec614394808bcf298c1bbc5130286179c58c832d268e388c661837706aa215442b906721ce3becb4545e78a26179c6618739065e2e440a18751a78e328a2f3c5e70ac632ba214c66508511bc6196961886ef144c440853f197e114c1bb806a8bcf10f4289853f10c2203c0a1885721ce056c2f380cf06b1179e289843d0a7e215c88d885520ce5a2c58c85e700d62ff4ba88cc1197e45d439993bd0d7604143ac45e7887a14fc2b4d5eb10c1158e332811b069203242148179096e49f229dc3f91fc104163a8885721ce21543fe814322b64e349e3802f012e14ec2fe82f7020a03ac3f987b08a77188c43a887720f21ed4101810505ed0dde383915506a5093e65f91dd1855055e3dd92328173146404e80ff02ad02de4ac80b701725d3c4bf851f263e255205cc3770172093c4a7892306261d043188e372729093e05c83770e9e02dc0af824f17a6136e2919700893f1364b9f424f816e256424f896713060cc412784e52ced093e24f8967049e02dc4ac898306621324880449f86ee48a405cc0b712b202e44b788d1087e05844aa40b9929e02dc1278959069a127c26484db087a150442a9067106a02e226dc3772db6260a24fc5690ac60ddcb6d866709b6127c67a89f089b733d44f4449f86ee256432283131fd502e621e92df175502debaf8537049e1c4408d80b70f7a02e44b340b7aebe02dc05c834717c6259a05bd75f023602e429b80b70ad2156c4c784d929d25194127811b0a6e1364a7487110ada158c38743fb82f64b0a05cd75f06ee0fec05c8537049e1c4408d84d32ad91136292974c87f70fecba4872d2e9a25fc4af9359049d0fee29c86f10a4d02e605c8922849f093cbaf84db06ee113424f83fb1379127e226837712ee43fc4c1444d92ee0ba4226853b0a42127a29dc53b0f9d127e4ac84db0176005c127801d019611344bb836b0bce127c4cd89a91d751f3e26d894e8bcf1dd44ac85690ac626bc33386451d8114eeb57844c89b725dc22680b712b2003c010801d002e252c26d92d707f6059c4c144db89b64d4c4c144db92aa127c4a8833101764ca441e87cf11a2059609e8164849f093c4b3817d001e0074053974f232e2552226c24f12cd102628d971287f72fe44bb43f7ad3a59c2127c977016e256400e801707ee032c1fd824f089a136c31e8409234623ea204c63d12b210f4204870725660cac98e890312264fa497396a4881318f44ac843d2346240c48989150e5e102226dc43d2ebe4ac41958923051609dc104894a889b02ecbaf44098a1e0f8445390bd0eee215424a853a849f0fec00b801d019614e405b895906d60db4204845f09b6178c1ec8069049e02ec47d874f298a240c21e800f003a029c46280a126a23e1c43086170f5e516413d88f3086b0c648c9424f8e9e) (q (ReplayFast.packedGroup 6 0x4b740ab4305860a1f2426f84f50a8e10ac4fc8143129a27543dd870709fe13d429a894f1622058c9248113092e321c25e8beb073e32244ee916a93ab050c9e38c84860b050c28f872d21ce1ffc88d89d50609222e4458e2a975713045f54ba98bfe062c3c081051846147c3a1873b09ea323c8e594af11661f0c60980f90bce3222597c10518452af628f93c70c3a0284a8149dd89a2277255cc74509ea0cfc32d869f2815299e1cd8f7893bb190c371872a8f0304144ee82e9020a1e044eec74718dd1e063c0874718411e060c585ff0a3e1d0c39d87470a0e1cb427a87810e9a5abc6858b2f0d7e04f43ab88b30f86211c9088cff237a179a3c0c7470f0231f22ffc74714b2290c2ff818b13ba29a49de8a6493bb0ba44ee45ff8bfe27724ffc12d1d9927d6332921c93bb041452d47818d7e579a34fd5810c861a520c5c73b14d6141c0c5874d0d3d062e39d818b020a324439d84f52d5e33220c5c73b03162c82321c58f0b1a45820c5c64303161e0434f47ed84f609da3c0c33f29121cec3c090e710ae5a342648cd28f0352243a1873b09ea04f4600923301f2179c66046438d3e0ba4321412386d63e64091949e8c871e0434f850703d6190c0c587430e7613d466485131642334c09e84c923a2330498985e68d3f041439d8c908c87041439d8c910bff13d4b57454188a601aa1f2c65b00d5093e005807883171cec61941058e76093c0828c328107062c0a185110a52439c3ff911b10524f1c17a87570eb20da42ff808304061a7c2bf87e90fd61fb443383e50f36190c31142f1821a042497a4105849e27d408d87470e860a9c39d834d064a141c7e8810506923f7c0bc8c2105e23e94035824d13b904163348747049e27d427a89f9185a1cb42b19751184214445218c31185246cc44084c9238a1aec21e81050a8127e60be933c93eb1d1c12789f113f227fc4fa851f027a586461649ff849e290c3a389ff184201ac2a28c290932309a4ffc13d0a3e0a0c83480a1184d27e61278af684d309a442b49f5849e290a4f8d0a72b862be24eec2831f751be635e8a4e853b03ac0179555053909a6269860c849f1cec3a3834d064a2774127812d0e8e1d0c15382690e7613d417589af2d5109a626f87070e861d1427f85350e5604a47cc864c849f09a439d8747069a0c9412784770d9227d2127c6f913ba093c134873b0e8e1d0c39684f513e127d637a8fec93e304b41a985e7100a201c6818abd0ffa439c88d814305e6147c4ead21522e91be64ee824f04d21cec3a1872d09ea543c35f8353100e446c8e485170a3e04b409a90bf0df1222e4ea8f908df3284c55e817d23662ae22f3c4d3217d093e19582690e761d0c283872d09ea179c44586f9049e487c5038b1f0d7e46cca57844116362c6407c84d9217d093e37c826911161cb44f889f5175627dc12781010881093e1278cba93ef1afc3648cbe93eb1cec3a184f509a6279a4f8c6f904d20cac44585e70e5a05f450388f911ee2c7c28f86bf115652bc220806b163203e4a0646f993ea09a419585e70a0e1cb427a86f91c0627e237cc9f504d2222c2f3872d13fe2eac5d4888b0e5a09a439d8747069a0c943a182a7065627d42f389ff1756050c4fb811b0a0e05e4bad89f129c21b2482281012e8a258c7738c9925e61be42c6948905d601d41368a66975729948228a6294cf299c5d4c3771975299e8228101171e3b4c6ff81cd1dc927fe383872d02fa281c58c91550a3e1b24455806a93e313d44f889f504d20cac2f385070e5a04b44fcd21f13ef2c648228b1a93eb1cec3a3834d064a09a43a182a71116179c4fa96f909a227fc27a916106d645944fb859d025a4e5a4fac2691116179c37184d113ea27fc4fc975b11f127fe46688f712c6158c0a189570c1a215cb5249f98dc627de1958743228252224fac32b0e8613d4701817d291223e447b914082e7046c0be817293e70e9448048ab915646624f5c26d1f25222e2f3832b04d21d1c52c8b0f0a3e1d1c3a187450a0e1cb427a811b02e605f463c904523ba31dc63e84d30e0e5d0c445812d22c9222e4a4894b0d5a1b8c3ab857311660e6c8af888b18e1179e3a3832d14b204f44a4894b065609a43a1873b09ea179c638974518ee134c4f58c7913e642fc8b29143291127ce09e851f0e8e1cb427a80f902b21f1445a91c92dc627c60968e028c1b147c39684f521ce446c306815893d7147c39684f5098e578c42b90e722363004306c60d0ead179e3a3832d1292252c19587430e5a13d42f38c79208a477463b96e30e0e4afc4f2d1410f15179e26e813d0a3e0cb43a3872d09ea46940359199100e439c88d923302b21d5c3068c7684d31cec3a385e704d249344f245e78e861d1c15342698bce1cec13489db85d62e52134c1c10bce137c38387470e760d3419287430e8a13fc27a853504d204b409481331ef253a4032864d13b63e4471581d30e5626bc7a649db8382276c2f387470e760d3419284f513d607340e38dff1c360404848949f198127ae0e087070e861cec27a8e41038a1cac7b489afa122166cb3f464d8e4a4ea4766818d135d09a60e0870709fe3c943c08f2b04d23c4c1288f090c9a3ca439289e1272e27a60248c508c9b16e40e681c70e5638344798efc84d3070429a877513d23c24134825d00c63a8c78785ab0102) (ReplayFast.packedGroup 6 0x363c17382df17662dfc62f48b1828622c416c91009163112c6c38d852ba618749e88d8311622224173954f175d2af66518cf9157a34045b18d8919ea35ca6c4cd01014236246c0ce2d27192af665191931b022af467a971b19fd2af62258abd1a09360665191931b0227745b38cf52e362d826c0ccf9232646c46514d73a4ae360267cd1a7198247340c08ca31ae634045968d070c3a5abc27a90ab239e10ac8e28cf89ae7328c8e88b631b165a84b578d7309ea473a8e8c9dd1945473e19f9714a39b33046519193239a33fc680844715794736050938d21ce215c4ee84e11b0125b6003896ca38b028428e83e1289e4ee28dec4550a9d46c69d39736a34f3df466148eb886623aa8d1c707232f3e2ca4b5193827a050c5965155814223528a6d51508c5139e30e844b09cd452e9748fe0a2730ccca8f93a711761eec45487ff053903960aa920501c944ce2528894a26344cc8dd49d793ae0bca881d3f525e605da880c513271143fe92b8d44a1d3062c90650e182f6046c39c8513197e44c4440806b065621540bb912f01924aac657509d8e72427465f8cc123660b7c40b509d8a2632fc898832b052a2f5a17bc143213a0bda86ec6490bf2154a85fd257198542f642a88570ffa439c853d11b053942760fe8f9886ef0ddc6444295852a0c7c1b250978506469c9c4505d83164bb2829d6cf097d2f565ea8beca06f15445e7503597aa2f7a818d6cf17ad408eb678bcea00f1adc2a94ffb8a263f8eb48806a9f3b060c0744f99a1ce446c0ad87591f0f0254a9b4f8585be52f27c0d44111653d7621d969c9e9b215cb464b4d969a08fa2a8c315041215427a5c0c904ed3cd6b678c109b571d1c6d54f2b8cba48726d5c14d0a6e0d1c95a8dab2075126e818849a853b050cb69851f22ea304c9c6921505393ca6ac98f2509264ff2792d59325c2411a78ed6a113862da2387d09721a21c3a789c6450e5e146c30e83e1217a20b445495b49e1f13640be811b02710df68e6837c9e1706440c9909c927f0114628493b927e24ea784ce451eda074c7f34efd838e3e4a77dc4f706153bd67e58f83039e395a350c7830d421c3a772cf47056e3b2a316c62d1f5e45e4025913f26613b4e7a18e6f1e22081479b4ed18e820c2a762ce9b04e53b061b6836f084202da75fc4ab25453af63688e9a923b145448e4ebb9d361a6275cc6990b4a1a7275bc5250e7a1b5c3b64ea38e3a4d1274dc65d016e523273fc631282139e629595849bcf379c0e581c91bdd379e6f381d51cf139de6f48e77039a39fa04dc46f01353a56b1a8f1a8223003400f81109d27004c00381109cdb040428c90532421397697981208887110c1b983fe82a703d40a94e55a75217c2052c01900160292716d3a70f7538ae004944a9c2f13bc27c87688cc3198438693ac9c134384b4f4e079c0e071c7044e118e8208cc10c876b1c6e0c2c8878e0d80323c2a4e5d3f5054a1e5a414c6c91e8d1c0e0f584f713f117ee383818b0f0d154e2bf855289370cc493f87010e06126c397852d0a3e04f488289cb22261f2488d8829120617ec2bf83ef0aa5272e09e89ca9bff14449e8844725fd377e383818b26812796225861d13c9216e440885b1112144c13f92612c1a4b4c8f747318e624bc43ac4aef88924d44080885721ce2bba3a9c4790ea537363a3830c906702843e18833254e4f1a6ddd6e3163d36c62898811902240826d7c5e1204936ae25893489b4b1494abe4bd58e0e1bf42b18339179e2f545ee96a509922164430882f101e46545de8d6d86b2357617196549ab71bf425092748de305143784d0b8a3e49ea681c459252133360809233193741449d2436186c23c6a64cc2cb2a6931c6335946e98c71604019837897d73c5c70880d71cd52f9620d846097c715f40e9901897a715546d247dd80fe07143ee4bc98da21aaa33bce9b1d2e19dc74c4bc389a212f25d5c59103da17ba5d4c59103da17b2597c0b72812199a55cc51318c605524f2c4e909d6326c20049e19fb239124eec1432b5527563779164935f1d0c3a291ab13c925060a1851f2af645d23c0c5bf098d19361d489008bff25042f945af9fbe51547e84305831e064413942698f76125c97c418b8bfe062c3c08105060a16bc13481430e5a47745d589af259625cc3268cbe935f4b2c4bb4269831617fc3c08105060a16bc965814318622f948dd82692a4916be27a81052d5e16bc616464d89a60a4455c45af820a0c1496584f52d5e17fc3c08cc70b5e32ec27a96af12ce134c27a96af12c62f6414a8ab88b5f050c9f144c7a39e45d2182c18b0bfe1e0408284c70a820ba418244c785d2131c182c4f52d5e331c3a1873b09ea30b418294af0bce32ea263c4f50286147c3a1873b0a7e215c873911b02b244f407c85e72a4a1cec27a874301f2179c4fb8c30860b147c07c8c130f8a22d48e58cc6820b0c145978ba909be1c1c39d8747064a17fc0c58781028604143a1874509fe13d429a894d054e322c4a78bab191227742b984c72e860bac7bc812513c20e7c9fb44c78e0e16a41cd872b19061ab42639528873f3d3c4d74305965e2ea42ff818b0f02041418281050f022ea459784df09ea151c2158e0313f21c1c39d8747064a17fc0a187430e8a13fc29a832b29120a9c4a68b11129e3de409681290c9a105c2d78c871912)))) (q (q (ReplayFast.packedGroup 6 0x1cbc8cf828318f225944b08143065e41a4af9971f06aa025c35a86c70c7e1904322880510ce209a91fc06b000a48fc93a851905ca3324810885721ce30cc08093732466485c71694a509d2032470c8cb6a4f705341a19392a4f30324a525275800a335c91fd23f00d60b94141927524de38b293ac11b24ea19f4810845310aa529405880c925aa30a293acc2d0686040436494a3253a342c24a80c911764abc3228cb0a4b709347d2523f85ca477666591598cfa30d278ec2e52091306e73c88ba98171464364968f26c911fe9d1847e972b30d461689dd994e3c72082c2e31729001600289dd09b25cfc2158105181649d460d813d24661eecb718c7d249232d491f8ca893bb49d460d810513ba302cb7193d704d1306e0028c1b180e456260dd275020204144ee8c0b08ee4774605810513ba0d341928c1b00094776b738b6f08822cca60dc4770dea05f49eb8f2c98174d4c93a8005020a302c24f842b183604f491987bb20ce20d41a2903b0c7a1994b2b8cb4a2b3041458f4c0ba4ea27740828c1b027a48cc3e288b51815306e082800517d22c7a605ccd327ae01aca7d8ca8924f0c649e44005a4ea49e4082800501c74dcc58f4053871e10b441a925a800b49d408091dd020a146493c84c120422274b8c885510ae2184365883521ce415c40787af2466456c0aa847d027613a409f8cf7023645641a38bfd0ac6410c60d82831816249c22980e32352102c0298004a4f304146635275820a27746184c5da042215c88d882b0a323174b8c896b09d65c5a928c6c91a1547764ee8105225b4f5c618912d198d33f667e96a119ed275e4eb8354a2ef419cb4549dd820a47744ee949502fa45dc63e8b1f19525a8465a923fa47e1514035523f814214641418baea4330c84b945177a3ba277408291770dd625cc4bb8906894702ac25151e78b820ec24eec10523ce334c8ee810513ba01acb68854524322c7a4eec10518fa27746545225ab1a202a8f3d1e7020a1d1c18a834504124d4c184813b19a601acad58ca8a447201c8cc4be982fa2fa290cccb52d4232a2905c6d9296147d6abf970aa3df57eca964c5d88920284a50435198ba0d448bf51e7820a2f728eed1dd020a146466384c123ea14f28eec10523a309f41718b92a39b0a0c0355155998e455465451c58b2a0f5a62ec74718b9469e1a491a727ea02dc72e51a7869210a406484bb02ed43c6878862b2355453e1a3903a8f171e2c3c484bb2d7145061a3814d06193c1e7838f19039a382a76fc03b1dbe029a14ccc272d4230a2082c299069a0b9408250e19c6e522a85fcf0916e92c1605b84df0e0e14d42f1872521e6333c239893d054911ee28c847b090204045824f8b82663cba49ec01302324caa32cc23f2ae6090a082c10524b90d4632c80b6853301ac14c82e517f23e2cb688535069a041429197050e0e1e143328d8911ee04f414185fb06560d443568269229e24f27c5cbf905ca0d3419282830bf61c1c082878504b23eea134c13d04d1362638384df1b12148c947911f0f0a14d4968914111f61da423982eb02524eac8504d899f163622134d23304d2413a6c4c5230dba1da26bcc665016e450214cc29900d50ae68b592ec85330a6428c9690853301ac17282991af20d340c18283057247dc977866504de096475095bb163535e638393ad0cca18f458d813d185a36246584299a4ee0a6415cccc918f230b408086c908810a66383834d020a0d243c6856324ee14d40a687cd04ce0c341418299016218f408d84df2cd612f41c68359100a201c41a87fb057242fc6bc42b98572316485fc43f081d0ae608086c90571429e27b8170a13b30b460292329e3b33249b98c329c5b2c6c6c5caf7164219f608093f286a34a3c21592ef0c7a47dc19585230e76135c38383510cf9362691996d90f75209e41388029b0b149c20e4d83a1ce360640383529aeb111c03540c593f213dc0b940bf817e03140114d738e9e340626d972898bb0c5c9c24b7fadda3b425a6c06b0ea332fc5bf8c5d169a1d448b78b18976704f45d94751827a1d4267cc345207655fc8bb475185061d441ac4c5f887e1914b064c5d96fe2d3463b828318ba53e458c8cc302fa0d248a9835902fa13640b984f70a9210acb4c80b1100e202c87387ad01c601a478780f91826330262ec13d050631dc1968bb386aa1d4640390e70ea12ebe09e832d20d12dfe5a68ffb19752d8e1a387cc96c35b3cb94437798ee0ddc65d4b4d85b2322258ec7ff214d0b6653182d906722c645a68ca309c22c7442b4b4d9976060499e84f509ee328c05082d9272a50da458cb4d20710b6663b88b105b2328c050817b1cde02ac18f8f2e91630ba44584abdaa461a62458cabd11620b641fd817b19460284270909d10ae5cc46c84abd85b205ec4e184f7267a32ea16ccc77157a33d48c98ca30a3a2d8c5b0844905b214fa5b1cabd19ea2d8c85f8cba96c73df455ecc7719462af40508b191b02330255ec8b119462af426c81810a9642ac27a84f708b2483478e8d74957b328c5b182e915792d8e65180a109c2215c873938d19812af60508d851b06250416f8c5c916301ac63b8abd194622c41748b7f19ea2d8a5bfd6b319ea02840a1851d1b0e488c88048b199462af44588b7f0e070cf43814b7f85d22d8e8708cba916322c40bf8d9105d2) (q (ReplayFast.packedGroup 6 0x38c00285191b3231b417c8d1481c70a7c23d877b0106038c618477b8ef6020cb678bdc8ef70a7c041912c8e0313dc8bd42f586622c7a179d02110ae439c42a912f0ffa14640a18739065e4dfc17a82f322b61de43bd807f0c02080c07d870128e91cc609e814316650a7e04b80830a3211ec260902110aa215c8738731053e2c7c09e83312cf2056c06796328e6311ec04b80830a32271c63e429f88f6025c81088572236020c28c834d12ee0d0c3e680b1019232d421e8cd117ba1914b6795df00d6334c14f881089032044a52447b8106331a04bc00519aa020e04b808309020b9423d8731027a0cc43bf923318161eec833883502ca02c44139163251e11646808875199a212c64b487598e6273c6504827827a48cc3dd883520ce32ac4258ccd196e3a1c64e477f8e621dfc94787ed88b20a623bfc7310a3230cc61380a122251cc657b873122c61d3c080972909b61dfc0a18b15199a2c4a3bfcb290a522c9a398caf702022c847088b1488f70b942408083012e001428c847b0e621dfc9a3937318411dfe23d8331027a14641a68c2d020248cc3dd90670ffa44bc1a58c79265a059439c84a501620bd43bf81fd0c7a1fb460247318902001404b808305ca11ec3988afd09011cc6398847b066230b413486ad104d1cc623d89dd06622e546058cc888f711eca269137163511ee4b2873116422c6c3a081c108ee0d34810885720ae12fc3188319124e438435686dd0da2443423d810111ea1fd42f18f528e631d3c71646c78d5a4422240c083012e001417284810a3251341758c81186a2e5c080827d1809120624086c71ae6332a363c48105ca1b1c09e84c1186a413c356892717c11b1e1728b0d15de2d62240c2e505d61b1c2408cad0d6a5a848d2951d1971120617286c70a322dcc5868b5902021b24050815519361efc5a88843183a116c2f184810266575a363cccb0d8e2dcc33e8b0c8d8f335c665867d17291ad609e8b97195a327c5dd93c68107001404182e505d6414c35a84c10d8e40849328861101e0d6413e8b828d8f30d45778cac8d6b414c17582e5180e332c1b785190d6a04045c7827d180a31e235ac51916f630e413e814320d2028462945298142326a1b7c32f18f10bde74d836f26d202da041c083013b05f417291712091020e04b8005069a0274172832518ba35c426095e310ae215489787fd0cfa11a417b808318410bde26095e310ae446c87388550ffa19f429486690a3211a461f81430e66231489e8c130e621d645e586b50d8e03ec14582f70c4651dc43a4d71a042215c8738c7f028648cc6194c5d9992332c63c832f181630b23ffc1430ffe565c7cc40838e5e050c19782f301061dea5ddc27d240a3c7223ec50102f1027604b8669000a0b945dd8d7118ba408442b905721ce215441a84c10a32529493c80b1186632dc4bc8101246610f4886971902aa11f4274969d0d961ae404e91a90c8e19244274c5da042215c88d8bf70d6a215433e892d1262240ca529279016230a421e8c5d21ba5a726b8ccc905d630b491f8b8e9777332c8ac82eb177609f4a529279016235fc9098d709f4f112421e8ca090230d0c18a828b24f6582c39692f30eb2185c4084f1d888a01b4a2c4e118d9202845ed81549937326c0aa4c7b860e432c1864c05980a456a413c92717b120461048315034608fa17cc1011021025e03582f90e9e00144138c0718f60a0c1a6834b289a5ca47df8fdf045e08a411882171d223dcc7fb80971f4d31ee63d8f1d180e0a0c3a7972906323eec7088e8d0142309c3d58b149e3b31ec88f874f186a0404b948e1986324512662c74f1e39209e00282e5104e41ac6628519212e513428c9097065e0cac810885721ce046c28c8c21020248cc90b813b09d205e470c80c918e941ae662828320d5275e0a18739065e275a835cc7902860cbc84e4cc59996408442b90e71989209e17282f9000a209c829906b2042215c87391dd0a32425c195833120862bdc09d9232a3bb146484b833115c941ae14191dca0a70d341759052904f0da441340978142025c8359470a3bb2c6c3d58c2ca33f0dcc7f04c7b980e1d3c1a68c7b0696513478ed2191fbd33166408143246630d257ec331226d25961758ad6904f2c8c61a937319951fd657e8afe8f331d3c5b046418662331231fd04315c90da6b678be085f301ac8ee82f9000a1464234828318fe050c66b852d065e1ce4b8f906906aa18fc32280a1012e20143fe88030f320bd217cd1dd0fea0be48cf8c7285f3467c141872f0a5a14642348143065e5c7caf9906906aa18fc32086450d6a1b1c04b88050ffa200c17c836926d91fd68ee8827000a3c741418519289a0d5440288070ffa439c88d89651902050c39995f32da60bd48ad937f0eb203ec04b87f528e13c760be8f1ca3bb01ac8ee8827000a335c172916f05062c8461987ab8662040466243b18896130c03685c106e651643d583b09d0f3a1cad3523f92ca09f4b1651dd80d6209c8ee82e522de0a0c937872f0a322bdc36488aaa3bb209c00282e522de2c8c09e8c352dca2594ba284970f92201c64f933b01fa32e4a1e8b96a0670c540ce8209206525960809250904f001491f882700d60014664902110c2203c66b8c7f05065c42413c06b0a32209c33e82e523ba425c1978c20904f14642348ccb0a5a) (ReplayFast.packedGroup 6 0x419420b8bf918e9140e035850312d22c82281c5031646147c39796f90d5a22aa281c521233a1c1c0c58e0302461e1447a96f886d702741b58097000a2c6403585032a8a0a0c5d945038a4614c439d8bf92e0a25746c444d186423f7a1b5c097000a2c641b58cc12dbe330a1b5cb1906d61c1c09e82e503161e1403586652be232ba1b5c32b065a32cc63b409d812e248404e8b91247203e458e84d1231e2bf45da850313020daa281cafd186913468c78afd15ee23dc1b5d18f1f5e1b7c175909106d613449008525230648e41a6862d025a475c70b85030a0e1d04b7a834b289a2e567988eff05663c7a5c8c921013a025c0028cbb0a262c6492f95452bc2497c661409d812e2484002809d163a2e545c84bb586621ffa5cad23901f201ac60090e710ae44025c8d23901f25c6458a4b1d95fa48e407c8b1b2b06332c09e96dd2c392bf67d792390dbe134423785350e0e4bbca72872b05d6049482f90a0928f0bec8ae409d928e32ec2898b19027a55140358e230139251e1a68bf906ed248604b800505ca251c4908afd12ca144c09e971b163a581c66b4b1d994e32b2490cafd199225944904afd96362c6426f896516422c8c2748b14928f3fec4a346e3ae36328a2ebc4d10dc6175c39549e59d3644aa4edc06510e5276610491ee93af10b494a49c785ca259632d905c92bf0d2ca268fde92b70c0c9ec830892435b7c66548f591ee450a40ecd7927591ffe60090d921ce125c7a6409d85d603f45c64097812e301c04e8096890305f4894443988b203249af928c86df147c0a0c84b00d504fe0c9848081c7439c88d90ef278d025e00280e3027e05041b78097247203e4b8c881d18e50dbe21c809712c648e463c836f069a1ffc03582eb1c4e2e3c191812d04fa57da3ffc14305060d543d5c80721ce4f1c6524439869a463c1bb4141827e038c00281410a2610e44e38c7e8873025c26884e90f5631ca0a0c13f01c60b941a6832506de31e46648c2d0e72147c5ec814100d60a2c3ff8d808283147c0a1828313ae57cc6c19214827f001409f8741023640c42269239021204340a042f98dba3af209fc00501c604fc21c82f924f2144c65b843d0a7e2184407835904fa276a274c4e113de5c6442b837101f2446c916848c85f3144c1a6834324f2529417280b109d2255cb0589530652259417c828b0c7a0c12274d4a524f202dc26889451f4e5a1c42b88612236203c5fb83590d5a09f4246837113de0bac5c44481abbe248221cd4a5016249e465882eb171e09f41ac880b0f5a10e4652426985062ed20a0c14d0686279209fccbb0a26328c050844909c2215442b88351056446c13489ef2e365c641b3803709d2050409f84010b02328c660895b18562fdc30d9279294a1adc65780b127d6564c324963884d332ec65184e110ae446c289885d17ae257c660848111e9038e00280e313b22bf41348b1d1f5e2dce1b889ef19592c7657e826919952bf693b8ca31b0e341c4eec1432e3527664ec89dd15fa2c360a1971b19592bf607189d919011d5e27097192e3627bc42b80f909d60dc488d91fd0ead27be05091a109c1277666589d993b2144cba88fe293b35d444a3c9471949273e8b48d78924f44d427040e3800a249c4e7853708de1d040a685250a120f7c7d78371247203e44ee89d901c5279658192f493b3028480f92b902a9038e22696ff13b2038a4eed2390212046c7d7804b089a5bfc0a689ef1391273e00289270df6273c4ee84490142144c26884e12e32215c07c90e71056446c9e384e909d60ff41b8848d0d5a1d5c66b49dd8df632b24e7c6fb19952596289806b088e14fc43087af2055251e28e806b109633224a2c109021a4bca17cc42f05f24faa1c0c3810919249e37d8cc291eb01ac660851f1946212e05089e52b55209e19796131b01207619785130e722e448ad47ab8e5e144c19790bd17225cbc58e88ba8ef713dc09d9622890f11bcac0908881c748e436f852508de14dc0a6874101c61db43b48319210e18b424342f9a5ce14fa179c10929c109a639d87070a6e11bc26886df24723ebc5b5872b211e046c82f40e38e8232f204bc34d06ed020e261842d1039001604b80e301060bcc09e833104d20be414180050ef6302c6898d0f22c633bc6668cf6800b0bcc1348083000a025c09e8c3d274e1eec9e38c5484d3025c1798331000a038c041882718161eac134972905064f5c26d806a904f038c00280830a32025c1798945128e126c635972909b6319c141809705e60cc409e80050106146483480a118a9126e198911324de033c141849b02c90bce07182f31096301c179884b0106001404b882718d61dec689484b8106001404b8b090ef62cca413c0e3069a0014192847701061bd40be8f2d0d924e3a3e6d041212623b217cc097066204f404185191f1e41a40508cf6800b1f34071884b2e52209c17c8321012e0cc40af8005069a21d61a58fde85f3212c17c48278a321f34071809710965ca4198813d0106334c26d91cd104d212e04b96df0f9b0bcc04b80830a321dfc63e81430f9a209e83480a119511f3604191d08eff0cbc63e447ba25e49fa17cc08319a50bce071808322de2c7a14fc52b25f9038e17c829f0106038c3bd8c7c853f11ec17c8083053e038c1798c3c8ef70cbc08085191b06456a17cc083053e))) (q (ReplayFast.packedGroup 6 0x644b794643a6c60012201cdf51cca034c6f240098012507a0b2d0af07b50026004864102ca190a1b5d553213d0596004817d1066209c587800902ca05f429091ed0d5a2fdc45a880f10660d6413e82e315ad0596b7b84cd06d60014388974702fa0024419872f0dfe449c1958521069a1ab4aba931917ee22a445988af116a44bc3e1882f101e4a7c38a83590c7a16e413d86952b02506c98786a518f604ec9e38b148013002466b800902fa1b6c201852123da1ab4591816519011f2635285e68ddf4074aee46db800a05f41b587112e8e0024290840323da1ab437786db000a2c8c4c0813d12ba523419589710f92201c44c8359255a2f8413d952e88070dac002800902fa147c4ba827d195a23440508899186a2c8c5cb86bf027a5a8438a93c7197216e420186172a1125d60048359100e25c64688cac92bb04f4002851f06a6437c4038809092e1294873882f135e1c5a408d0d11d891b9e145952c80130dac2a2800902fa140e2818b2080130dac2a2965b099a1484373817d23da043c356943925c6204400380090656032c9a988ab0a3e2504af980d7121b033c6fc48ab961e31d4b508c729023151405b965b099a14844ea92e3001a549a373c00506d6062c29084cd0e2249a438589e68c830cc4002972106a622acb0b436b86d601aa0b2d69b065a20444a09067019e05921b5c36b0dce19023bfc2872e51190629090810856190c66b8167196e569c09e8283000a1dfc198864106aa4704455c0f91012125c85d882f2c791dfe35a8d668dcf0dac0be851f10961b9c4198cac8dcf147c361c84b16291ad60028521099a1b0a1b5c36b0a4213344f18caa8c8705f4590436b86d6584c911436b86d6147c2ebc84b18e50dae00287112e8e0dac29091ed0dde0d1409f890686d7147c002884b05060d343888c270d7e0d644038d0b01f21d6c1b580050a3e212c1418c270d7e0d64404882f0e2a16f4403911b0eaa185c87388ab09d6056c04a8bf3174e41f4143959886d71484b1297470a6242ec2f395750e161a94aa9836a8937190cab442c9859258ea1b5d09f060d0d3e38a86790ea90016002895c85eb1c2c9344155869218b205ac0a10a3a05541a74005812e0bd424d836b000a133466a8c7d0bae1dfc0a189d724da458c9ae817d0169175e04b8ca919aa31f4035851d01421dfc0a1828320d10dae17a849b000a14842668531012e1cec5b596d10e6236ec3739705278e147405087bb20d2419c141806b26ba491c32d836b0d690bd62eb849b0e9e001404b8ca919aa14740508b610e9e001404b8b1f05ea04f4b94906909b647322ebc49b0e8200142668b6b0cc20d149a9903b0cca197c2eb8b2e92170c5493d449b893614b4002449b800a025c4ba8971163e334c24d851f19aa32a442596a100d6151465a46b78d6e4152296c52113f111ae167846a860f1d1c1a28dcd21960c1a236ce4d1c9d11ae16890ba816b2d54485890d16e22d3c5ae851d278e14b439c83e10f761f044758803106a20c4324864708d611b42ad80b512d5278e050844b0a3a46640aac807101a439c0aa48338a3e04f419891050e5e1ab485d80f921ad055641992c102a9275e9d39124935f1ab4b77815890230cb4b0989de8937147c24d46b599fa2cca002c097198e001404b8c7d02865c6c37343e7a2324f1a1b5cb1f096e5a2c4b980b1017646ac1f38cb486a3433ca148240800b025c002836b163e04f4b8d8ca8800b025c6638513000a30c44b8897506a2257426986b50cd2529493c80b1196a10f429f885510ae2f74b4e911b2d9e191c3248cd321b613a48038902889b05343a3834716061134b1f46e7812e32a22adc3e113ad00161a8809712ba463c00286e7198d0d4604b8cd526a61ad2002c0971b420d443ba800509a6046c35a8343294a55b42ad83152c161c3a2adc0b1012e35748aa400586d6144c35a8097000a328c2708857223630444f1885d1e6a52944088d8c86a30dac2ad8351135e0c541a18fde935f025c60f43518aa20d1c1a8495d812e001465f455b86d6368435a8097000a0cac2ad8d8f13fa27ec60f870f821e134c237814d0236217414595df041249e44e4950d054258944ea870f1d89156e2a8832b06a31ad40a6874716060d445ea8bde85ef156c2b682f6924345ac3c647a985063e3a373c097163e329c66946d3869252fa35ac06b06d6144cb48462d935e501a2ebc09712e5105e12d8fc286d7025c66341138dbe48e429291830e8218b43b440e58e0e175c37386d32276417204ed58b29f5025e0028097013a044c1b596f90dbe1ab4840845901ca105c882850393da32aa20bc0e52df21b7c3569081085614848d28b1505d614745898b2115ae01b486d827d261a5162072c0e505d614848d282e512ca1ad2072d08108b210ac29091a505ca0bac4b28b5916a22d7c57080a100da09f478e80e50f5203e4415971d0eb50dae1b58b1905d6328cb508b8d195e09f422c926f251e33021b5cca30246271c5b44123ad42330c2a28cae822702741b580970a0601ac08981230506105c198813d0c820d5407c8807247223d687393c71955105e4b48cd6824714848ce870715fa062c70181232df21e144bd91428227147c0898283109649bc65641138a3e04f4290919d0e0e17ec0c596f90f0a420419586ad050657c4b4995f50226) (q (ReplayFast.packedGroup 6 0x50c39c8c1b2969175e94983871e1d048e09185d70c82050c35a80b30e76148c2988c072e0a1b0c0048097169a14640a180b309b25cfc2158c070e76148c03588f7162a0a0c05093c720d21f0419588890f1218f4abf92eb0cfd1b0e0598c07003e2bda35ac0b30e9e148c004801f180e458c2a283e72af25ca21f3cb010fea0f9c57f46418166048c6038b0e8c4f331405945d78246189c6408143016600242eb851900d62c8c1418cad01424f1c83487c106561eb4b9196988c4f002405985d70a3213648b18c072e7e32b459b8b5108b202841b98b5f22324dfa2ebcc0716d1048e059801f0e82048c1a287890cca02dc2eb83172c1633e22ebd16f15ed13ae18c96c92c1640a2091d16f1645041605984db01735094059c12309d65b7c0048cc112f2007c619897d016609f408240b3866204f400294ff2b3e2b7c1ab8115022e1ac43608805100e44bc3be94f521ce22dc2cf80b301721cdc3ca44eb89d62c8409184eb22de0db463f450383763b12275c12309d600245758b1889d7048c004916f09d511fe26286bd08fd13ae575836d18ed0fae13f84ea82470fac2eb81230c4e0a0c0af806b0a8a140a091c5d707d6048c28c864118fe2ebc0508caa8c83175c1f58627027a4d4c035919911ea201a313ccd70baf0fac0af81230c4e19042eb82830d6a1b0c03546b58bae0a0c9a9806a8baf1ad4313815f0a321b0c2eb806a8d87151445546b5800a1af428c801f26a601ac42584eb184e1ace1718b888c83007c320827d186a0b8c5cb4641824632b400286bd0a32038cb164627800a1af428c829b2bea250445480cf22ed128e7008eeb01b239821f5c4a307d65b4459043eb8246189c1f580050d7a1902350c6f5064a3fb2320cb0f162a02844a046278246128c1f593530a321b0c03543eb800a1af4004809707d513ae90195a08947335c0918009000a025c35e8b2307d705f47a38f2f05a21bd2091c3eb0012025c09143eb87d6002465180a116320d3408d817d17d227e47978e6f2092128c27b822f044605c47ec808512e23c3a1f5c0091985007e0048097003e27b45a684d907d6148c2a38ca308b25a8465743eb8012007c4f683eb2dbe33021f5c009012e007c4f68123969a048c65143dfa14e27e200fc0050012025c00f86690ea24664ae89210803f0014004801f0dfe4a941f58009000a007c37f92a5012e470c157834d0dea0f7c0be916f064a1acc68243df800a1bfc9528b18803f00141ef801f09d6131436296a3281e02846038b2889d70f7c00483eb980e2c6200fc3df0e9e00141f596a301425ca400f8cac87d7002404b8b4d180e48a45b443df800a0abc0048097069a1bd41ef832507d604043628ee7025a3cb21f5c34d055e0f7c1928009000a328c05083eb165a209c4a08b6687d7002404b82af0dea00140be8f2d0d7e5b446c843df800a0f7c28c921127c65a8c42184eb014222bc65691c917d22d5a1efc009012e2d348b7935316d1007e29184db1b562d4a004c3eb05060f7c09e801f0012463c313832d06aa201c87393c7184d189e004801f0f32463c61043eb87be01ac00f8009231e4d7414c43df803e00248c78c0715ed007e00f8641000a007c37f87990012133429091c307be58941f5919913c620148978b291316262408d817d220652e419593dd19e10fae8b1852113f22cc21efc005003e470c3cc84cd0a420f7c4f186b519d50f7e002801f23861e64004806b26ba301c45540b58d5a5be200fc3df0a42569c26680b5003e1e6414189e302be22ac65080bb29e50f7e29084cd016a278c35a8c94816b00245d3801f07d601ac004873b11ce1ab426685210a8e10ac3cc815f0a625c148728005069a04f404b935d248e1bf43fd832b0d420f7c64b8ca112ae132c9e380b520b61efc13d86270d290f7e00280090f32057c1a692470a4214c439d970511ce1ab48c780972d42254c1ef47fb8e7658fc3c4818f003606340c886870d121a2c46d95dd048212fa1f5c01f00d64d7465696a11971007e2668521003e278c2968b14803f00245d3801f26ba01aa00fc0090a5a0fac00f8b168c4f20bc92543eb88c2127a00fc0090a5a02dc0028799231e14842378531012e0d34591873b248e239c35683df0036007c2b5964687bf1c2c37e873b287e196c26685210a8e10ac8c591ab0c4e0c8c106861505163d4c1ef83eb06a216e4a7195dd2aae090407c819503ba0aec13a87f90ff602c441a88990816124c38c479992aa19043cc495597220024266852113c632b44a989552e4d1e665c887990a4213344f18b14974f458c0354b9180d635cc00441619646058465c4b8d86325ca23ccc79900111ad622886b496e3168c3274585904e5b9a01bc0370b090fa676083e88d4316b43504b658aee31c21b0c35f06c12bae575800495cf2b9c0024b61a9f20012257c4b3095d251e219944e86db470c00242f786da0bda163c2c7128d2c763a3914095c300ac5f14a8787f2318a4fec70517910b2e165951691ff00b447f49fb8afa593a4f6d5cf0009279e907800493af0b6454349af808e45f232ac8810009025e38880968ca34bbc32886552d0202dc875497582f65c224b8c2cf2e652576b05953891a31cec9c2416188620582448c4b5230d20ce3928890882b14cc20a46cd83823e522c2c5850d99209e3888b648db7) (ReplayFast.packedGroup 6 0x3292071c6ad01c502960a689c8803f007c05242f188a6216a00fc2f1003e2ff47fd401f803e0bc41f384bf028617fcb8d86b2897f17fc1718b8287cf0d240c583e7000a13246198c21118a309a1f3c65510c2203c42c882f000a13248cc806b0cb61e3437e919518fe050c1b4d71b19550bc600f8b0d190102ce3bd82f122c9007e04b834d0166007cb678bfd097e0da45a682e30caa215c82b800524222ef21b4c343029a1d1c5819279016e1b4a00fcbed003e154481a401f97da40d41a68bed0e16053418382a906861d1c58194a5017a49e405b865510c2203c1ac827b0506007c03540b386d202ca071d279016e52942698525128a4592059c3430166038c0c995df1251038e05980e317c202cc32a885722360014289831524f61cb466b93711985038e93c80b7294a02c41a1865510c21ebc29b809705c632b4050902b11aa09f4b2a870f177102ce07189810165038e66b8c350cfa330a059d4a5016249e405b865510ae446c42a8835000a046c29b809708de134c4a280b32ab612f465c8cd7186a0e3421e95e5081502ce5b9848c814b029405985e0817313dca8940b3816602e400482e30fed02e640390e707ce050c9e38009194902ce1a4856301c6466405c919900d6025c002800908220d640c5865b0f1a1bf438580b3028632c46648c2d0a3e1ccc26891e91152124414f8ca481671bf41a683250012001404b8cfb1872343495286bf016633fc44c8837232a1c5424984cb0b7233b4812807706fe33cc379959301a6390a071c0050012025c0718bfd07ce050c2ed80090ac602dc4b186d28bb72d349f18c2c87cf002463c40e380123324403911b000a002428f80b3239630b2059c51f0012001461c86bf01c633ca00fc63b003d029600483e701660d648cc827b0bc201ac1a1814d0e8e2c0c0028009294a02f493c80b7023645cc1a6865b240e189c9d68307297a18ec5e28bdf0652029435f830904be0844a238bff0bb6028446d907f1d1518ee005865b275a1c2c33082092a5a548c05381d904811856005870b0bce13cc053861504820684a2343e787ce17860048cca816702cc0048ccb07cf15445ec40b3901220bca5292790012001404b80b307ce2f641a1814d0e8e2c0c93c80b7294a046c8b9834d2d9e2fb418384ad0dfa1c2c316914f2036096c13684110342236c2dc85e12636163c38d848d1ac110461a682ec87cf002460c8d972d9e10446cd40b3800a002405883430166481c4038009185a0f9c66446278686007c5ec40b3901220bc403911b183231946bd96cf0516366c35f80b30eaa4df438a45ff84fa2b9a2a4cf0505663c8a268c51f2395104628f884b19590f9e28f8009000a1afc0718ca482c319147ae41058d5a568205ccbfd00d502ce4028807101220d488d882f2bca104424984a12329007e330865b05162762004c161020a0024059874f01720014b94828316c20cc4b0d877502be0d341a58b83050e3efa004c01f02c202e400281052c36059c1f382e3001202cc05c80052c3619a404b87510dfe04f43a7972906321d0414183310a462e24050844b0c7602c426887df0c2e540434185b90b7a23b45c344d1971219a435686eb108a1f345c343e785c62e2a00fc0b30e9e058405c8005020a025c00497290dfe04f4141961b02ce0cc4291801f18522ddc1048287184e0284225863b01620f9c30b95010cfe1a0c31e85bd208230921f3c319047e22c4121819f16fd0ec628c851d19450a6622c849e820b02e40b083310eea057c059801f069a01ac24f8459053204141a5862682c3058400283e70cd2025c00487510a320a0c1d884d1017202cc39d85230e9e1524ad3902d0bfe2ebcb9480a10642515c64a45ff827a31cc050866520d20cac3c44549850604f40af88ab065a2ebcaf880a11941134605c813d02be007c61389f121f10f9e059874f2e5202cc1d8852307ce55e403543e7817202cc24f801f0fda01aa1d8c3b102c202cc3a79729069a02e40af834b28d6134405943b1803e30d20b0c0b307ce0c5c3a0874f2e52058490591510dd60d1409f8d790f11058605c877d05060f9c334809700121d440af8cad02c20b8c5cb85490762115464f45498166148c05c8005050619a404b80090ea213642a4813d07ce32b418b84c50e8214c45cb85bf0762491464f832b11da0e6482187b5288613ae2808f7887cf007c61a80b3003e24bc49985230e9e241c1a286610ab213acb9441238e9e340403540b9803e048c35a83e70bfe0b8c1f381230d6a02e41b68ad88173048c35a80b9000a19a404b80090ea213141f38775289a486c00245ff86da2be21f3c0b3284a0f9c361885d01660c5c3a084d9017219a404b80090ea2001426281230d6a2c4c1718b1511f22b5c141844b0b7e486c576832b162e410c4ae88ed08aa0e6428285ff212610821f3c6c3017219a404b80090ea2048c35a80050dfe02cc3a7918d11325ca441583e70f6240cc30b809508862c521f3cb1515ae0a0c1d840b982461ad43be80b906da2cc205cc77d09b2048c35a80b3001200148b1973f08b21e6405c8b27169219045a540b982461ad43be84d901665cfc22c80090f32458c1f380b90166458c35a800906425594190919f16291e660028b2d2326460465143e78d6a007c0048af902860f9a3bec10500d51ad660380b28c83)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e68dc8f9682e71b243628d9c81c704fc082817d04f2009413f848101c60cac0b984f71c05038e0028c23000a31bc0718c8884ff00146484279800a14b462386a0827f04fc1448337062208460c08364827f45bc082c0051621038e9b288e1092a11ec454402f8d7e00ba04bd54d1c8900be28f91b4804b0014649401f83863db2004cdff00d5001607182e3000a009400484c90ee6009400f85ff15ad00260178bcd01c60b8c002801f00120d340c1810501d2009432a8097005e038c430880f170625244a58c7f23b20c8439d832b11a20bc40354105803e00bc5874097803e00bc012865510c2203ca268352805f038c1718097005e0094035950715cd025e13c827f0662009432a802f0656038c42c882f0a26001418a95df2a1a04fc03582a1012e410c2828105062e084448c43178cc21d04104902906d9084693095a10dfa1ab440e8633207104163808105172d025e017802504fe038c035827906565434198821117da1bf407180250caa216441780050992025c38d871723720c1e35686bd23da2d32108c211172d09fe13f802f060e541c5738024860f007c578427f805e09e407180250caa216441780050a26007c004809706560c5442e84c904fe1d1c5f6903b095a12dc37e86650e3602dc2dc85f512ba118c1ed427f80d62b5cae48b22805f0c1c13c827f06622f8491480250caa09fc430880f000a007c004802f06b109fe13f830781c6007c004834d062a060c797427f803e2b9213cc9e70049084613f8ae6822f0c6408ac7012085038e01280050992045408b80e304221dcc6104211804a1954430880f003e00241a689e713da572c195944d06ee25244a594be81c7009432a8855022a215c88d90e70ffa007c1088c2113e2038c6194211822a009432a811710c2203c42c882f10ae446c00284c9003e279c1ac832b289a49340c5919504221bf4962806a822f0454012865510c2203c42b9057000a007c04b8353065651344f894690316484408b9207169a1494b8288f7297d045e012865510ae446c00f8005161e59945904115804a1954430880f022e48ac0128ffb022a009408b864301f2195418b8859105e00142649229051e260c4c08c3513ce27b4195954509a6122c6d286ad0dae4ab474d928b016209e40dd89e4822b045c002801f00120d3408a8f9d186504560128655022e0454035809710ae439c289813d02b6025432180f9062e21844078859105e446c00289e713da0d641958b4d04f6134c108897f12f6335c5ef862d0ab20684acc941b0b2a1232108c6bf069d0456012865510ae439c28981170c8603e418b8859105e00142648097069a0a3c1088c35125e2fb425686fd0e2e1ab440b877b060e52f408a8bbc84230c5c1478025022e190c07c865510ae439c2898859105e00142648097069a279c195821117da196c25686fd060a1c5c8ca86ad102e1dec18394bd022a2f7a108c005003e00241a68f9d19ad045e012865510c2203c42c882f10ae415c87380050a26132400f83530656045c9a28af70d5a48445e88b191642134c3bd863e822f0014012865510c2203c00f83530656215c82b8097022e08445918af711f223dc90894bf1699084608b801f24522c8a08bc0250caa21844078005003e0d6413d835306560c5c42c882f10ae439c28984c90012025c1a68b2303162fb425686fd0e161c6c38b85b90d5a16143bd830716060aa480d8021091a045c81d862d0cca0dfc2ce8add1ab2117477882b71ef5045e010870b0dfa19840c5865b022a0ca44ad82110ae6165434b842b15c62ba45ef41158cb6008400c870b0cc2062c10495230c2902ce37e9194805f0d340c1903c804b00940598005066204f437f8009224e0d4ca82961d182a138c39b8735100a201c24b8115022e230ca7a90e72646056c2bc859f005e01f44b08924862f025c208429d9f6a0ac47af40e3800a0a6c14e4025804a00240598c79065a04f400487ab06a50096071802510ba00242f0896717b20c5c1a2960b24161984aff9605205242d43ef436da3ea1f7a0cbc4791699038e01280090166332c1a28c2d12ce258c4f694bf197502ce004801f163500960028009003e0d340c188a31635007e00f836d004a0b8c0714025832e1954002802510b220bc42b90e70a264a2426486ff023600241a68c21129625244f392a5268a0cac1bb86ad09a6149405941978caa001401288572236144c9448009069a31fc397937106ee134c2748c7281c717fc00280250a264a245c1402581c6009417185ff16e90096071885d055e49e405b8343029a195442a912f000a144c94486ff02360c544858209027e1cb44e48777004a068c2ff8fa51eda065ca4140e3800a124c32a8859105e13241a1814d0e822c0cb6780050dfe2ef4952934501c62f5a249d2790caa2164417885710560014264849324f202dca5280050dfe30cc4bd8cb7254a4d1466086ad09a62514246837112d632aa249c65510ae446c42a912f000a597c35f929f12061abc2fc892d126230a440b92b70c92134c274855287cf0c64318903886db007c1f3800906da31e21f3d279016e046c8b98343029a00241f3885d17b2258cb67950d2bbe2724664810b00122bac09a82c322ca32ea1f3d4a5016249e4002800917b230b465896cf1992147c3978bd12392124c45488352b26) (ReplayFast.packedGroup 6 0x3f9a164c1332679028e143811105de3fa43878fa501460e943778e45059208ac7b682db2826096412888651fd63e4c3f48051038a500a16dc111050e1c3c05183a50dde3914164822b1eda13547d28fe905de37646ed854710ca1fa43ea883d1e1207141dc8f9304a209542d584af060640ec25e87230d4e510a164cfa51fd20bbc746824500fe5adc3f48815150e03347f08eb525d2424429094b304ae0c0c16d82c88ddf0e947d28fe902220bbc39b8fd904563ad47b680812d6e1fa43ea8133272242aca0983c3079e09447f08fe70dde3e4a39bcfa51fd23a34122807f2d6e1fa440a8a871fc24ba48d7908081471c3c7d28fe9050e04441778dd91bb6028c746822b1dbe3db4722802b10ca1fa43ea88a71e12071426c85f31f2616ac39ac72300c5028e7d28fe9012a01fc12296b720fa1fac7f087a507f2028a387c20902211c0e513806d15251c061338eb48ddf071c0c243dd87ba3912375c3a508bd1b0e06a80d30d8509a61348d4705022e7a361cfe51c8a01dc23346b58692196c3c546b388b61a862fa8fe482230444532817d1e5d1a5eb218a908c87296ca5b8a588c7713548de43df82360f7a1f5c4631fca0fac6b784331aed0fae2318fe50896190a088c1110c76281c1f58a648cab3e3c55b43eb87d6296c52c854514be298424c8a6b146a1cec46f43eb92be0fac58845f581b6035406e85f4812f072c0e181c91fce025c7b64211867e0842322ca0f141a0dcc50943eb869651e47ef424b95560dcc54e41118caa04443228875032758c453783331521044632a824b1bb61cec53291510a465c14a12819305ca362436f955f1192063408896a883271cec6ed85232e0a45443b7859303261a5c1f541938c5a064c0c885af11a51a5e0358697119a43c234bc2590cca09bc7dd8eb5050619fe05d8a8487d74544356874f1416286450b83eb050628043bf8fba8cab092c67a8a648497092c31dca6503023cba125c24b0caa28545058a17141e286c50486410c3a3fa431d8a190506112c7dd89cd0b7e0a1c5004655849619165058a1d14120cbc43a424b84962992296c6c91fd9092e0358a6b14be14b430e8fe90c7619041258fdf2c5e296a125c61d1fd2551c52d82831f760a1c12b824b04b20944aa08f6b1d6a3e947f58f931eda3f9c300859f038e426a296c52d2c6221d2321c4631ad210fc7f246418c7217847f4463f960e11847f2463b8e0e135c8cb452d94162a0c5478a8b14de14b454846278a3659b230acdc716b117fe30a85ff1a22354230acb4116da0cbc59845ff86620ccc67145f59d6a278474645e1947a4ce4b9445db958e575455145798cf215dc954456d800a147428f8d2c8aa74a04647452da7a24e9c454450597ba547c57244fb800a4e344a084e90f761af49d38b4289d300146a09139167d136e66f8ce50d7a339a249c51f273511ee0028d57128233a21bbc00501422cea1b6c1c91ea90dae0028b84827f5a8469840f181e25112071cd1d06e634a2017d51308f5009609f82e9004a2f6409f802f05b200940719629198d00be09f802501c60dacaa8802f063e0d72017ccc72aa2332c616802f19910dae09f80e3004a0db43a08311066e0824785836b0ada256a1aec35d1fbd0db66658311027a331c61683370412504c181817301f2332428f872f222905ce269817286d71d0429284d306220daa0b9c7c922c904fe09f802581c605cc67a874f004a5ca20abc46f0ddd0096012800506da308c88f8523027a00141bb896918de32249d3815686ef00143a083190eda1b7c64481011c310db60028c232e4a00941b6849306ee2d32249c13d000a4f8c647436d827a00141b68c85236231ba1bbc29909d10db623784d90a4614c400284db0e820c64035843106da321464184e90142112c22a837688630014647436d8a460db20b9c0e3086205cc174818101c652a461d81810dea0b6409e849318664f8c6694493827a124c618938f0dfe441c796831118411246722844181ae3a320b9cc3501c610c417480e308620604071813d29520b6437a810102e64f8c7968d9d183e0c442208d148863124421844bf9096336a24dd6a11a6d12460028491097e126c6484491800a3244248849a897f135c25f93c30bc604cc9c584e9800a3214268d6a1190d12fe0028c91027a00146428c832d425d14643935d1911126e002851f00d6212c64244938d922f6c9194491800a0094647813d0a5e001413f851f0e5e1afc5e88bf7092e124426588a91906419c401933b2cd1120631e86e688ff0a04035445d86c63cba218c00518450dfe2188f12869f001464240e381c60ba422e40e381c60dfc22e834f16350dae10483372106410c27d895b0ab21a9c36b91652e8204341b5908e869f11fc16c817b198e2f64665939d098a0cf4b5380c9052a0b9c9528b7b18b20d3c630447f82f6046c292951309a614dc4b1956d08f70cf4881445d81c60dfc09f4411a7c60b621bfccf5180e04121bbc6ef1d110db623784d90a620e942de8fe70252126a1a7c5bf05025bc2196c00518dd0c5e0028c8c85e3053c85a40e381c62f640718005179e0a860c08c3a81c7038c09f82e9027e2c6c4e184f70292258c4ba82d919963324616851f020211fc663413f800a322a071c13f01c60ba43818af716422c7c58784d11166211c90894a905b1)) (q (ReplayFast.packedGroup 6 0x3a347228027019a3ad2013ce450146066c7f38027039a0622013c027074a3fa40cd8fe70aee028c02a8539121e3fac1e2886d10a2167c33585f903fe118c203864e83ff028c0ff828f16e907fe14580a2804f028c0738e8d1fd2015429c802708cd066e0cd8e450146039c74680551bb2376c0f6869305b60ee41e58f2f1ef204a439193b48337039c7468e4501463fa402a819b004e0b6a0cdc0a301ce3a347f483a503fe066c7f043798d120ea2051cfbb0d420dec7228fbb01ce3a347f480550a72028c12391af1fc20de41f5846681470dec72280e71d1a3fa47dd80550a7228dc06783f901463ad47f0846708be206ca16437b86f6039e0738fe900aa0d9e7c58003815608ac7b682191f4a14e472283671fca095441e87d120f20ed4055822b1eda20f43e890790fb608647d2890f1fd6000c0c440e79f163eec72280e7008a029c042830a81cf39147f48fbb1eda073c41e87d910a61f5c40c80550a7202ac11f8089014e011c7f088ff1fca039c7f585891fce19e4b00896f01a614ea2d1c26d1d6916264ac830a81cf39140e7883d0fa21f6c0734401a16e000480c43e38afa073c3ec885301a6517c75a85a31fd50eb67b6857d1c8a3eec0e784670d0e3fac1648fe12c02517c43787d3030900e67b68fbb135e3f842c485390d1a119c1d2842b039e185c04a9301120200e43e8850d26a21f6c83c885701a620ac75a84010b460f8c7f590b72c220eb47d245c5825652b2054c1c1007637646ed80a91f4a17147f381cb1f2601642edc12b00f20f34ab845c58bfa0f3c2dd846708be535402c86690d12101c75a8f931fd6518cb9e8b708b7700ec6e0458f87e200e22c5c449124512bea178466875b097c7c940e7ac223e4c06980e684ab3db47228dd91bb6070478481c50d263e4c231846704a616acb5d84af073212f439187b52886095412883ac878b19aca2843b5a8c63ad21b3cf6d1c8a37646ed842b0b163f84023836703823c240e2964d0b1e0f141da8f9329ae16ac25790a50e4617b4ab8828b29250d9e02385831c8a20f43ec879b0892114c83083670c45162e7b685831c8a0e9c1f888ff007220640e288791f265afc2c0c2551fd507fe72281ff1eda39141d280550a7216047f283c11fce3c240668eb5121e3fac33592868b0303647224379874a028c2c08a871032036c1bc80cf10f23f9403f8eb50b163e922d1c68727dd0de6019907506f1162e1e782671fce2d947f5453b93d63ad225cc0d71c89106e1338fea80fb01f402a853908363f9c57087d120f2033475a890f049a3fac85b8fa488371a4402a85390b16357c7d280cd08c63ad420d863e83373db472283f9033600e21f5cfbb00aa14e422f83eb019e3ad21f5c03f00ae50b40f98078875316940f98bfa86f707fc74643678bfa3e92073c25f1d69009e3348e4500aa14e406c8fe50d261a2c7f58027080e117a013c5f91fce167c7228055004e3f8483e8f6d1e1220f49ef87d0804f17e42cf8577004e0fe41d49695137e204c40c884f10a221e4438864b0c3e171437f85110d5e4e8203ec07f00fa039a16dc53908ce086a164c595258d044631a84b9238901565328f8b00aa3eec722811101561102088ce4500aa3eec1648e8d05b61acc72282c91d1a0b6c1d280551f7604446ec8ddb0bea034c7f28f2f1d6a11542a18085286a029c7f08209000e010c02280cb1dd23db411f814d2d9e073c84386351202164ca6d42db80aa3eec16d830b81a63ad216dc2db00aa3eec350845902220214053800722de032a16dc0551f761a8408882ef01a63ad4042943517ca029c7f08feb008a3db40e781850fa241e410494831f490b26722805503ff035c7dd40e7a4b63ad202acf8b01ce02ac7468a3b00aa39140ff845b043507fe72280e701563a3402a81ff1fd21a4410dc0d91fc907fe72280e701563a3402a80d91fca1a4c147870307f23f8483890be81cf0a2c02a40a387ea0fe47f283c31fc1015608882ef1bb2015456188e31546239451d83eb08963f9423383a5014628b407383c3079e0f347f08fe70af616ec2df8ac503fe086c119822d1f4a3a347b68099013e071c7c982551fd6180410387e90faa205443393d506f61ae47f687210256409a0ffcac3145a16fc5628aa31fd2176c1fc866b0ed61b847468feb2ae6095477e8f6c81cf28b45518ac308963f9472280e7046608b47468f6d033703340e28eb50313094c7c940e7945a2a8c0888dd91bb63fa42ed87410ed638dcb64852501ce0c2c0c48e8d045620cc78441899fd202541fc914b0489039e10a82191e123a341e0853a814701541438a3a80ab0154a12864080ab044417780a3043608cc1168fa51d1a3db40c4807f00620b6c72282c909ea13dc291852128260c2ca9e898d04a2095c7f08f931d6a0d9c2c481ff00aa1fa43c887d501ce066c15782a885930b6c72282c902664e4216dc0a3045a3db41198e8d04363e9408882db2826096412885a285b70b2426a80a304663a341168f6d04363e9403f811105de151c0ff87e90faa2b840668fe71d6a0f041298fe11f2607140c242c9814608cc746822d1eda086c7d2828702220b6c1648e4501b203347f28eb517ca18fe12985a39fd61f747c942db8c7e08b47b6821b1f4a13cc29194132a8e09447c9825904ae3fac2128eb50c02168c4a8909b038e) (q (ReplayFast.packedGroup 6 0x3ad474683a5078202047f082030fca2a1a001c0a91fd2025c7b680031f7608fc33c8fe703ca2dd40e783788007025c0018fe903c23f9c054866b0b01000e22e8fe90152009c0028097179e09140d98b9f0b0219ac3368fe71fca015400141b3804e00145e78245012e16047f480a9012e19ac3368fe71fca015412a40a9812e02a40ec80a9038206cc7f48fa50bfa009c00280971eda160c0ed8fbb03e6077c7f541f3850a1fc43f787d520f210020efc1e31c8a06142d141db8382009c0ef82931c8a45241d440a980d6076c7dd81f31f4a009c0028fe9012e086c121821f04da3ad4a3190790fde0a1406a80d31fca02a4722421b9fd241c47f0878f01563a320f9c0971eda076c7dd823f16ea073c0e8821a83b711740d941d785122dd20d9c09703e606cc0eb81dd03b639140c28eb504da009c0028695191907ce04b81f31f76376c6ec8f2f026604a409a8e4521a2034cadb8eb4843f090c34a896d28fd086e1bc8fe683e717e418b80268367009c0028bcf047e09140138005179e3fa414583671a8d06c62d59452830f0ed47ac8e3303a63ee209bd67b009a3d3c2034097826e0b9c04b41379f263fa404b81c1026e3f9c2d081871f7619e40138005036506ae0138005273106160698fba826f009c0028097030e3eec09b8e8d179e091c0f984b8826f061c7dd8fe9012e04dc334866f1fd607c47dd8027000a025c5e7823f04ce1b0c75a41379f2604dc0f98e4500a23eec0138005038206c414241379fd23e4c7dd81851d6a009c00281c1179e08fc4f08027000a04dc20d4185838206147b681f3032f034c7224185804e00142c182850fe21f5498081851c8a206c7f04187804e00149cc8096825753b43c240e1874a119a04bc0e11f26025c7f3812b1f163eec0e585a11c8a065c22081cb16ea01447f48679123615dc2d08187008a087cb3d8fa50ed63fb42fe87e3176e21ac95441979fd23eec33c821a812f03847c9812b1f763fa40cb8e45012e01ac33d866f1fca01f47f54097832e39147f48fbb004e04ac04b8b751eda091c0d58fe5079e3b7a0d5c2db074a0f242c78fe0832f04ac0138fbb1fd203747f28005012e04dc7f580d327de3ad209bc66f07c5025e0e181c91eda39142c888f32ac2025c7748fed0be60f241e88fe1091a065a095cfbb1fd219a40958711026e3f9c2d085770396171c43687db1f160f7209bcfbb004e00142f1809716ea04dc72281ab0d123f941b1824301aa1c021b1cfe51f760b6ea6a80d51d6904de09b809785ca025a095cf8b0cd204ac7f385a11f76072c10d8e4508823eec7f381cb1fd215dc2d0869d0cd20b6c1d285c9015a214c2ed8fa485b73eec06984af1d69086e7228fe90aee3eec7b68ae116ea1f6412380d310a63ad42e494352c0104ae7dd8027000a04ac09b8e4503561a247f280d51d6a1a247f285a51ec23f8410d954d004e0b7c3448fe51fd216947b08fe107e200145cc421b96ea3fa47b682470b1e0e94a6a41ab9f762dd43348027000a1a647f583cf0f263ad40d594d5007e091a09bc66907c63fac344803882573eec7f481c30392025c7b68e45055e0b4c15f859111e63ba47e88fed01d615fc0958eb91fca3d847f083f108f21eda095cddb1bb20f3c2f8813702564ea20e2c03f2a6903860e280e11d1a2dd41448027000a02845cc41c59fd23e4c0708e8d0b52086c16d81c5039a3db47f385910e4a55847f68ee91e5e0d8c14b82e5042a42447d289971fc116a610d8f9305b6376c6ec81c5039a3db47f38ba90b52169c7bc8f2e843703847468f9305b607347f3869304351806383937b25d9086608d817881c3038410c80aa836b2e840028a2e81c318047f48fa501c20a2405540e19f26009c04a827b052e08ac7b680e1038a0b6a070c00517422e7c289845301c22ae40da80350fa2229a12cd2ef04b247da300c45d0bf30a2c0138005179d17d62c890948bdb114448a45db8bfa1f8a2ddc5b31ef1167e2d0857d0b8e50048f145979116165c0e381cd1c35165e7b48e41038a3e422c4c46f17851186132862c87d711841f5453b8a6e4482230c0dd01ae3a221bec3f106f90e7e16a839e80bb032c02e9098885f12c427f878487bf05f41ef4407aeb23d921f5cdeb01b6393a02dc07909be016a02ec05d01950f8e8429610879716ac3948734878b016401d85da876b0ed470d81d51ed10ed60e881cf1c810eb61d284608753160c837883c87130e941c4437b8c4641dc8564379a8e639120f3c1e70f46478a16dcf8b1c89079e01890ac8357015c03c407d879e0de202ac05903ce16ea01cc0dd1fc9009e7c580271c8a00e40ff8e8d0436009c01c807d0b2e08b434895410c6e181c02a92e92336451a02ac039004e1a4403e8597045a015429c82db2a822f4c0d581ed89ba41620d5c74f03da2eac3e38ba9035641c41d282af0e221b840248fe11fda1b3c774407d9c8a01f47f2837b01b23a321bdc03903fe009a03ece451eda00e401381ff00fa3a3216dc039004e1a4402a853908cd07fe11980aa807339147dd84410072009c0cdc2390155039e513842f145100e67228fbb08823eec722802700aa039c1d286a11eda3eec29c80391fce0f8c57040e79f76009c02a86a11c8a14e401c83ad1fcd009e0138fe501ce3a347f483f514bd009e7c5802681470f0483e402781ce) (ReplayFast.packedGroup 6 0x1426c816703da1cdc2e3833106a60a6418582830f520d54ae68a7086a70cc400291c306a659d453a41ed8e9e420422d8455171a105a0b3c02702ce11ac192416782ce507c0be9081000a06141ee84e90a36176cacd8331117622fca6483a9107229240f693290ea1176e0028a0d140a132c10d44e9800a2a4c5078a4b0996445a0b3c6ff283e05f4290908108b611540b385db0a3613a419285ff0d8e47b2274c5db000a13a42fc833103da0a0cb7d45f9800a169450b45db800a1b3c33644e9800a0c543aa85db086f168c50b402783c200140138737086e470c53b4437980e1d3c002843705320c2c14194f914121b0c90c8a44886f1364936874f0dfe0014b9483210b8e1b0c52292c91499009e0028777086e009c2fc8a62804f10dc1928777004e001406283df03120cac531806901620014b7e8a9b0106032434b44378eee009c8b78437000a2afc54b84e90a36132c18a821b149d10de0c280dd2df9009e0028a6d004e148c8b195a70e6e105e603830b05061bbc21b4167800a283c5528167153d009e0028777082e298c19280270bf3061428a80050d7a52eca608a08804f5b5c06283df031210ac22d832b016201a42fc8026882f001420b8abf22de13a425c83150662543c52744178eee1dfc0138283089645bc3708e8708aa105c90e46e1800a1df437084090cd9009e013868a8eff1ddc002845b2dae1dfc18a86f51e561df4219900b0d7a1b1452a477f800a2f7cafc8a028efb001434b95f914211dde0028aa9004e328a14fc29f105a25aa3b9c5b91ea51d5618a97288ea3116452647378e9e2e3239ac2e503150c5e0c9831700d51c3e0b38a6c8e07051453745c9a492509cb6c43178b920d4c18b880483db2b3c56681ed14a11c0618a8a348df30c84a1246ef82ce17222edc331147a0a0cb7d85da8dc30cc4b7e86cf956a059c34546c3866256f48db46b3832e2a32350cad1000a354a34bcab5000a34e2345cd4f000a2b32336cb45000a286a32ac2d111f5193ea26947a8c973a447f980db1f7d190629c80248c7f0c6cb944623ae520c6c012461f8e9e185618f97288c271a5c54545ff8eea0cc419785ff0c2a2cac2048b348bf30a0c912835489d3001451c42338d9208cc86d40ab815622bc41794eb26ed124e37f813d09d2441c24980a119b513a6388874f0d7a13a426d45db82ce2ad22e4c2830b51171e002817d1412470c50e45a9800a195453a45a5800a16948b78a1c8b4b45bc2d1c005141e102450843a988960ea21bcc28306f20d522c7c283000a2a7c55b844b07520cc44ef4437800a28745048437142112fe25f8941014232122c0c197191d15ee290919c897f001428f84be8aef001452c4517933e001446e44b9967e001450944af96720014506447989ce300a183c711060d118609e8b248883382c78c81d31df1106e78a8e6901ae383a203c66b1c41100639c963687e3446c05543eb89965caa1f1d3f51cb90f7618a81de87a3001452e43cf800a290a1e4c6ad0d7a47b4531409d8506221488d8005089653f4a7d809d0df10ed68cc800514b2201c88d800527a2297a06ec00501b90ea688d809d07510d9e00288b5101e0d9c50343a9800a0d8ca7d8a570d922b021bcc0052c4d027630e911b013a20ac88d90b886cf0cc41aa43638c3a189a18bc43f24910c2e0028acf1596470c53d42db887e45b2167c00514bd0a5e65691c314e50a4e443868284ab14e40128a5a847314546044233981a247210fc87718a9086e39786ff15e9080e8b7832483ff001453141f3800a281a0f6c3312a1d07860028a6c83bf001451a41ab950624445404197800a29a20c4c2cf1e1d06160028a6a81bb0cc450340ab8a2e4dc2040c0052e5228fc0748a028073001451040278a2e1af426291ea8007009c04080ab052e03747f58081000600e41268fa51c8a08cc1168e8d1eda1f740c440dd8102096c01cce4501023ad401c80028157020401381aa8103009c7228fbb01a6037475a8fe51e5e060c0648462804f11740134039819a07fc74640279c8a000c7dd8039030a009c0e781d51eda3f9c309868d010100b61d285f0804f061401c86691f7600b47228027000a000c0cb8eb504da3fac06b80dd1d1a3f9430980ab0d1a3db41138fe70afa07cc7d24197832e3eea0c2c0390cd23eec7228027000a000c0e081df030a3fac06b80dd1d1a3f94a1a80ab0d1a3f8411382391fce15ec7d281f31ed906160ef826d005900e67dd8e450072077c7dd8e45030a035c746943503da119a0c2c02d1c8a16ac0c28eb503ca56da016c02d052200b43348f931c8a009c0028fbb039207841f18fea83c339140168fbb00061a1c01c402d88ba3e4c7228027000a3eec0e481e11fd6584406e87e11fca1e840168fe70ce60f8a016cfbb0392014401641e183be39147dd93ef0071077e722830b1f7500b623383a507823f84016806e83b712b434f41b3a05202aa095c665016e0644230411f81e60a92054c11f2d61025e00582a481030fac7198e7b01b23eda03ed1ab0255015631990f08007025c00182611fd2025c00182491f763fac337806b04923eec34a825f28e60202001cfe9012e02a400180551f7619ec33c866f1fca3f9c7f5807d04da02061858e4480ab000c0548fa51fd2025c2c086690bfa19ac3368fe71fca16ac12988f11756)))) (q (q (ReplayFast.packedGroup 6 0x6ac03e941f0496297c013830f1516275c5478a6f08d2145422581450e660c2c5468e0309ea4bb431e86650a5e19fc54283e109da1032185d41f13ae145423491bf0f960c2a187c08103560e441ba4081861e0c545e7802717f20c5403e824b02be02020d5c07d283e092c52f80270a8a4f0c1c3837913ae0ea416f851508d22a3c5468a8514de4c940d543a9861e26a21bcc07d070e009c2a2824b14be0c5c1bc8a6a870f009c7018655252213d434492ec86f303a41bc407d8df20604172870100fa0dd41c38a5f08d60e445458a81151a46fc4eb4393868a50821c3c181004e27d41c34391876a01aa1c3c07d0e02296c125837514be0ed453d849915610dd60c28a8e80fb009c2a280b70496057c32d807d09ae195492e96cd09ea250c00a407d8302092c0af8387062e01f41938a6b14b6009c2a2824b02be196c14580150a8602dc52f8379072249a4386870b2a461a541ba873314b10e4652f824b004e15141bc851b02be196c14580150a861cb41c8869506eb11ac2dc842b07fa0dd4250884114c50dd628d83fd09960f241ba4391804e196c2a280b70c2e18bc3ac943b116a0cacad7407d8302009c32d8545016e0c9c26c828b0a8e005434d869909ea43dc317862900fa17c21c3c24b02be0c5c1b3437994fa12645594367a34a13d422d80270a8a02dc906865b064e49a4145870d0e16005455e4317a6a6009a125c24b140e40fc013430b950218ec54242d1ada2009a0b5c73b0a4614c423784cd0dda2dac967863722fe05ac84342bda1f601aa125c17d140d08e687982d1057a45a2055c7332e69014e029882c804f009c17480aa84671ccc0a18802835f41449e34197800a3114b508afa815702ac29c830b0049064e31c85e11e8502ee2618238815729b452d80bb01561cdc6038a59140e1ea403540bb94da296c01380ab14be25a46038193251e11648b18737017628442d4827d05d628a205dc2e5071e065c5098a77066202ec899910a832f0dcc0cb806d01ba0d2c7f78387262e4ba41758eef1ff23dcc15b8a1e832f020c05d8a09065e130c1b98239010657f406791f11049064e947845922c610ac54a8c07141a0cc4924880506aa09f41758a24815702ac52f8197035e2a4456a8acf050608cc50e8a4103260c541d4880706f1064e5488a7f03264f12119cad5159e1874b6b89f908aa148454e8ac10bae0dcc8008fc1046218e20d7c1970156297c53581af14b601ac141836706c506be06483de832f02ac01381af15222b3c55b81970e1e28720d7c0ab14be29ac0d782331516184c5428a0b06c65b644544233835e009c52f80ab14d610dc4e8823304961024035424b8b1e2ac2119c31500d60c5c2d141af94be02ac535815f035e2a2c542885f0236112c9978362835f057c01380ab14d60b9419285a500d502ae52d8a5f004e02ac22c9081035e2b041c88a9d049611147ff92e921164a4c1758f7b200a393c0e98a32835f009c26b80ab08b2151c279908114be06bc119830b06520e441c9833114ba11147f9928d05165b2c7e185e504fa28821c8c4591a06135c2f1813322390c2e17280268467135c21c40ab94da297c0d7851b004e1cbc185839107ba274420b8a07066202acb7c86ad21b622a49248a6081570cc452e80ab155a293428d8232882f0f742358315140e0cc41fe8a610a3602ec24c924914ee20144168373010656941aa43fd952a126453843dd888a10cc54a4393941a281425c8645088a1b247ff931720150e4626b8c1d08b6178c09980dd07b6281c5309127071a1294885430b832e009a101c27d249d06be52f802709ae2b540d784592102151c27984570cba2a6c3dc8421088a12dc4898ffe835f2ad4219819714360cc49249124832f0b9410140ff921a37ca013c027295214e40cb81af0e9e03fc013818105b20c2c52986f510510d4e76593051e8d0c2e18d8a3e85330284b50813d115a35f422a8d64835f009c07f861519a5065e0cb802481ff009c67a81970dea0b640d780fe832f009c0c4c31b0541059e0a18e6c81ff009c07f802703020b6467a863f0dea576207fc5390c45009e0138c8f004e065a055c38f2652442c41c84a5117e49fa013c4d90a72009c0558d2f152226dc4dd8167180e5cfc5a3842b2d4204f469d93c7053211543df87c11aa2348c4108843106203ec6a2918f004903ee2de84cb014214741b98529246e247422183fd01fe03ec1c883930d821ac430c952a82cf2a446978d5702ce3514840941f02fa2d1cb508d3b08b2139c6a841679aae1af45488d2f014214e45488025135211ea055c0270156059c8c784d924da148c37f8539004a217c7bb8a6f23ca225424b867f2ac6569c14c8a810b7a2a2a0b3c0ab004e059c0c4425595f65a8c25c41ed9946310cae78b3a8313136493685230dfe14e40128a8313ae291c42f86c5179e0c645378895274e19fc41f95a7123a2a020b3c0ab004e5902055c02701564204a0f81670dfe14e40128a83151e291c42f872f0a361afc86d88a9106a44bc94f81891502132c9948375150a16f422c8a8a8313116c22a861282cf11ac055c02703da059c12a80ab014232440c484fb09262c920c4c3df02fa06247ec8e6e8157336c69680ab194509565378a8f13ae02ae39c80aa83db009c12a41679352009e0028a6d004e507c840842b0a42) (ReplayFast.packedGroup 6 0x5ac264971b1a5506aeb8d8c84832f16c434d4185900a2424833912f09ca138c97b417f86362f7a0b3d19114d1057618d8bcc820b49e469b409f99ca132408286ad013e136a055c00514c9026617280ab000a026453440ab85be02aa0a3c4c128d902ae17280aa820b14445fa40ab8132323a04fd41d06e227bc66d4099813205fc0c2809902fe059a04cc0990312041204cc105030a041400291bb10c2203c04c8a59020a15446b64099a376215c88d882b10aa20d43fe8511020a0014399913d053602ac35686af0d76298c30b82df06920bbc19387330ac6046c288810f23da507427a84f706e21e1c0bc88cf14c2232c52f80b1286a065c21e95930c36411c0ae8395072e026404f8146820b041416f8c9105be2f3c2a88c6f0992578c42b911b1056215441a87fd0692158c08d851105be2f3c399913d26e202ac35686af0d76185c0d588d913ae235c542810f23da507421e84f509ee0dc4541878702f2567430d83ef0162065ca1a809f0132102c0ae8395072e051e0a387948357144488d913d0d5a1ccc87383490236050c609938d0dc603e404a84d3283a18343bd878702f2065c0aec15d031a0644120419784b61e220aec563016e046c1a482c529c24bd40d18383048208340ae4193837607ea0bfc19303e605fa0c9c17f031214440028a35062a1bc452c4189800a02d20bfc2df179e0c540828c6f099205ae52d88c51909059e16f8c908283113c2248d16827f44c41ac40fb800a03ea082c2df01f70054645408185220202071c4cf070102d600a8a64815759748dd409d8cb60cfc18280818cb6483419f93570c5a13d40ed402786362f6400ac015004e21fc04e4015813a187c013809d020a0054a5496af09b206041d884f50a9e038c04080fb016a0c44035817f05b204fc30e80aa827f2dbc14c8c6a815702840bf873108560b64234813f0b0a02ac7c68455169d04feb5091cf196902d607d8105016a005207dc081013a52a407186f505b203ec04e8311004e05fc08280150142050409f806a8283050458581671669050609e8e6d186504fe35e861d1d3a08ec80a40fb85420272040cca901c6009c04e8181002a52a416c817f0dea02045ab95cf18ad02060408f4681c7062404e40ab96de2d740558b32816b01ac23c9728813b005429881410a46009c071818b016a027409f970525da001407d86651b122694b5088fc827f1cdc0a040fb831600144d185171b1102d60a08523002a009c071818b020a14c426c809d2e7e03ec0ab80b502d640b400280a1027e3a620b5c0150282148c0b580b5000a569c268416b802a0014071809d162103ee2158005169a05ac09e843127c6064c624893512724f1c0cb87bf0f8211544108843106203ec620416b800a2d0c1bb8254827f01ac64185bd191d038e071801505ca10c2071c105002a1c44071846b1699038e37c816b027e041400a802703561af40d784e7027a001407193c720a256fa0d7c015027e041401384e7000a5a844fa8d34835704f4002868b136226d4b5093c708961a5c3df87c11042210c41880fb13ea34820b5c015020a00146948d2d0d7a2f3c18a84be827f1c440828015000a06ac5a6816b16822cec28e918f027d05aea0f8105004e0504190816a8283041400a856d016a050413f41ab802a041400282d116821be40028b3b0a3204fe425866c820b009c09f818b241a04fc04e8027002a00142a2834f09a204120c9c00503d902760138be9013904fe16f80270a8a00540028bcf06420c5409f865508d6064c2dc85e30a2e26cc4cc8985134a269c1c78373085a130c0a187331cf2207c1d5413f802a00140138545027e34ac168821f03b904fe00a80270a8a08cc05a81ab08d604fa0d5c027002a08cc0028bcf064202d40d5813d0a8a08e4b508d19035e244211cc015046600145e78321062a057c1b34233802a00145e783210ada0c54013854504720b443368b3d164a0ddc21982330972043c3ad938d06e2563a119c14307c214ac234823323a508e600a800505a22cea10fc0050935077600a800511fa064c5a1413f800a04fa0d5c5452d421a5a0c9c0270a8a02dc11c8654816b0d3c00a408199461af410f407d9d3e3acc1588eaa802b009c00a808100fa377c5344081804e01f400a80810e6e02d40c585310a465c1453488cd1b1102d693b8a688103009c03e8015064a2fe43594015802a187c03e8027002a05fc04080b514be062c5358a07148601ac52c851b0e660514a7e88a9239e0cfc53087890c7a23aa05ac07d004e43a400a4081802a0c4451a401594b6009c03e808106460c9400a852314be064c24f842b148601ac1418359101220bc0d58a612b4e29742de964b0e2a02d40ff41ab85060d644028a072c5e49220c9c07d010202766038324802b148c52f8bfd22c615141ee853114c20f84530818b24d21c2c25884bb095a18c43b486ad016e1c44903865b05160cac00a86950b1a548472a86f7041a055c1a8824125c606540ee80f904ea02c452182bb0ff220d49249295095d020639b802700fa0c5c0c98be9068a0e4c81d80810c7a02745458a4714162a3c33f8a8529fa1e749f4409d868a40ec31e8393010206ac0358283013a0d6434b85c9100906ae50d809d142d064e1678a828103112c2198ab080fb1be40d58081063601f40c940818102)) (q (ReplayFast.packedGroup 6 0x339c672958923be027c61b4105805e07b40028305192200bc002810505b63222082c14709ba49e405b94a5018602c41a1802f0236144c0028d41020a13048109365087a5cb4668885510ae312c6a6863d106a20ac42e82e3014a01d469580a103ba2f3ca3f86e6828f49e4a5280b1005e144c0028147017e14f442a885710b220d482b882106420c3c3508d211a7248441d78c4d05c62e8a187c02f24f252940588005017e144c0a3853d10aa20d4190872f063a0c3a190c0051a62328c9318d1a863b144c18e853c861f144c0178005028e14f442a8835294a02c468f81050ab634aa182c02f0172001467384db19ca56248d942db8e5e0c8214ac32b0aa507b617284df005e00140f68d57189e19f46a28d2f04ab144c3ab41ed85ca084c26f802f0a2600140ed94a524f202c412a8d39087a14fc42a8861106a1ebc14a85e303da34b214ac02f24f2001469c94a501623484142c55b1a59095612a81db294a0a144a280b124f219a426f802f0a26001416d82951a4a26744d0843d07ee14fc324864710ae446cb3690072cbd0a56270829513dd0b6ea5280b124f2137c0178513000a311421e853f10aa218441a87af05b6178c62181ed8142037c03481ec85b700bc93c8005188a52940588c410ab6310a142d4a5018602c493c83430cd2137c38880b9005e046c29b8513000a0b6c6268d43136226d469c8101087a22741fb86cb0d7218f4324864710ce1fa43f88bcf0402082414586e71b9e55c40e085e5109a0a147cf42dba94a02c493c834309be00bc08d8513000a0b6c6988ca3087a1384050885510ae218441a90e710561ebc2ad92bd1a3601a42f181dc85b700bc002867d18450a561b88857091a446cb834279988a19f469c4213805e0014172805f042635446ab84e71a5d084e93c94a5016202e401785130a7200142318213135a31246a78d35087a0fdc7f2853f0c920a6442b820922363ea4b36965f0afe1ada109d4a5016249e4017800522020b6c42a41eb9a7e312433e8d4e83b7001401780b918dd06ae26f86510e0e5a040ed872a817f113cb3040b9828600bc00281aa80bf00bc29c827f1f16000a017c05f07f602e402f8339005e02fc0f582d9129205ec08d874d09ee544c8d341eb8202150492040bf81720ce416f8c20805f02e40bd811b00be1d3427b95d32d660ce46898993132a0b7c61e867d005e0b6205cc05f0e9a141c906817b0236017c1a0817705be19d417380b10e9a052428384f72ba65acc289806b03d6132405c82d91ca2544c8808453277a21544bd91b9106a02fc6348d5b196d07ae5c981af85020d8418740b9a1da09e202fc05f067205ec16f82e7042602e40d784c91102215c42c9057105e07ac90882d9052a4d1464042958a4a134c356848b22ba0424197854883d70ce40bd833d052a2efa0d7c2e9067205ec19e829517dd02e610982df067202e40f58c8081730ce410982e905be05ec08d8d13132630f44ca867d05b206bc05c89c284270ba416f805f060a084c61884c91102245c42c882f0e2e476c5de4213867205ec08d831b05b23cbc292951306b60c7c10989ca860b050c17482df00be05ec08d8513060a220442b90e702b203e412a89c309ee0cc418d82d90bce544c2b781ae8663017c12a83051102216441784c905be245c38b89c309ee05ec08d892f005e205a182c2e905be017c0bd811b04aa270c27b8c3106360b64a898973035d07ae63f91df1841075e61a93bd19ad06be19e83e280bf0b9c19e805f04f60d7c187405f85be017c0bd93f50236434c0bb805706620ce4152812f05d214e40d780c9293a2eb40b380750be611947908f011e723b24158945c835f0b7c02f817b27ea046c869817700ae0cc429b81eb0a020c1474a405f867a0ba40bd811b0a6e07ac0bb850100be094c0eb8f0d2c5638540e681311e81017e0bd811b02ee032402f8bad0a72118c79e405f82f6046c0f581770192527405b93f521a6030c011805f0a020ba429b85392bb604c402280491e0e06bc3f980d701b65d4a098c5f309ba4ed202fc1eb0a0213dc0bd811b02ee4fd416f85370a72063c136805f02ce03247fe95712a26137409882d91ab211947648f391e763c5c72781010ce607545be4331807e3fd2197cf4f21220124a24432988ce3cf2193c44f087a3364b018cdc864b385478d832381ae39ba103c5fd20da081a190c881063b0fc442b431b820236c216dc06b05b6321a18bc1bb04c2248218ac281061f11747dd430b838e167a182c2e70b890bde0f183c485bb07941e54291802a3f9a04ec29101390b460138024830b0a2c0c24037856a00da162c02727050aee01396bc8543005446f429b804e0b7214cc027065109fe013832484ab15c417b424b8e7a27f211cc027125506660138198846700548a8421f804e21ea0f9c0271bb507b62878f2883bb10cc79241db8b962c120dbc475127906be6f38e76830b0c6473f417f839606da0b5c0151f75059e06480b725e5009e0b380270642077a0b3c027063a590207dc3310309009e07d8005004e29aa07dc0271922009c0bf40998156322a013c0150132299404c802701f5057650e8005168d026604c831503be057204cc0990aee05761d4809902ba31ba04cc1670132078404c82df1926059e172816b065e00140b3416b85be296c0a182df05ca) (q (ReplayFast.packedGroup 6 0x29942868a6920424f4c42a926101ca47540638a16813b3df4040c289010202740b982df0c8105ce04080150421051e00d800d014e101204ec2e905120b7c04e41158666281a04ec081002a0604a54836505b21bd4195833f028e14b453540818512045404082e11bbe02740124081813a045404082df022a0274027818b241a05cc0d78d9482e7062c9068173035e364a0b9c18b241a05cc0e181af18c1070e35f878100d505ce0d78d08822b299404ec04f05be02741748114813b377c0c591cf241a002452c8a6914d602745268a5108c610f496c4115801229ac004811514d24f4c9dd8a42822b002452c409dacca1afc45795a300d5013e19b804f022a1d0404e4115866e013c188811482b70b4cb1d414f82b6053c7c4836c82c313249a296c71141039656480e5159d013e19b83110412504cb57804e82bf3efc72580d71d21056e0a78e25038638c20a7ce391f123d7a0a3ca5514a65bf452b413b8d4e552a027c13b009e2994040c2df0049013e0a3804f01020c4419b82090606504c14482e928b605ca0a3c13b05be0ba4535851114d2290c26493d321c504ee188833b0e8e08249ca8303029e3e149594105888207440e78e1281cb143493040818512020204ec31104124e5417883028103009c19b82091f9e543416182c1057e4594247823f047a133c16440098102050c0048368810331fc004c2df01ca00240178081277a2bda040c0e500120ba401789dd16a90026072925505be0ba405f8009277a075c61389331bfe02740354009a4aa02fc004897712e6020466a4009801232a2072c0bf09a6095463940df805e495c58f40c7a74e308205fc0bf05be0b6426085130a7a215c82b9211018e04f4b8d8c26817f0b6426080bf027a0ba406f810126f232a206fc2e905be30c205fc2df05d20b640178b0901be040405f40df805e2c2418d8b32817f0b64260804f0e820ba40178af3272a2d5409d93788173091c12181a5219902de009824e809f0b6402793730171013e05f804f26aa0b6416f82e9186202dc61a40bf85be30cc289804f05be0cdc05f80df0e8e03945e3831104124e54181814f297a4c1c96d866518b503963a382d90a2604f419b80e5020a1994983870b17820c44104895a820b1d1c19b8bbd062208244ad870b25b630a206fc0bf009e0b7c61a82d9027a1304289853d10ae439c88d8bbd0622037a072c4530982144c29e88571056028430e930301c9037e104828901bd039626085130a7a215c88d80a10c3a23a43a99378809f0b7c0278c20817f0b7c05f40dfacda3e1c0ad40b7a042215c05b8c32818f0b6416f82e9005e02fc080889d0d8a2c7a05fc02f15ed02e616f82d9005e362a038c0c700e102de88d85130d7a436a027c2d905be0ba418d938f209630ca017c1db24f2076c05f80b9005e0014027844d192202fc269802f000a017e12a8c84809f02fc269805f016e00bc0028d55009e34ec4408525087a215c4158d2f014225ac1b8848901f22ae205fc0b901be2ff405f40df809e158c0ed804f020a00bc00280df0a722d8c0588747068e32244408859105e215c82b8855106a013c017800524220394626843d1ab64dda082c0df00be00bc0028d411aa619f462540df83b6013c0178005206d013e05b802f000a26e402740b9817e158c05f81db0a7200bc95a870b229e037c5b18347029a02dc05c815f000a099c6e682a90032002c231825b014e192c19a88010fce0414224811388a634a2082cfa910d23a5a06fc005005e02fc81b81da817f00bc00280b71925017e05b802f000a017c05f86fb137a26e402782e50226313c6a28aef1a5d02fe02f84df023600bc29b8539000a037c05f96ff0e0e2d8c8b38589016218f41c6841f020a353c12a8d28820b0014229910110aa20d42078d3909ce349206fc05f005e14e400280bf2dfe2d8c06f81eb017e1c1c2148005005e017c05f96ff020a328c2738d42820b017c1a3814d000a00bc29c8b630162114c8808bcf0412373442a883501be1c1c8b3863d2dfe046c26f853701ca103c1c6966b09790396002827881bf1c1c06f40bf842602fc02fc4df016e046c05c802f000a26144c38ce90e0e041466f846f064e2bf413f805f01ca3f94b6a872a820b02e401780b7000a33a493b8005005e02e4673867d05ca30da06fc027120902de0ed80bf01be02dc26e8775005e001402789b304aa267a06fc1050eea00bc002804f134e408442a912f01bd041605f81da81bf13040ed8775005e001402789b30e5e2fc449b80272c160b9414a40b783b649e405b40bf805e001481140b7805e001405f80b72046076a05bc5130a7e21540ed8775005e0014027818f134a52941a180b12c160584b4e8299090226aa038c3a100e1027e03691e6809f00bc0028c93005e07b408d8537000a0414269809f294a49e405880b7128a013c3508d390dfe220421e885510ae218441a882b0f5e051c1428d211a5a0284ae3896b01be0e341b88069214a0f6438f848c828f220443087af005e49e40028d39087a5294058851305c634b40a38ba2809f134c017800503aa477c02782551885013ea529279016e25141a1802f0236009c42e80a5009e009c29c8005017e117c7f241d589a600bc00282551a55013e071804f216a471a0a3c0a12426037c0ea8c68813f00bc0f680b9000a) (ReplayFast.packedGroup 6 0x84c00a8a8904fe10041684141809e00540898d27028210f469292090821044e089844b00d5044e0898d268823013c17880b31909100619393ac82e705cc208865d0a8105ce0b98015009e076a0b9c40102e6104432e8d74882300540278fa7013110360028a6088170a2403544058cd2111c21d81d7080910261a1827e8313114c21f8188880b546421d8d248803196c332801505310d36645843b190d062600a8b5b016634ca07ec0bf059102ce0c480b3000a1bc42878a5e81f7035c73040b38aee02cc07d874724ba02cc2bb8005080229ac07d8707002a0d3404c806b2cfa298421d968710c2203c07e82eb144110061878576816702cc07dc005069a005404c80fb14d902ce2bb830f0aee00141a682c9002a02645358a69099246ec42c8bed105e02ca1fec30f158d0fee08480228593013c1fd800505910fee0138c2287e30c9c3c343ef99c2001453c43e7805e02621f1c005005e352a169c2d3057e48c21eece851cc60ad474e41519dba3ed415a8fca801305440044147828e002208bc11700110f2e1f380088793276400443c78dce00221e2d59900110d461a88008876f49ec004405580aa00220c2c18500110ed621a800886cf0d9c00443afa44e00221a3c34700110eaea96800887531ec400442a1854200221cbd3b300110c6e18d8008872b18ac0044237846e0022116c22d0011067e0cf80088347068c004423184620022114c229001108ee11d8008846b08d4004422384460022115c22b001108be1178008844f089c0044225844a0022110c2210011087610e8008842b0854004420d841a002210bc2170011082e1058008833b067400443938c520022145c28b0011091e12380088483090400443918c6600220d0c1a100110e3e3178008834b0694004423d847a0022072c0e500110c4655d80051a7d02e605c80088423142484383ec8297052c01141459ba20c4207fc1450421003e00780fe81cb003c07240b9801e02e2060c00f01810c5e0078316870f003c1f141b3801e06ca1c1c00f0a750ae600782b882ab003c0aa4381801e1b4a1bcc00f12890156007805486ef003cb224375801e45e2052c00f01490db6007952686d3003c3164367801e548a1b2c00f17cd0d86007929686bf003cad6435d801e1b6a1adc00f199d0d3e0078890868f003c7a94341801e475a19fc00f26cd0cf6007957e8677003c8c44337801e53b219ac00f261d048600781208667003c2ea4331801e4b42197c00f0e7d0c9e00791aa8643003c8b5431f801e1d2a18ec00f11710c6e00790288633003c2b94023801e008a18acffd029d0c4e4fb881719a50c46a3f8694861f0c640044305855e0092178cb3b000a283a173c3a50bdd0b86817910e85bf0dac51042db80fe266a16cc0151402288c5198a31224628b2164c02714850b0e9fa82fb24610b066e18dc50a110a661608299086610f46b742c1887e112c2298d68853335dc2248d6a852b48c40b342898c620022143cb1d04fd0a169d8800884f33c1479182b31e8d09562b496628427084c027894c849f1a4409e4245850e0022121c00511dd08fe441889a842700144664209880a00220efc23f0011069e007819126dd06064468008801f003c027c04f001100861048008803b090c00440178696193c799400f801e008400e8017129e0014a6641638696193c78a413d848a002207dc0fb245502feb568f048013002451a800505d22f3a004c0bf042628d400481df000a2f7c0c086f512763d1a004c00917b102fe51a8005179e3df451a800904260092004ca35005e2b945ee8a35000a2f3c1098bbd017e2f7c00491df17c243f451a821317ba02fc5de8bdf09925a3435f9308817f00145e780bf09925a3442c882f10ae439c42a912f20ce04f4289802f049e2f34282915b17c203e40d3848b06561ab49568162849f00145e780bf0a4a1324b468859105e5b6c3a0831317c21bfc26491e10e2d084e51a800505be2f3a108c33308024a620c0c181179d083e397904483db3ad40b68fde83bf077ca548bce83d72014406883522be4f9a0eec3b7078e12f20edcd27000a2a8a0ebc005153d0756672800514f9073e0ae8acf2b722b4a0e1cdcb1bc2074c6d441af9be639d40e98e9882f73e04b2f415182a2083c7684173802a0b445324161aabe461415340ff89fe13e49d4873e81cb1cfca0b40df89a64244a1495352669031e2c585ed1ac611146b7409d9d6203fc06980d71cbd025e0128a428103025ca02404f85ce037c0278081013a2e0c0a182df02c252a42088b76813b0b9c0278081018e027418f80e5171d05861748b9281cb2e0c0ed8ad724ae0d74a658b96818f020402780c681bf020404e40c7813a00241738b8e813b0b9c510408185be0ba414480c7013a02040728cd501be0092072c04f18f90206040831f013a031c0728147063e18c43b586ad02e605840124173804a0c7c318876b0d5a02fc28984c91d6e1ba429e8859105e1c544c18772822b00bc01240e5862a01aa063c09d01020c7c0278cf501ca04d4096817b14b2031c318876b0d5a29945348a6d0992045475140c78382031c2928eb709120a9c84896a9148503960408cf5013a0c7c0e0804f06ca0cac52c80e50c621dac32c86ad04ca1a542dc8a6514d24f4c2648719112e44bc94c8a6c81cb11fc78d40c785b2))))) (q (q (q (ReplayFast.packedGroup 6 0x65a068c2a301a2396406d8ea081a3035406840af88b21974163802101920934131865d009e151432784590d3202bc32542db809e0bb216cc4d90a8d0b1e213842509564d7a160c02f14450ace645802f14b5017e02782c914b6323ca578c8909a6017a11dc36b05b108de109804f04fe08dc8fb864f002a013c917423786620d2a118c2ed025e07ea112c12f10e5084639384830de906f60eb82c882930b0410841139efe3bcc15b901082233d5c76b82b71f5903d67af8edd056e3f2a079c2c9004e375c6e482b31bc5024601382ff01ea0a92015c113046e084c164802b071e04440488e9b0d0e1a9419d802b01221a1c0a44091822200ac0898231004e03cc2b0809122ba0b1c1e383c9025a078c0de83831e2d06f6118811101e61584013809122ba0b1c1e4802b078e078c0968322812304440158289009e024417d827e8123013c01381bd05da044407986a70d4a1aa40488225046e08ec11882c9002a09cc3c681e503c6076c32782ef05b6060c16841bd822203cc352802b037a1a34353827789be1caa0dec02b022203cc354925d0d4a15840488113046e08c4164804f08020bec17583c881e70444015838f0122089411880270426013c1b396591d8a09dc0de81bb2cd60bb415484df003203cc868853301951006327834b1fe23bac15b8f6e853b0a7476e4111822202441f6c015079b013c0c143918c9e56ca088c111046e03f21bcc4a9096a04e2088c02b02220de409783838512013c13f82ef0d1a089411b823b04620b6e7e28f5f1d023e8471c82db15c10de602780150122060c097832286530c7c186432384760b461918e14822304440a4c12d025e044c11d823117d50446089823704620b2408882d11eb5044611b81130476044473981491e01044608982c90222044c77842d19f660ac476d414981ae04cc727402b822608dc164802702920b44015837906524eda1bcc02b05a205240898237047608c401383791d2e3f0c8028f7b0b26550c0e889fb0afa3f3438887d92012214c4494379a76e0b22015c2d10056052404882370592009c00a804f030609e4194c7252a8500ae1688149046e009c164802b05d6550c018c1d7025a09e2015c37900560b440a480150652164c31a8609229900ae168802b04620de4aa382252b6e09cc0278015029208dc16489c1017d00ae11b812d1e0a04bc096801506f201ac2338237047608c40158105070500ae01580311bd237bc3398df0870704bc09684dd002a0e0c80c85750afa161c82c93af1e7d0e0e02782d104fe0bbc11287d120f20e0c31a85f704023c421c1c4dd002a165482c437985a23f342c98149065308dc16481d7047f04b413c82c883af08fc7b381d71fb90b460a48091046e084c164804f0ec60c3c16883018c9e0d2c7fc8f7305663f5a168c391139e0152160c2c11ee20ad47b142c1856e0ac47ea42119dc23b3c1598eec8293024411b802704260b24027814913a6557c152915d054e006407a953d0d521d9c108864f0696076a108c53500aa199410841db9ff23dcc15b8eee8293024400a804f03060c3ca9e830105f60bfc08982250462009c00a804f2cd6406c154801301e60524a6983288293551c26f82eb079206fc3028fcd04e216542c9848d1b0a14d4aae40e39dca3c12048c04f029202448b8827e81230524027809101c502960a6827e812302940488113046e0b2400a80c908c604b40dbcf7b1de204461588fda81c7529413f40a58292013c204838f012205241128231009e14dc109827f029a0c3427f8749063e3b142da85ba8123052429b8113044a08c40138015009e09fc048953d20360aa400c92790582149c0db811100d502460278231044a052413f8301029a0d0c013966b0a6e084c00a81db0122142429380a50236529409a80c301c502461a181db07260fb404894a483b719747a540e383b6038a0b7c04f04fd05260898237047608c43b187610ece0c3c1ca816f0a6e009c10982c905a2274c152915d054e006400581490d4e142409a838307da104c19dcf7b20160adc77842d185920b44099812d1bf60f7406b815085a33f747b3812d03af0adc771416f8722084c0aa840b072a0a2418787670ec21d8c0eb8113046e08ec118804f002a05bc06482a308ce00bc321840307860f34ba08aa1212e296a0b7c02705a200bc32182c9002a118c19d816f05473c5c73580cf1d4d05be29b80bd02de0fb4151433b9fe23dbc1598fd285a314dc4e982a500320524a0c80a88583053429b84752462421c18093be854714241608dd5056637720dbd54709a6002c0db9331091a1c84aa141db8ac21d241d190c10619075e00a8173809e0262088c27f002a0d0c8b894a524f2118c09980c3022218141398ffd0ce24022052c4cf08de013c13f814d068614dc1128231004e084ca52811b06f205cc27a830d01c60a8c05240e3871e20441b340a58426029488780e282e748241c78393029a0d0c29b82250462009c10994a50236137405e83ed0676158476290d1028313fcb35830c82270054027814103b605040898173087a075a0b9c173085608941188015009e0b4471780c904ee0d0c063828904fd0b4620881418892050408980b3000a0054225843300d62abc9048a148283044c00280150892111454c41138282013c00a817302260e3c1c982890892) (ReplayFast.packedGroup 6 0x48201bc0fb089a00dc06b834c806f391c72480371c75113674782b51d0503ee70080fb1db1106e096812f08351126013821309be06ac175804f061e0b2400a81830c9e0d2c1b08f31172a3c7c10f8229056a106c0978ec6888f05b404e44318dae1ba418c4419a4e61f8a1fdc02102dd0fde6da8db91b660c2c6d643f3802a2d8c0b742f380420d0ca52814d05e60c340b384f506a1083e5188a2b041e28ca1beca910516046c0b7814d0a6e2a3c26f8015151214440138343294a49e401080c3028202c4542843d07ee18f41d582eb2ae10dae0598005141228748e18a18852f001414b8aa686ab0014141909706aa138c402880d225e457cb3184950ef229b203dc027004a0454327807a8477009c00a89d719be34f408a823a820304045a6434d9f7a0ad47d842af855e2a320a1c34d028611821a6c7031415043608683fa868301849d58419074503fe5488a8d14de03fc505432582764bea16bc02705d90abe164801513ae0abc54842d187de2b2456291c315110ace08d834a855f587c544429f802a0aca11dc2c9028608ec59f9021209a48ca11dc2c926e643fa11ccb4324ae35520f8c0050166281a0f3c015145a0b0489b8a2a80a7001413e8a27146228945158a290a36014a0b1c4ad0d3e0c9a095c40d150903be1b58005069903b67d58e53201e3e6c3ee8f7e80e30c9c0958784802f01c411c804f01da079c096801701da04b4097816300e208e402781e70516070c3b182d7022a0a7c201841b04de098c34a81f101dd058e038804f0386088c0b140ed809e03b416b82ec80e3013c07682d700e20bb20f2c46703c901c6038812f025a088c1228324842300541f3407b8ffe2c42038c2d700e204bc0968e2b048a3c6c80b82d080e3070c3b287630ebe11dc2378485025a01c403d8f371b7e3d0c788901d28e20d0473740718906070c3b182450eca0d44084812d002a084c011807108c60842077c28b03861d8c07741e7848a070c7be87630426491c9e585a70e1616340f88319041a03be0b1824081db0b5c0e186df04720ba411b853705d63d3c097872504260cc43938763022a190c0778a21029e537412e80ed288a0902077c2d703861b7c11c823704260cc408a853705d63d3c3b186d10dba1c941a3806b025a04bc7498727002a08bc2188439042e03bc85190592d56031c7d483f31ef63dd433b846d03cd08e618781c3809e070a076c01308ea03b4ab842259e363d0c7a08f0d055e3852108c2991e7907960638f3c83870794392872105ae0844356816f17f208e41128245025e04940969171047658ac0e18dbd24b108960f2816f047200ac11283c48473166c1759560844b07940b78bf90e4a1c8416b82110d5a08e411a82eb025e04940969171047608946cf925883cb0b5c37a90c9025e04b40f2802b088e08bc11a86f508ee3cdc1be8f052bb627cc98d444788ee05bc17780211e223d0c79b8e6f10ca0d063f2887c83cb0b5c37a8109088e013c14582d721921bd40b7812d025e11dc0158235004207941a0837c888f19a416b816f025a428c01580211cde3c447a1878f1e6d0df67828f372bb638543268f4086830b5c14587250d121bd48648477025a04bc79e8f051e863cdcaed837c83cb0b5cb87828b0d2a1c941a0416385ae0a2c3b181630d2a1c940f24341a18e09d20f2c2ed05161a540f2970f04e9058e3b1875f05ae084c32b8653068238ac7499445025e04b4077830f0cb619741458163069609bcb744163a43e193c0658163088b383c0698ea488872e7c0028a2c888306340c881de88770a6c15d82ac87d340ec3c38605064d030606083e8807300e41604439823605c412b921e886f12b425b83d521e906e619081b9086b0c9c3c244318236094c1288065037e16cc0bc84eb02ed07360e68ef6885b060c160c2c1173d10967bf8f55039a38920bdcba502f62e8a209cfa31dae0ad47d6441184260dd413b436189be529c15282a72abe02dc382913e8573104420982b9042600541b081df084a10b436a86e51af110b613285fa884b1cd4976436185720b5482e82b905aa104c00a842506c20072214c5350316055a212c59b02550cfe00a833e88270ae410989c709ae0cc48d1436185d655ca19fc5232a610ae647d82330426271c26b801508220cfc0f885d30bbe0d8415c82650825105e308860503bd104e8d181de867f104419f88fb0e6a271c00a91fb25da42842fa826503bd104639a8600867f23ec109833f0c02271c47d85dd0ba2084c1b082b904ca17a426b8233234600540ef801d08220afc4e74411aae624fc47d405780ae008a204c2291bb10abe02882ae880311bc97443cf879e09f41408d3e879f2e741418bb0878f0a6c7668322823f1ca408f84bc87071ca4a4d4373821e5d2a1b5c453087e2aba1b2c42b0532418c063424f849e08f2191c04f06450d6e349868d048d0c8e1e78c2286271db4191876a832f065c18f42af839615e20cac2af0625027e228809e820b065408241978aca065a19ac21306690026187800883571cec8fd865106b64bb4383872b0d0a1dac17d802703550a7e91086428107147414f405388660dcc04180d701a6014c82343238e7a0d9205dc32f0edd020e04180cf017502e61b3828b01710bfe9d490b2854713d477d428f84ca05e20cbc5610aaa0a3c28140db8b56)) (q (ReplayFast.packedGroup 6 0xac00a822f007206bc12d88c1080e03b201bcc99001642d200bc0270062005c175802b043a07147a781a92122087c39282e909be00dc177830f00a6018c059811b088e04e2059c015030601ec7a180819e8219e478d406385de32cc186814d02be018c03d405389ea1a8c1cf403785d60ba401b8053010200c417580171e9e137c01381c505d200dc08d813902de06a410f82130662005403580fb050202740b68fbe810300c4392801702de1b442cd802b04260d1a030c0270df6045200bc0310e4a0ba41758017025a04cc04086df0dba1b4418780150306084c164815501f6084405995b103ce09440304081802e04cc096808100621c9417482eb002a060c0b7802b002a0f14a528253007201861648425051a018415881c71de5005e07e80170061020601880ef006e0c3c0e1808101f903be0409171045e00ac1748027002a03bc07d80f100d6045414f835514c903c601887250d2a00c410982f902dd03be0188213066205ba040c22f00621c9417482eb042604b4040816f0dbe1b743688331016700540c1802b042603ec1088347059201ac14e828103cd02061748015030604b411780310d5a0bac164830f0df60204035829d04d20a04141845302f50206174801503061bec18793db026604a4111822f005600c4392872105d6137c013821305921a5404084bd00ca21cc221811505e6083a040c14d004e11bc0a0832b04d621cc08a81e680b70eec02d4061851a0ac476a81d31bf9014e00a8038806f08dc018c04f00a600c401b823e80a700c401b81bc80630bac013805304ee1c2426f92a1002606fc09d803102de0bec01b816f05920054089808121aa04cc01c8425123e0adc0e98e0480a700c40b782fb004e59ac01582eb09be084c029806b00c2406c2ac85610ace1c142f7812d024a409c59787cf1b7e4eaa030c05300d60054013966b006e137c164872300c2020429b811b2756409c077833a80c300dc018816f05f61c8c013966b09be020429b811b253a0e0c9d4806101920e8a029c28b0bc600c40b782fd006e00ac120964d006205bc17e85e309be0bec013966b00a641ec8b0901b09de1c1416e8125097a09cc846827081030b2400a818301c5014e013803102de0bf401b802b048203c42f184df24020bec175805312da06fa029c02b04820b2400a80f51dbe053c13986890cba0cec0298b9a806f00c40b7803705f632cc013966b043a08a41759091043e0bbc01580812a9a314404e815f00165a5c15485610ace1c1405986690bc601ec29b811b07060d048468698816701ac031811b0165018e00a818300c62e141408f1a810300c40b7803705f632cc114802705d6424426f801504ee4a8425d87090276004c005848d037e06b42ab80810166060c78d8353079d02ce0b7929d075603243334081804e0bac84884df006e09dc09d848d097600c40b782fb19660874114821f05de00ac16486690d3a10ac03d8115253a0df4058942d016a103410781eb23e501ee00a81831da500de114802705d6087c015871100f627a413b812d025e1c2401b840280f701ec018821d0452009c1759091043e137c1648015091a104c1ee815101020f3c1408283085a0d4a040c16f05de00ac164868b06221b2480a8205200501ee018821d0452009c1759091043e05bc177802b0cd201ec4f482c908260f740a880d7016604cc71f8e57056a381203dc03100563afc01382eb09be19a410e9091043e05bc17782c900f6104c1ee8081026602ce79b82051e85020611482eb004e3afc848802b0d3a087c00a849d08be50b404e407b804e0124096812f170200ac114869d043e005422f942d080500deadb822480630c3c01b91f7004e0bac01890911f5e013c00a8081005608a470b805700f602cc079c0fb0c9d02ce1648ff91fae0ad4777407b85d6137c01380f9025a04944c78e93243e55c432781f10d9a01ec5114037804e0bac018803709be0054059812d025e27a40248ebf17020792059c2eb00620c3c0138081045200dc02782c9002a0544059806b069611fc14182c08167009c01882eb0102092c26f82130e0e4bbc39585911af100c6187803080c702cc06e815c806303cc01b84df0592009c00a802b1c2e00c408f81210236075c03182a70ab2159c382841103ee409c9d58299067504861648027025a457413c411f809e09640a4406389be15542af93a9082100c616480310056385c079803705d6013c26f82c9004e0054153915d0ab215842b387050822047c03185ef07320ef41dc814f0676110c20281b4806f0bac02784df004e084c1648015240206ac0ed830f029200ac01b8537023603ec08a805702420a2c0b8812d026648e40eb81e7054a053c00981be83b70bac10f84df240200ac22480370452385c02b811b024205c4099809c82930d2c32782c9004e0c048ae81da82430a2c109826304de1a548ff86990e4611c41a084bc806f0054027821309be06ac187844901f600ac02b921f025a00da07dc3e70c85015e27b9252806f0bac3a7830f004e137c2248037023600ac70b920105920524153809113a60a941b085590ace1c140bc8019001604cc20884bd014e0d04251805701f60adc74780d91fe103ee73880d91edd015e70e82b71c9100de08d802704260b2410f9091010208a420d9231006e04cc01f90d300ae) (q (ReplayFast.packedGroup 6 0x2460098fba803f004c00f8fba8103004c7c940538cb6014a03fc2dd05d901f60098fe880f7060c019407180263762030c0131fc9017e00984410d2a077c2c881b88093004c7f3403580261daa019c0131e5d000e00980028057134c867834e804f0ddc3c2401585164f2a009c04f004e00d400a818300920454009802b061e0b44015830f006a00540c18049002603ec14f8927052d00ae0138035002a060c0248115005600cc030809d016a009c01a80150306012408a801300be2a3435085112d22018a02fc27b004e00d400a81830092045400984c900be2a3c12a8063851601aa02fc13f00bd018601a8015030605b413f802b00c601c4030824501a101c611480d103b20eaa031c0350092009c00a8183022a02d40b680a504fe01c40a0801327b601ec03e812d1ef2556c03181bc80fb009c03881410026084c06881a11ef216b4031832880f718f4058838d083e04ac21e840f106a2154b43969f15a1018e2d69558809300d400a818304260124031827f256a453c068865f03420c9a031c049005608a4019809d006a00540c18049061e009c0b6941502d2046c109812d01a203dc0cf8166809300ac0308035002a060c024827f07e6096c8a74049806a00540c183e7002a026401a8015030600ac030827b04260e0452d948503fd00d60158e6f0066385401a80cd1d5100d60198e15005639bc01a822901ae3c6a01ac0331c2a01c4788802b1cde018478280351e8a00cc70a802b1cde005448780d91e7900d63ee82531e1900ae0198071002a08d4024803502de08bc015874f1e2238547828f1b2bb63d0c41e85830fa21f6483c879b28c6188475486790cde19ec7a08f4512b23cf201ac2ef046a01240198071045e00ac7888f052bb63d0ca118034809301f4117804f002a060c00982c9004e3834096807b0dea0c3c8398063022a0abc14b804901f656c2024c027022a004c00a832b02da012403f4063805601f4013801300f61bd4117804f0ebe04b4706830f20e604d4a9f93f9002a060c068834900660b2400a878700c636bc2c68e3d2d56031c0db407b9c1a01f40278015030601c401384d300f610a48878765050d01ee0278015030604b42698e0d12da01f4117807100f602140b4816d2bba13d43b2827f216a0c3203dc027022a004c00a807b065601245538a8d00ff249c562407b89a600ac08d807104260c7410c84f706a10126013811505920054195807b15122a8c56494c92386012203dc027022a132435682c9004e443c9e9829d00f61c5c06a8e0880fb04b403e82c9026a075c706804f002a060c08d8013004e0a94048830f05f605e4a1a848d032901f603e82c9045e01c408881d7005600cc0138f83202a3bd42fe883d0fa241e4a318ec3010a029c005820105de0a9203ec0330592389470282b71cad00d60198e15005620f47a14033809e009c00982ed006604cc03f807d025e01c41648027038207e47888f411d963c1405f80352486557c01587d105de5b0c7a1407f82660b24097803301c601f601395ec806700cc0998e6e80c301c4030403380e202540158033048207d405d407b80fa0b22030c02b048100ce09980b30332009caa6803f005607bc84881ad0aea018478d8f431e823cdc2fe867900660fe41bd4061816601fc01f802703de06b42ba90912a6a02540cc802b2a9a02840998f4300f60204030407b816600fc015802703de06b42ba81331e8617f4050807f0e9e4e043124061800a00ac02780710592005413f82ef040e01ec80a83e3005e018435f8d48816701c40998f1080e302ec05981f901da0fec187804f00e2005407d8223042e0274131815e816703b408d821d042e02cc05b826111b503b607680ef00e2004c1fd830f009e009c01280f104720752078c0ed01de009c03880250a260fec187804f0286087416493e3110208ec42b90e702b203e4245955f072103be038801307f60c3c02781fd01fd03b6038801307f60c3c1b540d1804e004c17640b784ce09940bb40718026013c01382ed01da01c405b8267043a088c10b801511b607ec03b80d10cb6119a076c261016d01c603880bb8026013c16b4071816e099c111821703f2100c1f683fb00e200ac02b80b704ce046c1474071816e18441fd873b0426163403840b7804e0fec39d87890026088c10b804f05da02dc0fc8263013902de01383fb0e76004c02782ed061e1e1438582a70f12087410b82c904ba08c446d80be816700ac10b805b8d2a01ac02d900f201a19bc7e24063804e084c0c583f080b7404c7e3866b0cf23f22029c28b0d3101261fe83ee807314e415c8024806f01244c840318aba15ac31a8440802f005429180ba802700c4392804f0062009c00b910f0232002cb3582cd006e0bac26f8015030604e439080b7204e004c0358dbf0312016c79e4013805600c40138017221e004c17580390516051201cc669005600c41758027002e557c887800b2a6a006417e8039045e014a01cc015006e060c01882eb004e005c887800b2a6a1c441fb8031004e005c01b801503061c8488781192cd6137c17582cd027202dc015955f05fa0bbc0ee807a806f00c400b82eb09be009c29b811b006e557c166910f2cd60bf417d82e10672004c00c800b058655c40158725026600e41458053814e090201cc01500a6053c01c405380d6) (ReplayFast.packedGroup 6 0xe2c03b9239009d04be01a898d025e122a0ebc34700d506fe12f809c82f3158436c81788377097c0e841b3896611f20d7c1af03fd02ce5358005016506a622a80be80c308340304187881a07b2088c39d29bd007e00f811082eb0a2401a413585160a240ce85cf04720d7a08cc4dd017d019e1d08066820b0a2cac340cb8ace0e4c1a34097834a0e3c07e4071824225b4057810522de4ffc07e807103a209d40998687215501c626c80fd012e1a1c1358070812f04844b680af020a025c1918e0d0a62021407e838f028e018434d845b05b606ec18c831f074611cc06594450dea075c3538f7901c50416090896d015e041407e4097824225b405780fd012e04163428ffd04e609d41a193fe812f04844b680af0a6202140cc916f27fe0b8c0da813503a201940df85b3012e116c05f81190b86368c70f8f79020904d601d8133278601e206dc31502b9025e06d8174810b0b940004071826a151a030c0fd0c0e159c2b5855f024206cc0308e0d00e2035415680850196061c04b970f23f205f4b7440978a7203f4172966f03ae025a0c3c12100c201c4706856b030e059c1ef40cb899a032a0c3c0fd0242018403880850ace383430380d5055a14e40218047027e1d6c0d48096810b15ac2ab815480e304844b6855f030e02147ec827500e206fa042c085006506a6090896d0ad6159c07e855f0366061ca99829b2e1e0b8ca3e4085824225b4706806101fa15ac2b3855f0366181c26c80cb010a07440df82e3055259bc0a48322810b048407e860700c2136406594910109055e225843f1941032e298852102ad0216090896d030e032c0428ffd04e9032e09080fd072625b403081870abe3ff413a80cb2b2217ac17581a880c303f41c98609030e08ec8a6836500c108ee09080fd07263f640014239841a03f20f1ca07000a078a11bc25d062d08d635e8b4c84630f6405f415b85aa056a117ce351cfa0334757422984c604820a5c25f080501fe03f8065025a0aec7bc40a98152052a112c13d0c160482111c399017d087e37a80ee843b135405f40c1ad6a02fa057c0af018105fe78781070216008a08cc17f017d03060608119051603f205bc17d0a99013e02780b680ff013c03f40f3809e03ca0a1c04f0285085e02782b28423013c17841cf809e073a107c04f0c9d0826027856c840f013c3214205809e1ef2100c04f188d07fe02794ea83fb013c9ed41f9809e324a0fbc04f1a5d07d6027899e83e3013c69841ef809e2cf20f6c04f190d07ae0278a9083cf013c61141e5809e26e20f1c04f1621077e0278b3e83bb013c1a541db809e313a0eac04f1915030608c828b015e007432e8459031a011406081d38032029a0e6c14f036904660ea81d3039a1a1422c921d017e4204a888118839b074c0fc845903a61a141638fd909e610841d0921d0d1e01e401f81cc83ab116416c41d385164d820e8c87303f606d207bc06d01ed07360578120839738a40e981cc8303060400041c785ca06620e2c3d7017d070e03b80be8203146423b810122b506e64a387a6835b19841a283c88333013c2c0417f80da06d205dc04f0175050612281b481cf187403e40bf87a202fa06cc345067e08cc2c98198817f013c64140b3809e324204cc03b007e04f2038cfd903c609d200fc1ad01f5000617581b5013200041458071003e02fc16e80808163013c52d4001809e03641758099051619a438881410122012408881d1088605fc058800101661974343806117360014073414185164d8406c82890c2e0bac04c89650cd21c440888091009200e40e88a27146628c4514817f0866189c28d83e1181e050206cc0990e2203620d6c2b701dd00062be889310da21bc83c87d3216e0004921417f8afa089c07889fb06161f64040885304c2224c05940d9809204442be828b012219a407e869504c2099c040817f01b10266175828b0372026434a8669038a007402281ad0e221a742ba801d00e202fc048807d016201242fe81c701020bdc13681c2838f16840e58418838b02b4133809101e2033c06c409985161794aa6893f0131070e04a80d301b106f6036809483730bacaa4803f03360a2c04c407b809e01ea0cbd073027d046608c8095074e01820bbc3430042065c0bb41b781e205ac06b8094836b013c16f41b1809e32120d7c00527a506ae197811e8353155cb60419f837609c20ccc74707d1004e009824e8063004c0184195802658220c4c013078d061e00984168307004c1ad40b9802602e20bdc013054505e6009831282ef004c1db417180260e5a0b7c0130509051e009814682db004c1044169802607b20b0c01302c1039600980e482bf004c301415d8026061a0acc013036105460098f08829b004ca984149802627fa0a2c0130b5d0076009801c8283004c1d7413f80265aa209ec013048d04ee0099452826b004ca09412b80264daa090c0130479047e009876c8233004c7f0411580261dc2089c0130edd04460098f6c81ff004c09e40fd8026077a07dc0131dd103e60098db681ef004c72040f580260c0a078c0131d1903be0098fec81db004c7e840d980263ad206ac013029a0d0c18440d18026165a063c0131e4d02fe0098dda81770cb452c40b7a31e0bb205ac0131fbd02ce0098fea8163004c7d240a58e860bd204cc01309223eea04ac0131c89)))) (q (q (ReplayFast.packedGroup 6 0xde0038323030600ba018c2450449009e059800503620464017400d804e0034018806b000e00bc002803903322d349088843115e53f40d84031805e001c29c800d004a0ae401380b3169a00bc0038539004a0ae40cc921110921f1410980d9020202ea013c005000e079a006c007005e14e40028039004a062c1508201043d001e003802f001a0b941718031006e013c0da8147043a0304840854f09ea04b4099803d029a04bc034836d004e49a415d878306ce1a62013c1a325d20afc4638437004d01a6003800d05ca0b8c0188037005e08740da804f2102153c099803d025e053406084f5028e01a40d192e9057e231c21b86ab06ce3aea034c007005e087400682e3036a0b940188037009e42042a78133007a03042788531029e01fca2190c4807b071405f92e913b500de05981b5033200bc298806b006e0a042df84c70e2a02ec44f8889007a3f2c7e28dd30f6a4444a2190c3283e04347bc403d836a0a0401e81570cca06b201ec6810c7a06b2018c2e503320b8c0da802f000e003c03585bf0502003410e853124da04a4016cfc51ba604acb24400f8a460302006c007005e003c016806905ca00f429182e3018206d40cc83b106e209ec017806b169a16fc018808d001a0652018c199098a11a40358157005e148c018800503fe499c38d923b0d5a225c30b8115262a1cb40a1820f03da020c73381f6807b0664034802d06e2003c018800500ee028401e81df03de08142628433264d01a60038223005e06a410e810b005e096c9af8420805b01dc061827b005e001c10e802d007a02bc0d4822300d6069c0db844b00d2049ca2c87af111e00bc05785b9038601ac2258223035209ec29886830d02185c31e81cb08420b947ec824d09fa04c407f403d84f606e40c3402d84f606e40178007018e061a007c02f0a420dcc1b8827b005e00142bd918f033202cc145824500d606d42df81b10142112c30e94ef07fd001e171802f001e148426681b5005a0dcc08789d50712001c0d1803d01b500b6007810f051606d4007802f247a06642e184cb2c2a02cc28f875b06e242ec356806b08a2027c7a48823117a221c457889f182e45d499f87130c7a02ec37e93ad01ad003e061802f05ca066417181b50b86003c0e78290801f0b940cc82e3036a170c036800f0166001401686bd253606c2016c02f015e00146518c2f03e1003e172800e8037148c144817502f20b1409a8346801f00bc26c926d05c600bc26c81330252003c0cc81b50b8601b4002855d0aca006c006802d014e07d40508dee801f00bc03980a905420b140074073833206d42e18072823302bc1b740c7815e06a4035844b018d042e9af8422820f039c08440c38062078a01fc0af00d500c6017817d007e19a460383df2dae0314064825700620eb4011403f805e01ac0be828b028e008c26c82e302364c841ef96d7018a030c131817f1fb201e401f801281ef15542ac80b88153148c1448179058a0d1a03ac021017501ce0e780f68047046c99081190046041c09c810b014e059c201402382364c8403a8073014e0e1c054802305a608a2017c02f03a9057e3a0811700420ea40af41d5800a07520c1c5390609026634681830132079604480a6838f071c19140f58f2e03d405d40c1809e03020f0d01d014d023e193808e811b148c046823280b3016403c416b848a05aa0e5c223084d032e2b580ca80cf01a40e5402f805e019a03cc3a500f1074e1d28384839f0e942f940bf87b602fa0dbc3d3017d069e1ea80be833f0f0405f419b878602fa0b2c3b3017d05362e680be825f176405f411f8ba202fa08ec5dd017d044e1df80be80e701cc05f407580ea02fa088c4cf017d04361cd80be82130b3c0d840df83ee001455540d783c207e2067c24303c9026e0e781ea811f063c11b408d867a01540a64077800a06c2033c53900f5016e0998032806f066401b8234809f116c05f40378a42001418386bf03cd00ae117802b01a6035c72d402b9bda033c6fb4009a5d201342ce8f03231e037c0f4804f009a1004974907d0b3a3c0c01b8067001213e40894009809e0634026859d08024ba483e8f03006e58ec03380090056053400e86d72472016c308966700ed016e027804d0b3a1004974907d1e0600dcb1d8067118e016a03bca67086100aea188129231e037c0ec963b118e019c91c818d29b2074c8c784cf00465bb404581fd01360cd41cd97430b5a016a004c04f009a1004974907d0b3a3c0c01b8067099e463c06f92392c760634a6191ad027242d401181e9001201dc05694350056539c10b819f066901de00e81a70805019eb1d86d7231e037c0c68395045a066c3ae831b06660e6c0338379298646b497d840300460764046841d0b6d019eb1d86d7031a0c6c267918f01be0e5419990b307361d74110819b051208b40ec812900ce14dc60384bd08c616b404e841504e5019e0db83cc806f04b4974860f231e01342ce8f0301be41f40c6804f00ee00dc0ec81e9022250d408f8109099e00440b2811d02221cec3a0808f003a0a24a0f806708c5023e1ae8263041e106a03bd2e9231e01342ce8f0301be41f43078401031a013c08681e900ee50d4a194077824a0bac2678403011e0074144811f09f21cec39e832f05fe0e6ca0f970d2cce531c231404f808204bc307859924d6) (q (ReplayFast.packedGroup 6 0x102c02b808f01060224053803b03a2097412f801f04320f32008c0090d7e02cc06380728017132400481af0e2d002603181470096002401b82bd02aa01fc0c580bd005203040d280152e1e029c2c6800b0061002603d8033007e02941f2842f00c614d426c8009007a150c00e818b0022011401080ad0442067404f8015036a4ea4036812701290116105818b00c6051c12e83690052030400a80a7008e4cda010c1470122011c04c81cc802300fc05284d90012150c031801d0e8a062c1f2842f028e14d404b8321064e004407e80211ef216d4048401180c6051c01f80a509b200242a1801d0e8a062c04b8327007a06740d181b500da01140088079012901161f2842f00c614d402e80a70172016404e401d814a018c0a383e50f0a1c34030805101fa017c00e80450116029a028c04b014a0f943c2870d00c6051c0308015085e14d4049820d0416142421a80a300a216342c881888013018c0a383e50a8e014c00484f521ee0182042c0850331027e0b6809e818f470c06b409182660742035c0630121004e3348012800b19a4002403185de00c200dc01b00d500b6334802c81870bbc85840c181ee01aa05dc15f017502fe33481ce81330264035400f801e01aa042c08500d502e6082806a812f025c035407180d601c405d40b1830201aa000c00100d502be05d817700d5017e02f806a80a7014c03540a5814a01aa054c0d50175028e1778152814305d40354015802a01aa04fc0b900d5026e05d83cb00d5023e0b8806a811b048c05d4087854201aa041c16f00d5000e3348002810319a40ac403985de00e203fc6b500d501f608b80ba80ef52cc05d407381760614035406fa2de02ea033c3b5017501861b3806a80b745c405d405185de4e7a027d315017501363349342809701ac9a980ba808f0cdc03540418cd204ea01bd15700d500d618f80ba8057173c0354029871e01aa010c68d00d5006617781dc80274ea41734005833253e400240098d3601aa003c013036a001c0cf819b00120542009c019000e06a40278531033e066c0048245032601840e8814700520b8c2ca863506460c64291832f08e600ac09080130042097401a817d025a083c0b095b08057011c05380872bd10066003819f0336002400c8041037600aa018c18908761a9c155402b8012010400c820d000e067c0cd803103f600ac01a8595005100d60c8808e80570064003819b033e0024020803103f60974010802901e6089c015401f888a3c5200cc007033e066c0048019003e118c299866300620914a1580fd024200dc2ca8035008e11bc781804a806300c40da401f8516007a01bc0fd2922048200fc68701f9006602080090062001c0b2819b01fa04842ca8047006e5b840da80a7003220ec2319433025a0f340bb82e3003d00de004803680970cbc0f040418062050201bd435024100d62ca886280630024003819f033603440e0800702ca044c01a82530492094401b80310a6e046ca5284bd017642a40a24031806a002400381130336067c1458251049200c41e680f500d604e491a80e32ace071a01bc035000e066c01884a7079a094c12881b2806b0024003819b033e0572018c12d00960704003819f02ca066c0048031031e00d40148d9f0b2a523c237810f2e1a0b6c0308374806b066c0cf804b00620594089828b0492094407a806b006a559c0cc4035864a0b940928b7901f212f2018ce2900ce381a009c14b0241001e02d800700660f34009804701c21bac14580c90139004e003801301c1007e1918197003d004e009828b0053002401b40138b2a0e22003c009005200dc0098009005216541c481d30016011c0258121217658541918007027d00a6014806b002610ac1b8827b006a185c2ca838903a6012c91c90bb03321ab401840358026010401a8599071101060208245037a06d2014c01300120a24145803680270024014806b009a00dc1c7868d0712011c0208013037e0742026c02900c500de09e80fd008e0792018c5bd1e920a4a014c0b30cd200a408380090b2a0e240238030805306d42e0806d012a206c148400980e6424400482eb03310026019807321221674026838903864ba423b800901660c8c0e087110d7e076409680ef01f6025404082cb00520144076806f01d61e7c3d9803680e700cc974807d00ee0854115807f079a0afc039809501e202ec0668145065605a203fc2e5033206740da8077045a08ac40d91af051601ac2df8677200a40341fa810880fb01f49744077a5d201dc03ec52102b501de03d818d0b3a01341c492e9021e008c0ce81b5023604440f9840102660afc14a809d014e025404880110392034cab88eac80e70afc0bd815a80d30afc0ad817b0175015610980e4807b013c0354005800a026a01cc005040d00de0028102805f00145314027800a2ab2012c005016100360028ac0800f00848394005800a0034003802f0a72009c36b86e9004a084c017833f1af20152013c005000e00bc29c823300490016017800d0a4213340038531000a02cc104802700ee00dc035861d007206640f394fd00fa22cc24395430f861dea01cc007005e14e400282b903da0c141bf81da806f00bc0068521099a001c10983230a96151c01c803703160a2c32d93530f0a1a7c05282a702c61bcc0a480cb01463d4201cc0070001) (ReplayFast.packedGroup 4 0x4cc00140018026000201ad6730001001600280008063039c000402d805a0002017c0bf000100ae1b180008007000c000402981020002010c3eb0001007e62f8000803b0134000401bab42000200cc0410001005e2df8000802b0a0c00040118c3a0002007c6830001002e000844b0211002609586d1023e0392000c025000202cc005817300c6051c0468087001e0024041808f0416383405393ed0086080c0da801b0646030c09f4009810e1cf405080b10816018c0a3859b002e075c0158136800300440008009007202d2008c011001602aa008c033000200240be8018800300040da827d00d5000603a80010e9e018c005807102e500060318147001206840ce80af064600040cc810901ae0374a64400b810a1324004800b112e2284897915f09c2578c29e902101be328c059850b0e3a52d4031840b00e6019c03b809b065602ecab9400b8992002400585b9035e1c6a005c01100161ab4264801d003e53e400a832b021201f428780b304361af4191802f00ea01a200fc6ad04fa06d40ce83230d7e1b148e180b301361494017401d8012035a008c011001500560048357101a58848af84e101bd004635684c90a720044191801500f6018c03a809703e6051c054805b015e13fc01a809100ca16ea00ac0630a72002401c95ef0166))) (q (ReplayFast.packedGroup 3 0x446c084802b01ad000600181b5251e001c109911f0a4613642988029001201b401a8da7025604a400040098046002408e811f0355008e0118230805304cc88f4027802a05aa011cebf021a1b7436880548043005c00a800f0c2e008c02b8438803f005c56d401d9ea21ab456d40198332005c00194b50e72153c45e88bf004249c4003882f111206a4262801b003e1ab47a880268027004c0cc81b5002e0122009c003005e08741958199018a006493680b3003a004a00cc003005e08740cc81b5002e14c400a8133025200c40598019005200b49d48409138900c6084874f003a00c2009c0e91e86004410840038066) (q (ReplayFast.packedGroup 2 0x185c1198005009d001e00185230016066400b84d9002a05f40379153016e00640678007003a003400f84c50d8a1ab419181af0e36227c4118889114a0082004c001036a066400b8003002a002c00991d91012202c41788890036003c35686bf0d7a004419192831945000600080b300060ae400a8359100e) (ReplayFast.packedGroup 1 0x250002009c0014001836a000400480b30026042400380030a46002c0cc8017002a4764404880b105e222400d800f0d5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35188 : (runProg 6 (evenMask 217) (s35188,get4 s35188 0) p35188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h76 h78 h87 h91 h92 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3608,(R (R Z7829 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5057 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1967,(R (R Z5484 u22 22) u102 102),Z1967,Z1967⟩,⟨(R u49 Z2694 49),Z6756,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3825,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u8 Z1220 8),(R Z5148 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2180,(R (R Z5662 u27 27) u91 91),Z2180,Z2180⟩,⟨(R Z2865 u64 64),(R (R Z6981 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z478,Z4220,Z478,Z478⟩,⟨Z1499,Z5240,Z1499,Z1499⟩,⟨(R u109 Z2324 109),Z5739,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3011 43),(R Z7301 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z4510 u27 27) u91 91),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1772,Z5350,Z1772,Z1772⟩,⟨(R u49 Z2528 49),Z5853,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3252,(R (R Z7485 u64 64) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1128,Z1128⟩,⟨Z2043,(R (R Z5587 u27 27) u91 91),Z2043,Z2043⟩,⟨(R Z2756 u22 22),Z6790,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u8 Z262 8),Z3863,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1287,(R (R Z5166 u78 78) u102 102),Z1287,Z1287⟩,⟨(R u43 Z2222 43),(R (R (R Z5680 u27 27) u91 91) u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2921 113),(R Z7056 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4322 u22 22) u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1563,(R (R Z5256 u27 27) u91 91),Z1563,Z1563⟩,⟨(R u109 Z2356 109),Z5759,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u92 Z3082 92),(R Z7347 u16 16),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z922,(R Z4559 u102 102),Z922,Z922⟩,⟨(R u107 Z1828 107),Z5378,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z5984,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3357,(R (R Z7577 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,(R (R Z5101 u22 22) u78 78),Z1144,Z1144⟩,⟨Z2060,Z5608,Z2060,Z2060⟩,⟨Z2792,(R Z6851 u30 30),Z2792,Z2792⟩⟩,⟨⟨(R u87 Z342 87),Z3885,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u92 Z1336 92),(R Z5182 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2243 43),(R (R Z5696 u27 27) u91 91),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2960,(R (R Z7171 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u45 Z627 45),Z4454,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1608,Z5273,Z1608,Z1608⟩,⟨(R (R Z2460 u16 16) u64 64),Z5776,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3141 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z989,(R Z4592 u102 102),Z989,Z989⟩,⟨Z1875,(R (R Z5435 u22 22) u102 102),Z1875,Z1875⟩,⟨Z2647,Z6304,Z2647,Z2647⟩,⟨Z3455,(R (R Z7672 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1187 87),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R Z2098 u72 72) u102 102),Z5643,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨(R u87 Z2831 87),Z6909,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4168 u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u92 Z1452 92),Z5207,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u45 Z2299 45),Z5712,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2985,Z7240,Z2985,Z2985⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4493 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1663 92),Z5298,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2512 113),Z5802,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3193,(R Z7435 u30 30),Z3193,Z3193⟩⟩,⟨⟨Z1022,Z4680,Z1022,Z1022⟩,⟨(R u45 Z1892 45),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,(R (R Z6688 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3505,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R (R Z7841 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u87 Z1070 87),(R Z5062 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2017,(R Z5490 u22 22),Z2017,Z2017⟩,⟨(R u113 Z2713 113),(R Z6765 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1229 87),(R Z5152 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2203,(R (R Z5666 u27 27) u91 91),Z2203,Z2203⟩,⟨Z2872,(R Z7003 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z489 76),Z4240,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1516,Z5244,Z1516,Z1516⟩,⟨(R u109 Z2328 109),Z5743,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3033 107),(R (R Z7311 u16 16) u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4522 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1780 u102 102),(R (R (R Z5355 u27 27) u91 91) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2532 49),Z5858,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3261 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1132,(R Z5081 u78 78),Z1132,Z1132⟩,⟨Z2048,(R (R Z5591 u27 27) u91 91),Z2048,Z2048⟩,⟨Z2764,Z6795,Z2764,Z2764⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3873,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1304 u91 91),(R (R Z5170 u78 78) u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2227 107),(R (R (R Z5684 u27 27) u91 91) u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R Z4366 u22 22),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R Z1571 u78 78),(R Z5260 u102 102),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5764 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u92 Z3098 92),(R (R Z7365 u16 16) u30 30),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z931,Z4568,Z931,Z931⟩,⟨Z1853,Z5384,Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3393,(R (R Z7622 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1175 87),(R Z5118 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u8 Z2064 8),Z5613,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2804,Z6861,Z2804,Z2804⟩⟩,⟨⟨(R u87 Z346 87),(R Z4138 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1341,(R Z5186 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2248 43),(R (R Z5700 u27 27) u91 91),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2965,(R Z7182 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4470 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1618 87),(R Z5277 u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2483,Z5780,Z2483,Z2483⟩,⟨(R u109 Z3150 109),Z7399,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z995,Z4612,Z995,Z995⟩,⟨Z1879,(R Z5440 u22 22),Z1879,Z1879⟩,⟨Z2651,(R (R Z6346 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3462,(R (R Z7686 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨(R u87 Z1191 87),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5648,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R Z6924 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),(R Z4176 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z5212 u22 22),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u45 Z2310 45),Z5716,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2989,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z752,(R (R Z4497 u27 27) u91 91),Z752,Z752⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5302,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2516 113),(R Z5818 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3205 u128 128),(R Z7456 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u92 Z1026 92),Z4696,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u109 Z1931 109),(R Z5458 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,Z6719,Z2674,Z2674⟩,⟨Z3521,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R (R Z7848 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u87 Z1083 87),(R Z5066 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2022,(R Z5496 u22 22),Z2022,Z2022⟩,⟨(R u113 Z2720 113),(R Z6773 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1236 87),(R Z5156 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2210 43),(R (R Z5670 u27 27) u91 91),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2882,(R (R Z7015 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z510 u78 78),Z4246,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1547,(R (R Z5248 u27 27) u91 91),Z1547,Z1547⟩,⟨(R u45 Z2332 45),Z5749,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3052,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4540,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1792 43),(R (R Z5359 u27 27) u91 91),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2552 113),Z5862,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3321,(R Z7534 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1136,(R Z5086 u78 78),Z1136,Z1136⟩,⟨Z2052,(R (R Z5595 u27 27) u91 91),Z2052,Z2052⟩,⟨Z2775,(R (R Z6805 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z300,Z3877,Z300,Z300⟩,⟨Z1315,(R Z5174 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2233 107),(R (R Z5688 u27 27) u91 91),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2949,(R (R Z7117 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R Z4423 u27 27) u91 91),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1582,Z5264,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5768,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3113 45),(R Z7375 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4581,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1863,Z5404,Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R (R Z6097 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3412,Z7635,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1179 87),(R Z5123 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u8 Z2068 8),Z5621,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2815,Z6875,Z2815,Z2815⟩⟩,⟨⟨(R u8 Z357 8),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u92 Z1346 92),(R Z5190 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2271 107),(R (R Z5704 u27 27) u91 91),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2973,(R (R Z7201 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4480 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5284,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),Z5785,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3163,Z7406,Z3163,Z3163⟩⟩,⟨⟨Z1002,(R Z4628 u102 102),Z1002,Z1002⟩,⟨Z1883,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1883,Z1883⟩,⟨Z2662,Z6476,Z2662,Z2662⟩,⟨Z3488,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3799,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1195 87),(R Z5139 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5654 u27 27) u91 91),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,Z6938,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),(R Z4188 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1477,(R Z5218 u22 22),Z1477,Z1477⟩,⟨(R u109 Z2314 109),(R Z5725 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,(R (R Z7282 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z772,(R (R Z4501 u27 27) u91 91),Z772,Z772⟩,⟨Z1731,Z5311,Z1731,Z1731⟩,⟨(R u113 Z2520 113),(R Z5837 u102 102),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3209,Z7466,Z3209,Z3209⟩⟩,⟨⟨(R u92 Z1030 92),Z4708,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1955,(R Z5463 u22 22),Z1955,Z1955⟩,⟨Z2678,Z6728,Z2678,Z2678⟩,⟨Z3547,Z7806,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,(R Z5070 u78 78),Z1124,Z1124⟩,⟨Z2029,(R Z5502 u22 22),Z2029,Z2029⟩,⟨Z2737,Z6781,Z2737,Z2737⟩⟩,⟨⟨(R u8 Z251 8),Z3859,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1254,(R Z5160 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2216 43),(R (R Z5675 u27 27) u91 91),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2890 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4268 u27 27) u91 91),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1554,(R (R Z5252 u27 27) u91 91),Z1554,Z1554⟩,⟨(R u45 Z2336 45),Z5754,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3076 u28 28),(R Z7338 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z906 u22 22),Z4554,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1815 107),(R Z5374 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z5867,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3327,Z7558,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,(R (R Z5096 u22 22) u78 78),Z1140,Z1140⟩,⟨(R u8 Z2056 8),Z5603,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2784 u102 102),(R (R Z6828 u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u8 Z307 8),Z3881,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5178 u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2239 107),(R (R Z5692 u27 27) u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2956,Z7152,Z2956,Z2956⟩⟩,⟨⟨(R u76 Z613 76),Z4431,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1601,Z5268,Z1601,Z1601⟩,⟨Z2435,Z5772,Z2435,Z2435⟩,⟨(R u45 Z3121 45),(R Z7383 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u87 Z968 87),Z4586,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1869,Z5414,Z1869,Z1869⟩,⟨Z2628,(R Z6276 u16 16),Z2628,Z2628⟩,⟨Z3418,(R Z7655 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1183 87),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2083,Z5633,Z2083,Z2083⟩,⟨Z2821,(R Z6885 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u8 Z366 8),(R Z4151 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1351,Z5197,Z1351,Z1351⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5708,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2979,Z7230,Z2979,Z2979⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4488 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5291 u102 102),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R Z5789 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7425 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u92 Z1017 92),(R Z4646 u102 102),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1887,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1887,Z1887⟩,⟨Z2666,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2666,Z2666⟩,⟨Z3496,Z7718,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3816,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1199 87),(R Z5143 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2175,(R (R Z5658 u27 27) u91 91),Z2175,Z2175⟩,⟨Z2853,Z6954,Z2853,Z2853⟩⟩,⟨⟨Z459,(R (R Z4208 u27 27) u91 91),Z459,Z459⟩,⟨Z1492,Z5236,Z1492,Z1492⟩,⟨(R u109 Z2320 109),Z5732,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,(R Z7295 u16 16),Z2997,Z2997⟩⟩,⟨⟨Z776,(R (R Z4505 u27 27) u91 91),Z776,Z776⟩,⟨Z1754,Z5343,Z1754,Z1754⟩,⟨(R u49 Z2524 49),Z5845,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3234 u64 64),Z7475,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u92 Z1035 92),Z4724,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1962,(R Z5477 u22 22),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3563,(R (R Z7817 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R (R Z7832 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5058 u22 22) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1968,(R (R Z5485 u22 22) u102 102),Z1968,Z1968⟩,⟨(R u49 Z2700 49),Z6762,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3826,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u8 Z1221 8),(R (R Z5149 u78 78) u102 102),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2197,(R (R Z5663 u27 27) u91 91),Z2197,Z2197⟩,⟨(R Z2866 u64 64),Z6984,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4224 u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1513,Z5241,Z1513,Z1513⟩,⟨(R u109 Z2325 109),Z5740,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3016 43),(R Z7302 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4512 u27 27) u91 91),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1777,(R (R Z5352 u27 27) u91 91),Z1777,Z1777⟩,⟨(R u49 Z2529 49),Z5854,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3255,(R (R Z7488 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z5078 u78 78),Z1129,Z1129⟩,⟨Z2044,(R (R Z5588 u27 27) u91 91),Z2044,Z2044⟩,⟨(R Z2757 u22 22),Z6791,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z272 u22 22),Z3864,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1299,(R (R Z5167 u78 78) u102 102),Z1299,Z1299⟩,⟨(R u43 Z2223 43),(R (R (R Z5681 u27 27) u91 91) u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1566 u78 78),(R (R Z5257 u27 27) u91 91),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 Z2358 109),Z5760,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u92 Z3087 92),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z926,(R Z4560 u102 102),Z926,Z926⟩,⟨Z1833,Z5380,Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6010,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3375,(R (R Z7587 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1145,Z1145⟩,⟨Z2061,(R Z5609 u102 102),Z2061,Z2061⟩,⟨Z2793,(R Z6854 u30 30),Z2793,Z2793⟩⟩,⟨⟨(R u87 Z343 87),Z3886,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u92 Z1337 92),(R Z5183 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2244 43),(R (R Z5697 u27 27) u91 91),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2961,(R (R Z7172 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R u45 Z628 45),Z4456,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u87 Z1612 87),Z5274,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2476,Z5777,Z2476,Z2476⟩,⟨(R u109 Z3143 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z990,Z4596,Z990,Z990⟩,⟨Z1876,(R Z5437 u22 22),Z1876,Z1876⟩,⟨Z2648,Z6326,Z2648,Z2648⟩,⟨Z3456,(R (R Z7677 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1188 87),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R (R Z2099 u72 72) u102 102),Z5645,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨(R u87 Z2832 87),(R (R Z6916 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4169 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z5209 u22 22),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u45 Z2300 45),Z5713,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2986,(R (R Z7247 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4494 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1668 92),Z5299,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2513 113),Z5807,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3202,Z7436,Z3202,Z3202⟩⟩,⟨⟨(R u92 Z1023 92),Z4684,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u45 Z1899 45),(R Z5455 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2671,(R (R Z6710 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3506,(R Z7782 u30 30),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R (R Z7842 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u87 Z1071 87),(R Z5063 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2018,(R Z5491 u22 22),Z2018,Z2018⟩,⟨(R u113 Z2714 113),(R Z6767 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1231 87),(R Z5153 u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2204,(R (R Z5667 u27 27) u91 91),Z2204,Z2204⟩,⟨Z2876,(R Z7007 u30 30),Z2876,Z2876⟩⟩,⟨⟨(R u76 Z499 76),Z4241,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1517,Z5245,Z1517,Z1517⟩,⟨Z2329,Z5744,Z2329,Z2329⟩,⟨(R u107 Z3037 107),(R Z7315 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4524 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1782 u102 102),(R (R Z5356 u27 27) u91 91),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2549 113),Z5859,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3262 u128 128),(R Z7513 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R Z5082 u78 78),Z1133,Z1133⟩,⟨Z2049,(R (R Z5592 u27 27) u91 91),Z2049,Z2049⟩,⟨Z2769,(R Z6797 u30 30),Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3874,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1305,(R (R Z5171 u78 78) u102 102),Z1305,Z1305⟩,⟨(R u107 Z2228 107),(R (R (R Z5685 u27 27) u91 91) u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,(R (R Z7081 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4368 u22 22),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1572,Z5261,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5765 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3099 u128 128),(R (R Z7367 u16 16) u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z932,Z4574,Z932,Z932⟩,⟨Z1858,(R Z5393 u102 102),Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R Z6037 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3394,(R (R Z7626 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1176 87),(R (R Z5119 u78 78) u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u8 Z2065 8),Z5614,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2808,(R (R Z6862 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4141 u27 27) u78 78) u91 91),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1342,(R Z5187 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2250 43),(R (R Z5701 u27 27) u91 91),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2966,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2966,Z2966⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4472 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1621 u91 91),Z5278,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R Z2484 u128 128),Z5781,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3151 109),Z7400,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z996,Z4616,Z996,Z996⟩,⟨Z1880,(R Z5442 u22 22),Z1880,Z1880⟩,⟨Z2659,(R (R Z6348 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3464,(R (R Z7687 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3774,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u87 Z1192 87),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5650,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,(R Z6926 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z414 1),(R Z4180 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z5213 u22 22),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u45 Z2311 45),(R Z5717 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2990,Z7266,Z2990,Z2990⟩⟩,⟨⟨Z753,(R (R Z4498 u27 27) u91 91),Z753,Z753⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5307,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),(R Z5819 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3206 u128 128),(R Z7459 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1027,Z4700,Z1027,Z1027⟩,⟨(R u109 Z1936 109),(R Z5459 u22 22),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2675,(R Z6722 u30 30),Z2675,Z2675⟩,⟨Z3524,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R (R Z7850 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1093,(R Z5067 u78 78),Z1093,Z1093⟩,⟨Z2023,(R Z5498 u22 22),Z2023,Z2023⟩,⟨(R u113 Z2726 113),(R Z6774 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1238,(R (R Z5157 u78 78) u102 102),Z1238,Z1238⟩,⟨(R u43 Z2212 43),(R (R Z5671 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2885,Z7016,Z2885,Z2885⟩⟩,⟨⟨Z512,Z4248,Z512,Z512⟩,⟨Z1549,(R (R Z5249 u27 27) u91 91),Z1549,Z1549⟩,⟨(R u45 Z2333 45),Z5750,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3073 u64 64),(R (R Z7334 u16 16) u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4542,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1793 43),(R (R Z5360 u27 27) u91 91),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2553 113),Z5863,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3322,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,(R Z5087 u78 78),Z1137,Z1137⟩,⟨(R u8 Z2053 8),(R (R Z5596 u27 27) u91 91),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2778,(R Z6820 u30 30),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z302 8),Z3878,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1316,(R Z5175 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2234 107),(R (R Z5689 u27 27) u91 91),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2950,(R (R Z7127 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z4424 u27 27) u91 91),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1588,Z5265,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5769,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3115 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4582,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1864,Z5407,Z1864,Z1864⟩,⟨(R u113 Z2616 113),(R Z6236 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3413,Z7637,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1180 87),(R Z5124 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u8 Z2069 8),(R Z5627 u102 102),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2817 87),(R (R Z6877 u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4146 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u92 Z1347 92),(R Z5191 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z5705 u27 27) u91 91),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2975,(R Z7206 u30 30),Z2975,Z2975⟩⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4482 u27 27) u91 91) u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5288 u102 102),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),Z5786,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3179 u64 64),Z7408,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1005,(R Z4636 u102 102),Z1005,Z1005⟩,⟨Z1884,(R (R (R (R Z5446 u22 22) u27 27) u91 91) u102 102),Z1884,Z1884⟩,⟨Z2663,(R (R Z6490 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3489,Z7706,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3800,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1196 87),(R (R Z5140 u78 78) u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5655 u27 27) u91 91) u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,Z6940,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z446 65),(R Z4196 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1489 u30 30),(R Z5219 u22 22),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2315 109),(R Z5727 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,(R (R Z7286 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z773,(R (R Z4502 u27 27) u91 91),Z773,Z773⟩,⟨Z1742,Z5312,Z1742,Z1742⟩,⟨(R u113 Z2521 113),Z5839,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3210 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1031,Z4712,Z1031,Z1031⟩,⟨Z1956,(R (R Z5473 u22 22) u102 102),Z1956,Z1956⟩,⟨Z2679,(R (R Z6730 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3553,(R (R Z7807 u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,(R Z5071 u78 78),Z1125,Z1125⟩,⟨Z2032,(R Z5503 u22 22),Z2032,Z2032⟩,⟨Z2742,(R Z6784 u30 30),Z2742,Z2742⟩⟩,⟨⟨Z256,Z3860,Z256,Z256⟩,⟨(R Z1275 u27 27),(R Z5163 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2217 43),(R (R Z5676 u27 27) u91 91),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2891 u128 128),(R (R Z7033 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4299,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1556,(R (R Z5253 u27 27) u91 91),Z1556,Z1556⟩,⟨(R u45 Z2337 45),Z5755,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7342 u16 16) u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z908 u22 22),Z4556,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u107 Z1818 107),Z5375,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z5868,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3328,(R (R Z7560 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,(R (R Z5097 u22 22) u78 78),Z1141,Z1141⟩,⟨Z2057,Z5604,Z2057,Z2057⟩,⟨(R Z2786 u102 102),Z6831,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u8 Z309 8),Z3882,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5179 u78 78),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2240 107),(R (R Z5693 u27 27) u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2957,(R (R Z7157 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨Z618,Z4436,Z618,Z618⟩,⟨Z1602,(R Z5269 u102 102),Z1602,Z1602⟩,⟨(R Z2457 u16 16),Z5773,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3134 109),(R Z7385 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u87 Z969 87),Z4587,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1870,Z5417,Z1870,Z1870⟩,⟨Z2635,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2635,Z2635⟩,⟨Z3451,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1184 87),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2092,Z5634,Z2092,Z2092⟩,⟨(R u87 Z2822 87),Z6893,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4156 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1353,Z5199,Z1353,Z1353⟩,⟨(R u107 Z2276 107),(R Z5709 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2982,Z7232,Z2982,Z2982⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4489 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u92 Z1652 92),Z5293,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2509 113),(R Z5791 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7428,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z1018,(R Z4648 u102 102),Z1018,Z1018⟩,⟨Z1888,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1888,Z1888⟩,⟨Z2667,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2667,Z2667⟩,⟨Z3498,(R (R Z7722 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z194,Z3817,Z194,Z194⟩,⟨Z1201,(R Z5144 u78 78),Z1201,Z1201⟩,⟨Z2176,(R (R Z5659 u27 27) u91 91),Z2176,Z2176⟩,⟨Z2856,(R Z6973 u30 30),Z2856,Z2856⟩⟩,⟨⟨Z466,Z4212,Z466,Z466⟩,⟨Z1493,Z5237,Z1493,Z1493⟩,⟨(R u109 Z2321 109),Z5733,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2998,(R Z7296 u16 16),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z809 76),(R (R Z4506 u27 27) u91 91),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1755,Z5347,Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z5846,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3235 u64 64),(R (R Z7478 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1038,Z4726,Z1038,Z1038⟩,⟨Z1964,(R Z5478 u22 22),Z1964,Z1964⟩,⟨(R u49 Z2687 49),Z6749,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3564,Z7818,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R (R Z7836 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z1067 u22 22),(R Z5060 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1969,(R (R Z5487 u22 22) u102 102),Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5150 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2201,(R (R (R Z5664 u27 27) u91 91) u102 102),Z2201,Z2201⟩,⟨Z2867,(R (R Z6991 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z483 u12 12),Z4232,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1514,Z5242,Z1514,Z1514⟩,⟨(R u109 Z2326 109),Z5741,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3028 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4514,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1778 u102 102),(R (R Z5353 u27 27) u91 91),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2530 49),Z5855,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3258 u128 128),(R Z7503 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3660,Z35,Z35⟩,⟨Z1130,(R Z5079 u78 78),Z1130,Z1130⟩,⟨Z2046,(R (R Z5589 u27 27) u91 91),Z2046,Z2046⟩,⟨(R Z2759 u22 22),(R (R Z6792 u64 64) u128 128),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3866,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1301 u91 91),(R (R Z5168 u78 78) u102 102),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2224 43),(R (R (R Z5682 u27 27) u91 91) u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),(R Z7060 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z4340 u22 22) u102 102),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R Z1568 u78 78),Z5258,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2361 109),(R Z5761 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u92 Z3093 92),(R (R Z7362 u16 16) u30 30),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z927,Z4562,Z927,Z927⟩,⟨Z1837,Z5381,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6012,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3378,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R Z5116 u78 78),Z1146,Z1146⟩,⟨(R u8 Z2062 8),Z5610,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2795,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z344,(R Z4124 u78 78),Z344,Z344⟩,⟨Z1338,(R Z5184 u78 78),Z1338,Z1338⟩,⟨(R u43 Z2245 43),(R (R Z5698 u27 27) u91 91),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2962,(R (R Z7179 u16 16) u30 30),Z2962,Z2962⟩⟩,⟨⟨(R u45 Z634 45),Z4457,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1613 87),Z5275,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2479,Z5778,Z2479,Z2479⟩,⟨(R u109 Z3145 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z992,Z4604,Z992,Z992⟩,⟨Z1877,(R Z5438 u22 22),Z1877,Z1877⟩,⟨Z2649,Z6328,Z2649,Z2649⟩,⟨Z3458,(R (R Z7681 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1189 87),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2100 u72 72),Z5646,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2833 87),(R Z6920 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4171 u78 78),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u92 (R u76 Z1455 76) 92),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u45 Z2301 45),Z5714,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2987,(R Z7260 u30 30),Z2987,Z2987⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4495 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1675 u128 128),Z5300,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2514 113),Z5814,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3203,Z7438,Z3203,Z3203⟩⟩,⟨⟨(R u92 Z1024 92),Z4688,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1913,(R (R Z5456 u22 22) u102 102),Z1913,Z1913⟩,⟨Z2672,(R Z6715 u16 16),Z2672,Z2672⟩,⟨Z3517,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R (R Z7845 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u87 Z1072 87),(R Z5064 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2020,(R Z5493 u22 22),Z2020,Z2020⟩,⟨(R u113 Z2718 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3831,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1232 87),(R Z5154 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2205,(R (R Z5668 u27 27) u91 91),Z2205,Z2205⟩,⟨Z2878,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z500 76),Z4243,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1518,Z5246,Z1518,Z1518⟩,⟨(R u45 Z2330 45),Z5745,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3042 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4532,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,(R (R Z5357 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z5860,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3263,Z7516,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,(R Z5083 u78 78),Z1134,Z1134⟩,⟨Z2050,(R (R Z5593 u27 27) u91 91),Z2050,Z2050⟩,⟨Z2771,Z6801,Z2771,Z2771⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3875,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1306 u91 91),(R Z5172 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2229 107),(R (R (R Z5686 u27 27) u91 91) u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R (R Z7094 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z4421 u27 27) u91 91),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1575,Z5262,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5766 u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3105,(R (R Z7368 u16 16) u30 30),Z3105,Z3105⟩⟩,⟨⟨Z933,Z4575,Z933,Z933⟩,⟨Z1859,Z5399,Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R Z6040 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3395,(R (R Z7632 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1177 87),(R Z5120 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2066,Z5615,Z2066,Z2066⟩,⟨(R Z2809 u23 23),Z6869,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z354 8),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1343,(R Z5188 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2269 107),(R (R Z5702 u27 27) u91 91),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2971,(R Z7193 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4474 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1625,Z5281,Z1625,Z1625⟩,⟨(R Z2485 u128 128),Z5783,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3153,(R Z7402 u30 30),Z3153,Z3153⟩⟩,⟨⟨Z999,Z4620,Z999,Z999⟩,⟨Z1881,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1881,Z1881⟩,⟨Z2660,(R (R Z6398 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3465,(R Z7700 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3793,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1193 87),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5651,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2843,(R Z6930 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),(R Z4184 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R Z1461 u91 91) 92),(R (R Z5214 u22 22) u102 102),(R u92 (R Z1461 u91 91) 92),(R u92 (R Z1461 u91 91) 92)⟩,⟨(R u45 Z2312 45),Z5720,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2991,Z7270,Z2991,Z2991⟩⟩,⟨⟨Z758,(R (R Z4499 u27 27) u91 91),Z758,Z758⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5309,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R Z5825 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3207 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1028,Z4704,Z1028,Z1028⟩,⟨(R Z1939 u102 102),(R Z5460 u22 22),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2676,Z6723,Z2676,Z2676⟩,⟨Z3525,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R (R Z7851 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1122,(R Z5068 u78 78),Z1122,Z1122⟩,⟨Z2026,(R Z5499 u22 22),Z2026,Z2026⟩,⟨Z2731,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1242,(R Z5158 u78 78),Z1242,Z1242⟩,⟨(R u43 Z2213 43),(R (R (R Z5672 u27 27) u91 91) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2888 u128 128),(R (R Z7021 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4252,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1550,(R (R (R Z5250 u27 27) u91 91) u102 102),Z1550,Z1550⟩,⟨(R u45 Z2334 45),Z5751,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7335 u16 16),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z883,Z4544,Z883,Z883⟩,⟨(R u43 Z1801 43),(R (R Z5361 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2554 113),Z5864,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3325,(R (R Z7545 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1138,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),Z1138,Z1138⟩,⟨Z2054,(R (R Z5597 u27 27) u91 91),Z2054,Z2054⟩,⟨(R Z2781 u102 102),Z6821,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u8 Z304 8),Z3879,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1317,(R Z5176 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2237 107),(R (R Z5690 u27 27) u91 91),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2952,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4429,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R Z1596 u23 23),Z5266,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5770,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3117 45),(R Z7377 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z959 u23 23),Z4583,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1866,Z5408,Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R Z6240 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3415,(R (R Z7642 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1181 87),(R Z5125 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2080,(R Z5629 u102 102),Z2080,Z2080⟩,⟨Z2818,(R (R Z6880 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u8 Z363 8),(R Z4148 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u92 Z1348 92),(R Z5192 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2273 107),(R (R Z5706 u27 27) u91 91),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2976,Z7210,Z2976,Z2976⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4484 u27 27) u91 91) u102 102),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5289 u102 102),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),Z5787,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7410 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z1008,(R Z4640 u102 102),Z1008,Z1008⟩,⟨Z1885,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1885,Z1885⟩,⟨Z2664,Z6510,Z2664,Z2664⟩,⟨Z3491,Z7710,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3810,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1197 87),(R Z5141 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5656 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,(R (R Z6945 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z449 65),Z4204,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1490 u30 30),(R Z5221 u22 22),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2316 109),(R Z5728 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2995,(R (R Z7292 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z774,(R (R Z4503 u27 27) u91 91),Z774,Z774⟩,⟨Z1743,(R (R (R Z5315 u22 22) u27 27) u91 91),Z1743,Z1743⟩,⟨Z2522,Z5842,Z2522,Z2522⟩,⟨Z3211,Z7468,Z3211,Z3211⟩⟩,⟨⟨(R u92 Z1032 92),Z4716,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1959,(R Z5474 u22 22),Z1959,Z1959⟩,⟨Z2680,(R Z6732 u16 16),Z2680,Z2680⟩,⟨Z3557,(R (R Z7811 u64 64) u128 128),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,(R Z5072 u78 78),Z1126,Z1126⟩,⟨Z2038,(R Z5505 u22 22),Z2038,Z2038⟩,⟨Z2748,Z6785,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z258 8),Z3861,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1278 u27 27),(R Z5164 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2218 43),(R (R Z5678 u27 27) u91 91),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2892 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4300,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1558,(R (R Z5254 u27 27) u91 91),Z1558,Z1558⟩,⟨(R u45 Z2338 45),Z5757,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7344 u16 16) u30 30),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z920,(R Z4557 u102 102),Z920,Z920⟩,⟨(R u107 Z1819 107),Z5376,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z5872,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3337,(R (R Z7566 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R (R Z5098 u22 22) u78 78),Z1142,Z1142⟩,⟨(R u8 Z2058 8),Z5605,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2787,Z6834,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z340 87),Z3883,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u92 Z1334 92),(R Z5180 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2241 107),(R (R Z5694 u27 27) u91 91),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2958,Z7159,Z2958,Z2958⟩⟩,⟨⟨(R u45 Z622 45),Z4442,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u87 Z1606 87),Z5270,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5774,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3137 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u87 Z981 87),Z4588,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1873,(R (R (R Z5431 u22 22) u27 27) u91 91),Z1873,Z1873⟩,⟨Z2645,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2645,Z2645⟩,⟨Z3452,Z7665,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1185 87),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2096 u102 102),Z5638,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u87 Z2823 87),Z6895,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4158 u78 78) u102 102),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1358,Z5204,Z1358,Z1358⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5710,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2983,(R (R Z7237 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4490 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u92 Z1657 92),Z5295,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2510 113),(R Z5792 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3189,Z7429,Z3189,Z3189⟩⟩,⟨⟨Z1019,Z4656,Z1019,Z1019⟩,⟨Z1889,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1889,Z1889⟩,⟨Z2668,Z6666,Z2668,Z2668⟩,⟨Z3500,(R (R Z7732 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3818,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u8 Z1218 8),(R Z5145 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2177,(R (R Z5660 u27 27) u91 91),Z2177,Z2177⟩,⟨Z2863,Z6974,Z2863,Z2863⟩⟩,⟨⟨Z476,Z4214,Z476,Z476⟩,⟨Z1497,Z5238,Z1497,Z1497⟩,⟨(R u109 Z2322 109),Z5735,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R (R Z7298 u16 16) u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z4507 u27 27) u91 91),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1756,Z5348,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z5850,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3236 u64 64),Z7480,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1042,Z4728,Z1042,Z1042⟩,⟨Z1965,(R Z5480 u22 22),Z1965,Z1965⟩,⟨(R u49 Z2688 49),Z6750,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3589,Z7819,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R (R Z7839 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R Z1068 u23 23),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1996,(R Z5488 u22 22),Z1996,Z1996⟩,⟨(R u113 Z2712 113),(R Z6764 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1228 87),(R Z5151 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2202,(R (R Z5665 u27 27) u91 91),Z2202,Z2202⟩,⟨Z2869,(R Z7001 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z488 76),Z4236,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1515,Z5243,Z1515,Z1515⟩,⟨(R u109 Z2327 109),Z5742,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3031 107),(R Z7308 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4516,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1779 u102 102),(R (R Z5354 u27 27) u91 91),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2531 49),Z5856,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3260 u128 128),Z7507,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,(R (R Z5080 u78 78) u102 102),Z1131,Z1131⟩,⟨Z2047,(R (R (R Z5590 u27 27) u91 91) u102 102),Z2047,Z2047⟩,⟨Z2762,Z6794,Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3868,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1302 u91 91),(R (R Z5169 u78 78) u102 102),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2226 107),(R (R (R Z5683 u27 27) u91 91) u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2934 113),(R Z7062 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4357 u22 22),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1569 u78 78),Z5259,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z5763 u102 102),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u92 Z3094 92),(R (R Z7364 u16 16) u30 30),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z930,Z4566,Z930,Z930⟩,⟨Z1850,(R Z5382 u102 102),Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3392,(R (R Z7611 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,(R Z5117 u78 78),Z1147,Z1147⟩,⟨Z2063,Z5611,Z2063,Z2063⟩,⟨Z2801,Z6856,Z2801,Z2801⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4132 u22 22) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1339,(R Z5185 u78 78),Z1339,Z1339⟩,⟨(R u43 Z2247 43),(R (R Z5699 u27 27) u91 91),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2963,(R Z7180 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u45 Z637 45),Z4459,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1614,Z5276,Z1614,Z1614⟩,⟨(R Z2482 u128 128),Z5779,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 Z3147 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z993,Z4608,Z993,Z993⟩,⟨Z1878,(R Z5439 u22 22),Z1878,Z1878⟩,⟨Z2650,Z6332,Z2650,Z2650⟩,⟨Z3460,(R (R Z7684 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3769,Z139,Z139⟩,⟨(R u87 Z1190 87),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R Z2101 u72 72) u102 102),Z5647,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2834,(R (R Z6923 u16 16) u30 30),Z2834,Z2834⟩⟩,⟨⟨Z406,(R Z4172 u78 78),Z406,Z406⟩,⟨(R u92 (R u76 Z1456 76) 92),(R Z5211 u22 22),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u45 Z2309 45),Z5715,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2988,(R Z7263 u30 30),Z2988,Z2988⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4496 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5301,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z5816,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3204,(R (R Z7443 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z1025,Z4692,Z1025,Z1025⟩,⟨(R u109 Z1930 109),(R Z5457 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,Z6717,Z2673,Z2673⟩,⟨Z3519,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R (R Z7847 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5065 u78 78) u102 102),Z1076,Z1076⟩,⟨Z2021,(R Z5495 u22 22),Z2021,Z2021⟩,⟨(R u113 Z2719 113),(R Z6771 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1234 87),(R Z5155 u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2206,(R (R Z5669 u27 27) u91 91),Z2206,Z2206⟩,⟨Z2879,Z7014,Z2879,Z2879⟩⟩,⟨⟨(R u76 Z501 76),Z4244,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1546,(R (R Z5247 u27 27) u91 91),Z1546,Z1546⟩,⟨(R u45 Z2331 45),Z5747,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3047 u91 91),(R (R Z7323 u16 16) u30 30),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4536,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z5358 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),Z5861,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3318,Z7517,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1135,(R Z5084 u78 78),Z1135,Z1135⟩,⟨Z2051,(R (R Z5594 u27 27) u91 91),Z2051,Z2051⟩,⟨Z2773,Z6803,Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3876,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1307,(R Z5173 u78 78),Z1307,Z1307⟩,⟨(R u107 Z2230 107),(R (R Z5687 u27 27) u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2947,Z7110,Z2947,Z2947⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z4422 u27 27) u91 91),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1576,Z5263,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5767 u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3108 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z934,Z4576,Z934,Z934⟩,⟨Z1862,Z5403,Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z6085,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3399,(R Z7634 u30 30),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z87,Z3738,Z87,Z87⟩,⟨(R u87 Z1178 87),(R Z5121 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u8 Z2067 8),Z5616,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2810 u23 23),(R (R Z6873 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z356 8),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u92 Z1345 92),(R Z5189 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2270 107),(R (R Z5703 u27 27) u91 91),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2972,Z7194,Z2972,Z2972⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4476 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5282,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R Z2486 u128 128),Z5784,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3158,Z7405,Z3158,Z3158⟩⟩,⟨⟨Z1001,(R Z4624 u102 102),Z1001,Z1001⟩,⟨Z1882,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1882,Z1882⟩,⟨Z2661,(R (R Z6446 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3467,(R Z7703 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3794,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1194 87),(R Z5138 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5653 u27 27) u91 91),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z437 65),(R Z4186 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1466,(R Z5215 u22 22),Z1466,Z1466⟩,⟨(R u109 Z2313 109),Z5722,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2992,(R (R Z7271 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z764,(R (R Z4500 u27 27) u91 91),Z764,Z764⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5310,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),(R Z5828 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3208 u128 128),Z7462,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u92 Z1029 92),Z4706,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1953,(R Z5461 u22 22),Z1953,Z1953⟩,⟨Z2677,Z6726,Z2677,Z2677⟩,⟨Z3545,(R (R Z7802 u64 64) u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1123,(R Z5069 u78 78),Z1123,Z1123⟩,⟨Z2028,(R Z5500 u22 22),Z2028,Z2028⟩,⟨Z2734,Z6779,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z249 8),Z3858,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1253 u72 72),(R Z5159 u78 78),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u43 Z2214 43),(R (R Z5673 u27 27) u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2889,(R (R Z7026 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u43 Z530 43),Z4262,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1552,(R (R Z5251 u27 27) u91 91),Z1552,Z1552⟩,⟨(R u45 Z2335 45),(R Z5753 u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7337 u16 16),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z904 u22 22),Z4548,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u43 Z1802 43),(R (R Z5362 u27 27) u91 91),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2555 113),Z5865,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3326,Z7552,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1139,(R (R (R Z5094 u22 22) u78 78) u102 102),Z1139,Z1139⟩,⟨Z2055,Z5598,Z2055,Z2055⟩,⟨(R Z2783 u102 102),Z6824,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u8 Z305 8),Z3880,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1327,(R Z5177 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2238 107),(R (R Z5691 u27 27) u91 91),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2953,(R (R Z7151 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4430,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u87 Z1600 87),Z5267,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5771,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3119 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z960 u27 27),Z4585,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1867,Z5413,Z1867,Z1867⟩,⟨Z2626,(R (R Z6260 u16 16) u30 30),Z2626,Z2626⟩,⟨Z3417,(R Z7654 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1182 87),(R Z5126 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2081,(R Z5630 u102 102),Z2081,Z2081⟩,⟨(R u87 Z2820 87),(R (R Z6883 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4149 u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u92 Z1349 92),(R (R Z5196 u27 27) u91 91),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2274 107),(R (R Z5707 u27 27) u91 91),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2978,(R (R Z7226 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4486 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5290 u102 102),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),Z5788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7422 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z1016,(R Z4644 u102 102),Z1016,Z1016⟩,⟨Z1886,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1886,Z1886⟩,⟨Z2665,(R (R Z6530 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3495,(R (R Z7711 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3813,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u87 Z1198 87),(R Z5142 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2155,(R (R Z5657 u27 27) u91 91),Z2155,Z2155⟩,⟨Z2852,Z6947,Z2852,Z2852⟩⟩,⟨⟨Z455,(R (R Z4206 u27 27) u91 91),Z455,Z455⟩,⟨(R Z1491 u30 30),(R (R Z5235 u27 27) u91 91),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2317 109),(R Z5729 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2996,(R Z7293 u16 16),Z2996,Z2996⟩⟩,⟨⟨Z775,(R (R Z4504 u27 27) u91 91),Z775,Z775⟩,⟨Z1744,(R (R Z5340 u27 27) u91 91),Z1744,Z1744⟩,⟨(R u49 Z2523 49),Z5843,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3232 u64 64),Z7474,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u92 Z1033 92),Z4720,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1961,(R Z5476 u22 22),Z1961,Z1961⟩,⟨Z2681,Z6740,Z2681,Z2681⟩,⟨Z3560,(R (R Z7814 u64 64) u128 128),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3653,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R Z5075 u78 78),Z1127,Z1127⟩,⟨Z2041,(R Z5507 u22 22),Z2041,Z2041⟩,⟨Z2755,Z6788,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z260 8),Z3862,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1286,(R (R Z5165 u78 78) u102 102),Z1286,Z1286⟩,⟨(R u43 Z2221 43),(R (R Z5679 u27 27) u91 91),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2902 49),(R (R Z7052 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4312,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1560,(R (R Z5255 u27 27) u91 91),Z1560,Z1560⟩,⟨(R u45 Z2339 45),Z5758,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3080,(R Z7345 u16 16),Z3080,Z3080⟩⟩,⟨⟨Z921,(R Z4558 u102 102),Z921,Z921⟩,⟨(R u107 Z1827 107),Z5377,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),Z5972,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3352,Z7573,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,(R (R Z5099 u22 22) u78 78),Z1143,Z1143⟩,⟨(R u8 Z2059 8),Z5607,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2789,(R (R Z6838 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z341,Z3884,Z341,Z341⟩,⟨(R u92 Z1335 92),(R Z5181 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2242,(R (R Z5695 u27 27) u91 91),Z2242,Z2242⟩,⟨Z2959,(R (R Z7162 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u45 Z625 45),Z4448,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u87 Z1607 87),Z5271,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5775,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),(R Z7390 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z986 u91 91),(R Z4589 u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1874,(R Z5432 u22 22),Z1874,Z1874⟩,⟨Z2646,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2646,Z2646⟩,⟨Z3454,(R (R Z7666 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1186 87),(R (R (R (R Z5130 u27 27) u78 78) u91 91) u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R Z2097 u72 72) u102 102),Z5642,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u87 Z2828 87),(R (R Z6900 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4166 u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5205,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5711,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2984,(R Z7239 u30 30),Z2984,Z2984⟩⟩,⟨⟨Z724,(R (R Z4492 u27 27) u91 91),Z724,Z724⟩,⟨(R u92 Z1662 92),Z5297,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2511 113),Z5798,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3191,(R (R Z7433 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨Z1021,Z4676,Z1021,Z1021⟩,⟨Z1890,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1890,Z1890⟩,⟨Z2669,(R (R Z6669 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3501,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3823,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1219,(R Z5147 u78 78),Z1219,Z1219⟩,⟨Z2178,(R (R Z5661 u27 27) u91 91),Z2178,Z2178⟩,⟨(R Z2864 u64 64),Z6977,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z477,Z4216,Z477,Z477⟩,⟨Z1498,(R Z5239 u102 102),Z1498,Z1498⟩,⟨(R u109 Z2323 109),Z5738,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3005 43),(R Z7299 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z813,(R (R Z4508 u27 27) u91 91),Z813,Z813⟩,⟨Z1771,Z5349,Z1771,Z1771⟩,⟨(R u49 Z2527 49),Z5852,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3237,(R (R Z7482 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R (R Z1063 u22 22) u23 23),Z4732,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1966,(R (R Z5483 u22 22) u102 102),Z1966,Z1966⟩,⟨(R u49 Z2693 49),(R Z6755 u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3591,(R (R Z7822 u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35188 ok35188)
