import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s34388 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309885) (lf 90117) (lf 90117)) (node (lf 123708011454609) (lf 8264916043329066860560) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302181895) (lf 113262180548666) (lf 5302181895) (lf 5302181895)) (node (lf 7047258149) (lf 114359947362316) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 3178869) (lf 110510650499205) (lf 110510650499205)) (node (lf 10994520700901422022666) (lf 105563317338136) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114362968260804) (lf 1144046258962169910) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129722466349) (lf 828752502127525924) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114908697059465) (lf 139651064250398) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015777091751) (lf 8855211861385427648542) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855378520966094717072) (lf 1144030867007111240) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846348531) (lf 1062939679261163556) (lf 16846348531) (lf 16846348531))) (node (node (lf 101715631349909) (lf 139651064479802) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200686117051) (lf 7822284270745919422504) (lf 140200686117051) (lf 140200686117051)) (node (lf 761939) (lf 140751649833016) (lf 761939) (lf 761939)) (node (lf 17249067249) (lf 129757942218856) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 7379535378184181071888) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 116561655005256) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 12751192076) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 878285499884830736) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 7379535382582227583000) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 8855364999165921312826) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 15839002732) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 8264961087021922041886) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311307415701) (lf 1144037464479629390) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 101166478721066) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595987) (lf 139651400097864) (lf 2080595987) (lf 2080595987)) (node (lf 17114325151) (lf 1144046258022645800) (lf 17114325151) (lf 17114325151)) (node (lf 2056347) (lf 828750301493657608) (lf 2056347) (lf 2056347)) (node (lf 3326211) (lf 1153049060304551992) (lf 3326211) (lf 3326211)))) (node (node (node (lf 882795696851320965) (lf 3359063) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 127005875314855) (lf 8265069165716397735952) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035209) (lf 123159530176596) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 936853181466918924) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43431850270731) (lf 13087473688) (lf 43431850270731) (lf 43431850270731)) (node (lf 12819193999) (lf 1144024266716020760) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395977) (lf 8855337980866691924032) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 1044939577892864062) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954846693886673028) (lf 16107044899) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 864792845495894168) (lf 7600977379558972555294) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827033) (lf 116008006680590) (lf 1827033) (lf 1827033)) (node (lf 13872496542763149099064) (lf 8560172049193664806954) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10738679956) (lf 123158389522528) (lf 10738679956) (lf 10738679956)) (node (lf 140750441873568) (lf 1144014372453400620) (lf 140750441873568) (lf 140750441873568)) (node (lf 1585320401457348688) (lf 97865662087176) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293461) (lf 9003056050843736145988) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 1144001176971493400) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 1144019870682710070) (lf 15772246155) (lf 15772246155)) (node (lf 1080992018976014504) (lf 129751902421006) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10671480971) (lf 878296495940796446) (lf 10671480971) (lf 10671480971)) (node (lf 133602945163411) (lf 92369580261406) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858284177) (lf 1008911877701107776) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107217) (lf 7674611236765148987428) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282159239) (lf 900827140072210486) (lf 12282159239) (lf 12282159239)) (node (lf 855786745484361882) (lf 109962437656616) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385289) (lf 14161477688) (lf 5973385289) (lf 5973385289)) (node (lf 17248985325) (lf 15838576700) (lf 17248985325) (lf 17248985325))) (node (node (lf 8191210140077751713934) (lf 7526983229984559317008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 1080958476622889004) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 140746615652360) (lf 1876163) (lf 1876163)) (lf 3260709)))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 102264245534736) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 12483231802) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 90163980304396) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001391241) (lf 3375481) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550774955) (lf 116558433779736) (lf 12550774955) (lf 12550774955)) (node (lf 44535523139599) (lf 7822320309438543102010) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057873069) (lf 936839992696242214) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 936836693155233928) (lf 139651064332328) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135802102669479) (lf 102265185058846) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 8855365009061525962828) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 8560226089090658467876) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007061) (lf 954870336271843392) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575583) (lf 7527172394363048755240) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 950373883335802942) (lf 680011) (lf 680011)) (node (lf 141304358904001) (lf 134156257230956) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 2483101701) (lf 2483101701)) (node (lf 1026913085091496068) (lf 7822284257551779889168) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485861384) (lf 17047289928) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 15838576652) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 878301992559493136) (lf 11476885643) (lf 11476885643)) (node (lf 33538124849165) (lf 837753101628162072) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 8855392020763685584954) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648378493627318350) (lf 855781796473192498) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 46730922074117) (lf 13087752250) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953443865) (lf 7600896314765679738910) (lf 35737953443865) (lf 35737953443865)) (node (lf 972894631594852500) (lf 1008922872817385556) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783927) (lf 127554758180906) (lf 17114783927) (lf 17114783927))) (node (node (lf 3959644171) (lf 1080976073842098252) (lf 3959644171) (lf 3959644171)) (node (lf 1441187619047702584) (lf 105564659515436) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 140748226887688) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 1044942872669356092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 15503515783) (lf 8855446040869469945872) (lf 15503515783) (lf 15503515783)) (node (lf 8560262138234951729288) (lf 131956428636256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 140751447654412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43432789794827) (lf 864780748853870616) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040386703) (lf 918817894920978456) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395921) (lf 7822338327135587500096) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372026984762366017742) (lf 1044949473497514064) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080563219) (lf 983075) (lf 2080563219) (lf 2080563219)) (node (lf 34638710399019) (lf 1144026466141962270) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728711) (lf 116012436684880) (lf 1728711) (lf 1728711)) (node (lf 2089211) (lf 17181327410) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 17047249016) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 837764096744439852) (lf 614467) (lf 614467)) (node (lf 141302345441441) (lf 107761266884616) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424537) (lf 1153049061915164752) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402149) (lf 7822176175558769311768) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 8265060179407863906358) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 1153025967741452302) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706439) (lf 878301993499017246) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177395601554) (lf 7527028273677414498334) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085556937) (lf 139650862612544) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 101166076067876) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330428896601853558792) (lf 954870335600754742) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126002723126591642) (lf 123156577386536) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120967257) (lf 13959323728) (lf 8120967257) (lf 8120967257)) (node (lf 16779215084) (lf 114361960628286) (lf 16779215084) (lf 16779215084))) (node (node (lf 15100813471) (lf 1144001176434622480) (lf 15100813471) (lf 15100813471)) (node (lf 117111478853765) (lf 105565330604086) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 1153025967338799112) (lf 1892547) (lf 1892547)) (lf 3211559)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 113262583201856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 936839987327189004) (lf 15638241445) (lf 15638241445))) (node (node (lf 6198790635083801870468) (lf 3473785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 17046896664) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465414) (lf 1144024268997722170) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177957) (lf 855777398426681386) (lf 16175177957) (lf 16175177957))) (node (node (lf 114359947894920) (lf 13087637548) (lf 114359947894920) (lf 114359947894920)) (node (lf 7010591510958326464662) (lf 113260301500446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 1008918474770874444) (lf 1990867) (lf 1990867)) (node (lf 1675403390463279188) (lf 11140562982) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 119309428007049) (lf 105564055994432) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911309471) (lf 8855355982071061905448) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827019) (lf 140752455336016) (lf 1827019) (lf 1827019)) (node (lf 141303419248833) (lf 1153022671622438962) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192706764834) (lf 8265042144118633463824) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128106595147913) (lf 131955086458956) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 855785088431357964) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626565) (lf 1008913528579162128) (lf 42332338626565) (lf 42332338626565)) (node (lf 130303739125925) (lf 7600923333064909127704) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434573) (lf 1008908579166224442) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058063) (lf 1044936279357980728) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1243039678253408260) (lf 13087801408) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 106115288719529) (lf 1144016570537164830) (lf 106115288719529) (lf 106115288719529)) (node (lf 974937) (lf 1144046261780742240) (lf 974937) (lf 974937)) (node (lf 66528440295481) (lf 1153019372550635562) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1532059) (lf 113260637388878) (lf 1532059) (lf 1532059)) (node (lf 106115691389089) (lf 116559775957036) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843423) (lf 8560027915313891016712) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 140753326932028) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 6198817661073102192664) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 17047617648) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 1044923084010487822) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 87420906365067) (lf 1080971123154092056) (lf 87420906365067) (lf 87420906365067)) (node (lf 130853293572238) (lf 927825094175735832) (lf 130853293572238) (lf 130853293572238)) (node (lf 62127843385361) (lf 7822347334334842257472) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 140753864228980) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893331) (lf 2080803) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487963) (lf 1144037461258403870) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023647) (lf 14161313828) (lf 2023647) (lf 2023647)) (node (lf 17114816755) (lf 127555697705016) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960982613777367054) (lf 7084234350616960499728) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 900814491527741484) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909216) (lf 130851011411976) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359007))) (node (node (node (lf 84122371432583) (lf 3211631) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447385737) (lf 6715389545532692463640) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 927841586850152502) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 90169885884436) (lf 15906726059) (lf 15906726059))) (node (node (lf 9346855575561) (lf 900827138461597726) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 8855193846986918133790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556881) (lf 1144026468960534600) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919587536) (lf 114360215797796) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573028832560988168) (lf 878307492936286266) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 173727132655660) (lf 7084369471799921393704) (lf 173727132655660) (lf 173727132655660)) (node (lf 8120901657) (lf 15571083368) (lf 8120901657) (lf 8120901657)) (node (lf 141304358953199) (lf 127556503011396) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10805780625) (lf 7527028265980833103888) (lf 10805780625) (lf 10805780625)) (node (lf 8412670172896167502018) (lf 116560447045686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 1153049057083326472) (lf 1925283) (lf 1925283)) (lf 3195179)))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 9664659472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 12885884992) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1062942977795899404) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399558) (lf 3219847) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633913990596238000266) (lf 7600878297068635340824) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967755) (lf 918836586618650682) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177901) (lf 12751994942) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 918828892922937388) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 10604183582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 8265096221399022469198) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615636) (lf 8560118003799113007142) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7969822186296669536392) (lf 1008916280780783688) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200551866527) (lf 1144027566324695080) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056403) (lf 78074452492296) (lf 2056403) (lf 2056403)) (node (lf 3252619) (lf 936849882932019256) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3490127) (lf 13221568645) (lf 13221568645)) (node (lf 12282306727) (lf 7600977371862391160848) (lf 12282306727) (lf 12282306727)) (node (lf 128107668906181) (lf 123159127523406) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 114354578489356) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797121270329483274) (lf 878288798956634136) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 15839109284) (lf 7527172385566955733016) (lf 15839109284) (lf 15839109284)) (node (lf 44535523123217) (lf 139650459959354) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194319) (lf 129753110380604) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876933) (lf 13826023502) (lf 10268876933) (lf 10268876933)) (node (lf 864792845495894168) (lf 1144019869072097310) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 581655) (lf 1728524) (lf 581655) (lf 581655)) (node (lf 13872496543863466164280) (lf 1062942977796046890) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 1008922877850550356) (lf 12550627475) (lf 12550627475)) (node (lf 106115624272032) (lf 17047060524) (lf 106115624272032) (lf 106115624272032)) (node (lf 1843297) (lf 93467615510536) (lf 1843297) (lf 1843297)) (node (lf 3522833) (lf 1153035866567475262) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 7379409281792660979736) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 7822257256844736544822) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 104463134605326) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731956871) (lf 139648916717592) (lf 9731956871) (lf 9731956871)) (node (lf 11289920813158002606098) (lf 1144030863785885720) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178595533) (lf 1144027567935307840) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792662138960) (lf 7231871364596804927524) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10671546515) (lf 837769597188259894) (lf 10671546515) (lf 10671546515)) (node (lf 67624193450027) (lf 94569274638376) (lf 67624193450027) (lf 67624193450027)) (node (lf 2023575) (lf 140752454991910) (lf 2023575) (lf 2023575)) (node (lf 16846250171) (lf 17181376568) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191075032088930599054) (lf 6198817656675055681552) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412128261) (lf 8855364991469339918380) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 8707691939896383438856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079))) (node (node (node (lf 110511187370119) (lf 3441009) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044928033423917192) (lf 774702706844860440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323595) (lf 1144030865799151670) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 129752305074196) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023080250851340) (lf 1008913529518686238) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407757334) (lf 6715389548831227346974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178546321) (lf 927851482454802504) (lf 132505178546321) (lf 132505178546321)) (node (lf 8255348851) (lf 134151425392676) (lf 8255348851) (lf 8255348851))) (node (node (lf 88520954929289) (lf 1008913531397734458) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356211743) (lf 8264979106917989695528) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272265) (lf 2097375) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099733975230) (lf 129756331606096) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15100813457) (lf 6715389541134645952528) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172895966150788) (lf 17047142454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 90170691190796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 8265006124671624741008) (lf 774698308798349328) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217785703672605851654) (lf 116560715481146) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 17181179916) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325701) (lf 3277173) (lf 92919001325701) (lf 92919001325701)) (node (lf 10994736881380184383522) (lf 109961363914776) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 129756332400842) (lf 139650191523894) (lf 129756332400842) (lf 129756332400842)) (node (lf 13429734148749317144620) (lf 90170691387428) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114909770817679) (lf 878301994170105896) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015777091735) (lf 774706005379743774) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906966672) (lf 8855446071655795523656) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16577880243) (lf 140748494700580) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307817394325) (lf 900825489529700416) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953575607) (lf 8855301938875533361192) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 116012436029500) (lf 761931) (lf 761931)) (node (lf 17249067233) (lf 130857453863016) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 774711505958748292) (lf 1144016569597640720) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99135754527527676485877828) (lf 123158724870216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 13153894412) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403045515) (lf 878288798419763216) (lf 10403045515) (lf 10403045515)) (node (lf 33538124898317) (lf 7600896311467144855576) (lf 33538124898317) (lf 33538124898317)) (node (lf 8191291231262545068174) (lf 927843785873408058) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906480301) (lf 15973220462) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 12482723875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 819742001653530654) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704738771093) (lf 1080977168320561230) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783987) (lf 11408998442) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080595979) (lf 954875282128011340) (lf 2080595979) (lf 2080595979)) (node (lf 9371810785588751548574) (lf 139649251999784) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1126021966727823514) (lf 855771899257929736) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3514795) (lf 8781713129760258621496) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1006706695) (lf 1006706695)) (node (lf 127004935774343) (lf 8855364976076177129488) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443769540) (lf 131955623329876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 140750239547404) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 17043571204103) (lf 819744752580083736) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040583339) (lf 7600977376260437671960) (lf 16040583339) (lf 16040583339)) (node (lf 62127843418185) (lf 900825486644019264) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 140750240350270) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 16107462768) (lf 1237015) (lf 1237015)) (node (lf 105565532782744) (lf 8265060166213724373022) (lf 105565532782744) (lf 105565532782744)) (node (lf 1777863) (lf 122606956314666) (lf 1777863) (lf 1777863)) (node (lf 2056315) (lf 8560226092389193351210) (lf 2056315) (lf 2056315))) (node (node (lf 1310874) (lf 139653010710624) (lf 1310874) (lf 1310874)) (node (lf 1597507) (lf 7822257251347178405932) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 101164197019656) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277079) (lf 1153049061109858372) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999369) (lf 92369177608216) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634004080183119200394) (lf 7822320307239519846454) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 17181032462) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955787) (lf 10940039198) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213598867) (lf 6862945487022662680606) (lf 133603213598867) (lf 133603213598867)) (node (lf 132506252353743) (lf 1144037463540105280) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 8707628904894762926116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6715326495144419672198) (lf 918834390481076278) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126004372998078634) (lf 112161460944936) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8120901717) (lf 14966784056) (lf 8120901717) (lf 8120901717)) (node (lf 140754267570412) (lf 15972810812) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10805829785) (lf 8264852992934283558928) (lf 10805829785) (lf 10805829785)) (node (lf 125907840344261) (lf 1144046258291081260) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 7231979435594699227144) (lf 1876131) (lf 1876131)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 17047175226) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 936838887815544844) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187435657) (lf 3408249) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234443) (lf 123155503644696) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806735) (lf 8265042167208377647162) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726093) (lf 11409817642) (lf 15906726093) (lf 15906726093))) (node (node (lf 114358941237384) (lf 11543085091) (lf 114358941237384) (lf 114358941237384)) (node (lf 105015642841239) (lf 105563719991326) (lf 105015642841239) (lf 105015642841239)) (node (lf 942163) (lf 927853681478058060) (lf 942163) (lf 942163)) (node (lf 66528306159701) (lf 1153035864822644772) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 101715631349897) (lf 1008913531800387648) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114341567) (lf 7600959370658021179432) (lf 17114341567) (lf 17114341567)) (node (lf 679963) (lf 140751649882174) (lf 679963) (lf 679963)) (node (lf 17248952545) (lf 17181802604) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 8855301925681393827856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 113263388508236) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 15972810764) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 878307490117713936) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723173) (lf 1144016570134511640) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712209) (lf 954865383637680186) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 101165807665208) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1243006692703223812) (lf 12885426211) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023593) (lf 7822257243650597011486) (lf 66524816023593) (lf 66524816023593)) (node (lf 1098997070630109332) (lf 1144037464882282580) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781943) (lf 129753781469226) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 112163273244748) (lf 1302683) (lf 1302683)) (node (lf 175926223028284) (lf 109962706092076) (lf 175926223028284) (lf 175926223028284)) (node (lf 794719) (lf 6125057697579801018376) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 140750642249788) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 127005875298439) (lf 1008885489422041104) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443769480) (lf 15033368672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 140753326931980) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43432789794823) (lf 900827138058944536) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040583311) (lf 1144026465739309080) (lf 16040583311) (lf 16040583311)) (node (lf 62127843418129) (lf 8265060184905422045248) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 1062963872007028816) (lf 1974385) (lf 1974385))) (node (node (lf 2080563207) (lf 1335416) (lf 2080563207) (lf 2080563207)) (node (lf 34638710399003) (lf 7822347315643144585246) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023635) (lf 122609506451536) (lf 2023635) (lf 2023635)) (node (lf 2056435) (lf 12348522552) (lf 2056435) (lf 2056435))) (node (node (lf 10551960965571011592206) (lf 6346364587667236257808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 1144016571476688940) (lf 1614019) (lf 1614019)) (node (lf 141302345375905) (lf 114358336749576) (lf 141302345375905) (lf 141302345375905)) (lf 3473689))) (node (node (node (lf 40134926016521) (lf 3195245) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402121) (lf 8855193843688383250456) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132458639373) (lf 918834387595395126) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 8560226076996030562318) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892837519) (lf 878304192522305566) (lf 13892837519) (lf 13892837519)) (node (lf 1089973376418857106) (lf 7600815249972386922526) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178579145) (lf 7600977402648716738632) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 11006345252) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330573011789929414664) (lf 1008913531129298998) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227823600260169882) (lf 131952670539816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288921) (lf 14161674320) (lf 6510288921) (lf 6510288921)) (node (lf 17181868268) (lf 127556100358206) (lf 17181868268) (lf 17181868268))) (node (node (lf 123705863954585) (lf 92368640737296) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907571875973) (lf 109963377180726) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 8560172030501967134728) (lf 1892515) (lf 1892515)) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 116557896908816) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 116561118134336) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 11408850956) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 3506553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204227498123) (lf 6863008534118911098904) (lf 129204227498123) (lf 129204227498123)) (node (lf 100948774286038799349235726) (lf 7600977394952135344186) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 11946688562) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1204243) (lf 878301994438541356) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 116558836432926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 1144037464345411660) (lf 1728659) (lf 1728659)) (node (lf 1675405039932047444) (lf 114360350015526) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 6789122479188201341064) (lf 107215269593152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200551866551) (lf 918826691014000680) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056415) (lf 140753058463827) (lf 2056415) (lf 2056415)) (node (lf 1157564758318907584) (lf 140749434224690) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 4630814725) (lf 4630814725)) (node (lf 10847144904496058220550) (lf 8855337954478412857360) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119311039013061) (lf 13691191372) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 1062950674377408524) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 1080971122617221136) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611226276) (lf 7822284261949826400280) (lf 11611226276) (lf 11611226276)) (node (lf 44535523155985) (lf 1144037463137452090) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194343) (lf 1071957877122252856) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876947) (lf 13423370312) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719513) (lf 7600923336363444011038) (lf 106115288719513) (lf 106115288719513)) (node (lf 729111) (lf 139653010096224) (lf 729111) (lf 729111)) (node (lf 66528306077785) (lf 7674674290458467172394) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10671579283) (lf 113262784872526) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744825) (lf 123156845821996) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827023) (lf 91268592222216) (lf 1827023) (lf 1827023)) (node (lf 3162383) (lf 7674728344649111994430) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 6346391613663047041048) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181279307) (lf 2080888) (lf 7181279307) (lf 7181279307)) (node (lf 128108474212521) (lf 90169483231246) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956875) (lf 89620399194136) (lf 9731956875) (lf 9731956875)) (node (lf 130854635782286) (lf 1144027565250953240) (lf 130854635782286) (lf 130854635782286)) (node (lf 62128917192721) (lf 8265069192104676802624) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 91270471270436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671562903) (lf 2080931) (lf 10671562903) (lf 10671562903)) (node (lf 67624059232307) (lf 1080950780041494558) (lf 67624059232307) (lf 67624059232307)) (node (lf 1826967) (lf 14966620196) (lf 1826967) (lf 1826967)) (node (lf 17114816747) (lf 129754720993336) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615247) (lf 7379382255796850196496) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734412161093) (lf 8855355984270085161004) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564843680) (lf 17180983304) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408159))) (node (node (node (lf 92918464454791) (lf 3285391) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160329) (lf 7379472332187444281368) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947084) (lf 1144027567264219190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 93468420816916) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898509) (lf 918823944785068062) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855654) (lf 756691606870229022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178579089) (lf 7822347338732888768584) (lf 132505178579089) (lf 132505178579089)) (node (lf 1153054011731837136) (lf 127554355527716) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10330573028832560971784) (lf 900822190994817082) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564735) (lf 8264961092519480180776) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 15839420524) (lf 15101272277) (lf 15101272277)) (node (lf 141304358953151) (lf 129755526299716) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12953329817) (lf 8855193839290336739344) (lf 12953329817) (lf 12953329817)) (node (lf 7822338331541218279556) (lf 123157516910646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 9529573388) (lf 1990851) (lf 1990851)) (lf 3162419)))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 10773348921001831055364) (lf 17046831120) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120437257) (lf 17047224384) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 140748897206284) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399556) (lf 3416479) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 8855256894083166552088) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 1144026468021010490) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057627309) (lf 13154648132) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403094675) (lf 1008913530458210348) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 17046945822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 8855392031758801862734) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 8707691956389057855526) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576584) (lf 1080973874818842696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292319) (lf 8265096200508301541416) (lf 12819292319) (lf 12819292319)) (node (lf 1728667) (lf 7010402333927667777544) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 140749836877880) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 11074183301) (lf 11074183301)) (node (lf 11342766215) (lf 8265060158517142978576) (lf 11342766215) (lf 11342766215)) (node (lf 119310502109321) (lf 131955220676686) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 127550328635404) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270329483268) (lf 878294296514854936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819194023) (lf 8265042148516679974936) (lf 12819194023) (lf 12819194023)) (node (lf 62128917192783) (lf 7527172407557188288576) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485263) (lf 17181179964) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295441557) (lf 14228676692) (lf 14295441557) (lf 14295441557)) (node (lf 105565532897448) (lf 8855337962174994251806) (lf 105565532897448) (lf 105565532897448)) (node (lf 974871) (lf 1826828) (lf 974871) (lf 974871)) (node (lf 13872496543863466033208) (lf 140748897353770) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627467) (lf 116561319755860) (lf 12550627467) (lf 12550627467)) (node (lf 140750441922744) (lf 7379517379178834346028) (lf 140750441922744) (lf 140750441922744)) (node (lf 12986944728738600517712) (lf 7231889363602151653384) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178773) (lf 1153049060707205182) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 7526983234382605828120) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 1144016572147777590) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 107761669537806) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113809185431687) (lf 139648177823768) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920815357025861650) (lf 1008889887468552216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858316945) (lf 8855392024062220468288) (lf 114912858316945) (lf 114912858316945)) (node (lf 1657386792527921232) (lf 8560036937906308562980) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276715) (lf 100066832859176) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002143725928598) (lf 14161362986) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17249034485) (lf 13153894460) (lf 17249034485) (lf 17249034485))) (node (node (lf 8191210140627843104918) (lf 6346391609265000529936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 8265096202707324796972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 882780298319200264) (lf 1892581) (lf 1892581)) (lf 3522847))) (node (node (node (lf 110512261111943) (lf 3457393) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044936279962468488) (lf 1144008873553002520) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886871749) (lf 8855446061760190873654) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 17181081620) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250851336) (lf 1080971123556745246) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101717107957927) (lf 6862963501421172195358) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353681) (lf 8265096218100487585864) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852679219) (lf 17181212708) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715631349911) (lf 102265521111098) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638576148511) (lf 837761897721184296) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272217) (lf 140751649783858) (lf 15101272217) (lf 15101272217)) (node (lf 9445881521099197104318) (lf 130855843250256) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15101075617) (lf 6862963493724590800912) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 105565599039546) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 93469226123276) (lf 7315726437) (lf 7315726437)) (lf 3178813))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 1144008873016131600) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 123157785346106) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 765702099425329164) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 3309941) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994736873683535806474) (lf 112160387203096) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 129756131049668) (lf 1144019870951145530) (lf 129756131049668) (lf 129756131049668)) (node (lf 13429720636300764741676) (lf 11141382182) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114909770817673) (lf 900827139132686376) (lf 114909770817673) (lf 114909770817673)) (node (lf 135802505339063) (lf 1144008873955655710) (lf 135802505339063) (lf 135802505339063)) (node (lf 8855446076609906933904) (lf 1144046260170129480) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16846315699) (lf 1153025969217847332) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094446217) (lf 900827140743299136) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691372703) (lf 864783495485456424) (lf 106115691372703) (lf 106115691372703)) (node (lf 761883) (lf 130856044576828) (lf 761883) (lf 761883)) (node (lf 17249067201) (lf 17181769832) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 1026915284316102818) (lf 7379562399781945344016) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135164195684672269221896) (lf 131954818023496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 13959299084) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 878296495001272336) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723179) (lf 7822257240352062128152) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297806) (lf 1144027567532654650) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855504637150434525356) (lf 2097312) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 12483584058) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 1144014371513876510) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704470204565) (lf 139651802136654) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 107763548586026) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959676955) (lf 954875284275494988) (lf 3959676955) (lf 3959676955)) (node (lf 1581121) (lf 100067101294636) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 882793497022201864) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 140750239547452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 2617319431) (lf 2617319431)) (node (lf 12282290311) (lf 927820696129224720) (lf 12282290311) (lf 12282290311)) (node (lf 7969930299079227113608) (lf 14228062292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 936856480001851404) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43431850270727) (lf 878301993096364056) (lf 43431850270727) (lf 43431850270727)) (node (lf 16040419471) (lf 8265060162915189489688) (lf 16040419471) (lf 16040419471)) (node (lf 44535388905489) (lf 1144024269400375360) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040911055) (lf 936856485370658884) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080579607) (lf 16107044931) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 8855355976573503766558) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 1728672) (lf 2023641) (lf 2023641)) (node (lf 8255332411) (lf 114361155321906) (lf 8255332411) (lf 8255332411))) (node (node (lf 1261716) (lf 131954482544752) (lf 1261716) (lf 1261716)) (node (lf 565315) (lf 8264979109117012951084) (lf 565315) (lf 565315)) (node (lf 141302345441489) (lf 9127297032) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375385) (lf 8781695128555888640080) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271621) (lf 3211625) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168335525) (lf 7084306412609045069848) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 900819989085880374) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 8707691943194918322190) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706443) (lf 13087522846) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 7084306415907579953182) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085573265) (lf 1080969471739166784) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419363537) (lf 1153014974101405732) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253401) (lf 918841538581725238) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 113260972589096) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385241) (lf 1728572) (lf 5973385241) (lf 5973385241)) (node (lf 17181917428) (lf 16375513148) (lf 17181917428) (lf 17181917428))) (node (node (lf 10805829777) (lf 8855148803294062952464) (lf 10805829777) (lf 10805829777)) (node (lf 112713432342661) (lf 139649520435244) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 7674701293364533772296) (lf 1925351) (lf 1925351)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 109960827043856) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 109964048269376) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 1062939679260966924) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261177481) (lf 3424633) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772000427) (lf 131951596797976) (lf 15772000427) (lf 15772000427)) (node (lf 61028197556295) (lf 8855337977568157040698) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726061) (lf 801734202898137130) (lf 15906726061) (lf 15906726061))) (node (node (lf 114359947894926) (lf 11544059948) (lf 114359947894926) (lf 114359947894926)) (node (lf 100617327796375) (lf 109961766567966) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745107) (lf 1144027568740614220) (lf 1745107) (lf 1745107)) (node (lf 66528306045013) (lf 1153051257985663012) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 119307817394313) (lf 1080969474624847936) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200686117023) (lf 1144024267789762600) (lf 140200686117023) (lf 140200686117023)) (node (lf 614427) (lf 140750642372676) (lf 614427) (lf 614427)) (node (lf 17248952513) (lf 17181818990) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 7527172381168909221904) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 116561923440716) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 16375513100) (lf 15638257831) (lf 15638257831))) (node (node (lf 909820593553129611) (lf 900827137522073616) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 59926403915789) (lf 7379562404179991855128) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523156041) (lf 1144030866067587130) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194347) (lf 855785095008075832) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981044251920580612) (lf 12886237248) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023577) (lf 8264979101420431556638) (lf 66524816023577) (lf 66524816023577)) (node (lf 1098995421161226388) (lf 1144046260975435860) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1144050111280365750) (lf 134151828045866) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1269907) (lf 139651668533324) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 112161729380396) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 90169080578056) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 1044949469739221052) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 1144046256412033040) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262142083443753096) (lf 17047486560) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404841) (lf 10738581518) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961593097067841052682) (lf 918841536568459288) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 104465014505614) (lf 7822347312344609701912) (lf 104465014505614) (lf 104465014505614)) (node (lf 62128917192777) (lf 8855355995265201438784) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 140751448309840) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 983107) (lf 3691241495) (lf 3691241495)) (node (lf 67624193466427) (lf 8265096195010743402526) (lf 67624193466427) (lf 67624193466427)) (node (lf 1728663) (lf 17181179987) (lf 1728663) (lf 1728663)) (node (lf 2056427) (lf 107764488110136) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 83572547584016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 7600959372857044434988) (lf 1630403) (lf 1630403)) (node (lf 1153045214564909264) (lf 127552476479496) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490073))) (node (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 1144006674529714200) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551661581) (lf 1144026467752575030) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 1153035863346249742) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600770206283894702214) (lf 864780749256523806) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061901273685835922) (lf 7822176178857304195102) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912724066449) (lf 8265060189303468556360) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419314385) (lf 104464611000356) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10330573028832560988180) (lf 107214598504502) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738222026797) (lf 11275272232) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901705) (lf 14966980688) (lf 8120901705) (lf 8120901705)) (node (lf 141304358985975) (lf 17181425726) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 123705863954577) (lf 7084306408210998558736) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111747289221) (lf 112162400469046) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1153029265873731592) (lf 1990891) (lf 1990891)) (lf 3309863)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 123154966773776) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 123158187999296) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 93462515236876) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454313395251101828) (lf 3539321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12550758539) (lf 7084369463003828371480) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 8265060181606887161914) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 12349341752) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422724115) (lf 837764099630121004) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 123155906297886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 1144046260438564940) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 127554489745446) (lf 16443662549) (lf 16443662549))) (node (node (lf 7969714099905612644488) (lf 918844288233209928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325087) (lf 1144026466813050920) (lf 12819325087) (lf 12819325087)) (node (lf 1826971) (lf 9126903816) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 1153025970157371442) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 900799098364952592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 17047322700) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 140749836845068) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652990688889487364) (lf 107212048367632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15839109290) (lf 8855301930079440338968) (lf 15839109290) (lf 15839109290)) (node (lf 53331750412361) (lf 1080966173204283450) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 140749837697080) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108257235091) (lf 13691543628) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107875993) (lf 8265006123018195828766) (lf 101717107875993) (lf 101717107875993)) (node (lf 680007) (lf 14161084424) (lf 680007) (lf 680007)) (node (lf 66528306077753) (lf 1153022671085568042) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671579275) (lf 139651802488910) (lf 10671579275) (lf 10671579275)) (node (lf 141300197744801) (lf 131952938975276) (lf 141300197744801) (lf 141300197744801)) (node (lf 2089183) (lf 6789149491433807593480) (lf 2089183) (lf 2089183)) (node (lf 3375377) (lf 8560172060188781084734) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 86871619387416) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181295691) (lf 7379535399074901999670) (lf 7181295691) (lf 7181295691)) (node (lf 132506789159081) (lf 101164599672846) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113809185431691) (lf 107212585238552) (lf 113809185431691) (lf 113809185431691)) (node (lf 130854635749518) (lf 8855392002071987912728) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912858317001) (lf 8855365002464456196160) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510992464) (lf 6789149506826970382372) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893319) (lf 2080835) (lf 10268893319) (lf 10268893319)) (node (lf 67624059232299) (lf 1144046257351557150) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023623) (lf 14966636582) (lf 2023623) (lf 2023623)) (node (lf 17114816699) (lf 130854232637496) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357582479) (lf 684626316250775568) (lf 88521357582479) (lf 88521357582479)) (node (lf 42336097181701) (lf 918828890037256236) (lf 42336097181701) (lf 42336097181701)) (node (lf 876647) (lf 7010591485112017682440) (lf 876647) (lf 876647)) (lf 3440927))) (node (node (node (lf 110510650499207) (lf 3375473) (lf 110510650499207) (lf 110510650499207)) (node (lf 828755251310133384) (lf 7527046284777389129752) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114897932) (lf 8265096208204882935862) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 9932603412) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 918841536971112478) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 1144006674932367390) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353737) (lf 8265069196502723313736) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011731804368) (lf 129753378816036) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 88520954929301) (lf 918836589504331834) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356244535) (lf 1144014372184965160) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368585) (lf 15839518828) (lf 14564368585) (lf 14564368585)) (node (lf 141304358887615) (lf 17181474884) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15100813465) (lf 1144006673992843280) (lf 15100813465) (lf 15100813465)) (node (lf 8412634141899923931268) (lf 131953610063926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 855761998686830604) (lf 1990819) (lf 1990819)) (lf 3195187)))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 7379517363785671557136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 112163608428616) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 12348489740) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 33538124898341) (lf 819738703118647320) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967695) (lf 7822347331036307374138) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 13959954512) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 139651064365100) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 7084369466302363254814) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 1144030867409764430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147507) (lf 1098969576328626214) (lf 8121147507) (lf 8121147507))) (node (node (lf 7969822190145161560200) (lf 109962102505544) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325175) (lf 1144030864859627560) (lf 17114325175) (lf 17114325175)) (node (lf 2056395) (lf 1152999579059339272) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 7674701319752812838968) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 15503532199) (lf 8855355968876922372112) (lf 15503532199) (lf 15503532199)) (node (lf 128106595131529) (lf 13825409102) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 129749620326412) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 878296495538143256) (lf 1171471) (lf 1171471)) (node (lf 11476983951) (lf 8855337958876459368472) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412305) (lf 7600959383852160712768) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718443) (lf 882809991307231294) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108257235077) (lf 15033720928) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532897432) (lf 900806794946347038) (lf 105565532897432) (lf 105565532897432)) (node (lf 103367511432038938879508502) (lf 14160461836) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 113643491687329514818043960) (lf 1153025969620500522) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805797013) (lf 139652205404244) (lf 10805797013) (lf 10805797013)) (node (lf 1153027620231119008) (lf 7527091331768779194412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944728738600517712) (lf 7674611221371986198536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195157) (lf 8560226106682844512324) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 8264852997332330070040) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772278987) (lf 7527136373262611120182) (lf 15772278987) (lf 15772278987)) (node (lf 1049465172316979368) (lf 114358739402766) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671497359) (lf 139651064201240) (lf 10671497359) (lf 10671497359)) (node (lf 102816619585683) (lf 1144046256948903960) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573321) (lf 954868682172563520) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107241) (lf 93469494558756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546503) (lf 864791194952532022) (lf 10671546503) (lf 10671546503)) (node (lf 102816351084699) (lf 102265856147496) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 14966669354) (lf 1777753) (lf 1777753)) (node (lf 17249034477) (lf 13959299132) (lf 17249034477) (lf 17249034477))) (node (node (lf 8191210140627843104910) (lf 86871082516496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115941660810297348) (lf 954857687056285740) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 936823494652952584) (lf 1925349) (lf 1925349)) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 3482023) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044936279962452104) (lf 100065759117336) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306155323589) (lf 1008906380142968886) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722712141) (lf 765702107344224292) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1225023080250834952) (lf 107212987891742) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101717107957911) (lf 7379472335485979164702) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609906966728) (lf 8855392028460266979400) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16577896691) (lf 8560118002699601379364) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462601) (lf 107214866939962) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691405495) (lf 1144016571208253480) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564270233) (lf 1004407182856798264) (lf 14564270233) (lf 14564270233)) (node (lf 9445881518900173848766) (lf 134154378182736) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123705863905425) (lf 7379472327789397770256) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302198343) (lf 109963645616186) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 1310732) (lf 7852597349) (lf 7852597349)) (lf 3244349))))) (node (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 100065222246416) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 131953878499386) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 11006148620) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261111941) (lf 3252619) (lf 110512261111941) (lf 110512261111941)) (node (lf 90068884532266470469812234) (lf 113259898847256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129756332400836) (lf 7600959380553625829434) (lf 129756332400836) (lf 129756332400836)) (node (lf 16175177963) (lf 828753601639153702) (lf 16175177963) (lf 16175177963))) (node (node (lf 87970662170760) (lf 918841537642201128) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107859607) (lf 100066161770526) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609772716176) (lf 8265069198701746569292) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9224480056519836713138) (lf 7674728330355460833316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280490633) (lf 954868685058244672) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200686117047) (lf 1144019869743185960) (lf 140200686117047) (lf 140200686117047)) (node (lf 778315) (lf 17181597756) (lf 778315) (lf 778315)) (node (lf 141304358904033) (lf 130857722298476) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 7600923328666862616592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877768) (lf 13422755912) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 15570108428) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 13087408144) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 8855274908481676066840) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 8265096210403906191418) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 97867272781874) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074131) (lf 12482797626) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279136281) (lf 7527109338470707314718) (lf 66524279136281) (lf 66524279136281)) (node (lf 1098997070630109380) (lf 8855446078252865290324) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783975) (lf 114360618450986) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959644179) (lf 1008918479804039244) (lf 3959644179) (lf 3959644179)) (node (lf 35738356260921) (lf 102266124582956) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321741) (lf 1044923083607834632) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 936856480001851452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 4764803079) (lf 4764803079)) (node (lf 15503646887) (lf 1144030863249014800) (lf 15503646887) (lf 15503646887)) (node (lf 8560226109437932765320) (lf 17047388244) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 1044949469739221004) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789811215) (lf 837759151089598488) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819161231) (lf 8855355973274968883224) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192781) (lf 7600977398250670227520) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718415) (lf 140750643003460) (lf 17114718415) (lf 17114718415))) (node (node (lf 3691192343) (lf 16107724912) (lf 3691192343) (lf 3691192343)) (node (lf 34638710399027) (lf 918821193455861790) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777815) (lf 14966587452) (lf 1777815) (lf 1777815)) (node (lf 8255266875) (lf 127555295051826) (lf 8255266875) (lf 8255266875))) (node (node (lf 1310868) (lf 139654084452464) (lf 1310868) (lf 1310868)) (node (lf 581699) (lf 8855274919476792344620) (lf 581699) (lf 581699)) (node (lf 123709622460577) (lf 104462731952136) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408153) (lf 9003056057440805912656) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3342697) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 7379454317788934766616) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 1144024268729286710) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 7674701296663068655630) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671480967) (lf 819744752982736926) (lf 10671480967) (lf 10671480967)) (node (lf 1089973376620322978) (lf 7379454321087469649950) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595473) (lf 1144046259633258560) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347177) (lf 97867541135396) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31337759285257) (lf 927841589735833654) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998013082) (lf 116559507521576) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288969) (lf 1826876) (lf 6510288969) (lf 6510288969)) (node (lf 17181917420) (lf 2097212) (lf 17181917420) (lf 17181917420))) (node (node (lf 12953329823) (lf 711647914015047696) (lf 12953329823) (lf 12953329823)) (node (lf 125908377215173) (lf 102266795671606) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 8560145008904202862600) (lf 1990887) (lf 1990887)) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 112159850332176) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 112163071557696) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 140748494503948) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431499) (lf 10201530392) (lf 102815948431499) (lf 102815948431499)) (node (lf 43435743043599) (lf 900822188109135930) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307900154029) (lf 93469226270762) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 936836693155233928) (lf 11543273516) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135801968418983) (lf 112160789856286) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728707) (lf 8855446073854818779212) (lf 1728707) (lf 1728707)) (node (lf 1675405039932162148) (lf 101166210285606) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 119309428072601) (lf 1080971125838446656) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819325111) (lf 8265060171711282511912) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608356753915930) (lf 140751447679056) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248821441) (lf 17181868148) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 10846928731713944436742) (lf 7600959357463881646096) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 110514274869385) (lf 123158993305676) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 2097164) (lf 16577847527) (lf 16577847527))) (node (node (lf 42332338626571) (lf 918841536031588368) (lf 42332338626571) (lf 42332338626571)) (node (lf 59927477723149) (lf 7527136356769936703512) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750412365) (lf 8855446063959214129210) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 936849888300892216) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1243039678052057092) (lf 12885450816) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524279021593) (lf 837756400163045406) (lf 66524279021593) (lf 66524279021593)) (node (lf 729159) (lf 139652204789844) (lf 729159) (lf 729159)) (node (lf 66528440393785) (lf 17181261866) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269899) (lf 1008919579315667022) (lf 1269899) (lf 1269899)) (node (lf 175926223011896) (lf 113261241024556) (lf 175926223011896) (lf 175926223011896)) (node (lf 778271) (lf 6789140484234552836104) (lf 778271) (lf 778271)) (node (lf 3195149) (lf 140753058463804) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 139647641387024) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 16107110512) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 936836692953399310) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593097067841052678) (lf 1008913529116033048) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 130854635782310) (lf 8855364980474223640600) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750363153) (lf 1144026468423663680) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946257) (lf 140753058922600) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84022336846697872777953286) (lf 1597560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33539064487979) (lf 1144030864188538910) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827015) (lf 17181597856) (lf 1827015) (lf 1827015)) (node (lf 2056379) (lf 114361557975096) (lf 2056379) (lf 2056379))) (node (node (lf 10551960982613777399822) (lf 6715299469142098378768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 8265042159511796252716) (lf 1663171) (lf 1663171)) (node (lf 1013431976446263456) (lf 129751499767816) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522841))) (node (node (node (lf 79791760605864921497911300) (lf 3309933) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160357) (lf 94568200896536) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947140) (lf 7822347328837284118582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 1153049057485979662) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 878307491057238046) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 8264898036627138740254) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 8855355999663247949896) (lf 132506252353741) (lf 132506252353741)) (node (lf 1153054011731837160) (lf 107763145932836) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 84628054252196339615170568) (lf 139651064447030) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 173726931304492) (lf 17047027752) (lf 173726931304492) (lf 173726931304492)) (node (lf 5973286937) (lf 15570985064) (lf 5973286937) (lf 5973286937)) (node (lf 141304358985967) (lf 114362363281476) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123708011454623) (lf 7379454313390888255504) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182341) (lf 113261912113206) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 8560226073697495678984) (lf 1925315) (lf 1925315)) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 10773096719422698307588) (lf 131951059927056) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729259986953) (lf 131954281152576) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 936842186350477324) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772115115) (lf 7379517368183718068248) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929432590) (lf 8855355991966666555450) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177933) (lf 1310780) (lf 16175177933) (lf 16175177933))) (node (node (lf 3422740499) (lf 878304193461829676) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 131951999451166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 139651667918924) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 17181229094) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822190145161576596) (lf 954873085252239432) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325179) (lf 927833890268758056) (lf 17114325179) (lf 17114325179)) (node (lf 1728715) (lf 855758700151930888) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 1153035865762168882) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3457359) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 1144024266179149840) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 116562057658446) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 107756703416332) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797105876965343236) (lf 139651064135696) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129753983303844) (lf 1144019868669444120) (lf 129753983303844) (lf 129753983303844)) (node (lf 62127843434569) (lf 1144046259230605370) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114734831) (lf 104464342564924) (lf 17114734831) (lf 17114734831))) (node (node (lf 14295408787) (lf 13691805772) (lf 14295408787) (lf 14295408787)) (node (lf 106115288604825) (lf 864777997927317534) (lf 106115288604825) (lf 106115288604825)) (node (lf 974919) (lf 14966390792) (lf 974919) (lf 974919)) (node (lf 13872496543863466164312) (lf 936842186350624810) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550660251) (lf 1008922875703066708) (lf 12550660251) (lf 12550660251)) (node (lf 141300197695649) (lf 11543707692) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826975) (lf 8560036922513145774088) (lf 1826975) (lf 1826975)) (node (lf 3457297) (lf 8560226103384309628990) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 7084261376612771282968) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893214411) (lf 7527109351664846848054) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110461640) (lf 9529950222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 87420906365063) (lf 139648177561624) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 954846691940007960) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 927847084408291392) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792662171728) (lf 747687702123823140) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12282175639) (lf 2080963) (lf 12282175639) (lf 12282175639)) (node (lf 34638576115755) (lf 139648580911134) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 116009617293350) (lf 1630359) (lf 1630359)) (node (lf 16846315707) (lf 134152767569976) (lf 16846315707) (lf 16846315707))) (node (node (lf 105014166282383) (lf 1143997877899690000) (lf 105014166282383) (lf 105014166282383)) (node (lf 55531042086981) (lf 8265069181109560524844) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 8560117987306438590472) (lf 942183) (lf 942183)) (lf 3473695))) (node (node (node (lf 92919001325703) (lf 3408241) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044936279962468516) (lf 8855211858086892765208) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912724082885) (lf 954863184614424630) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 114359142055956) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 954870333990141982) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104703966975552176150) (lf 94568603549726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085524113) (lf 8855365006862502707272) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153054011597586640) (lf 130852890460196) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 101715094462613) (lf 1008908582051905594) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356244511) (lf 7822257249148155150376) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368537) (lf 2097363) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 127557308317776) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12953329809) (lf 94567664025616) (lf 12953329809) (lf 12953329809)) (node (lf 8412670170696942895236) (lf 12214796342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 9932275724) (lf 1597603) (lf 1597603)) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 95119098552453) (lf 1144014370574352400) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 113263120072776) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 491532) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 17047248931) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 1144014371111223320) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 8265069188806141919290) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906676909) (lf 15570567272) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 7527091324072197799966) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974708232082422267924) (lf 8855446074954330406990) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147495) (lf 1153035864956862502) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 109964249989192) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 1008898683561574440) (lf 140200551833759) (lf 140200551833759)) (node (lf 1663131) (lf 10738532360) (lf 1663131) (lf 1663131)) (node (lf 3318163) (lf 1153035866164822072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 1144026465202438160) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668971721) (lf 17047339086) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642341) (lf 17180360716) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 17043571204107) (lf 10939990040) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040419495) (lf 900803496411463704) (lf 16040419495) (lf 16040419495)) (node (lf 62127843434513) (lf 7822320312737077985344) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 936853186835775550) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295408773) (lf 15033983072) (lf 14295408773) (lf 14295408773)) (node (lf 101717040758936) (lf 1144024267118673950) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777875) (lf 17181696012) (lf 1777875) (lf 1777875)) (node (lf 13872496543862660726840) (lf 7674728333653995716650) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10738679956) (lf 1080987068958376032) (lf 10738679956) (lf 10738679956)) (node (lf 140750441922720) (lf 8264961094718503436332) (lf 140750441922720) (lf 140750441922720)) (node (lf 1585320401457348696) (lf 8560054936911655288840) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277077) (lf 1153035866970128452) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 711652312061558808) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 864791192066850870) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110232232) (lf 127552879132686) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13892722831) (lf 774708756708950046) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 139648178257944) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595529) (lf 1144030866470240320) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363565) (lf 765702100633337892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282224791) (lf 878307492667850806) (lf 12282224791) (lf 12282224791)) (node (lf 138001260109995) (lf 105564391079976) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288981) (lf 140752455024682) (lf 6510288981) (lf 6510288981)) (node (lf 16846332141) (lf 15570108476) (lf 16846332141) (lf 16846332141))) (node (node (lf 8191210140627843072142) (lf 7379409277394614468624) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115943859833552900) (lf 1144030865128063020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1044909887320457224) (lf 1990885) (lf 1990885)) (lf 3227941))) (node (node (node (lf 92918464454789) (lf 3506545) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 1144037462869016630) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129722662989) (lf 11007164452) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 88520417992841) (lf 139648916766750) (lf 88520417992841) (lf 88520417992841)) (node (lf 135802102669491) (lf 7527046288075924013086) (lf 135802102669491) (lf 135802102669491)) (node (lf 8265082710607389065360) (lf 954873080219074632) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16443662515) (lf 936838887815741476) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520954912905) (lf 139650460311610) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575611) (lf 7379562412976084877352) (lf 12953575611) (lf 12953575611)) (node (lf 1008925627771322520) (lf 1004417078461595704) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9408965512754617893054) (lf 17181573200) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123708011454617) (lf 7600833256674315042832) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912860231) (lf 112162668904506) (lf 6912860231) (lf 6912860231)) (node (lf 7047258181) (lf 10737909772) (lf 7047258181) (lf 7047258181)) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p34388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2439d51398b6213d42bc85cc901f2044407513786763ad241bc87d106d44d634b84f3090544ce3a48778a26301a40b8512f89f6174a896c78f0ba13fa62db83991fd144ae3c185d0a25315b4893c6410e7d44862d881e92241430e80b90c2836b06ac0da45bb8ace13342dd51258a22168a861c38f06ca0d9c16f90c28cb718b432d5123a022070a890c15f07363f6a88fc74b0ec9447627384a6a23714dc213511989de173288bc03b0045445629c816aa227037c80350d3900a203444e88590fa2215c86981cc8fb720443ed511189e2173a3fcc88f0ff1443e0b6910d90a6442e44787c8a21304dc01151078e9e1d92882c2d706c9440e402880d113a21643e88857039a16142df5101828e0dec87f438d8b6a0e347ed4385870a1f4287fc56b0b56069486f81cca1fb1d4c3a885f8a1f714443a88706a19716ac26085bc8fb31f6486583aaa1f316d43aa83990efd43de286852aa1eb0f8429350f389b6115c24050f1829a42ea877c44f090943b60308170a1d7057c86d50e9824a05b2873c50d0a4d439642c8856a1c707e42e850998cd61b7484c50e1823a0b9286fc19d02d943760a290baa1b707947ed50d98b6a0e8435b877c813710242ad40998132001c04d50d78b6a0e843bc50d58d4e1b62869c5330b7d434635e86c30bf1433e35b87768d571aac35785f8870b227442741b58b6e0e140af81da81af057406b40d1836a03440ec47c78aca14243e350cd90ae432e42c880ca1931a5c3b350c7824a0702862c13b0381430e14b85f8a18315ac2df50bf827204cc01150bd880a112a85dc5af06ee06940e6483f8852208e41f889b104542e6284855f0a3a42de8068fdc8f8f14740b6883f11361f1a85ac3970ef142ce3138776a163215c42c8892a15f1f4444e8804a15b055c3948314a09316c4824421980660862855c5750a5142a61f08528a14f0cb42b88170a14b18dc31a855aa1471d54850c7290ef141ee107863720f5427e2f685f102420baa84ec8930f9b21643e6509b8c16196284cc60b0d49425e29287188437081410d50798152168a3efd0790fbd1fae10987eaa12b19a4848509380aa156a2e3c5430a8a171a3ffc8730ffd42460508284a11f1efc43987e087bf0f1423683dea11b084c37f82e8a117084c38282e89033213440c48878fce1f7210ec20504391ff63ef88870ffa0dba844c4070895421e08e81c4a10b18a42fc50838812008a840c3c50a2e0f7283fc37706ea2c1a83ec5750ab541ee02e824ca02b00f480a41b9837606e401147af91321eba3cac79500091e5e3cb8004a0f3221c3fe486d910e21b283bc3c50c0a145c1ef4fcf841a3f3a83ac47b0b451fce44b87f28f9f05c43d2c7a50f9d22162ce84828f3f1c44097879f110908a61068611045141ce30b9071841a08a2837c0590ab50fe61e583f8a0db01742ad488390e6220a835c61b044b083411247eb823a41423f3c8970fcd1e66106803f0c3a08a2333c7990fd50a0e3338282a0d319b433785a2849717e4011824b0bf2008c395906782c20c62115c20d0c361bfc115800b05d11fc63f488990fe141960d88364a0c708341155061879600fc30e83f4a0bf1dd43c94881879600fc30e83f68f8322043894231840e08c23cfc79f0f81417610686110449416e44087ef912e1fba3fac7e911321fd282cd0110389415e2ba852aa0ab1ec4829c8871029414637f82ea84470834111504f841a00fc30e8226a09b221c3ef504b8cf202ac14c50498ae6173a823c209009208ca3dac7b5208b22743e850438c4e3fba820c6270cad40ee30a8762a06f1bfc38c4a2f945e40ec81b84c3095a290a517d041206e28cc2588a2ea083410467784b319ed410626584bf19d540fe192832f152940f610981ad03620baa81dc4d1098a12e4684503994322a3c0348c26a06f28e451e84b7145940d60228621046540ce13d82750c22195a818c1af205f02ac2d1502d8146029c2d1502b875a40a6446888f1011171e2d885c90b8e1ddc2ce84a095e32bc45738b3d0c862cea813c87d104d2d4e2d8857909ee173a579cb0d1632190458b40d781ae408a578cb5315e619045784b538c8a191c5a946618dda197e33085db0cbd40962d8850d0ae6156a811c1ab03b140862d98ffea03f10e4216855aa03b3d443698f52a03719cc36450198ab6168c38085f90ea61cb280bc7590eae17e2226c1b303c206d40114447889a150c22350158796149430c83f88ceb083430e822a8ce719d433985a2a02715f40cc5011835a06bc011500f8afa066a806c8512017226c41f5009836a02b241cc45f09511e8e3d18838a00f16cc202845709aa128a802c74f20070a241b350018b6213747ffc405094d3ff63aa877a9ff716c427485cc9ff31d3c3b44ff78b6a1ca43aa877f1feb0b141b34ff39b66370c12c8dcc9fe316bc2b88145065a07441b1c171033b1f4444e87c4832706742a3819286c30d8c2d08360836705640d981e09fdf183432b4fed8d161a742fc4feb8d1a1a7c2fc4fe9836e076a7f3c08f08913f964a7894b0bf13f8e2b883270e753f5e1bc8fd69fc304ec0f88fdf832a065c044833a9fbb16ac2af85a50b7d3f6e0d581da9fb32a3c60c831f17ed3f5e0a681cc9fab16ac269856b0b853f4e2d385ab09923f462b585ba9f9f00ec1154fcd823a0ba27e5c2050431) (ReplayFast.packedGroup 6 0x1014221489d806a00e4294489b82c22266029855a82b7056c011482b88de1244418882a912f16b4877488f8b5a4772293c50d0a4d22362bb8fe090fb16ac88148738b56434a226c5b7089921ae2be91ca90cf169485c486183e6450a42fc38f1fed0866304821890bb16c48714859840e42421efc60307bd2136195903e9097096c81a428384120a0a0e7c5af039d08be103822e8b8716ac2e142d984160b6216dc20b05b508ce1038232846f081c11b428584120a12140c20905010a1e104828687b70f141ed43dd878a0f7228fc5090a3d124e2d684928a3b142428e45198a1214622e0c5ab0b81072e2d781ca83a316bc0e844978b5a125a248c5ad092112562d68494842f081410b47c390b21f0a414c8591051210e44c88428f2f22643cb48139132204a3dec8990f79212644c886a8f6f21f43db481d911e2072423c88f1119207e44d881e905b226c416458f913a163a401c80310cd206e401881a8807213420147a9909a1ea20a7c873029d1efe43987be8bb3225c2ec4795912e1e523d9c8970f65176642e85d8908b21842ec484390be17622c7c8490b1d207e425858e8a7b211429e481d908614f23e1c8470a79100e40f84028f432074201414f8f86053a002c7a100091e6e3cd8004846b081c11a45bb8b5616ea8f7c14d039b16bc0e651ed8ad616f62d585bca3d7006417550f58aea43d28bcc1ab03c6054c0ed4fe38e423f8a7ebc5af1fad42ce2da90b2a22316c48884fff89be3ffa8b4c74922f14536100914c871b079c1c650e184264382855c50d215544ae2da912aa25b16c48965077806241da84ac2092129035e2db80d6a04716dc81150378c3640da828c21320a13ff62da8ffc907316cc41c43f187960fc21fbc3cb07ed1c1e28887068247144c0914227841a089a126c20f0499174e2d885d28b9f16c42e745cd8b621732296c50d0a5914a6286852888c70f3c23143f387960fca1fac3cb07e9128e2d984a288230f34208429984220a62252c5b3094912862d984a0894f16cc25344a98b6612a23bfc5b50efd1dde2da87768ef716d43bd42eb84260baa176c21305d90ba610982e885cb084c17242e784260b9a7e6c2131f99077e2db81de9fb716dc7ed41d98b6e07620edc5b703b507762db81dc8ef316d43bc477d8b6a1df2436c57910d90e461c89168836b079c0da5157870e455a87dc72321f5412e108904a9ff715e47fd41b38b6e06ca8f4c023217e479e0a88194a25f16c40fc912ea3cb057c1cd81e18b6e078286dc5b702be0e6c86d51e38b6e436a8f0c1a506e6470a8efc4070ab547760e5858d0925476e20284e108954766228846ea3af004c0a04fd18ad616ac0b8910d1fa147562b587cf1fb9474e22b84828f9f1f3c42d50ff828a43fa875c5b5073e43aa8e8c761090d473e2f38658a2e3143438b9170a1671c9c85946ab8e2e1c5435551b3827e06fa88cc687227d43062d984050ab503462db80d090db16c427485ce902b21b440a482f90b220ba85ac5b12231215e2da87552169208e41184228f9316ac860885710a6216444788930f9246ca413c87d0a6e209c21351b38ae20cbc03686472365473622384450c1a18ac32c45bf8b5616fa8e5c4f9011606542ab844aa3930c94390873aa38f15c4197806d0c8e47160b8909d0e7d470e2d78145039921ee2da88091016223c43e888d10f61cfc36c871b0d4e1dda8e0c4b5233146fe09290f6a37b14cc3e851bb8e9a1d2c2fc51b98b421da2412c88f104946de8868168a3631a448d851b58ade05c28d9d1a102e146c634385f89fff1ae47ff50cf8f021d2486751af8e920e848bc45d18b621e2c2e851ad8b621742867c5b5219d46ae858873ea3531ca42da86a7073a1dfa877c6d5092219ec877511d8b6a1ad43bb855501be44728d3c325234b1c8439f50a18b6e0e7c85051a3906220827ffc5b701d63ffa28dc5090a3507ae2db857b03d61742293c52721ea0f9c35251558b5e45523e8c5af075a2014404889d111e1f4444681cd234314ec39f519f8cd644fa8cec32b0759466e1e98fc2a3330ff42135197911a223c43c519587a6108a3cec005109a1e728c7c74f231d464e0a2816c8a571434295519189f2043a8c7c39722f146360338170a14716d4851518b832646260ca81570675461e2ab8194a30b109c8c1d0270f95204632f8ece8f7320443dc4831913a20c20b9c6270d9105a60b9853302d146063c59138a2f316d48bc517f8fee20128bec4eb090d45ee8858808a1eb143487a50a98a1a42a28bcc7810d6e1dea8bbc87d10f545d634b8762a2e7094c6e1517187ce149a7f9cf1504c63fca8b7c805075942be1bb8145075242bc85d50018d8e40028b6c393036e3fdc8b443138ae20c4a8b5d1490e7545a62db815f036e07828b3c641084d45963c683baa2c7115c2d15161826a008a8afc2c906860c628aec67b0ed1456e38b87150bf10c4e0b6909d0e750c461888559062545660a287c6a237446c39b51578e5244ce2da87852265428e1c990a2a2ab07348a9d0af0759454605e8106a29f022c807514d8b621e44897514ba02206fa8a4d00b1115451e03e8071004545163c683c0a0af143482b47f7913a1fda8a1c1ab0385450635e913e90832274420853ca27f1c8c39385f8a27b1d943b3866b0c261a92866d0cd075914ae2bb852aa277)) (q (ReplayFast.packedGroup 6 0xf41fc538f80d23f4252fc14d028e297a9c6c5a90a394e2e31586290ab54e263b293878b42070a9c2c141035a070a9c0d38109454e0e2d2851ca7030b2c250537f8c361c629bec82d08e54ce63069338a6f70ecc75247df8fbe0dc23e3c5a90f8d4d9e0d8936703854de68878fd2a6ef051c0b6536786620ec41db9366a6eb06c40e1537387a6146a9b8c72118f14dbe39d936da16216f29b5c571108e442c39f853b02d94da63aa934b0ef21c0c7e653678362441c3a7836526cb1bfc7e65363828a2c8a050c0a105014d8627185d2a6bf0a241b44291852217e29aec14706254d6e3908bf8a6b313bc2e953578af246b29aac41f1d8d4d4e20284df08954d4626985c0a69f0de40a6887d07514d36047833502ae403a9a5c1b125c94d261f4813f21554cbe9978442a68f13bc34b888521914d161c29318a6871a5c23f52f78e920e0497b9106a33f184c8cf513d8e920ec489e91330eca1d9c3458613227d4d06004809294e729d47fd8a72a4db0ff493640059036001299fc0a500454cf603d8022a6770df41dd53398c161daa37ac6b90de94c9e3949326a66b4cd45d452efa5de441a99bc38322c94cd697c8bb8a31b0cbc8c653338f1a441c1bf83650dfe4cc67e681c4a5f34bcc3c287490ece184c38c85f50be64be2997c03907f14cb697987850e921d9c30985b503620e047fe8367226619ac108854b227e4cae1e785a2a6530cc41dd53278d6e1df2401c80300094c9698785bea6471e241c093218d6e3ff298fd0b11fb94c7642d87b901f54c6e1bf83baa63316942de5317870a3f7289ec749076244f43bd53158ab2078291fc0690c8248fa989c24500454c467ee930f86f64c360d2884f208a47ba985d15717714c2611c8b58a60f08e413b530583620712981c27b00f64c060438022a5ff079c57b52fd824a071297dc64f0ca617e297cc38b25e61d243c292f78ece184c899919f0ef54bd638492f38f0a4bc63a48764a5df0d943b386ff25db184c38c52eb80ce0cbc7e852e9857e0c62973c00920b14b963aa8364a5c741541ed52e18d8e1dfa940c0c72502125296fc19f03894b7614b8366a5b7031c0e547e587b6087440d87e48d771b0435d85f8a5b318541fa52d38eee1de4353837325a6125a96bc4110ab54b56063922ca583211c412881d0e7e109c0a1831d25814b4e41d87db039d1f0e3e18892a5a30f44242528ba516072a967c45b09094b363ed8894a597224c964d0e50b7d4b1e34b869107e94b163aa877ea587155422552c180c2066a95fc62b1fdd4af620284a0a57705540ca51f3a1ee14a438483d123e54ae6423882523e54ade0f8808b032544663489118a56b11442c752b38a8a15640ca52b18b3e120a957c3fd21a54ab62d2855f09820f4c90e52ab807a0fda954d0f308ae4a9e1fb861509054a960f080e781c2039c01152a38c8e469a884c4d908ae4422950c3fd24b94a7e9328768a53b0e4c3bf529b870a16f294cc089032503460a980d101ae42fa94bc54b0efd4a5616f8706a5271b1c25452918c3a0fe2947c55903354a3641b8854a51714e42495289895e434a943c3d108914a161bd9283834a47ba8f4c15523d14a062c681caa4ff1014281527d8d4e1dfa93dc66b0d4949e60288276a4ef155425452758e9249ce3c0924483b70e7c0ed4fe187c23f82938c59d0ed120fe1e985a9107e146a937c125246d49b60a280c702d648e68859238a467137c919526b89ea15e42e752698356057c1cd81daa22b10a421385172229499e3848518862b057c394839f062948de2b787090a5a0f442149237084949962ce8484a4c709043958638a4c31ca41cf877ea1af1d2486b525383621d3c929525f809a024a92ec0c7111d496e3aa8778a44306c43aa9220a4b31de43bb83730d4e074424a9257906e1f5a04dc055013549568dd85a2a4a71d9c3b285a30c2619bc35252518a761cea927c63b089149367f6845908fd492e14a8366a49314f48138426a48f1e0c3a492458e52490e1ce8778a48315cc2e6523fa45e42748d2523d836e078291dc035012548e63ea8835111d40d681a85a2a46f14e439a8170a37f1c248df52358ce6127c23151a5864e4692919c4050945489e3849226a463116c240522f828e0c9c0b8522d87fa124a432c84310c948ae01c83f2a453190488d522787a214620adc16102b5474687a83e123a1489606f810e8d270444039807f0d25442635c84a4a01b403428c469388ae43cc8088483021a06fc34980d522120fda911c51b201621442df52218eee12642d1521f845a09e290ec51b201621442de48238b520f4c411851aa437124436a87a38f4621fa90bd2170efd48660ac8022a42f1a9c24b52158ad6170a909c61907e945268a48518a423115c250520f8b1a124a906c1b10381482e2de900d0a39482630b8278a40f0d4c2c752058e921dea901c7832145480611c8318a0cf08fc83351f3a3e61cda8ffc641085147f63848fe2a207211c88191f107a21c2429651fb8f2a1eea33ac03f0ce947e688591dca3ef1d243bc51f5a162170a8f9c537084547c63208740a3bb214c2e151cba08a213c2e15103904a211c32084230a6e1cfa877c7490eed438e3558776a1a7114424850b9807a0fd21c8c0dd0721424623c85a2a07f183c1f8503588b6008a7fbc027024e01bc3cb87a69fc3) (q (ReplayFast.packedGroup 6 0x4bdc9dc8a7f151a1c842b4928523ea1f545418847227643d237bd0df06c61c844a49409227a15a497c831d0dee47d488089350faa214c2df85c30b0a12ec8f78373281e42a49968bfca2034a143ea8935908e47f497846f7a5f2252437b8c311286251c3a487670eca1a743458715227e17e436187768def1d244a490c912921bdca04913d0e924be41b190df0e4215a418e8935126e4bdc5ff910106f64a1409287d5108e450431d873d0e121d928a0d21f20c2450429646f78e924be432a86f7126a24dc899c76721c61d9237bc4eb0d2e1bda86fc94925f20cc486f9132a283438c35586eea2672fac2ba917117f20e2c3a4891f1242450489953b98e92432286fd409227a0cdc1988a7d03924ee44a483630ad2437c5f693d10faa214c2df85c30b0a133c0e68a0706e64f4a9e8c337066229f4a04913d0ad24be418e910b281605c4092806100d2281c9e88569095613cc8818bf4a1bf502489e8337066229f40e493b912920d8c2b4831d0b4e13042df8fd1109e214c03490452216281ca05812527a60dcc1d891c3033e07024a4c33112921e145fc49499292502489e836325f20c74a0690dea82b169c61a540d8e4247d40a685690f0a30a42ba90a9186a169c2df885327ff211c88593fea3eb15a426691f5224d42a62ba90f521521c24092935ca6c7081c10582f6a2b745dc36b50df866e1e1454849498f1a1e14628436386c625243c68c4e92930d8c1db9409227a0cdc547856b066207249b18bf7063a252450c90df1fa925261b183b7281244f419b8a8f0ad60cc40e4936317ee4be418e89490b86437e4278853208a442c942816d18122536092920c929312ac25d84cd098e30f46138c33080a15d404683e108890d8e1b183b1281244f419b8a8f063a0cc44a492f917ee253481cc125038d0d8e9e98362929b15ac4a5894f2202437c604837318a63ff435e86c322b525261b181a518120dfc9e94363a81244f419b8a8f0ad60cc40e49363129225345fb92f90a2a0c7450c941106c6503481c8585034606842de8fd110a60194031910b0f3605b43df812ea81b15d42b587d5208a442c427816d23da04942d390a9186540e694291ef039630246298373018e50321b1ca8f0ad6072481c8fd102e216143e28363208a0dcc8f7541388121112a08c4ab0992134c26784bd1866313c6138c3d1fc319542ba8fe0a81307eca04436394322c645478c27207215bc0b883630f8a302482288312542314ca06d40d1879460e2b8864100d205c48c18428a81f30d45ff8c2b281b1b1c7fe540b8ae205b2a04d2f9280f15cc896523f8ae248fa9ffc57127fe3f8aa02c3d108514ffe8df816ca6bb1c849ae513da7fe44f41df94038f0a313289ed3ff127e24f462683b722d244cc3a4913d0e461c9c7f58766a2b7456c88354018d6e1df43bd85450e4e14a487b861921f94ffe1c58c4ca7fb14149fc8502836706cc9fe81e1089a167c20684a2a7fb155c0ae84a327f7117c01153f98aea42a29fbc66f08c54fd62f28656a7e704fc0e353f1927e24f489193ef80e64fb606c8106a1c71d2488c90e28a7b124c41b853ca7d708ec16653e9a27e1df29f3c0d301b2008a9f2c1af035a01fc0398022a7b313b408853d183ee04429d3c779228345043bd53678d9a1252229c67504f1100e2c4845108a62104422804708054c7e2b585be9007200c32452f9866e4e9c97c833114fa2a2c9b393d114fe4f6452a931115114be69d3931f25f23132749ce931d2e0d3c74541dd836e07729efc5470aae112298fd36706624c7c5fb8c4527a24f64604931116314c5e98b91eea63f4d9c198931f17e24f7c38493e516263f8c444904527a24a1460153e5a6ce4f629efd31f25e6311a98fc331263e1c249ef92f317f14f7e98f870926ce4bcc9ef53e3881a036c25153dfa7a24f64605931116354c7e9ef931f1fc54f8658784af1621487e0a3910b0ff205c417c8061243d4f7e9b3833127a24f645f38b07034a2fe49768373262e470a9eec6011f96221c11953db8bda1c629bdc08d26f54bb63c292eca7b3079c9ea53d789f204420acc1591fb54f560d581c0a7a707dc1df53d1a41a0ec41db81b10e9e4bba9e7c1f724194f3614482b4a7971a8c3b353c98d4612129e3c49d0a054f1625793c388a212529e0c70906254efe34c8766a74f07ec9d353bd8e9e0d929ddc59d0ef54ee60a38145160d4d8e0a39362a433057490c53b781ba07720efc38901ba077a3e1c7c30e7d4ed63538776a49316b41fe9248a76731443208c28a763211c39f53af89e2174a88ac069222945ae1e9916b0a314eb62f686a4a75706b423185a286c72c645478a5f20720d8c94253a98b4206fa9d3d367038d4e961c583bea1bf053486f91eea72b0a6416287530efd413682687b0a6f7195427c8446a6cf4d9c19b812506620c749bd83b1076e07ec0f392ed272a31329d1c69905714e7e5fc8c0b06f62c6a76ecedd273e3c8c1548e12a7431d2c38c539f853a0a7c70f4edd9dd6381c1518edc82c704640b1539d8bce1c62796cf651c5a0a8c79651d7800e475a9cdc03b272f186c831537ba6f6450c9cb878f077d4e66004801902814bb6979874922661d9c37e92eca72f4dec1df8785189a0cc49b38125066e0c749ca51598b4a45629cacbf91522302c8808b1aa727051486f91c2a723) (ReplayFast.packedGroup 6 0x508e34785f8a8431a643c9541f8b82170c2c1852f09254c662af9318a537169c94d541d809a03b2a0dc02d042d0bce1798d62a83315ec8d642f39ae2097c6a942f185e614ec178541184c2370a82ac02f07b6415405b540f8f1a3b6a40dc43720c11eae037881b0f5550360f981c6a22315ec0fe9110a813031c25e91cb039d26961fe84b50925268e4d289a3004533de67b8cef096a3422675c4c719d54f8625884b719d933ae25d84cd19d533de25784c119ed1ac6358840b0941038e0719008a57310f4307803907ed49ae0fa926aa2b7046c0518022a1bf159c2e14f398a5e14e42de838503993cde2b6864125713c6670f8eeb055a3d82780c0390c1e10f41fa4edb8ce2185c15886a49b6f04ec2944db19b6e3bf476d82571b6136de780825104ba36da780cdd704a63c62772c5691dca170a77fd17710a93b968ad88549dc7084410682b29dc3104c32b4edf8c2a18643b54e3d96d619045b04db39c7a098412a8db29c7338e47b34e3da1be36b271ccefb055238ba70dcef9055238b270ccf5f1c4e0aa47794e158d3a1d9a6fdc035012d0a7614e8ee51c360aa479d429d9bf60a8c14e8e0e9bf737ec7814e0b9c163bfc14f8e389c170a8c14e8e0a9c133cdc70b82a91dc10a8670c8e3d1c2a0a847044e3d854e3b7a70cce3d1e020a7c79c4e0d9c1a0a8c1548ee29c1b386414e8e0ca77315a4263936e92b325644ad913e8dbb1b7484d536d8e921d9a9b3c9c10c8226629aec17f0121005600a8017227d4d4e0de85a29e7b0d3c79e5345935e4d144cd84c713294d1626684c1135126be4df8999096e26ba905c55f24154bc63dc885aa3bb157c9a24325864a43628a0c78522ae0efc1dd81f321d137ee71f829f1e7507fe0ff912c9bf337ec14e8df89dbf0ab476f513da5f20cfa874c16f067d40ee38b903b21cd438e9b6873ea1bf096c76950d98ad2190c8d585be803f007c010913ea197185c1124fe18ae646b26c6c6290e590d8e2b485be82df0cdc0b7836314aa2bce0f391428b13438c3b34581892a14f62c185bc871b04949fc41df8a8a43620b7d409227a15ac1b192f906620c7497881df079605bc48f8b0701ae281c7f085c310a6442c1c6814321d105be0ef83d107964bc4a04913d0ad60d8c97c8331063a051c2c08b1911c636344ee853d10a6211c41291a502de0f845868af309e61a4c0888b1100c20ff425a842482df0d8c2c08b19281244f42b592f103be051c18e833125f236344ee853d10a6211c8d2863b10a220b4427883107a22c3c2d3816f161a503404691db16224f84228846f0222041c27c80bd26ce2c5a0b7d409227a16041b18b0f163215ac97881df028e0c7419892f91b1a277429e8853108e469431d910b109e20c43fb90df0b56104c2608af3219604940b78061082e21042c48111020e139c05e84931621432e830833106c6437c47192f907960c7458d878921960be4116827900fe01cc8a550cb91c60dcca00453d86620d8c86f9409227a4be48ee853d161e45042d390cb281914f647183cb07da0f840df8b0d0a7a40428eec33106c6437c47183cb281244f497c813f0a4245041f08b0d224614f6039853ca2832c3c2d385bd0982131c9f08b0d22822c5a8d9c65526a543a6874816c81af06ac8d980d6a1d304949ea4581a5e2450a0efd409227a0d8c97c8331063a077c2c08d8d96324ee45834581a5f2502489e81df25e20c746c685810a8e0e247ed4d8da5f2502489e81df0ad60cc418e8fe10b86214c885838d0a8e050c8748528871b0e345fc4581828e15ac29490e7024a1c240b6935d221650448ee41dfa5e20d8c0ef914313b9077e97c85810a524bc419b833103be450c0b1807300aa041a3e6c5a70b79077e19892f906c64bc4a0781470b02439c3848529027e0494a04913d0ad60c746c687211fc6224c87287cd02de01840ef88e511c6448c29e8b0d27b24dec5878b17282f169c26385bc9b1b253c4a58b1901af035c8914581a5e20d8c2c0914316311606198836325e2151ca07858113ba0e3450d45818e42051c97c85750a8e4bc4a04913d0ad60d8c2d5831d281a077c47288e327e6448c039853d10a6211c7f191a516361c24579852d0f1204946c6453d8b56041c08880bd01b612ac58885bd07fa16042c1853c9b1b1c840a38847221646940b7841f082e363440e540fa2862c1aa06c57522862c327f0c4ab09a6132426784bd17ea2fb45f58fe117dd4bc61b1833125e2079c58352f186c64bc40f38b18a5e3502489e836325f20c7497881e727734f449dc8b0ca7a315ac26780690b86443491753b9828e15d485493ff161e4bde4298fd2a5e30edc1d8836303ce4f4c4ee4005800a0f72432c8650c91487e01d852ca1bf2c643908b06929300ec01f85288def01a461443638dee4bc44a4921f25e230d4a04913d06c6437c4a989570e4215a497c831d0b8642a42558c2923ea12d42678c51187e286c0fb8692a5e30cdc548521f866e2a44a04913d0b4e0d8c2b489490b7d450632a808d26a5252686f814d06c60c744278853208a442c942940b126b04949828c0a8def437c4a49409227a0d8c2b486f70b4e45042df893510a547f635590e30de54506a04913d0b4e437c4a483630ad20cdc45f88c125ee44069928a7e8def4be486f894906c6502489e8337063a1bdc45f88c1150a)))) (q (q (ReplayFast.packedGroup 6 0x13045194c81aa12320458b54ad8aee52b2640cc490b4e15a42df884f208a5484a468c80aa434cb4628551f87065452a8ecedb2a371da4a8cc5a10389545e2b881710e7e018431d827aaa2b07dc1dc45278ed215d42935303842208e414b829525f64c0a640ccb7250a3202a89c5a7263d54467e6908d0bbe17b43528768aa1f443498f550d8cf6542e3848768aa13455c628550782765334a82c89d0329540e1968a82aa030de41bb8c5aa947528c59854ff83f24dd2a7ec57909ba42f2a7dc8091016211c8bb873b0dae53e638d93b4a4a7538c92951bd834a0ddc8de94f2a4a716c43c19252a2ff114406381cb24ae124a16bc2d7075a45fc17a54f786f20cb48158fe2a6bf06c43a7935ea9eb0db485754f3834a0ddc8aa525b9d42172c7bc5253872e494c2a5925aa9e304dc09f8022a6fb06c41c7900490874bec421533d875a455440385850b1a4df2421c57909ba1014221844b00724cf233fc67f0cfa210aa77ce9729db3d9c2e58f5ca9d715c4196873ea38b11b47b7482f8ae247123ecc1a506ee0db43ec4475899602cc34084750db620bc43f54e98f0647daa73c6b7073a0b52a72c4c309962892a71c3970eaa400aa70c72118c1537e11c815b29bb0a2c16650038362400aa6dc1af0385536614c85dd20c5535e1e6850f0ab553560d780ab270e06fca69c5a30a1a4e629d5c0190a264eaaa68c6810dad479e2d385ba826b15dc09a91e6a293158c8a4509ba136182ca1d54cfa99e3e143748f8aa99f1bb43758f80a99b36dc2bb9213295947a62a391e8a997103427e54c981b20914a414fdf8a8a15643948fde9c5b38b428b8df6a98f055402f53df8bc617ac9c893dea31315f40459189256d4f7e32c93dea98b139c9124fc387a6191c7e154c3835e117c05654c18426083c18b548982ae52240cd54bf9eb63d9428b8e74a30f150c8c354838812017a705c08b2906382aa51c377294552f622584450c1e0fe2a5dc57d1b6e04ec21b81949483132c26384b114811e8e9e187a30db11ce639c85310e8152e62618641107d52de35c92bca96b255c4a990bea29345243a054b382ae0224900c335033523a61ce872902ae0cd490048e791ce23a401154b182aa01e40ca54af8276071a8a5c07d00e2452aa56c13b21ed435e8d6854521ad4f6e2ee93daa9571ae4810503b8e921de49d38545207549f62bc84dd0b9d20861fe84510a1216a41e98423104220c42c784910e8649f2a54c5430b9d529e06f86c7094d52962d4937294cf190c3208a66a9470dd459254a183861a648dc53d7811a4f5a4acc72912b150460f890c4864b1c84192501da03a3d3a9cac0a527294d1e3c59346a31b15c48c640d183ca0342893c567224d20fe2b0883e9047158441151f18ace47c239ec5710e7933de6758cf6a7c312ec9f0535d806a4d72917c25f2821482e2d2920aa34b15c48d247a18ae248ba1e3c3c70f41280630c8a008dbb189c36e40e388be038a0edc15f03b50866102821887bf00bc1ef521d8abe169490e549f8ae614a2a0cc1f5283107fe2bd81fea2e315d48b8549da216526e40483ac8fb31f640e753fb894e129420693faa93316ec266885522ee1b6a83ec50d20f9525e25a83fd092148d62d180a7246952560fc8b52a927014c217841090571144415473d8e420c9c39e49a588a22692a48ce99074e3a529dbc1e503564edaa47c957291b0e2c8a0548b81be13f2a3dc3cb079a17a42f0857528f552262a28316a90f07dc1e0548586fe0ee2a41c5e90bc21974a2f8658a9030f2c1e784f3090151fe2b990e6a8fb0f2c1e685e90bc215e427b947b888611140468658a8f345dc36a547787960f3c2424fe58b6651a22f7c5e10be617bc2f48fe4a8eb13b424054738b421d9aa38c8d50c82232a9dcc5a727714d9e9b389bea8bf13e4a2f4e0b87960f342be84489c13382c704546f80ce3f4210ac21505420aac706546d87060efa7f3c57d07960f3432a8fe6a8d716d428783cd28b71ca4a2d5469879e143ca33c1b10e9e168a9a1c3cb079e4d0aa32c583092936de2bb8db6a8c71d242da9461879e143c0d585a2a8bf0f2c1e6808b0afa1112a2ec3cb079e1a5c2424db39b66373477982531e29516e0ab855aa3bb47740e6545982be0c62a2bc9ad13420f4c4de4bd7865a502a5e7c0d508be128a5e6c4e503f2174a500c52507ed27fe2bd912a93fb16cc2d889fd13fe2f5c25c8bce93ff12f42678bcc93fb16cc2d88a0113fe12d44fe4d75870a073a359cd671aa60aac6ba46ad8d661ab42fc545588fa4182a29c21304220da2425c207109551462da85b10f25513e0288090a89b084414c85ef0045512e1bb8aaaa8931bec16d54479a7651166a982a91acd50d60169434a88706948e15441896a437aa1fc61104e2506e01b8226a11f04ac847941aa87b01bc3d4c7a90fc550ee2f286a4a84f16542c990029ae30a341458d71284e0932a1cc62d0dce426aa1bc02d013a50d6826821c9ae317a412480229a6f354c69b82611ae150ce028804d05a14c4e1459312a8431d94a108768990b321459c4d559ac6354c1288d54a863014412651c5828a4712a17cd551a6e094c6a9542d806a0252a15cd531ae209546aa5429882613f2903c351240d413682680b4a84f005c2fc5425808a5092642c37b190908d6022823480930124a12c6230465) (ReplayFast.packedGroup 6 0x226c85f4a37a9b642fa4ebc31906221c941754811aabe55244eb8a370f1e07ec89685790d96364c53388109b274be4ab54a6b80d637aa51bc9d703f629ac896878f0af255ac97c8099291a28dc8e49574946f1b2c32f95752ade28da5d0c03f252129aea4a89d70d9607ec232878f2ad6291c2e983bf179a4be4255865f229a2e845358c2897431b2c32f8d01028a19046c98ba0a29b455c89e4ba18c8215c45ce8d1d00da49241c1937094d719048cd4a4787e600f40e349d783f611945238ba1225a1e3cab585450af24be4ab689d715aa29ac55e49d788ca55b42e989d70e921d9c370877693af026453689d72a762b040358dec974311948a6949515aa2af43c7956b2ada4be4535ca6b0cbe3f0a523c1fb08ca55ac97c93a5225a1e3c1d88579077e0264ab6838b25f2174c2558ba126c255d45239571146e47260338da8948f05146568a471a3a4724680557593ea2e34ab9c0691b5155c61e9806d1bd955be323806d1be14e96ab592f903f611948a694950f1e55b49d28ba18cbe2e846828fc31a5955b676f83f0aad707ec977c78f07810ec60d8874f26ea0edc1d892eeaad317742f28658aacf00ec83844418882197a912c4e124495356a6a8298aacb00ec71a5563823a0baaab0c72b0e4a3faa2f8c5e30be21a9293cd27900f609f23a6c74d0531557eaad9548aabb06bc14c555b83f6501aaacc437113a0fd2aabd08d06c93cd61a78f34aaab102483e53ad8bbe4eb2aa9c6710531551e13e92fb2a8d092e10982dd0495553e659837b18fd552e7f192cd25095526a468c4caa8f09f413a862d1fdd369e0338da6aa7b1b2ca9e5545848a0c6a983c60b260d446e2b686410986446aaa1c03b02810c4e0a28312aa83031c249553f809a0242a9ec6431c7954ee56c83d315814cee99d8a8aaa6f091418c5521828a4b6a9b4c23905994cee1938bf2a39306948e448c38ac615b467d43818812112a116c70924150676640822d11860e040ce5101895e1f321c0d101024a4bd417783811521440609292f50ad2169c88052f5829a544c193910d281506765458c81045a230c0a68721024a0c9ca90819c87031e241c093689f9b1c8c7e6419d918608b4092819d064e053439092f506250676193814d19664a140ce940a9c6b185c83148c3845a320471a933b14fa32041168e3511864ceea9b953f0ad20494a89885322164cec8c955378ad20494a8988532216464c18e884f208a54f42b481252a26214c8859193063a213c82295412a955486aa38312a6770c743c6933a9c6b31348ab8bf2870f186c838422d870e08b471a8c80a803415ca9053cfa2164632991c40d095138d65458e35189a1e3434c936c9c6b0c9c17790e917661e34aa08a15016638d21c3c22d19022fcc1c38c4ca5db322c3238b78a59716cc202907ca54313148e4c3fd22fd3f4e14482ce939f0b7caa247c98c8e16a41e991488f7b029416a462581d2008a116cc810f92189452a82ef2646051c19387210b4e27742648fd325d61e34427885315c21fdc423910b02de545c1dd822d06e60be2312c7c905de32043de9323239215a42d38625139e16f28e4c2ef0ad2169c95081f725da4b2c8e45323a1d25502976c70920ae553a8e4c4f92392298c0468110a54315a42d385bf139f213c8229285139e29fa3ded51310a6211c7f1884f208a4a1438492f52a66302a312c4c10992274a1ecc5a70b7d012e284938d0a32210408a83d90096189409587bd078d273eaa387210ad2169c99189d7099216f4429884725da550a3e4d55319021f244e75279a4f209f24e7ca7d11870e1c54847c99902273c46192a103ee544c42790450b4e48341c38c290f925522950cc811186544c429910b109e4114982954a9187544c4279045139e230c95093cf1242247c5f3944306e650045fc52a1aa76544c4278831208a05145f58921123e281c9508bef0f1a54dc5fc48c3aa9e230a4e7c9cf2aa72c1c8ab8b1aa1db54643b249cf939e07dc876946d8f1a51b2876c9cf09f229f40fb85690382067c876554fa27a55060fb9144939f273caa0954eaaa3137ca55554fa2ae2a42aa6c2df0e315506a8988532216213c82289cf2a82552eaa591571435552e0a2918d2a935524a21837322ae2dbc3c69328aa93455c6055541aa26214c88581452a81551e3849532aa8355041be8a1b0f1a46349948b6eaa8b0b7498155418f12428a4e7c9cf14f94bb618e873a939f169c2b485bf109e41149828be728860dcc8a08bf8918715a489e9541139e230c462878d2a862a4c0d28a9f25da54dc1b994091531550e3c6931aaa8344f42d385690b7e213c822953f2a7b2f9ca9e9442aa7f4cb45fc50ed828a544c4278853208a442c8e181cb06e602f41dc810f063a43b2a00c78928011a2634485f8a4f349e4049553d86e64592a9dc4c109922872a9cc38307714c4e16a931305a54c9e05e82d4870f0e1c3c49326a2770c7489d55378d6a1d243bb9535a2321d9aa99c78d220d52de26f94b6990332045798c16aa6312bc66a552f83e24d348c4527f889249fc22352d3818e4b4a640cc81182d54b630a9390aa5704eca064bcf880a2f3a806c4c107a640342de5525894a12a420285068ce7168c3399524a05f16d43aa902f06cd54a60349236aa4f07dc0e355258d8e118aa91c32723255486830852caa13)) (q (ReplayFast.packedGroup 6 0xc843d7d24714f9052e2d485630a1212cc22885af07fa0f4c3d78833106a20b4805881d08e24dcc0a4814b016202bca9a482b880a13742bc932f088618649508768904f204416b882710e1199e33387b0904f092c41389cd049652540fc95891b021d243c1912b1fc2174c2a2855d09561ddc3538a8310561904543845107fa124441a882513a2108a415cacf15aa11441fe85a907a6124441588330cf6402c93387629b03092c5484bcd847209e2413c24b104e2732556c4c32329209ea7f882693a30f4c5444827849627440fc84e50b9e150c5e687831b0252544138377155a3afc9c0859f2139209e2328aa1154a19042618826955b130c56049d1ab122a32438c81105ae092c23289d1292a07e4ac48aad156a19042618871156236042728827156521c6a4a8aad2b122ad4261864103f211441fe8ab70e921e0c89588710a8a4ed490d5153834a0ddc8a981cea5ab15e426e85cca4db190c39c502ba0561cea910c755205e0d9c8c1c67908c544e6061879486270c4c53f508387a2108a413c3d3104d36060fc957e8f8f12cc24947af898a114496a45c79502092e12585c70f5e1e0c88387550ece184c0d894530b6251a4901832d0eaa16c419e8d810f8d256632091a48f4b1d541b386770d8e0a542808a2f08c61bde6b585a285fb0bf42ad43138f0e0e5c990424b8f5e171c4ac83450f4a132c1258709220e0c4c9b08bf886274dd49be85cb177202cc712424b8f5e171c37b89590f4a132c19681450e9e06c4a7b824b17f20e3c1b282dd038a04940a08bd7062600d401e87c50a6e420c822883124ba30fa841c579080a1374222424b8b8e53dc5fc87af03621d3c2d8850d0b461bdc8b8934908ca51a412547a58f4a1bda125d4530495256637b918118a1092e1c790c306ca0d9c2f282950496118a44ac3cd21051e96a4a8a1a8def171c37b87a5028a25623d2c6f70b8e05143d781b1038a04945eb87a5112a53fcac546f78b8e460c3d781450e9e0d1437b90a724422ee489c8c50a4434d843e587b7016630a4a7e84c501f9460e50d958918a144e63c593bea13b07e40e14959865a132c61495832306311a2e3c7af08ca171c60d913924a521e61938be890871d3c1b39005052e1a92125c2df05ba092c421834290af16a432093731046402c29b888b2251171e3d78c1b0b8e0c9c9018be88b8f171c36587af0362306c3aa94530b621194901946910f21e0c19e94e5220e1d9c6c08f9f0c26168c280866f227e48823e3c5a30cde44fc42b45c798361ebc0d885710f8e07140928c0d182e282c26280690b8e49b460847c7aaf6305a3d7c7af2b1e56443e3857918161e0c3a485cd0eca1d9c25587090c2619ec3a48783065a15c4a7b94fb075a0dcca74877b0cd62562644d1bb2add1f1eac8832d028a302c3c187490eca1d9c38487c714120cb40a2909d29ee21769238c548f8f19ec0fc885d1fc2174c2a284ab0eee1a9c8cb86412936322409287c6ab273ad4923833cab23302c6038929124a4ceaac7c7af2b1b0cb40a294f2ab17283450d8641248e469450354fd80d230a49238beaa65f13742028579265e53f2950c6150c16110a8c1c4cb23051ebe5fd87af064e2fa49238c1a8f5f306c3a48783028a21e43d792a11416132cac585790b9a13746088451018e4964394833d1eb1562e2658145181a460c60952a1982e460450581a5028a562c9508c0c8f5f21e43c192410f5e562cac684dd182156363c192410956051450595831819562e60b85c718211ebe3c19241095615cc43c81a50f5e282a8f0d04523c121e63a487830ae252540fc957b179a21742e9854509561ddc3538c1710e2304422888790c8230328dfc45110f121c633d87668d5321c4354518387a6460a3d7c1450ae2031c8bf81cb0a6e1f54423910b0e7646fca0547a78f5e1e9aac4c78b225d4d86196814526c1526e0fc81c6a6c31c841bc82db293540fe394839d0efd36760638d9c905f132c059868108e51ed63da80f8904f3b1481f8ec88d6b20bc41387ca8b8f1e1c35a84e326c2171c2e655878e521ddaac2c81f0fa544e63c39138ab07460c84e83d10e1251fa84ec57100d219040b8909d0e71560632a86f0aaff1394824557d8e520e743be557b8f0e44baa9ac79b0f7e04aa9d8c72106421cea3fcc60b0cad1fd632191bc85b70cb4423910b0ff246947f18bd7214e0bd417c86fb022a0b6c3fa884aa6771d243c09535219d48262cf81c485af2a2c904933b10224ec40d88145182a2fcc3908379189a1d541cb82d706c916263a787810b12441aabcd4e31751482654593b1036220440e484650ae2305449e893f065a1d3c62685b507261ca4962957726960d9c3538c4905be19dc9be86c7057e0a548688bb31872118c34084510962168c6a288791ad635846b982030c7604149048342aaef1e0485151198e92433c3c091190ec54ec660293b11022069460a8a8b065a05148aa55758e921e049df5571a02a1da2ab7c7670eca1c547f5555f835e168aaa4c08d08954ec64088c1506ee301243cc6d5243621e429b93b0a74b1c5486851978e72465c36a537199660ddc671529182b65552408c81103fe5522924c597095147262f085e90cb1466e2f485f30e5a535a8a6c5e10bd2195a6c9d38b0cad299e00e85a30e0e118497d489b835e166c0ab94c129ae) (q (ReplayFast.packedGroup 6 0x1e8e1fd92868e830c845f846a98642138e1968a7c882f1c841bc82da85af0cec8a7419786e60eb2025c2d7009607d4a5786a88297119416b804b0af607d42e7814b082e1e8c3e394af13fe1d040cb8c2109c6310a3e3c2d7009607d42bd89ff0d5236dc09d934907960704a58895320211aa616b804b03ea052c35447a3863a0c845f88db702761e8c3d247c386ee0de45f347a59b6e533409d803903251e8e21b8192882f052c16b804b0af607d42328157082e541c354c9ff188d138e32091bd1959105e16b81570e82052c025857b03ea173c9a694bb082e0b5c02581f513fe052c5ce8d2d0c8646f49ba8cac882f0cac5b3419785ae012c0fa93748297052c35488111835052e35482d7009615ec0fa85cf082e0cac19087a3063a12ac2bd816516de2fe4614895112aa52cc0ab8a1b032e066c0928061297220fc628873109c6052c61f47a380960b5c0fa85c796de4d345fc441785ae012c354857b03ea173c3d184fb09ca13dc3d285630a1216bc6288c290c82105c5fc8c3f02861c842e347a58d520b5c025857b03ea173c0ab87a309f6314420bc57b03ea173c27b8563095630a44a98957082d1e8e3548a1b0f461aa43d286a90ac60b5c025857b03ea173c2558c29159e215c4a68c0a8f4b012c16b81f524fa0b5c02581f5187e031c8a9937518151e8e3548c510e830b5c025878b28311aa602582d70cff1e0ca0c45c787fa1f0a20bc857024a452c0ca431388a21f1a025c2d70b8e31340258709295a0c4c20b832b06422e6c4748c74882f0b5c0258709295a19fc1898cfb189a171c20b8ca7159e349c4dc89b72231105e20b82d700961c24a56867f062633ec2628c4d0b8e1d543548c7506f20534a718bdb0166457499e46a9836219fc62685b5082e03bc232872921460e4c3c087a525890c4e2e3831306422fcc16b85c7189a21dc189c313009619fc62685c70d522fcc0a687410e123014567893c8e8353cc64546a9862619fc62685c718461ca46028acf28090c4e62685c705ae0c4c195832108eb53ec5f94313989a171c1898475072e441223ac313189a16a433f841718460f4ca718c7b177e190423a4313989a1d5402587090e520e4c96295770ed219ec417404b8cfe105c2e382d702ca0c4c390832106f2012c611856d0e762224620904523de067c9f8404b86f20c8439085630b5245ac025431397e60b5c1898c4d10ee171a189c3130d5231342e382d7237e2de2354c67f082e171c16b824f237e322c97684c50ada1f2403587411122329a189cc4d05ae171c43b8c4d0e520b5c1c994fb189a4b1433f841705ae0c4c93387a28627093c189467f8b8e3464997916e8cfb19f433f86a8a9cb158c2d48518a2df34642e3916f29ca2fca49ec93f127a446462454e5829a222ea798c048097053439085af0ac616a439d8889111641143fb900b03a20be417a80c7009545be68c8c4d0b8e0e5c5f9910586f244143fb916ea20b1d548824c7ba31e31ea882c1b117e61c840a6910505e9346616b8c4d0b8e21dc62682d729f6171c68c8c4d0e5230148de8643280b433c62451bfa37e14cca7951bf86ee50125bcc8e916f13466626872905ae055c2be85b50b8e11940d88755072621dc68c850d218253da43bc32b29f520be3538c4d082e16a462484cb0dae21dca7186c7105a2ecc61c8451105d346662683930e524b1416b8417237e1e8c4748b9a8f471a9ca7286b70d8e349c68c8643018e1e8a8dfcc4d07261ca496282d70ac646fca7dc8e916d146fe3538c4d082e539435b94e30d8e31245d98c390c861a048df54f7a442168aa72c4b309961adc3638d1e9cc738bc6e980f11cc55016a79853b2055477e39591dea7e304ec0e253b58bce17cc861532f86422fca5b9c32b06422dca990d015220d4a868d486d8a4cf04ec982521b8aee53348cac89d033122464488db7204e50128a4c72907264b12800c5770276533444e89d0882f105c50a4ded8c860cac8de4a9b8c2a0fc24e8c157066a066220bcc4d05ae20440f8841713a2382c6f68139127a2a6c19d914f02aa448a54dc2d71022105c4e88ded0afa04e449e813303e216d40ab8729153537b60f891889b0307c409d918893a30b5c0f889d102724fc23d7c57d03e204ec9a494b10f5d2a6e0e194db0b36208e44a855a8f5f36dc1e587ae882f171c3a482d71b02049409d88c3184631041e985a90a36402c445841716d20cac323873f0a6e2a6c411441785ae360409d8c410b52230c0928c2307a6146c805888b107a1424232813907e6171c2d7808911d22fcc3908321029a1cfc89488411892105c3c08dec9b03274416b4a9b898612b46248c390f024472189c5a918462da41e983129533101427094bc93a307c40e3487b871e400a435c157011e0cd4809483383e2462432a886a904f0cd494c47afa02250422e3c81118290c4e323914885af204416b824b104e171c6c08313232a1ebc23289d08f5f20cc923915329e602f4063814d1532400454b43139b02171c12587af062620cc23284c50ada104c3c1874901de16c49238a9b0c8221ec1d6837306f21dec54981b10f492a6e5538a9b220e1c841bc870920550c4e12585c71b020c4c3d7c83306ee06948aa814d0f5d46568c08a82a13b15b42d483d30a321cd42114acf8c8246f24e8d25314fd21c63c185cc9067) (ReplayFast.packedGroup 6 0x2d8c5b48d4f87fa437c427883125111aae3c08413084210646d48ec700fa0f2c30c86ab07ed06460ab8eb503223b343708766971f012c5c741919a9e108420c8da91d8e0644a49855a9967104c95b47f5909e214c8228847234207323e8d37501a6104c3e8865f1fe252d406986471d9e1e4c2dc911100960cac64d87f51a291f469ba885d1fe20cac06986472b521f448de8cb28fa30cac323856d0fa24b241d655a99fe256961bb8c0aab4300ec111552f8386071c351859f02721da45008484a56f1e043a4952e9fe34dd419580d30c8e104cad0865f1d620cec95b832b01a6191c20995a10cbe3ac419d839d01a6191c209832b2b42197ca5a8c071d620cec39489ff0e921dfc3538c05099a3fc486f52e186e64b82ad0c7490f023b3ca97d0b30cba1a443068762a96b298c1a18e94a7873fb43b452b786ee4aa61ce8ec0983b136c9544a6386560cb45314b53aa260ddc087c3852885034e08780d316a644442dc804b18394aae3c98eb4a26f1e0489b5225829a0de40e851918afa04f48a54d818426083c18d40d3a6ea034a650c04b185d2aee1908bea936f1b1c27e45c7820e044405e84ab09250b5e27c90cf0ab2328416b432583861a8c95840d381a6012c08789b701164f6461740d3821e26dc55d80d306420cac2e340d3864a0ddc0e480d307463b0c7568793067613e4a7e40d3864a54bc9a680d316de1fd462840d3811646449e180d3296920ce1d195011d850c96192883328be022c8c880d301b2249485f4abb821e360418e8321229e4adc0a1815702761d045f38abb1fb9360608792ab2b3a56846c08377034a15a404592252b4a2fc46218c37250a569e25d91ca95772aec42755a19b020ddc0d2808b269a5684ad2cfdd109e4114ad1d151039d56865b387f5188536062b48d810f5e52b49a687091112247a964c80d0b0a4b22955c10f2b3a0c925bbc56916ee315c6548c59097640fc2e186a71fe33fc442a4325a556300c60385a51fba213c8228325269a2f9c7eb9189833e070a192c929124a022c8c48b5d02720c945f393c322454aae49287ae8de71d243c091350d2e13cc8ba859f090e186495581be8d6f1e0435b869709e61bca4dbc10f136e0c841958beb16c223a461449b79852043cace8bfd184615a461287f5136e2fac44492850e124114a56884f1fba3082acfceff0db156763c08ea4ab2b0ddc6484ff1a2ee565a42ec78b09f6174a087c85d021e2d4c5414ab980962ae242ec10f26ea2d4c42e85b900963074278810d022202f40308ff0ab271e0cac95295a2561514a74485d86ee0de442e8c90a2ab19543c947c9828a45541d6819f101206fc88587c891171c5494a410fa6ea043c545832d028a222a9ebc08d27b149ce2b4880d21ca16fc2d38aca821f4dd40875153874e3a5a41fc161107d3ace67d884f02862aee82290ba882f53c482b410f9576105cace8a9106ee043c18e83212b2a29f2087d2730ad2454c05e93d70b8612ac7598343011a043a759c3771d6a3ab43ba8a8d1d661b448de53d7a2a602f41bb81a5109e41147eb8a7d2b2a0d0c0468106a4e71d249eb9273064229f2acec41714fd566e76687751d7d566611f9482ab2f190c36c5595873a5646a488eb6a9931d249398a7ca94f1014a5353c382c2532220bcabb26ea105a7fbc4bb0b4a15a40a28853221605c48c9884f10624a249e18537008e032486c8ff6ab1f084c1088360882f0cb42b484172b1706941bb90392725105e20b8c0a993b0ae44bac03b070d105e19693d70ad255fc2e184ab263e16147ee9513065a301c25d89751fae105c3ea49758e92051462b8975024a464c3e29045039602f45ff90071801315e62c8811193925d63a4917120ae4fe4a3d871518ae25d468c55838e2a3462abfc32d0ad255fc42953a5a2e24e9482b53d78f023ad49eb8342aaf7072c05e936895772a0ca818abb26ea55ec3ea957fa21640e48c9557b828a42ec5fe556f8f021d248ba4abb8ad215c455d5027a04e2152aa4c061024a064aaa2c31d0e7d54d61fe84ad0849541e0ab9506a9ff015c12652a3981a2d7c9518be89a3720ec3ed81ca99fb012c6664ca18aaa151432a9548991b012c6074b838c82191c5c14c87990e133425a8ca0990f321c25d8c8c99e733cc26684b51a3533ce67e84bb19e553f60448110a9f7167c0e154e7a7ce041aa5dc799090952a62cf901107da1202a08c54719f550161f08480a127016484948578986215a951c56d25454a9e9538480a6df0de40a69154a67b13c4824532f8472539a3dac7b5039d4bb62798486a57723a45ac516f89e645ba20bc145082d4abe62c93f9250e3152948c45709b6120a943c4cd22054946092936aa2df06fc9f28110a2d7182410e510587da44128a5c3e9220b22744a480409a4f12b49574d19a1a240fa67dc2390e520e7418c4ca787c236da63dd4110aee04ec6db81af035a0fb40119147257531d62a485a298830f842ba889500ea11125edc3e127f248c44494b89971233bc3238b909713190c3208b88977f0e5c9a54b9d865a4e4a5cdc4d7295248425bcc57b0b9d2b3e0d885a2936f23a45b0493d96c623a45424893a6924a44a784889a7622224449904521ca3f5c2c285be91231a6c24148778ad24dba41fc7292a8920be299925090231b1c81f47c9824a464a3e3c1450395))))) (q (q (q (ReplayFast.packedGroup 6 0x3236263953085af0c94069927505ae3032553c545251d21ce03085372a8a064a419c1b92496008a3fac643234d1f4655391f3063a504453246f38e921e0486443858982442c4128847024a2a9c0b3923722350d06276808d21ea0f8438a84470c9e493497d432596e20d0437983850fea034c540838527ae15c40698749070a0c949ba81450e9216d460a8c0d17f60694273884f208a510c94281cb06e62fa405e903f0d7a53549b4438581a60e142dc8c8c870b034c54080d31d7e15a40a287d1011a0e1425585c3109e41149ba8bfb034a45440e54385a6ea034c6078cb3070a20ca3e8c0d31d7e1b2c3e884fd10e51f462b480d30fa2170c42790450e923a1c2b480d30fa2170c429910b108e213c8228749232604949068c0d1d021c6c89448738ad2034c4394e8790f21ca49ba8e8197f64b84a2148738fa2170c427904526ea20ce0a28bfb034a072c05e810c8fa313342638cba8de70d0441987d127ae034c379892d1b42305c3a4878110e51bce3798c169b4352044c74cd5896a33523e8c0d3199a2a0406987810fa23ad493a887899fb18541fc4ccd990233325c4c1b128a50d061a080d314ca0d0c3658cfd0b7252540258b890f06306a5c4c65f275e2e247d04cfd81a629941a186cb2556034c532834319fa034c5af8c150d96190c758865f09da3abc25d94a7182133f60698ebf01a629941a18a8101a62d7c2b486cb01a6190c7588cfd2072332267ec65f0e924d248b890710cb23a0439386270c5a1dfc743837304a61a4c6d081251e0242aa664d1932216214c6598fdd19910d061a08b7181a6306a532ca81065e2d7a426d4951d810d060698cfd109a0d0475a8781182d21364268a65064e2dc267ec0d319f93afe0258cca864b3afc276832499fb49d460b483381a616e442e8783275e33f23fcc70927611f261e989a68ec71f9c1194475a16606463fc8fef0ec5052e394929c81a706443e488330642034c02584752222093c0a58c4c88eb30bc5f6857b2965052e4ff847481a74dd42dc87c9032220cc0a580d31d861e4c7524ec386420594127856d08261d2476184e710b6203c7688fdf2a5e23a488bcba51fe32f9c3e183aa9fbf24f45f64ed18ada139c428900b063a4a6409d81250b4e4dcc47487409d8723a45fa4833a6ea20cc0258ed103221f240a581c9186a44443c993711d6a3b0c19a83a290673b440c887c9029607242dc87931d6a0cd49ba88329da31f240a580d313fe3b44624864126ea46f46024ed18f920644069856d1da247d4273853b0e42213c82290bb26ea23a45f34ed18f9206440a58fdf26ea30c44a389431da231ec7ee8c429fbf1f240c8814b01a615b426085a721be21448058fdf241a499c092937318853f7e26090df1da3213c8228089180e06941bb95a29d8313c40e1859f254d3afe0e181c70d46167c3b48ebd890a280601e8a009d6708fc02f47c9a6ea1f22659d51300951f263e48cb31d5b0cb45484cb38f922a44069856d2b16302a5e2c84f208a2dae85d8c0a87570db41d547c982961f22553c4cd0ada440a3e4d3750f9125de08e95108f93064406987c9063a0c841968a8d14fe29f44bb804b15161fd45424977899a3acc86f47c9954e1f24ac98a8a8f9332cc0a28aa700961d240c880d30ada104c3948ea51d2a53cc3c18c2f18921f243208dfd06e63a7c3bf93ef04de189c4bb8e7f0ff20ab4750497792ee25e45e281c3038e1a8c2cf9011007a1212553c0d316d62a9c54691f50e4229f2553c74908260e7481f8e990d4e1b1c1bb8aa7190e1904acf90de9b47203487290de96d7034c5b58cb3867a3a525b5c7490ada40fc363903908261a4c8c983772216321c42990de8feb1e0c9d744e7899a170a0a5c19109ce0c745b59299024a217406987f50276052cace865096d7139c190832d29922a42439c4f323fa45d23fac4f329f9139e9ba84e68ca330d49568c4689cf21742738c4d09ce217435b814a89cf064427380d303921fd432883a32a0202246d18413038e04ec09c8873083e108475e8ebf09e60fca439cec31d821bb4a7e465189ce06444138335011204e40998239291209ec13a90510ca2528483147f58322022406984130b5e1d243c08d4d1b52433c2a2871b1fbe1fd4763803d14024b1c3b147f58ada106c20f841521be4b0442944e7a6ea139c3fa81c92a020e8c19e8eac89cf4dd42734693a726464c2c2950e89cf1fd442e8c4d01a61fd40c884e718161a4c5b58bb912a6255c6594693834a0ea4857887311b2237493985a5226a45bc56c93ef08b653c2273c37306ee512c0a282390d2612ac27984e721be326c652884f1a9e0ff482288310d4e4c9c4474693828a15b4209811100c2429c88588530b86544c25a86929967070c0e394db27464fbc0d691168d270ddc4bf8981194a1a4c64d4b6b86da302a3fac7811d6a1f4693a833c8297052c61746af86ee2df2355c529242643da0c8d3750fa21aac06981910d5e104c32f8b5d06ee2dbc5b5864125511aae0c887d1296a034c3558b692222012c5b146ab8d56437c5b587f506ee2d723fac56d0c8246243fa46ab899a2daa0c8c7d103221aac357c32116b51aae0c887d1226e2dba0c8c7d116de52d40ab885d0fa2034c2da87490f021ca488e87770d4e1abc6598ecf03220c7439a94c11da21aac76684f316ca) (ReplayFast.packedGroup 6 0x1694905851916de25544a88c0b186a04a4093816f034a0f5c0e58239017a030c05f831105aa1e7435387e30fda2004a68821b045e0dc476b90371e3903f62b481f71436134c7ea8853108e20946b6884f208a051407e8cad1a0206940e580bd018e401c68e40fd8ad207dc50d84d31faa214c42388251ada0514885918d10aa45dc42d87b910a2402c42785090b4a482c28c8b6f024a04a40b780fc8c4b1c240fb948d143605147ea885322164634412884f0706411426982ef188e1c343128b6f12aa2544605816f034a072c11c80bd018602fc16682d50d4e1cc409285170252049ca8e87970f2a09dc13a87e90fba3c04117821b1db11cc67ea885522ee214c88584d30ad2464c39a86d88c4b05142b48c0b034a072c05e80c7187e401c9d9911518510f1e36d87351ac23d3c6b1909081cb039431240fd87a2409c7c783c7076e03f40b38f56878f0f44822814508ca16bc0e2819f1da2072c33d80c7018603c436d81710c7a18fc39883db1082204c1e35027877604943b08fef9da207127efc6a32a353b462cf84848f571a8c0e2872f824a4b4490e44158aaa017a023c70d0a1205142b485af232605ac90e832f0e5e00ac4208415008e1eac1ed4ec3848e0b5263acc751d7d3b0633d86d49d7f12f49404cf1818e33c275ed285098e4a6a757c32f21b1211606580c90e161c34284910b028a16bc2478455103a1c7c39788452326049c094879c9adb01a49144cf1a50231d629c8496983b115c26a92bc95a7115c35187670ed6120c26a8eae8d63115c26c84828a7b1f5c8228837109e14f424946918b6651a43a787670d0e1a440d8945321922b4c25584c9099e33c4358845f0d72408498d80e9260a53c41d846b18b661ac45c14ad38ad22b4c2d385bd10a6442c982812526360c748c94ad38e9e307246cc1b10e9e164423193ab01560da41b3837d21191bd625e874f0ece1a1c34881b128a6432488389ad06fe4c6c1b283b10dfe14342fc86ad2662168c123872b0a9e18e43748d6c85a71bd4169859d18ea02f475e8ad311ba236435c84a9081646ec34886efa6721bba75ec1a50ad2051475f928523860dcc75e85a725d63b0c9948b99246645947608b8c9d8731cc919916518ce3b0618e938e9d7b343463692330d724ca467884a9172a01a432383fb230a463263ac2d30b3a06942b48c7515962b4c2d385bd109e214c8228825250a072c0e78a9f0a720dcca5b9329158229b40358647084d31d62b481451d7a072a169d0c905a61bd625584c9099e34345658cf10dea02f4a5546f5828a06940e587d5221646345ca86550de90b4e3b386870d3243240d28ec3017a3b049428ed11fbe2b4c35c83830b660b4c8258299095206bc63a4fdf8ece1a1c34c90c90ad205148e18373265230d42d385bd25d6214c5cc910b0d724594169831d0532464c0d792fc9da331b46398a9f0b4e16cc0a291c30d724bac1b98b7522ca0b4c97c904b05321434aaf4ec3834a3b040e5814515213b068648ebf8ad23af6822884f282a16f2758c59d090613ac757c5a10b3a3af40e24cd58ad206945538c34983b432461a4aa7897a169c2de884f208a20c45534b838bf2405c8924b718b0a16f2553c451018e4a2a2f1c1cb25021614418884f23d916063eb9045106e213c2c043258ece1d94348871885af146428e83d1024a06fe904848080fb0c9406982d700fa444460a407d96e20c94553807100fa171c16b80d3037e178c0448b83082601f4030856d183a2a646098c112632409c8cc45e3882613cc34b91352686121c22d83f70bc642fa0dfc325154e01c403e80d3037e24b4498901099671a9c3d24aa7838e0c940698139026624b45534b7185ae0c940698db7079624b463d4aa79262539a54cc4cd19a9299e2ce903e911b1904a4c48738ada336c668864107fa108c1e888970d4e337c3d2c749207d171e16b85c7064a022c9ec42d785ae0c9406987a4904f102c2ad47a5982a27fc60d42d7904e1e942dc82d7082615a419280d30b5e303c6098be90982169c28492ad029a1c842de8125109e214c420884707fa4a8c608808925320c7489494c5182d209e3d285b905ae0c940698569181e304c26085a7255a0f4c2de812510a6209c423882516be191c211887308511e960698c0f14ce0c942dc82d7082615a406984c10b4e16f442988470f4a538454c47a58ad2169c2dc82d7098216f419280d314ce214c20985690b7222343d2813b0ab20c74867928719992a663d2913b2959299e19285770b720b5c209950685af0b5c5b845c781a6303216bc0d31d7e034c19282d70116303216bc0d3181e0c9406982d70b8e2a646598c0d064a15f42d385690e9216d406985af199a131c2de884f10a2214c8058847038e04945f4814d0e42304c9c68e87125a24c4384863b26ea04e4099873f05ca0c74553819b0a9a05548f4901114cd3a1e284851b0f462102659c0d3064a0b5c2e38a99181a0c9409d83250aee034c94c90f7063a1c2466693b90e4225743d74a99a69a30322e3c2d7064a034c2e3833b153230348a7815503264f7c7058a3695330c942e3833b0276064a2e3c2d7064a034c0ab8cb3181a453c18e80d3199a15a42d384c70b7a214c423884f10620c942be918b01a62d7c32181390e7e2a6429b85c7182132ce19285770276462a2e3c4510b8d)) (q (ReplayFast.packedGroup 6 0x168c353844f08ae525c60840c992ce16d40e485b901fa080c429910b032e15a43a4887d1502051406481b1260a0e4c0a5946928a60d9c9a581250cee0b7c16e8c0d232605ac0a084ed14ca018401e84e28193259c07e885322161d240cb872910fa2fec427904528860dcc3bf86a7034a05140e581c90b72080c19780ef10a2402c41882ef08ca15a42d7892f125630346098c171d0213b428485a5182212ec06480cb008e04a409387950f2e1eb43f480b7046e124442282d6846f0ffc24782370b1e38441ac82bf1c2d0cbe428900b0ad213cc34b956f2aee121c3848bfb07a21464197487d92ce03f43a481970e5216d4286887d037a168c1e7845b181a24b4449496781fa306a4aac1b10e9e441c70a9453276a1c624a8c741260924ee41288470aee47ca49ac0792025011e2b485a5008e1472444c0df09b6210e22b84a4865f0694429910b109e41145598cdf028a072c05e932f02160cbc5c0465388ae4f8ca54432f80c20cbc0b841978ad2065c0a686530642210a398c6a30ed1194e0cb80fd0ca607c44448fdd18261cc42b480fd032e194c0f888890b8612ec273850d10fa06f446c837d182123666628cbd0b6a1d248b148898ad2213c429904522164a145fd9305024a548c540487da7f23032329c73101fa15a43298fdd0b86139c26984bb144a28a41be8a268ca707242dc80fd04061cc40cb8721029a15a42d7884f10a2214c822900b108e4a143fa887d024a05fc09d81bd0306304c28485a5103a147460d8bfb125a24c45af83fb0e1216d43aa87690cf61a2c329888d1819194e28d83d11d0e1114329864f08f22e0a43ec84f208a4a149828bfa8e631cc407e8c1690870de437a47ed8ad20c841bc814d0deb21f41d644e3a5f6111a0cbc73101fa065c0f886f5024a2fa45fa84e31086214c885880114f91d0624384830a4a49c2271c19703e229f407e8731032e07c437a812517d22fd4271856906e22004349910b06e6214c2e184ab09762fac1be947b23a231cc4b3903a8deb03f40cb81f10e6215a45f484e30dea2fd43a0884310a2214c351900b108e07147ef8ed10b3e1c241e8848323e214642768c628e83138c2b493f90d4607142cf84830956170c429928717d51bd65f48bf50dea210c3a0930517cd1bd62b493f90dea139c98287ec8deb14544298741260a1bd2421c5691fba170c27384ab0976318c63794a718f120060a28bd68fdb315454b8bbb0f570cb4a7a474190b6203c427904506ee0eaca218a708deb15a4549832d255d065e5038197039216e407e82030e621bd4092813b037a2fd42698bf10d461eac905859d2a151bd60cb86a30dea07242dc80fd04061cc42b481c51fbe4c142cf8ed10e12120c1e884ab0b862144429900b17ea1fb428c8741237e31620cbca070dea1cc42b4819717ea071426981b10b86216c4079116832f1cc437a81c90b7203f41018569024a04ec5fa84d30b86216c407891f174a3fc43a785690b8621548bb885b101e16e44908bf124161c243b487650cf61a7434587930dae1b6c89f86a70e6a065c96247ed9b6e52b49fc83d10e123cdc5f547e38f7e205a28cc5a50a311e7611d94c68e6303f42b485b903921a5c398879d11121c2437987690b3a1d3c89a8203295a311c9888c0a8f3b1bcc5fc473181fa1bcc60d46f581fa2fa2348c57508851a1e0d8874f2665086e32a8442833b43dc29685450a8e0fb418c824520b103f62dc81f3074a072407e86cb033a086c3c6948d0e622b2a169c5b322c5086e2dc81f3074a072407e86cb033a523410d878d0f3a0b4c348874f2a6634343b386f50d0e2362169c78d19363354169479d81fa1e34398c69721923ac43b5438d871a324235fd48d143503f607e83d7a91a31421bec45709aa501207ec0fd291a07cc54840fd83ee523407e8a1b1faa214c885884f208a15a41be438592ee07121becbf9064e4a1449a919281fb15a40a280fd0436134c7ea8853108e209488583d7231a07dca46838506fa06c45b7895718521d3c1988367139e0d921ebc0691ada49bc0b543c78132197c6d9438594360f1c0a28fd510a6442c8c6885522ee2094423884f07064114269856912a6302c5b78957186a06941988aa7039630fc05e823905aa0c4435386bf0d8a53445dc83851ada30a48b893490bf2537c17089d6870b3f5442987090e6204941c2905718510f1e0a28fd510a6442c8c68825108e213c1c1904509a615a46058b6f034a072c05e80c704720b5461f86a7200e30a46b69529024a1cc21d8d3f921ea04949e043718ad2190427384cd10a6494488140fd828a15a407e81b106fa086c2698fd510a621544238825221645dc8c6874f07620d9c1b282df05ba0dc43ce8709078e0f5c5b3479d9ada24ec5b39303184118960929304878f0ec43a781b10e121da433d83c686e306c41be874f06ca0b7416f8367076205147ea885322164634412884709a652342b48b6f12ae0dc41eb87091ada4c0c61443d783620df43a787690e9e0d9c76d930710850dc60d8837d0e9e0d9416f83b11faa21548bb84d306e21da4384871924161864813437192ae06c41be874f06ca0b7416f8367076219ec98193b30db5086ea4681f7143503f6a46862503ee286c1c180fd188e05147ea88532216463442a917710a2402c4278383208a134c17783a50ad2) (q (ReplayFast.packedGroup 6 0x6760e2859f0ad225542e184ab090612043518761079643dc0ce85471b0125569fc8377109e214c8228847288642ec5468a83117e14ec4608641033a1cdc3848fde92770df40cb80cb0e9240fc36386bd260a1adc2b481c50b3e06bc49d8fdd0b8612ac643848309020f841f286a31c6a0a6476e8bc29277032c0e281af0b3e067c1be8197008e07c43a4903f0d8e1af435393050d6e0e7449d89550d463f7c76884830c320ae4276803f07ed255614c885522ee213c8228c0714fe300425d9597028a55ec5ae493ba60a4fe4411419d833a3fb42fc83ed8e2e1da20ced3f9038a177c38a87070cae0674296876906860bec1f68e3527ca09e2411cc0714fe2ff419683708197065c1be80fd0b720724101874901960d144118139026606040de818328d6055c39494c10b6a0e74856831905d60914288903491b330dc25d8c42904715a402380cb1276065c0e485b901fa080c1be88e90e9240fc36383b10b8612ac7ee81570e520e746c087790b6a07142cd859f035e06b424088d919e615f41f2882287630ddc0d2884f10b6411440781cf233a0ec249dc37d24ea065a065c19706fa07242dc80fd040624ec7ee85690b861d240ab872905de49d4474839d207e1b1c4aa81b10195260e0c0831892ab321c6538b7692770df43a48197039216e407e820302ae1ca41ce903f1b0224ec09c8133030206f40c1831928d6091415f82c90046116c056493b86fa065c3a4903f0d4e07242dc80fd040623a493a885522ee4c1442248d9a95a4ff43b08482908b2824603884516b9225e56684bb15a921f63518fdf244e3b42439cca90976315a422c4d32b2d1476287932a871b0a8c797437d808e065c07e85b906fa07c41c6851d0f26255450d8569108a3f7442d880f181606941bb9409187e0eac5698bb88a3b0df40f88a1b008e0e342b48c471fba213c822851d034a0ddc0e79409017a442461f451d871a302c34b874f0ed21c242b48c470b4a3f74428900b0c4a1472422cd2d195a134c0d283770b86502442d8d1d101e2b4c1d58bde8ca705fc13d43b193d6031c5b2438d86fa07c42b48ca7071a30a41d885c309ce133c52643b1994e52b43848c291b6e0f4442983b118a1138e26985c28763133479b438d86fa07c42b4838d0b860ec42678a1a8763329c614438d832e0df40f886971b6e0f44a568709194e04ec4278853208a20c4614838d0d6230fa1c6c825108e15dc0ab8569096a0ff449d84250c8e01844e8819913ea0c74417925c86fb2a4402381c90b7203f410184e306fa15a41d8838d1fba139c696438d81fa011c2dc84e306fa0e321d8c56907623f742e18d2d1a0212ec8898d1c876316e41c6c793071a05145e2438d865a4c1488381250e124564623437d86fa2a421a0c4ed0aea0f849fc90f5068248c48e6807529e10df62718047065a0df41b88c5086fb065c02381c90b7203f410184e30f26194c19681450ad20e342e184ab18520df4a02947b076231442c8871b097626d45ed438d828a213c4299045221642ec1c688008ca715a4982812510fa200425591f889c707242dc80fd0406011c0cb856909e6194c7ee84e3226a1a5c2ce859f08ae121c56c8d1d065a510468083e3108a32b41bb92fd21fd211698281250ed21a4c1b9954d06c9194e0e485b901fa080c023884f10a2214c822900b2216138c89a86970b3a194c54887d1828a2daa329c569260a04943b488010e124e0c56c44e3839216e407e820309e644d434b859f06b31d040e2404781fa15a40238fdd0b860d6427185b50ad2011c2e184ab1fba065c07e85b90392080c4398653130e262466d874909ce12ec65f8cd121e6115c9f192bd07ca0f8c80891250d75194e2da85c3095614343a487d10ca6139c54c8da1131a43cc22b93e307da40442d147d18e921ca48e892428ca7143425589851306330425d8cbd0ca62362271c569008e170c7ee80fd112e0d660f884e30d2e0d64653884489c712ac243848308ae138c3e883e1144a12f465e47d18fa228a244bc04701fa16e40e4820310e6225c2b485c31fba336c27384bb197e444c668489781fa011c4398569112e139c673487d836221f244bc8730ad2011c2e180fd198a0df466c84bb19cd21f60e2813f026e1d04286874f220e514c38a85250a4612049188591079e008c0ad8fed0e56103c2ad4873839216e407e82030ad2011c2e18fdd09561a5c89a859f038a1d0460948459452134c66d435986b228942698cc08fa312f466847978c821b52271c4cf096a289a247c5e10be61c621acc4cf099a28aa023c04703e221548bb819701fa259c93a874911d2305c5058b5f09a6190c950432fa07e1b1c60842d78d2e45f211bc69709d611fa094c5110e31032e1b380c9a60a06049744047832e03f42dc81c90406259c06480cb065e011c5fd8a810e9204a2023c32f0e9216d4077885522ee214c885882510a2402c427883108ca06c4982839328d2514c9a581252732475c16e8023007a43cc54c8873008e2a02065c96701fa065c0e485b9040603243a485b5109e20c428686b701962fec0948ab5046e06f42d1844f08ae2ac48d49496846f13343208853104a211c2b487d082531ca4427904528860dcc3bf86a710aa45dc4298825109e20c48228569182e3a046088641099a0ff48418896819714342da81b10296) (ReplayFast.packedGroup 6 0x45dc422419782ca2ffc6188ded1279043e2b485b90f860e1408785a70b7e213c428885310b61fb4822900b108e20944078be7140e248448f9117233a069485d84c916b63ce40e78aa7028614ec1d680bd17de0c74363845d032e2fc484e8abb0afa101492490c0832f4b2c0cb445d8e9215543918727094e12a47f5850708ba1da4047913f0c36551a1c2c7ed1242247c99d432f81fa0b74023838501931d240a581b107260d9c0ab87290191043e3f68bec81fb0cbc0878311039216e407e820301de0b743a48047207e49d435386c70ad211bc2d385bf109e214c822910b0b12051419684892176301c6018927124630042638d4f1fed16262b485a70b7e29fc543845110e512260a28801217604944928929274a208a237cbff18622a1461583772b4e510a197c10f03620b743a4839306ce052c15f87290b6a011c3638677052a118c2d1854d06320c74a7186a710f255dc1888569065e169c2df885310aa442c8bb846f098e1cbca688a6e88df15a42d385bf10a6442c428900b105a213c4188a8d188630ec40084af08a2434c1be85370a2e21da197cc3118562eb425d8ee51aca0abc69c410f86221fb4023832f17ce2fb453e87c3021e544a197c2dd008e0e12188c2dd0e92011c07e8569062207c4237832f0911149e394839d1b023462197cbfb181e282c0d28aa7065d122607e804705ba0c440f8846f0ad22fec6078be90b4e4c92237d2670e9216e46078c1314163f74264885522ee0e14abb814b199a1a9ca689578870b06c43a494e3072e463c1c2934a86230b7402380fd0b72072410184890a4e16242098bfb034a03bc3a485b50b72303c497892b1502304c0a29513109e4114a21928503960dcc5f480bd08de40fc8b48c110d4e1af46668ff727560c74532808d04724da413a83111db641443b4458997f606943a485690b7216bc607892d12622a046098c0d0b4e544c0a2900d0982213c38491dd208a0dcc1bd911917d2333439486411d0220846084527891203f416e87490b6a011c5fd8c0f125a24c454081a5028a544c427904510624a14a2181cb17d20dcc05e903f0d8e1ca493a86a70d7a32346088d4f21a630341fd9171269241f4868815b0e2a1c1c293830d29b912262c480fd008e0b7435b856909122a022c4c0fd008e0b740e485b904061adc0d8874928a616d4a3485690b1233343e885a70b7e214c43c886b0aea2a045f4814527fd21e62da81b10e9214342d1839302961b1c910486b81fa011c16e85b90d6e16d4a3481b10e92514c2c48ccd15020dc460647d18b6a1d2428685a328a62abc1b88cbb22e21f4462e83930e52052c910888b0d751f461b88cbb0aea05142b493ff10a6170c25584bb294e331a35bc7490ad216e418e8a65181e169c2df885522ee1e8cabb814b0d6e33343539305024a304c263920b0e121cd476087688f4721e454046b78a1a06c43a494530b6a51a41c9872920ce40bc328d4f126090b76023856912ce0b743288c350b4e16fc42d880f18160ddc1d646518ca207c416e8967008e03f42b485b906560c8461a8a1b17f2302c5b785a7099206941bb85bf1e72213c4288853208a402c41281cf017a1adc3d1808f0f26398a35bcc351852400484e8c468ca30b744b380470ad230d42d385bf109e2a4482287d0864b169461641978276065a16ec04701fa16e43a786b7064a259c3f680470d6e194493382dd17f11e8e2be856906560c8461a8a1b17f22dbc2d384c9011e19548d9886b0b7e30fc092813b109e214422880c7188e20c480584930f46146a44bc32d1509194602386b703624fc461486250ca121f61c78ec321851ade4b386b70ad2169c2df885322162a44397c62510011ade0238c34864b1e4c88387670c26499c38c86ff26be4eb216ec57d03621d3ca29838f06ca0d9c16e82df052a0c94982817f02722254a5e86ed0dd655c422444898c4a3322237c4e1294d0df6a72950d08dd0d66317872c868313845e7419d87a647fa0cbd4ad2276486a065c32106f20eb2023c0cb03e2065c1be87290b6a011c07e8569073a067409281bd0e921adc81f87790d4e1b1c1a081a506ee2e741ac84891fba225a244c0fd032e011c1be85b50e52032c0f8839d033a06f409287490d6e1de481f86a70d8e0d041ac8569034a0ddc5ce86c3109e21cc822844f039e168c54388c1151222fc28884891fda1cba1acc569034a04941bb8b9d068a143409b813f0b46113c1e7845b10e6170c25583590d4641d43b0904b21ce151c6c0887d29e121ce4279045106242ec29c8a87151a12ec24843418e9240fc36386c3073a1ca43bc86b70b6a0bbc2b483411fba170c25588c72732475c4398749073a16d4a34836510be514c16e8023006a042a463c4ab0a1a0d648e885a30d3a321c1e7945321850d0635381250ad2213c42888531062402c885880106824e648eb8a7f024a51a41b2836705be514c86182dd057e3fb40118769006a00ec384860d1b664e0c13c8a68868314342d1844f079e0fb44638aa30682525c55043ed86ca0b7ca2990c31fda0fb244bc8970b8521f69f3824526d20d0c4eb419d92760df40cb80fd008e032c0f88749207e1b1c35e86c3073a1ca43bc86b70ad2067443e8fdd11b2170a43ec0cb038a011c1bb81f10ad2213c428885b208a402c407944315120eac2d2887d14dd)))) (q (q (ReplayFast.packedGroup 6 0x6dc3aa839906cd2166311866917b502861a786fb0142416c38745d58fce1fbc82385d510b1346e79f841f1b793436023804a9a030e84075877f0b3a1684254855703c10e161c285a299f3023c8074cf3a36e16fa678d04b0ce241e414c4ce58a0643d4282436b842608441b54cdf829a53ca66ec51105d5076e0d581da99b7054c5c14cd580a250b2668cc19181e012c5854ccd8eea0b42664c139038d33168a394e6998737f40788d9e9983107c82a4cbf8b6a516a65ec645184d32ee05181ab01d91f96107821105a119ce2da876f0ce50ec601987e4831f12fc1d8417b831e05ec2ad4ca9898e1702648c389077d32363c8935898f70e240f383b898ef03ac2314c75836e0e548024c7183d246b2637c3a122f12e061cd8b8098c7055403c900e98bb051c193816c98b305d408c814098af07a449e4c47a62a1dfa622c89d0d5526ce25787cd1366213a620d5912922454c7554c3786fe0a62352c29b0d491e7e37d81150f3d30866008eb7068e0d5c7474c01868e0d3c7484bfd868e302a5f8d07b049a016c2ad4bef8022002404842a18542383415782a51c092f7e0c2818b038110fe21f865e843300ac10c806e97b708cc0018284979f0c7c9bb4bc58af217325e1c56f22612eb6276934927f20f849188137188253c2426c4f1109a070c0e3859f007a1202426d33d109922468058890970707948114b8182be03ac5bbc1ab03c12dc6232851507a6291c6d2425384a63c5a5b5d27f0a0d2d966f0841f1f551ea6203844884331ea410c45d78ad2438a16cc79920e218442244281899202cc4fa80f9a5e203e211ac7e70fe608d42eb82d884630a043f882308e6f41cc15a82228b7715a432085bb21621cda5afd53d1c7a191c6124ad99f0a1b447bf4acd8aee04f4a824abb8dfe0b9a448d0c7125d136622b84d911212ad60fc8fe0956307c463d4aaf8e921e0485048138bfe212c1ed88130fd12a0654082c105652a0601d907305820ad2534ca8114d114ce1cc81b70eaa16d4a7b44278a6614e421347bd8f7a0a62553c1b70eaa3fd487c4aa38aea452a54ccd491a96168a54bc5b728c12a4e09c940c950f15a42e1473b8ae20cb439d4a83806e08a2540ca811c520aa478c4a8185560ab470f4a699dea381c1578f18949b429496b4a458e921e0c3b246a9874a1aa47ec4a2b8e9e1d9a514c1ab03ca070a096d1fb0259289ea8c876693eb169c26485c0939f21d443f883121ca17042e185830a5e12424d9c5ad0b4e4ad24d8d53b159514d6874833c891b14d4246881e931b1ca43bf4581909e16024c4c1fb2359261e0f48fda930b002c00382e90bce0932491c2b11c6922fe0d28377039d211636387a4906f0ddc4c6458183a2073c2998b70876320c48228cf085af1f5c2c088370a5e125a0a5c0ef008e21140a584ab097a133c1d889b3136233e434b848305ae11641f1913f219d052e0a580471879052e4228749029626144c681f3008e0dec1bb8c5f0e5240fc35388bf251a248a422c9850192011c65c8987097a21124c3c0471a49211602381f3130e262442249b5897a26360cb8845909e21124c4c197130f0ddc674498592ce011c54749678b720724077816504062556a46832292a3472ca21494ba27a0cf249ec78321ad24eea8094a28a33157c28c48c38ad2230a497c5612949161e2be94b08807161c201492d841e35c2495c32727fd247e19390a88efb4fcc891453da4ee1df2188c567099e031c29e40bf817e44e20a5c04718120326023831103e2286418883230192052c19185b528d206c43a794530622011c48f82d30a26144449586c10d763fb470a87690eea555a495c1b10e9e011c18883230296247c169854b0e5d247e2da926728d206c43a79453072e24ac1b386bd058a24b448f83791cb2031c61e491f98e2247c63b492d8ee2385489f492b83621d3c1cb892b06c9052e19186f30e9e0c440f9804719ca24b426987290296248c353884f106222fc3638cd6925b1bcc3a781b118be33940a684d31246213c8228831072e24b466b82d30d8e4a5a496c74f03620d9475f86a712571dfc7e69304908b031c25e88450b8616142c1852f039e495caa04927808e33a2491cfdd21be33746538cc2923f169443c48c7818e346c24a48bf818e519443c488f89762842445c6c70e5d21e606384bd108a17041b9884f0efe411441886a718e914f61fe853c90e712f40cb486b899e437a422c4bd0b82065c42748238d3613ac24148218d8a12a2400c84f0a7a20c444747d1a21e170a397c39725891ade15a90730565196e08e95428b13443c7ea4489847a09ea237d39b2aca1da21f6cee9076e3bea1d8cd2309a629121c2c5130a220ba2188c323070a07242dc8311074a080c0238a8f08de06c402383b1189e2fdc1f684bb18790fb63aa903f0d860e5c0d885b50a3a252c98283ed21860494622869d2a16482a237c6c711110ec697e83b088bb1844134865a876315ac18f83790d250e160e485b906220e9410184f3008e1d3c34b930512a21da40928c450e12219a197c56b063e4d3a188c311064616e40e4932d04050b7603382dc8647011c6294311808e07dc60c42dd864605c20cbc831208a031c0e881cf0a72483a087c14503a1011e07e81f106220b743a48047065e043c93a856911d240fc35386c7032e169c2df88550762) (ReplayFast.packedGroup 6 0x43743ea8847104a077c45a88b3065a2e7432084b7024a108c39c949f0a2e284a0efc0691b39064647e88a311f601a43208df0818324c449c800f079e143c00b80c10b6224ccac481ef0cfe024c0ef8a732aea1d240c885a3033e13bc3cd832d106a1e1c4518069016636523c3c4ad07fa2ef445344ef914222e446684b906ee031c05987b483bf1e1c0ef41ef8f160f2c1e781ef09de12020f7c1ef283223720f7c93903de1e6c1968835095a207241ac8af178623d240ec5b9103a012c451481d87fa2ef4472479b87fa26ac45a88fd095a2ef20f7c56f127207a49348c710ba63f842a384ab204602f43cd89ab116a07bc4dd479b87fa1e6c249845113591e6e1968835221622dc7c7896e81830304499477b8ad20ddc0d280472812034c45640c1927e2f8c49c85672202213c822893101821dec3cd896d06ea2724a31928311f91e6e93a89c88ef7159c880884f1062269405e885310a21dec0f28b8319b6151c0a1815f0356518c44889bd12de24ac46e477b8ace440442788311a4e1a9c42d880f0f36034c48087490f0255d43bd88e106e60eaa3cdc1f11a1a240445c832d0e921e04aba877b11c20dcc1b683a8829f1d243c08766818324fc5f1893908ca24c427f80c1116a0c4408bd463139103160af8b76818312d406088b728c61e0445180471d9903062b39101109e20c469386a710a620942288465096a0ff41e583c30be60084aa080c112022a5c7bf875d0de218ec42e842300d2515c6db88dc8183159c880884f1062269406280c1096a0ff422895411a4e1a9c42d880f10a6169c1a285ad0e921e046c78fbf0ef6561c40e83d506e60bb47cb820b240e045c1d4879b06420cb40a74be3a8ba24da188c9c111fa267c25e837706212f7604884449783527c9cd947e8b8f011c2e3421b87960f342bc84f50435077e0ef8c70977b06940a2917e97773adc6008ea897670694a904bab87960f3ca3a42a1909e440210ac215054128ce25e84bb14652a0e9aa8ece94ef069498b41ef80d207ba526c74f149929d60f281c094e713bc9a14a7183620e8a526c5b7036e1472523c271150528161e58db693f316dc0af94d6927b16642c9855a90bb159c8e0469581f216f2344c377196d11d634a868887131ca43c943638bfa107c76c41ef87fa0f4c22895352346124a0f6c147064e502c886836283d72ecc0c8c19103d62ee40f6893c83d7409c0c881eb03d2254c50241eba04e06440f58ba903de151c1c4898685b7051c23a41eb83d23f840f5902e832306440fd8af70322409c0fc89f703ea07e416d8ba50b72217453b8a750f1642d42a290cf177121765d4885d176a46045d5485d829a0de423a42db975216e442e804b05b627e45388bbd0d6a2eec5e089ff8f063fea16dc5b900962ea416d878306420de40a69029019653cc53988659c7a202216dc3210e420de40a680cb29e6202416d8a7a90bb27dc3658ba5029a0de4537831f08ea53cc5f28bc917a21e0c7fd925288eb01a42b7831f02e352740b84191a04e21942098be310ba06445268b050f0611d47674191832227fc9d7878317c927fe432841317aa27fc5d4878f1fc22f741e98a471d8d27fe4ff8be50f063f84817419190ba21942dc807d0f1e07fc7f085d3275e40d40a6903b14ee1904767819114f540ee3908327238e3ad497c8b58a06b012c5de49ff93fe2f925f1d027206a27fc5e089ff160a15ec2e881ff175227fc4328be517c640a63908321225240a40655035a04e3a94502c8650f161e0c5f28bc1140a29ec91f8be2a05f252c3548eb488eb1d2423a5027a48e2ee2809c2511ea14036182855a90672e2441950078b963da2800c1f900f93fde1d093b69feb15ec3c889889fe32a9c91e4865975615e48958bb88e1b0cb45db470b8e1a1c2c4324a7594ea012c53c4bc3818e12e41fe814524722f0a371c949272d06463a490b3235a4d5c2a290ef0dc60642526cb011606190457e4581a0da2932188c0c7062221cc2c04fed8e460b9a7edc06d23693f360d293929f5700d40a04f8f828e2f0a16ec56b028e0b727abc18902ee156a6f5c3d31bd53cfe0928bce9e6f1d248994f1da21a2f3a78cc57721cd3bd633d8eaa9db300c48404ed7853619d2768c29b006e088a098d0770062145c0984ec38d5e2b82747c1152891221e44394249d0300e496c4e7d9d020a7e14f8e7d05523a3a14fc2a3053e3a0a740c29b1d0255940e34ec18c2e3f3ca0047e39d1637f41518e9682631f8c0984ebf8826024a755ce811bf93a4638282ea9d0f145c018879e9d033a841538e8a8d6b05142b8832d0c82134403486b5178538f639082da9c2f01a419684d10c820eb440488252216109c5e14e15828e24aa708d4cd07e52de60fa8b789c1b15d404c4d719ae224ba702c03f243d37863c693be9b7b48642ad4da583e2034a637c3fd0972125a4a9cc6f1b4204cc09c81e302a6408c4ab895301cd1ee63dc880f075a03ec18e8061201d03760a981e301ba408a6d1cda3075936860f193d49b031a8c515481d8b564a24a7c881c9ae320f44188d26905f0cb44178bd69adb45ec0b4453da77614f26b1c78f0ba507be0f7912c9ac312e49164d4f8e2e43da6a5c04700f908b6255822c956347a40cd47af95621ebca664d498aaa1112692c6a3253d3476a7d84848863156c218819a97b7)) (q (ReplayFast.packedGroup 6 0x3ee0a785ef018224c449c800f0042007400b856901f6076c11b821b0afa0d442e1884f10b6203c1a581a911ce0c841d6434ba08a0ddc94288731151086e11b85690b86213c822821b21ba4a14462421b8ad2086c2e14311801e008400e80170621076e07d85ef0ad224c40a780c1082624e42e38bab03b6086c5439101097626a210dc00f0042007400b869104360c46473946312dd086e196885b101e0c420edc95311c906a60078021003a005c1b9837522f2239a07dc14f0bde0304498893903b615f4a3580fb03e206a207dc569046e170c42d88b701f620dc48041db9262053c49c81db046e086c34888371141086e2f78569126224e40a782370b86213c822832d21ba086a11bc4bd097622ca10dc14f043612e447d421b91ca17bc2b48931127212ec2e1885b101e0e6c10d9463075e0db40ec891c843717bc2b48931127212ec2e1885b101e213c2dc814f0b5a140ca318793135a363c7dc84510b4e0ebc1a6834b0b1d076e2f780c10826171c34881db03ca23920edc939126203042f78bab0826171c2b4814f03b612ec2e1884f10a620c4885821b21d623d43a48451207e1a9c248853920722f5a10dd2691201076e47d81db138d06a62be94b31c15053e2f780c1126224e428783cd029e086c28e81a90afa32fc45b8fe70ad212f42e1885b1212203c8ce80fb06ee24020d4c939126203042f7814f043614740d488a1097a20dc34841a9927224c406085ef029e086c28e877b02be0cb42b486cb082616b41e583c3079e2abc11b8a970e8622dc44f8c35097a11442d39101109e21444298831108e442c1cd8b77017a125424985390a6e0ffc200848d17ae429c8c6873f0e76069c0d480270bfa200a3bdc9310bde56340a7927512011476a2f9275290215a446e8c352202213c82290dd21b6240210dc0c10436053c060850f079a15f49358cbf1385053e2f780c11262053c10d857d24d63f9c4b58b7306a2337c47c43518b6e054c8bc83a12335086e49f81efa92a07ba0a7c5ef018224c449c821b12421b2c20983cb079e14740a7824f06a212f42578237115d0d461ba83210e4215a42d683c30b86213c429885b208a1fdc423910b101e4a149d8873f075217f434881470f422f3c9b182f905ea009c310835306a21e7c38585090b4a11542c746919172518c46e44f58aea439a0a7c51d0796003c1e68017012213d42ba844508921ba40a789568a3b0c8439085690796003c01083cd003a005ca4084f90a3a2024406884721ca1cfc7ee91010c761a444d1451d89f252042b4851d220224da28ec37506420ea41b687210796214c423910b0e7e18ec22380610f4222f4aba88dc843717bc060893112720f2c6db8fe728be086c27ac4ef101a43947ee8a87097a284a277c32106230dd41d6421b879636dc0078021003a005c4b489031152169425e85c110b6203c07d919d06ee239a0f7c3cb001e0f3400b8579043613d45ee41df80c2493a0ecc3cb079e4f2208bc3cb079e25949e4891281f706ac0a9917903c607641b980bd0f71034e1ba8a76818324c449c80c101f6034c0ef81ef1382267c2b38a0511aa139c427904521ba045c47e41ef81a6281449880c101f6034c18880fb1386518c0f7847f91f2012c4d343119272077c2b484bb0b8624e40ef884f10a6411442383111196237423f81430a76449c18e83210656231467d88ba88ff42eca3188b886230cb486e837108fe23c20efc99b138a26fc2b684b5140a23442e189c7109e411486e946311f5034e060894701f60304069934509fa24c40ef88c3229a24e4188874909de1a9c28e89990ef6518c478451d879619047de87870f36505c1e98853108e40fc28e89688f37003c010801d002e268c98c903f10a62594423851d8e420c8489344ef89de4d1427e88c3229a24e41e5800f0042007400b851d0c823ef47e287750ee23edc1bb83750f0e1e6c47a89a312ca4c644fc88550afe45dc4749597120d1e6ea0b928d1a4d1e1e3e489b88a3b13bc9a284fd1332265c98c885522ee565c4828f7b0eea1dc47b4837706ea23c44b089f911d215fa277d34509fa3dfa188d34509fa0f2c3c994571f7d034e18889bd127224c407d80c103be230c1889463137223dc1bb81a52812034c50943119262030407d81df12720c444cc847f0ef623c223fd46313410c4607d89310182077c0f785a508fe0c4425cd463138d11fe49880c101f6077c49c81ef096a230c2de885b101e0f2c1e784b90a0a11fc33d86a309de0ddc0d2940907562292277c88d11f512e606988fb06231904a3b867b2931034e02380d283df03ec060914d12624d9c4e194630b6a1d2447c851d03de51dc6d286a3119e1eac48d41ef935e24e400b88b1197614140638e6a83bf24e44e089c5137612ec98c884f208a2724a31831111fa22d486e9285117e23544b680bd03e251ac0838187038d064628292a681f703ec54b81e9270d03ee0c880c1138e06444e48191120224c40608191229a24e44d0900103be03ec45b41df9272007400b80ed11ba19040fa8e51018e22da0c8c933126203040c881f90f062ad424793888323518c33f801712720074076819081f743743eb87b7097201a406380fa8323003c00b80930b6245341e7850f0e921e0c2d1819f0322228445c88d1018e51c4737419187fa0f2c2b7819106ee) (q (ReplayFast.packedGroup 6 0x16fa553c13d22092a6e4e4872e86d706dc1ca836b25492a5e25793c5251a1702539c4bb18552996251809294c7024c9f345ad8b5a4ad2526c5a12841290e1568dfe940b0554038819a93ff135c90844298c8a10a2350c6a1284527e6394839f28b127ce3a4877e93e343bc346913e93931b1c04990d0938f321c6578c871916321c25b8c9e8f2f3bfc3cb49c582aa066a4e1d5250a0526fe2ce859f06c926f62b489a293734c3c27149af8952024a4d6c4570d8e49dc39749ab89d656024d4d18d0a763aba347c68f051a0ad24d3c721064e545a4d2cf67076e3a5a4d1d0cd09c526861d29000933f057c8f1499b84aa36d24ccc2111dba0acc48649978802104401b90728fe315ac679451d8a3a2a3c3f88c18932b386c7b249898aee0614622496f96d22d842608b628e5b1bf4396496b9c6a4e5c3b549698a86151431c49659bee36540b38e1c871b3d9c1c68e2e92c33ca471382a31ebd251e7ad8e2305463c9249fc78d03ee3a9249cc6ad059d24de1e683cf0942024a49acf4b1c3a0abc7a949338e9a1d9a495c0a903851ae63a587150ec91ab635c80930d5924866b38d3b054635722fac5f50e4a248401142e185c20c6a490c2e10e0d246e01b8e34922715dc37149098ad216f2371c6750dc6439a483d38b0cb924168f58298920706c41b349018c221962361c6c30e4e1cba0efc1df235923ee0348ae691eb134c98e8fd481f3134c07c8fd491e3134c36d47518ea21bf43bf48dd9fc250640a048d58b424f2a468c36121160d9a467c59f2975233646689f3098e27c2466c4d309922e42454cbbb184222a41a48e8c9197055449a425d9ea2097477948b9909e27d20ced5490339205630188b9102a1a12462d23503c1230e34e8484917b1c6c29b92169177057c1cd92a48f570e643d548b98c0600bc1ed48b7893a140245ac60104c23f2a459c5db287522c63518812915f0c0c2ad43bd877a3802456ca2f1d991d4e3a8875321a24fa2454cc211d4d0d5e7d283571f25229e1078211059d0d5e1ab8f3a914b101c0bd47c3a0fe1f0c58448a1aac60c6a44fc0270f3d226e2898cdc91233f94049488d89ae474a43ec437245521ce15d827a90bb09dc2008b5890af14342a4853f19fa2a6c01c844a843b181c10e483f8a2214349bf483781fe54fa41ac59b0a1a144c01b814102fe070a114c26f0451207601d86b72b41204e01c8cfc900706147d54787883e1e1a153c59b03890a9640182a71c260a9470f42a7855e0a9c79148039c523cac1518f608fe30ca45b647e5899e134c67747df8a1a168a3ebc7d70996131c51847d7945a134c67647c98b2e1282141cd0d189508be11787f105050a1633482848f7319a404f8285a84a1fc414247b78e4a42123dace2d1c451eae0db92e487bb107c1ee479d8fbe08723cdc399154d1e1e0158812833b130c0ce477b8ae231723b6c6051d0d1d0e03b879c8e7b2eac5d6401b803a006a25cc161097116a61ce883e880702ac8c1437d8b520df21e4c3c908051a4e3f2887c8d231f9498945ef8b2a226a0cec5630339178e2b188568b8f15ac9bc458f800e49e229ec56b0d25006e00d92e689cf159c27345318ad6464a28eca6314c912e603d959889234dbc1d68585101a43949a8448d84de0e1a12dcefd04b63b52208c4111fe63c3c208c4111b86096c7a8441184b2095c6e644018822100477482591de510467698f0f04be3c52200c25520250f0e2578a428447089411185dd00120a621dececb08da3b12043c27504ee021c32b43ab8a9a168a1a8cea31d421b3474f434b890614141f284848663104c20843118bbe473a16bcfe90ab243e2150c6c71a0108de1d086c701d614f4680876d188d086e8ae8ee483b7011c9ba409383b64dd404941df8a8a43ba0edc09303b6077c04989c30b6251a20efc1df008e17ba0f7c5791311077e4728a4d0125076e2da9468835312bc2d385310a6e16f494690d2829f097c6d640fb8ace349c41882a08127024c49440c1828a031c25e82d70bc5024e2f781db0352053c07d80c10f1a012c0ef800f002e07bc0fd8c8d225e024c4ca88cd2ae622ba0efc93f03b706a407d80c1008e1e3475241a9835203043c28956835306a40a780fb018224e40ed81df0436233c4e192f322ae1c24aa5896a8437011c11b8ecf049e47220efc8d1138e4bcc8ab870917ea4a14966873c83b7086c0d4814f01f6030449c81db0c8608dc467804b03be2ecc4e187d525e6455c42387091fc625aa11bc1a5008e12ec543884f208a4a1411b8373238623148ab88dc846f45041de8909066225ba10dc1a9029e03ec060893926ce011c0ed84bb28e23b345438505109e47849e941dba91a271a0d4c0c12ab6123c0fd878f2711053e0608957079636dc24792f2822f1e340f38c9081f7239457980c181f617bc0608931022e24fc0a781f50096563446e89ff1199053e436804b186a19fcac688cc822f045c0a7926911c9053e0a7811703d2491c480414f81f624fa08bc0fb029e17bc0608931127206a408b804b03b6077e4588bab134d076ea3e88af13fe22da08bc0c7117e4114402837700960eac065811683530c4449880c10bde03ec1ba8321075a2024423910b03b606a42bc81e906a22a5ca3188dd275215c479f41db87960f3447c89010af219fc45c91a503be1e820d4d4631385) (ReplayFast.packedGroup 6 0x1d2c86282c30dde1c620ffd48d03fe0ccc19b8ed9063a0e9479d8c0b1e52328658a8ca118953ca6629935b1e523cf45ad8ef3140d3cf62b48f29163626e450d4adb95b6278a697c1a506f64c5c6974f3b83e60cdc0e186a3281a3cde64e91b89e2b549c0fb81851351325609d93491e292cb66588c9516593cae0a287cf8ad6019c3e78fd4992b012c64a4f29990230c2791cfd51de6214c29d93ce992f320464b4f158b0e4042673c4c919cd3bf679e8f949de715a432191ab09c521f601e887c9cdf1dac1c382b893ab27546d44b8f9cde2b7a129cdd304a63bea147c47d057106ee0dd8019051d2bbe5c78aee9db30a240b78ecc9dab2bd40238ba29d9b4c1435b803b05653b2e0a28cbc972332045c84cbd8b4e32f275cd50f0a6132f6264946e96bf2d7c5b68cbd189d3ade2b581450f9e4c7a759c09301be246a71ac66b0d91339e2698b4499b7567c2df493d927a1dfa657c6c715a12b765558add13722a7a48dc5e112352ab60748aac991b25d46ed8192955b10343a1442980d610a2218c65f062236342184a818d9a3dea4d4ca81020d23d66288c5313522dba468c06711e90a3e14788d0934f1434169487da0c232323d1c399195d1a56264869485af051c4d341dd85ae07745ed45618ac22ab21e6d55910f906ce1e681b28d531aa43d144ad99b612b23ebc0ef0fad2e762898e34804b00946734a9782c23aca1f7c71707dd02e613380b88d272e743494691973a1a422fac5a7152d17ce2f985f4932f093c4cb481588da2052073c0eb0126039a3acc75925b93ac676e955314d10fbe1f7852c913f502c3d08fdd113d29d60d58a74924f249c59c4e799cf23dcc28b8f889d5b067c98b4c85990a3a9c0494ea9873e45e2020c08300811a562d380b30d2903161cf80c49d4f1b1cabe4e8d8bb64e72743cf7f1eea11a47174c85873a1d4a49dc93b19093a0e61a8b1b0096314a2b6c56d22cd299e3638a67094139be530804b15951e8e3d18fd8970b2e1403e8ae4916f22dc1a84ccf999e33a2728c5dd27e938c62cd9092993f03dc7184c85990a31820eec2c503b90d061a08c9e935b02f44d64e3f897e065a1d4c32d215e0ea2457c305115d38f60fc81109bbb367c74d841f1d3d36d60ab920099ef03dc6f94ccf9672012c66749d593aa019c0358abe93ab28d403689d497c72f8c5c648b580520984210943d11691976209865c861336d46ee4307860e0c221eec3c3149100ae01583dc99831b1c0498211198112b667b8d031a1e12b468f4e35835a168a08fc11f05c92b3e5678cf09bbb3eb46ee841f1f4d33ae8dd87071fd5336e6758cda94e300dc8384a65835629c21e6c3cd079e2992716c0112681126e24d84029c37070c9ba955c9c27384c0e34dff853e37fa4f8c69f13e1384e0e281ab0405382e7758dc504c23d7a20ac559082938066258327151537ee3a493ca9bbf104c2834899809e22626edc037070d01be022806e9b7b49943b3491b8be60f3c4e4891a8faf13443eb4db59b6a3ea42108dda9b6b106420d8dde9a9315146a44cc185861d4a648c09d01e233020c6cc911c3d05e60c681790ab51ab610686ac9b4b16dc6de42eda432078205dc35f0e0a0bb205cc037289d012604e8048800302e400080ba83df03b46ce906e80df00940374099a83207bc04c4d9d80aa03b242cc7ef10b126be209850092370f344d743f588260fd2333c2bb0775012601280f1009102de14d891b1c7101260248667016d1ab630d86ac9b1f06146fd4d678052413445a4d5d886a418269dc6e124f50c26184855a99db33b43f2c4c90fc90f0e1e18a3c99df02746774d2788d2340697180ba99df03cc6774cf5853638d2676cced098e5422679c18b030a071a677c41908d217fc82a4cc18bf611b46604ced947a13345164ce7813a03c405a42ad855a38fa66fcead18a52eee5dd8b1899bb540c6134a5194a2296227fc41309fd114e046937b0caa114a5b2cb651f5d336e9f08cf50986341a5cfc4c314752ae60d5823694a32ae455f48fb91f629640358a5091f7019c47d43a986f20ea25c7cb8f173d2ece689804b1a652b6e0258a3a93db427c2d146af8d5e27b457a89e900ce2eca4f6c9ed14ad1abe56d86af2b2a01b45d94adb93da2ada344cb550d12339a562c1a52b0929765628a5d00962b6a5bfc29b054a29a4237874f0e99290e75c8a431d0506760ce892e944b113c96849ed96fe27b40368a2496ff01a40338b7e9803405c6004cc3851a0ada65bcbab178d32be2a6854b1fe1327e0ad92ca918b1c5cac148658b6e23121d4c147065a21941d44c919b8a03c472b4c8da5b20ae2643c50d2aaa532c2ad46538302194a638c3211379317635392628f531a347f592fb0f5131163908321205530ae11e893898431e2c3c18c5098030a441b34be5828e21925f1c06900d629b25eec69b1d6117be0c285ee97af24dc9fd4999841a26625e1c78d077d0f762ff83dc97830b049ca41df8f06077a45ac0291169006e008801a954f15dc55344318afa10c25b8c41316e1092e0b2824a8bdf061c2f74bbd998639325ddc32d14a92ece555837714c12eb633a8bc086d748641b54673a14619cc8a442a18e520a82413c5b30e56209a5d5c7811e6d2e761e683cf135d1d4e3a993a697070f842434b7382c208fc18b4491863e0de42484ab58ace)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae214fc29f00d604f42c9876728a2153c2f393a303a219343569262853f15dc28681570e5602642ad840f0bd617a409d9058846307347bb8f810d9e3e0a0e6c1cd0da61b447c341cd95023de209ec5770a1a055c413872b0c3e026434c86a3027a074476d83350482073418b87610462477c9c586ab04f6194c0448501115908c6127829b05de165469f8d5f1ab2027c11883450fd6071209ec6a3056604f40e6c6a30d3201ac0ab85770a1a14ac78c887d23be164ca288764827b02643af871d0aee14340ab882708061cac2f585e923be156c2d186ab081e02a48b0409982ae15dc09e8aa7232202644a4852b066a1c7c1f78743274607343b085cd053d1d0e38f813d0a561c54007800d0aee1d0c7f581cc8e8714342bb815712921c7c5669191154e209c9d184fd03fa14021f7c50d0aee055c006800f0132252409e83ef066a14ac38a871d0e3e1d0c8c88907113a36ca3a1d0a50bf23fac661471f827a0fbc8c8850d02ae15dc04c83350e3a241c295871512922274007800d27e240f43a18b590e3e4c147058db306021f3c6e38bfd1b811f3e3e78f4717fa3daa3e7c2611dda2ff47734743827a15dc982894900123ac238fc74911891c762ca93f08ddf0a8c73985171e49162e73f82ab1d41158e1578f8a813315dc04c451f8c22410214fc65f16be25bc7e44201853e37e46ff4099827a4652035c2010a3e026403581f714520ee43e78ca084030264035820125dd147e28f858b18a5147e04c806b2a3e523428f85628b1702640358785290d158e04c806b17f22a440fb9527145254543e7812516364bd461a456191c62394011451f813207dc0e181ad1dc6536ca478a93198913167008bf28863037c5314387898a33b45188b9f14910b9e55d911f05cd0d2e35193cb11aa0714932876b0e963b7c84b4337a5f609f42c79300845b011c4ee41d18aee1e644a483871e3107364a482b8813302640f3948d16360734a46809903f631320e6c95501330264a46871d16350266035953900d655ac04c81cd291a34ca04cc1cd291a320c37781cd291a0cdc65c8d2f250a026482288b91a2d0736035956b0dde52341a586ef0ad201ac8a281d117ea134c2e18853104a213c822948d066e316c0d283b90f9e0dcc63689b5238607346398a9f028614e42d9843116ea33e4a958c6718f219042b041d1a91a01ac8a283a503a232046988d150d4602640e19387038e1da49588d2d024a08b20e8c6ef291a07441a5cbb30d4602649ba81c3270e071c3b492b11a3a34acaa781250e1212ac1e88a010ac6147c26a883d032e34820e8c721029a536ca4685af00d645142698569150e26e44278853208a211c88587f506960dcc8f781d1033e162c05e81c1108204941fd877b290a2b744bf898116fa1d0c85f46ef8e3e01ac8a28a17291a293ca4681c900d652141dc87cf0dde15a450f8a231d7a28fa3e7c6a303864e1c0e387692562347415c82b5140210dc21a887312e91c7e3c7871e8863093c3218d4508623a7a262c7e50fae340c2628d0e8f9740e44974797992a431238fc06b07811a4634881c48e3b01ac63d46918d364ac233ec5af158a510a1c0c07b070106ee0dd8647a02e06e4011836505c6300227ac0771389113627a8557081a113227ac8390952167c17643b389d62e0a1a5c06b07710cde0359484836b1d540dc836680d705bc03581f7036a0efc78a8383067d06d60359527036a1d8464e41b58f0a1e3c03581f7066e28a40da833397662d420dac06b2a4e07dca6d8ee3038616540d68785237206d43c783b3066e049449f8a29063a0e9419f8a910ad60ccc9f98035022212ac19285bd10a6442c2988b1a8667070c0d6859514520c740a0834b2ac24f9c449810700c213d41998b9106e22e3227acd1716ae169c75b434b802e0f2c04984f501be363c08343338cf6070c0d68595024a28a4ab093e71126043434884ab0d4e0ccc59f8b5516921e5c8f343338a621c743e5864328f106d60fb8333152606240bb919b198901ae0b7806b036a0d2c19f443f9e920d3c797434b90c201aa0ffc6fd0ab501ae0b781ff00d610fc1a59575163510fe3c681fb1fc251b44a5434b80d655d4626806b06961e3434c876b28da37845ee957503fe0c740238a4f0e3e3b52192c5a706490d2e0ff833e80d705bc03540998d4634740e181c70a4a46e2035c1ff069601ac32381fb280e44b46b1878f0af210fc04c956d15e219f447d8df08cfb27644f389e114263f0c4ef464780d652345a8948d069601ac4f481ff15c20c741d28b570c8e32045a246479e462982035c34b291a07fc35f867d03f6501c8968d630f1e15e421f809900d62f8c6d4406baada27543e7806b00ce341468a8b711a5901ae5638ad5157a01ac3238dea8f9f190c6d389b114d62b0233ec1ff291a1afc76c834b14962ecc1a5831d074a19f44668ba3063a0e9433e8a8710a62e54536910b0b4e23d233ec67d0e3f2b7c7658d168cfb19f438ecc811a2919f62b481a509a6190c77984e30a761c7c38e884f10aa1f3c822917711b6235c56592db2b2e19f44784a4b863a0e945968b5d149632d47958aa89497325c779853b0f9e2aaa1a5c33703f60d2a377cadb14950d2e3518337076e4f2c5698e6f0b3a0d2a19bc6a303863cdc0e341ff83e607fc3c686991bc22f0ca39876b056a) (ReplayFast.packedGroup 6 0x2f42558431109e41140e5847f029a257a23fc8bf1fae256a218ca87263226ea15bc093001e008400e801711fa23bc47b88eb1fba216c40784ef1022239a14ed48d05e2518c44880d1053a17dc4c5897911f20adc3ec429d853a523406880170042224400e800f289a518c3a480930b66143c1e785a3079610c447788f711d61f8c1b681bd297e113e3b0820688630a743c0948d01a2005c0108891003a003ca26874908621f8c04985b30a1e0f3c2d18891079606f40238207137625f43b0836d297d10c6068801700420074007944d1326263c4b888ab0ad2011c4dc84d31dea257c8d48ee4853b024c448800f0042007400b829d15a60344a26838c853b17dc75982f128c60cbc448948d001e008400e85e1002e113c218957501a25134831829c889f024c4dd897d11fa264c0698ea712d910c61789463065e2244a468093001e008400e80170862228c47788eb19ce07ac42d880f09de3a9c473443185e2518c1978569064a1d2404985b30a1e0f3c2d1819f0bee1b1c48d8937240a02f425583731aea16f2197c47f13810bc62478a44856f02f448d42b58832379a152c2c5040d086ea7180d0840f0a9415a80d083d70c942e0416d856e085406840d78862041a068c1eb01ae086c10380d114f6272c996816d14a6352c53c40d1843627dc068821b040e07ac4fb8bb70d66352a103c21b13ee2ee40f58207065e2ec47ee884f208a0bc40f58ba7250a2e948ab86ac85e3035c06882f114f5034622780d112a6237a227c91d28c62382068caf701a229d21c8c3d12072146a197cdb70796243411542f19fee294a115c1f127e61eba10dc0d70436254c537421b976e2bdc10d81db03d5086e57b821b174e2ee45db81eb0ad224445d2890d13720dec53b8bb517562ec210dc207174e2ee410d9157175214ac5db421b977249d45da420794de035e5dc80d722ae081c06b81b122da086c077816503d616e410181c284372edc10380d703d6086c4fb8d4b072208ac582421b9772455c06b420781ae081c9858ba8840f2ee410d8ba7040e0cbc06b82f1089e216c407870d0759113e06b81eb0ad63f742e18fd513ea2ec425e8749089e2c045ec8bd30356269a227caaf11be2eaa197d58d176d0bc604982a111c1086e06b8bb9043608ae57b90eb13ed086e1d281eb0d5a27da103c20706ee2e9a103c37301ae081c4cf8af6840f0dcc1038af713ee2ee406b8aaf06e6035c0af8b770e522f0410d8bb50e520dcc0f5815f16ee02f40d585b70ad6138c269884f10b620c440783af0692356c3a489f30b461a9c227849f092a2eba10dc21b01ad081e1038afa84370c74194930913f1081e06b8bcb21d627ec10388532216211c0b283a503d616e4394822b178e134c3a48e13179227cc092882f0d4e1c2410d422b955e2f2a103c917122a2f2c0f58fdd1faa32dc5d840d78e3a2ea45d282070456035c1bc837515f5035e38e8bb901ae2e941038ba9063e07ac2b582f111be23844ed933b13462c02178c31f028e07ac2b586f48457035c0f585b90e3a0594103820326e9081e5d28bb90e3a2ea40f5856b02ca06ac11b83a10126081c5ed958f052a08ac3cd8b7702ba19440e28bb1024a3c747ee422b8742563c0d587590d862f6c3d58755046e024c2ac854b0e4644fc5bb853327860af4115860d067a2172105c33d04f5081e5dc871d17522e9406b831f03d646bc5d38375176e27dc4de8bb481af035c5d2416d83ca0772093c20704160bc206bc1eb0e3a2ea406b856b1fba214c8858bcf024a29d457b81eb0ad62ea47ee885322162f3c093831f028e4754013884f208a0cbc0698fd7244a0dbc0d180430e7a1fea06bc71d17520c7c0a38bb903d615ac5d886f30e3e06ac0f281c1024a05b488588530b7e169ca31891901ad1c7e57b871f17611cf6485890f0f291c7e0f5871d17520c7c1bc853d024a352c3798bd52a26213c82292df1fad1bce5dc871d175207ac2b5871f179e04949fc81c5038e067c0d5873d008e3f5c822884f0de62f442738be08e7b4fe438e8ba9063e2ee40f58afd0de62c0c1b88b008e3f07ac3e2910b208a214c2df85850de63f5c51481eb11be2c0439e84e715f91c765dc8ba5176e1c7419381650f0a14d475a471d874a07dc0f393350e3a4bfc0fb8a0312ce07aa38ec1eb008e276c57c93d115fa15d448f8e1525ee2bfa359d32d17711ab66a58bb68bd31b144ff45cda6ba0712295cded257512d60fa94ae83bb0e640ee43ef900a203441890e5283d0d6e1fe84b50ace051440090de80bb0174183429184220a4218bc7412562071214fcad91f1904f639585e70bca055c2bb850d027a244c14f824706320c5c1f7938b10ba3b741ad890487df1cac0ab850d0aee091c18c88270b6216d46aa944716b2217413a864d0c9e02244fe85051b220e0c3c9429f848e0cd409e89130aee0a7c1f7852b0b9a50bca158185087a14a22e6c13d12260cd42e6829e8a57244c29585cda88e2d62295d42f2856262434b865e87df16543598b5917be50ba14fc335027a244c39585eb0bd202640ab85770a1a4e2c2ad840f053e29a45ac8db3030a416214fc099027a0cd4286857702ae4e2c395855b081e52b43b089130bd617a482c81851b6638e45ac413d8e56179c2ed81570aee143409e829f1ff214ac3b495630b26429418b83352ace)) (q (ReplayFast.packedGroup 6 0x1adc068446f853611ba44ec29b272d224e9e680d091230a6c4bb48899fbe034243dc29b2ac921ce14d93ac8be30a6c2f846498c920342431d35f01a117862f080d090c30a6ca6c485d853650fa42cc92d01a12106a1380d0907b0a6c865483385362f02400c29b27351fee9d180d08feb0a6c7e747f38536413a3f3c29b20951f9680280d0886310c4068468d8d1a034210fc21f01a11f6614d906285630ac4068428d851a0342145c28b01a10a4e14980d0844b0a6c11242278536089a34dc69b01a10a6614d829885730ae4068469f8d3e0342110c22101a10ace15980d08e631cc406846a38d4603423dec15f23bd1b769be80d08b9b17dc87b44b390f60342245cc7501a10fb64f98792875f0e3c359838f2a6d095e1b683ae848b39cc1518df682f3088c03580d102f229a476e86711c362bcc0fd87d682f301ac06882231dba29a4338817907061f641548d5113325114122860b0dba095c3de8cf10c5a143a12bc06b01a21f6415482231aa23b745348179048a182c4cc81b10966091c76986dd0d260a543a78e3904ae1e34169909a848b01ac06882231c72088c03580d10fb20aa473f822300d60344534875d0fb20aa46a88edd288a33c470c81790ce20edc1f6840104c609146d687cf036217320bcc06b01a21f6415482231aa229a476e94450fca38643e5878d0ec21d744ca8cf106fe1f9c77483b908021cd413182bd057e41ec6d68e532862014431a88b302f2122c5678091130a26fa245cef7020a222477886d10916348a3f3c06b01a21f6415482230f960edc73f47e580d603441118a690fca50e471c47e580d603443ec82a9044635445348edd288a3b4c3e5878d0eba1b7484d865f19e2307414a837f05aa095e03580d114d23b743388e1b15e607dc1f6941d04ae36b23ecc2231dd601ac06887d914d20bc44d28f4b04be094470c94391e211f6603580d1044638e4111806b01a229a476e86710f1e386c57987d796d22db40238ae08f9f01ac0fb8e1a8f9701ac06882231c711f1603581fb1c35088e035906b04451ede316890082cf1ebc4b282a302cd1ed6aa9893282cf3c840b38e728f5f36541518db8844701ac86587af0446081a3d7c06b21963fe23d4c7a9297d1bbe79686ef297d1ea673c82af0f691bbe37787b48f431f9c42c422b8cee0ffa007c00f04551e5e0078796866f003c19b436b801e0daa3cdc00f19110a4600782908c8f003c32341bb801e06ea072c00f01c91136007844c8f2b003c9e14341801e0d023bec00f19d51d4e0078da485db003c1764743801e23123a0c00f0f511a8600786a08e7b003c4f8471f801e22ea38ec00f25491c3600787528e17003c3db4475801e11d237ac00f23611bce0078ab08d77003c90c4417801e105a359c00f10651ab60078d188a4f003c2934699801e4f9233ac00f11251946007933a8c93003cab045f9801e47a22fbc00f29e1178600794de82b7003c0ad45bf801e49522dec00f22b506e600781b88b17003c3be452b801e4bea28dc00f0d75143e00791ba89df003c85f44b3801e430a24fc00f227d125e00790fc892b003c82c448f801e404223fc00f202d115600790188863003c7f543ff801e17e2011c00f00450fee0e395650cea34721eed00b0f950f5e0078a36836b003c0da43cf9f023d7c1578e2687972d340258d2885e301ac178428985120342156c89b13d90aae1558f031c1e0abc78642ab85560ab47d842ab85560aa472543c38b16290a197c2bd020d0bde19782f7078612cc25e8d0e87870f74197ca41065e12ec25f8a3a865f290451c82f989a6341a17bcd1f0786132468442dd8d32034215bc201124908ce3aa8b88842b235406842018e9e2e22060cc51042a2c5c0608c490cfe0804546421581820a746244201840203046248397073a301c5fa8a450e12552c627420198a2003c0608c491286308452294e9240a467c9b641dba0060342060cc5104022a341eb8c17189e030458b81db2b1a301a060c215142e0f5c60b8201151a313c196856b0b5606ac11b8c3b097a170c42788530fee211c88580c117ea051c3bd8fe30f421c849e891a505ba04943848063184a17f482b8c430a1221041ff864910c61f9c3f9823305ee0be41ba8e8e818306ac11b8c3b0742085450b82010e92030210acc4f07ae352c7fb8b1681830f5c39489f30d4e313c2da8c17151a15ac4a28941018212f458b85c302be213c4298b771062211c05e915f18de125c24a88bd049e30941fd83ff08aa53ac39d907d0e16310a100c3d7182e254c58b8c5103b6301c1bb8749189e352c50b8201136a2fd44088c3a8403254c58b81db180e06941bd9285262e4114621884f13ea21ac10041db83b6313a100cc25194e30c20ecc00f04224cfa049d0cb040d00863f595630e0a1da200ec00f0386071c09c9010802f051c193889e801f178400782b700d6418c00b802111220074a2680d1042a07641e585e1001e0adc0359063002e0084448801d289a034404985b3079e0cbc3b0875d0a5a1f7c0de8200865f003c15b806b0bc2418c178ce3901a10ade49888911252253c15b958d11ca518c4ab42b783b20f2c6db88c083b307644ab429d835607a40e141d98bee3acc3a480930b66143c1e785a3033e518c44882f1291a0a7415b81d9065d0ade15b80930bee1b1c48d8937207e) (q (ReplayFast.packedGroup 6 0x13662588c2e898b092431c414f84c6053a08dc513023641d225ec1c7270e20043b444b7881a03a425144b3896612dc2668c388967308c25d8c1e88eb3b1474487871d910efe01d81c68773150c2a3805e8717071c0e18383806a123a1bfc2f7153109d630b803b044d03f66e782af1b2901f607e838300f9045e33888a280fb0dfc03e80fd00d60e3407e806b022e21ec13a83b5038d09d608b80fd00d60dfc13a883c86ff01f43ac4117822e01f407e806b02da024c13ac16f22c9045e03e80fd00d6045c1da8eaa822f03f403e838d00d501f607e827502de01f403581171182503219fc3b7128909d607e807d03e6451208bc07d01fa01ac0f9894480fb03f403e80ef067e05bc08b82b90ce2459415d88a304ea09dc32a8e2c822f03f4035811704af248c43d8009260a231208bc11700fa03f419f816f06fe0e2c12b806b126a0ee419184c487732c1c4828a5486ff01ac1dc82c106fe2ef401b892b10c10cfe07e82230f1a01f40778117071601ac4a282b90d0e23140528bef125a0efc19f87d70cce10021fecf670ac638ba08bc11701f90f060498758870b1d3c1c293bc877f1ba415c438b81fa0e2c3c687ca871703f40b7933684af03f43c4838b0a6a0eea07ec2571332194460d407d87820efc12b80fd183201f45148b0a81fb0f041df825703f207940f88c15161603f460c43ef895e47621e0c93f077f095c1d9c6bf14150e0e3c88ff503f60f041df83830a69095e4d18985143626146298257135226144cc8047076630d44fa885b101e4dd40e181c72b4a302c0d789b5233a563461f8b6f15222ab427743b39352095c023869704ae26a44c286b126ea30fcad289b484af095c4cf43a786462c6a1d2c3a71ed10c4e01081c484af095c4a9898519bd095e26c8b8109b206ac8f280bd0736057c4a985b7074a268c4d485b9130a26644c78c53152230fc25e83ef0b86213c4298831108e442c23a8c0b04ae0ecc61a85f506261a9c29c8537197a429c39f8b6f00c218ec4948239043e0b3c38f840311422e721d9c9a9097a261434d83b307fa30a223ac9a909b206ac8f280e1017a261423a8695101a30d223ac39b133212cc144847511ed203634b8b7f260913664c28bf9130a26a426c8c530fda2c6a26cc4d9130a26a44a981ab131e314c54893d118523ffc61f84bd0b86214c88592fd179d005e0a383ad188a2014404880d0fee211c88590e505ea1cfc2fe801689b326144d18a1a876726a426c869b12b613ac348895f0766208c103812500760f443cc94fb243a26ac0a58c5916260b141618b7691ef0a2447b48a18e962664110850f1c261cac45049a9930a31344c29347053a3a0a4d3c40327ee05b24d2c1c7118225124d1ca29130a268c62693471d05268e4c28a2916360e946a58c52933f261458d432986523f6a4c9c29d1899252e026894a931f15ac2b48a8e93170c7c86649898ce21a924c2c9990ca126062d38ca892fb35b41d645bf8bba16fa214c4d108511cde39b875892f303649f5497783ea00724b8c9990a1d25be019916a8457084411548a3914601aa3accedd05650d961c7958f08fe0d943ac82df07fd25b624781c29273084c37f83fe91b7123c2d1477d8d3e1df23abc06b11b51d0e3a48742857329a415c44758eae08e44b6893908ea08840b6496d8bce176c615496b807633d42434967840e21ec76e495f8d36121a426c1f91099256e34d82b892af111c221805326b91fce3f9883d090d255670e8e5501e63d3a4a8c04d03b1253e10f82b8925b24046e5892d1b3124a65e6833d04f924064808928929748ec0e249459bfa3a5c1548e7e85c3029410881d902b60b824a1c64d24c5250646282b0926f1a8c243422b8c4e08aa499cf510d9a3d5204bc413012d24c624b877e925f0cec19e818504f11ef62db87bc925b03cc6ca490181ea2402494ccf71cb92496206848e923b41347e5491b892e168a48cc25d04c23ba20cac5410aa6065248bc10304052456394831a9227522c283491189960302397c49f0e5d133e48884d3099e2cea488c9df099a2792487c23905a10f2e1e58c2c921b022406b48339dae1212212c1ab0b6e1f9c2d1854d0a9620cc5bb43fd90a62094427883100d235841fe8a250849242e2b58950920f048c0114905864e2c6210bc74f120500a60148216920339740788e248f4f19dc14c406f8f4e01ba0dbc1b7072a4ef236dc6db1dfe170a2f2c40f152d16fe2f284590b7d23f616182ec91f718e41ff40ad851602b247cc3d10a3342dc28c47b58d4622321ebca0507ad0a6e14d87b481270a6c04943fb85360fea3cdc29b1d6103463cd80d085230a4406846e385361b8a1a5c34b01a121f643e80d09047208c06846478c8e03420ddc1bb01a11a4634880d091ef3b34068428f851e034247ac9a901a101ae03580d08efb1df406848f185362b3a477c29b283523ae14d8e1a91cf37ec06848e585364262229c29b08a5238e14d891291c30a6c69d48df85362eb246dca4d01a11d063a080d08d431a84068473d8e7a034246bd3cb01a1235614d896a8d1f1a3c06848b3853622ca458c8b101a1233614d8cf0918b0a6caa9447588ea0342460c29b2b4122f614d905c91770a6c76048b9853649ea456cd2501a122ae6c080d091470a6c61b474d85361d3226cc4d901a1227e7e980d08d6f) (ReplayFast.packedGroup 6 0x228615c86e71c71225e6d682a91b29225640087611c71223e4cc83fe84bf152c12f46d38da6110243ec50d2566461c0ca85770bf2156a12dc49f0ab5096612c825a90072464401425b9b62096c4cd8dae84b7098412d44af895e06a443b426d831609b41a1486d84da29c20c4c49f031121864308f84875700b448e41e18b6e06ac1d581e090671f9c419486383160cf2430cf8b0d9a3e323c7d247224211940ff478d912e30ca25ac6dd09691d362a292c28e2f11044478a148d0f0ae446f81f90d0d017615a805c8d0f0ad402e83bf0a5b4e140e342b583f60eba067c0cf1bca3ecc20f8fb6819f033c6f184211f69033e20d82b4819b033400180ce876f1c5438b83fe83ef08ec0fb43af80d61f8c035835f128a070c9ba81af12810d7e7508e97055e37f2174cba110da22020fbd43304f503263e5875900d603241af874d0e0a47aa064c0c900d60ae4430908681930ae4035886110c60ba43c780ab038607dc0f3806b0776511c0e2816f05a642449cc91d7028203b401a892d142a03244ee42e9857202ac035850d21ea1d64430887d0a5a439c08e813f0a8215142a381c3076e1d7446683af05d2177c2f387850f1a195c343844090fb01ac43080ab0a1a11eca23875d0b4512ce25984408d0f02ac03583bb288e3864169901b21221a1a431c2b910c607cc0e1486380d61d64430c5a10b2a166c1ae88cc907f40f40e1483d806e33d2411c28b0bed1f462b587d084bf152428888fa84b336c412f82588b1315ac2c448039bae48bc6d747b7858a23f2094c50d02511dde1d087508ca32974564804714b517ce05380590be511861cf84608c1b127c3bf450785ee3a72185c50505a6141a08fc30b023d11d63bf898d1fd909a613487b688c3057c48a444180fa03021e1c6f1046203021dec26f117909f60d784610fbd06266608776830b056c48a41778e9206144ba8343067605dc0c09245207e0e743b0816d057e24543f583c3043506160c48761040e06243b087490ca2061416082c5207e1d4419e813b0e324dfc306892e830b06243b0818504de0ae20c2c99903121d8432887810f06061419e874305720e744cc8801007640dc13e8914830b19444cc818502ee060409d8133027209e440094db29f624342778441155a520c953887d095a372c1de84748ca3174415c42cd85a2417c166450185820b144f9418993321d24922833d030206240bb85b526da04ec09981390ca2184c9ed87190e1a127c288837321de156c66086c712ce1a8ca6d84ef112a4fbc2808a2f2b351bce38b8715027a0ffa2e8c26512e916660ad831a896b218c9b2930487af235c351926483eb181c3048fc080bb07d41eb805d0386526c0d68cf3133204e406b405d83ea070c02e81f50b4206c40d781c708de1e6a02ec3d70af607d42e88b790cfe16c4a6d805d096a208c09c813302ee266401185010386166c8068a64896b21b40e186a31a3a071c8dc82b90a4a220202ecb7903ea017425a828f0d46347225ad1790cfe07fe2dc8e8280bb1bcc4cc84b522f207d4a6d857b0ba22de41df8823107a13bc280805d03ea0efc1eb867f20e64dd419a893a80bb2de42bd81f50ba20f5c09984b510060efc1148ba1089205dc8bc867f018216c40ff8ff90ed224ec2cc805d116e531a0ffc5b126fe20fc0ff483d90da1a8c4408d1c8de707d474c4441933204e4099880309de017ca418501140234721ebc99928320f5c3b081f50af625dc15c84f519190f5e4bb8823027215ec0fa80110de601841eb8c6309ea33545bc85d10882049425a80c1038626948dc86a3132e2db45b08b6729722d8a41acff90041208e0fa81c6901b0834108816c8a03004c20688950a011a5634a8e248ef33ff43bc866b093d1bd63b487650dea1e4a3e7c0e52646008a3e5c76105711e563c1936c84fb09f40ad47918bba0a623c4c0e517ad1e1e3a7874c8e5f29940e2429784220a5c397474194560a6a391c37915e9098e7fc88012609096612c82631b551c7e4938ce28d7f0d1487046679b8a387c7b08f5f1cae32447ad458f9dd245cc787453f9eb637147af87871e210eee69c8d650552354219fcf27069e3d1219bc9ef15ce031c5c542f1846e0e843a485b50ed219ec77286a713e6311c2a587230e4e03842d1879527ed0b6628685132a85088e16c850d0446187409442d984463b5c2868ba10b321cc2151cd391aca0abc6b9427d8516081a111c59b038a08342cc85110a1a152429f803b106a112416c86110fb21c643a0876882f3356c69c82a31ac905be055868b00d6511c3cd87590e7e06bc22d88eb03e60bc43ae94d2822f23343ae8e3881571c7c0b780ab281e0eec08b8009124502ae0358e3902de01ac38f867104461a94475860b0c261afc43994470e7e06f40f987cf04221d741da80ab05324ef408e817904fa163c19b923a82f301ac70c86b102f2199c5b640ab8012006405587df0281088e3c682f082df05bc111806b1c7201ac111833e8e7f546498281c50b36233238fc71f00d61d841c6471f80d6259c03581c70e3e01ac3ac88bb17421bbc61681c703ee284c059940d0c2e1f64544803712c91c7e1db838c8d7f01ac4ca8e190e6a38e41db86b19c3a3d2c1548ee88d0f1a1c34a86d11ec60aa477b46959eba0aa477846879c561b44712466784be381a2b1c16f0445)))) (q (q (ReplayFast.packedGroup 6 0x1ac585452f80d6295a1d1c06b0745133e0358ce8892f01ac60d449380d6317a248c06b19c10ea60358ce2841701ac027805b02aa082a19ec78b0ecd0cde3d7841f128d0c662fb849486173b5c15c42c99dae1d62150c969211108de2868223110108ce0d681b120a1022e0458016845f111c00b408f811e005a0f2ca450f2a1e0c309870c81f3401c74c40cb851a0eda031d2bd002f11040318017185208cc4b9406380c6254c0654063819601ac11780f91852018c36581ab228607a40f28c2305421d543d1830b046e307c25d833d1e9d0a86164914303d2308c0f281ab045e005c6148c8f154228842b484d31faa214c42387f905e1005e0658017053a308a07cc2c9064203e206ec7c5134d005e16480cb01ba08bc1ba8953002e31c42698abf039f262c90a40178592273451a831f0ad61c8400b40cb81962c3206ec0cb161a3fdc61440cb80c60b2406580dd143a073c61189a118c9073e03580630196037450e8d4b18c9037616480dd0fda309a06ecc29184619fc06581c901ba073c613806b0592308c0658c292002012c1d48a2d14420db43bc41cf839e308a06ecc2312762732065c1c918520b2406e822f029a0de41508c230cfe2afc065832114a22014a7990451c7e2a8491289ad183d0a86164822f06f231c4613422f80c62faa06ec2c90392018c0a2822f1846134c0c7849118aa018c07782c901ba0cb4632422f8592018c0e7822f191e31940d2831f26dd08be16480632b1a4d8462a41cf9852052e119822e81bb0cdc611406398520b249238c2300c60a8406e8165029628d459e84d3028a063c6478cdd066d063e1bb890a8297491c0318b0d05920374ac6814b0542491c61185690e9228842718811207e213c60f86a7031d052e06e82a10592491c61183930632011c906812518820c740a2858914190376150924700c603740a581ce8633491c18c433780d605942c4820312990a86613806b248e308c6a583188297018c3a482a1167a052c51a42a18e92018c61186cb0ad20a844ef84cf09c621548bb86cb11d240fc57890d485431d240318c230d96011c47488110cbe0cdc60f85050c8612ec76441cf80d6308c52c8749157e352c4e9814b818e14ba06ec06b00c6308c06e814b14b20a84035874900c6308c36589d30406124a0a5c063039e125c5868c23008e16d43a48a35133a160c67f850d0aee04eca5686f301321aac65f85bf124a052a2c1c7291846169443c852f9022307a24bc1cf184628343a486cb0927134c72788110a09073e035806318462c346a58c2681bb01ac0318c23039e037452c89d30543352c55f40dd81ba28340358c231a962c3206ec2c918460a847ee884f208a037445f885f191d0a8639485b519fe14342bb813b1b6e52b4150801b03de07c445142a182ae14344138999295a36dc30c84971021073e61184d3039e20ec42d84e326a214bc2c18493108a307a0e7c0ef00c61f6c0e782a090bf06c442f41cf82ae0b2403187290b6a308c3a481cf0632011c45f8c8f03620e4c1b39305057a260a18cc0631619073e0ab81c3038e067c2cd81af133213bc02c80571eae0c641b981cf16190a8603582c90406296445f9375154105b633d816c80c71b2c87582a10a0a23441cf8f690d9643ac150850511a2031439485011e4e3d741a480629277213452848d1984628cc5c08c1e8ef31e0c47342c980d63032117c3970f061e5452286130ef1037659e80dd146903e618f8abe80c706ac1778c1f21d63aa40628505129602f43d286a710be0b1416489c7191628845508dcb139e234407c80630dae3c4c79382af045d244e0358d4a920f3d746e2841b1eb5235620f8e3a912b00dc15c44c5881e13123e2c28b0eb10bb60d582ec8f0b123c4834667857e05b21f6c2bf04f50386070828b20110cae0358bf509a62d6c5fb832b0c862a1c2b489bd1de61b6c429885506e61c6c33d884722ee49b4acb87090d4e0fb43b545f983f2035a2f4c06b17d10ed620585e8867301ac19c43af855e0ae427c90611ece1bb41af8323820a040c33342ab82aa41b214dcc4d2b4a0c8c9ba41fb835607120f9c1f30f9638e20f9c06b0c3620044cc81f303f61b8c2a0854505361d843c98715153620ca14dc73f07f907ee40081f3113a00240fd9305053507ee76b81f30c361d8424288330e3201ac37f8793072e26fa0f9c44f071905d60ba81c482df2664008800927321252064c4fd0b3e244c25440ab82ea04e4a6d85f880d707cc03580c9076a0ebc0fd816f03624ef2035c2ab015601ac0f9868b0f8a1d62035c16f00d60ad60d881c5112a441a155c06b055607ce15a81f28ef31d543bc45638a0624ea0f9c16f00d606c4131806b03cf21ec0e2416f82de079c49f8f6683cf01ac0f38563075e07cc545893f11aa002401d8784927f079ca01478591aa0a6c01b816683cf079c035838d03ce01ac14d800911aa38e20b7c16f0571079e1d781e70f0a0e9a49dc2f7125124ae7b086810a7d24a67bc8f5d055e3892493c769100207121dac3b5075d247622d955e91fb272447e49199d862e1a486d47f0f2524163c185d291fb127c4f944758aee38320c2c39d0309048e011848f08ea048a47dc39905d923de37293c691bf184446bc07d0cb11b46368844091830d1482848b788262802451ca01038d223644692b12035) (ReplayFast.packedGroup 6 0x37141c28f5e86bb198c2fd884b0fd2212434142a182161bc430a88570dbe029446280df0f0e1d8420182a121724c12150c10b0de20294462867113321d3415083ff0e0e114c112835d079b511c2d143c79b8a3d7407b8e1e84eb3fbc44082b884b3371c71080f11cb107be1608758830f4fb40a9404f838e013c1df81c30b4225d48398768820f266402980d701ca140c283404f933207bc3ac81c304ea4dd43fd82b90ce21a7c02780530192071c2bc832f22863a6448c875504a5032624f850080a7041c2a5404f838609d415c869f0eb219c44dd87fb0b3616540f78999038e00d4247804d009e014c12c849f1132061c296907d08ea04344db80c884b3070c13a87fb03de1d5475241ef838609d42df82b903de1a7c0e181c7006a0ae40d6805d0a5a23742b990490d461f2c1e690e683df070c13a81b10b7e1d640d7805d053a071c0f7832f0af20f1c088949509f60d0c32f8c4104b2263a1e3c75902a62ef474c80ed058a01f493e81df078e24622bcc8f50582152a197c32f057a152e5de815283df16fc15c805d000e07bc30986150a9507be4cc81c304ea06b400385f90b7e166c0d885a1053a06bc02e81530eb216c45de82c11d3203a416282b90ce2266400a81ef0efe15e43578d9e802b0054324939e8b7f071c1df897520e20efc02e861d0a9751fc2964275836206bc0e3879b077e09d41138791040d0956310825527b914ce3aa83b38e921da21d5c6e70c1626221cccf5d0d9e3d8a1c2c41f1eb50cd63668f5e8613111c184801685e313e400b42519e3e39247368f9f1f7e3c2c04e860904a20eaa174d04905d106763fe896e82a7054c9ba819d143108b6a2381ee84031d3c2379304833b054c100819d133e286a0cec22d03c627342b8819d002e0ecc1968a150882139c1b88641099a47d44298a1326d614dc42388250846145c8f8426d934a441a0ceca1b139a0ecc0ce8a1504da0cb40a983990b6e08040d88441140e0e14390891f08ae284c38b85a510ee1c24178426da2da054a0cec15315721e8c299415384da27342df8da10a96054c4d48a1914120ecc11689dd142a110450794af1bda260450989ab13d62144429833519f2402c412819d002d16fe2a5826d139a26a450c8a09024a04ec50985bf0766254c4ee8a150882283c9568ded002e26ac9a689ea8b7f09b44e689a90b7e28622a5c26d139a26a450c854b0b7f078c116454b943609b44e6815304b7266400e87490b6a52bc2a581c30d461cc42cd859f1a3a071c24193db14020f8c215843304b5152e00880070a7e1d6467a889d0ed114fe46283bd85324f6c3b4415382a609b44e68999199205d20a9c26d139a054c4d4822d143105d60aa848f02ea070a136c3bd1352286c4738781136209b429f8ab905ed14fe50d89b11352239c3c0826d0a7e2ae4281453f8a7e28640b283b3065a152c29a8f988a9714fc4d88a1902ca286c1d9832d141214d4799834907423e7229fc53f04da26c40d58a1b1352239c3c08a090e920e7c0af80c524c2219416288f704460e1c212453f943616d43a489b1035628241de83a11352239c3c0826d15720bdc28184250b46037428182f71c1110966ad8d890692360a1dec26d136206ac50d87490b6a2ae41d0840303c2168c2a5850084db09b44dd8a1b0e9209b439889b1035607144cc85b50076186c094891d0b7e127c1de87b7074227ca1dec26d0d46081a136ca19076628241b6832d1e96059450d83b3137e28241b6846513621d2429a8343073e10943ac826d077a3b5c132853e937f450c4d8ca1902ca26a450d83b3065a15c45048749040626fcac589e313620db474b49b183861a8c39881c71a3a4ac438481250a4a12ac4d849bf943226a450d88e70f020ecc5048adb137e27945a98a3c937f283c4d48a1915b60ecc50484c7031e27724d4c9a91435239e50c816507660cb450d87490eca1c249b68a09133226fc1b68a150882239c39e8a0f0d4e169c26384af031e284455c89dc937f3e6c29a90a104063aea4ddc6a3057126c69058a12935b101400b49ab8fda281a116c22d142926a64cc899e934701f44d149a580fa1d52321c6430881268e3aa8f66933f267c0f249a18af2005a4cfc3730766110402e89cd14320cb42b887398f2a19ec52287090f0640ac1d6871b1012202c877884722ee1a9c39c86d70c8212ac5e28016933b0b143ac41918a1a165c2cd8223254e070c2e581030321266e2bc8442921b09cc19c46f1854a1bc2035c06b121909b6035826c90c701ac431499780d645524cac06b170d1cbe035872e859b01ac166417780d605da37ac06b0de926460358cd08e3f01ac38f451d80d61472497c06b125d245e0358916931f01ac5c2491980d62462354c06b0d5126360358cce931701ac532498380d6384a344c06b0d111abe03586ae92ef01ac82f438980d60e224b9c06b28a1092e035824a867701ac19d48ed80d623b24b3c06b1321080e0358202919301ac464496580d631824aec06b12b9257e0358cc6929b01ac607494b80d6332a49fc06b19ad24ee0358c10924b01ac66c48d180d62cca451c06b19a5217e0358ab2907701ac572482780d62a523fcc06b156d1f6e0358bfa868701ac1a1479380d6304a3c5c06b18311d5603587928e1b01ac59b46f380d62cd2355c06b163919fe0358b388b07)) (q (ReplayFast.packedGroup 6 0x3d6a224c093055e106c07e42af9c460abc7b943df89ba005a07cc0f91ed90e16146875886db27cc3aa829e8647102425c94c70a690b465778ae9008e2e4a154c2a91ddd0b3622084c714e509d62be801684bb2a0c6d4414f9006053c12e8dcc84d318ac31384a6830b06c41b440cf819e08ba024c5a52445007e7aa8e1d1b863c3c0248e54800300040378323109a007c27987991fde25d4299416786ea0dec41d406f803e11f427984ed04d201bc0d781b11282059c22e8017070a06143518947083e25820c2c7af0d45059e03781b1035e2504224801f02060c8c42684f3059901be000806f0389000600f84f3109a00040f98269012611240f8832309da005c76b82d108f233d443d8e05038a166c2ca81b10a961ebc4a386ef083e2584137801b82ce217c1b68aa48003007c224810303e20c8c42684f309da005c134820d1452088410f8001038a006c9828495033e06b43aa823b07721a3c0c2849b056209d487b871511fa0dcc1ef80c0893733344bc43df87be2c545838a5509ce214c423895916310f7e1ef8a8b23861f544238bf312b2312a0c2c18520a21a8c8dc43df89ce244c427904523862a3a000c6a3003e112408181f1064613cc26d84ed04d2213407788930eaa081c145868f05b2087c110820d08ca127c0108001004617dc08c85b50afe14cc6c9858102ee09ea000c24f23ae08ec28a85a90a6614d43549033140209ec313849b1c3a00043d8905307be3d3224dcf1b1f4639946ec80491c651126134820d03860efc0d680d686470c8c1a543c790c211021d7c20d077e25b21ccc0070bb6103c8388a97048614d413d4323909a007c27983fd03e621ec876406f8c2e559a00fc01f00de24da185cf6f083e3dda037c01f12d606fa00fc07d109a0c2c44292b1038a120c22c806f038609a40f8803f0c3a042c1038533140214940a082c505820c8c1c486fd0e9a007c6c643238efe1d52037c30b07fa3dfc134879902160c2c9488207057a093c426846501de12cc2098e2f1ba601bc78b430b8d4600fc67a406f80de0002134c20d006e09a434c9073041a09a434c88ce84d300dc10681c3038a04141348923090e120c3cc845b011a01cc2fb888084d3081c0e2887b0d45095e2e58754849b0c443aa956911f908963a48754831b112400b4093831a024c7b08dc5049a089400b825707fa09a497683af0dda235471b4269844a095c134818d012609341fe82d109fa0ae4103830b038e040ca8d8323257e410c7288263066b20e414c430b84d2024c1fe82b9100214ca168c1f30a6509a604986870319095e1128017049a241a112c0930572093412b83090c2209a432a8224859340dc3b442698126063412b810b040e3d8416283990181095e0c684f90182093404982b9040e3d8412b88bd066a0afc4954257849a024c15c825704de0994495425781263d84340818d09f23d9c276820709c2100c126825707da0cd212bc2a30572081c30887f50fb225cc0048aa3185a1ea49ed8506849b0c2c049c2570eb2024c1269455049a005c1348384849b095c04987590c2e063427688e10592014c0f8824d05a2243c13286a91e950936049818d09da095c3ac84f909ee3d9c16486170d4a19b445988e1044e001c168824d207e1d52164c25701260f1c0c642698126095c0c683c701261ba40c682c909ee3d9c12b875904d20b32164c09304ae063416483c782061f8a164c25701261ba43ac845d0a3e0b42049c2570eb23b5c04982570eb221ec0df4093878e095c3ac861713320b2404989070cda143c00b864b0d49024e1648093120e005a049c2570eb2024c24d82c9078e23940c6811104ae3d7408587590c2e05e4490899926f61a9433792bd0b463d9c0e9876111b600ec377940103f223641e5449b831a036408543c786120b261648257831a19c41e3807d04ae0c240858615014a1a94462847b1aca15e212bc2571ece126c6b2944708f2152e3ae88f0893701f47b3849b1db61d746b29447119a1d541cb8295260a06c49a586731121126e33885cb11d50f1e6e2860b0ce206341e380170936042c05282c5118a0a5c2a58f670eaa38f40c6454b878e005c0c686710936042c05288c501be152c45086550fe5152e1d584031b0e15e224dc60b0dd213b435243c78c1619c40c68413078e042c37486a508ca3d9c3ae849b0cc2195c12786270c5a1b0c2da88cd1a8234f46c280491aad126e33886e90c161a94278875488a711ec2bc43c7831a0f1c08880a5118a182c162829703f2268a1e3c18d0ce2040c475418d9ece054c1e3849b0a96114c23c847d08ca35940c685a103e616fc49087e31e5a1d7484881d3040606f40b28f5b026239d22dfc671014a15e414c45a1895653ba2bcd4670402511a2a5c153078e3d9c1af85cb031a081c052849b00fa07cc27dc7870ed1126e0a9818d0936081c052878705720f1c27d85dd0bda1d044938769097a074c2e5820311c61c6227dc153031a126c10380a50572098c14c449b82a635940c683c709f61d64a238671014a126c283d467053113ee6b281530c2e141c49084fb0d4a152c3b0906902a6387c0598e7d117606f45d086ef1859152e283838c89f713ec1e3450782a60f1c76d84fb8dd63d9a229c47d0dd21bac22944eb89d6005a23ad2d5002d114e2758b65002d0cd619a8f62870b) (q (ReplayFast.packedGroup 6 0x54c49680a5058a1e6c14b80930eaa01ba049c01b057203f423d81b90eb200040a9892d014a1e6c049869d0ce2511c1dd807d056a23ac14e85c91b3a08b46a48d9281fb006c3ac800102a624b4052879b01670eec2bc409380360ae434e8759288e0eec4cc84570126135c1da84810a1e114c466409388ae006c3ac944707760ae42a5806e8037006c0f380b30b6600ac3ae809308de1cfa049c01b0166115c2d9802b0eba2e74106800102a6024c4968481007e0392049c0b300561d7400d817905a6024c3d787610d1619ec07e807d0956135c26a82a1002e01ac4a380c107f6107c20e81bd0db61bbc69540b381fa00ac03e800102a602cc0e981fc83cf081c131883283a700ac0e9875d0eb6081c05284fa83a702cc00d802b00fa07cc0e981e683e712f43b485cb03e5074e0008cbb000e33d2059c01b016600ac00d81d303cf11bc0e241d38eba2212098cd9f1d3a03dc6fe40fd8e9201f400d802b0f0607cc3b4800101fa450c0f1887b130503f63a4807d003600ac3c181f30ed216d407e887b0e7d03f63a4807d003600ac3c181f30ed2079c00d800100561e0c12b83fb00fa07cc0b280930e921da4345846501660a844a38f2d037a04c412240b38b3e3b5c240401b805601f4000815301fa185c76d86a5117224840bc866f20d202cc3c1801b050224b495e80a30fc6074c10180ed0afa3b5ca09428181fa01f476d892102f2185c3529069005602cc3c18001117219bc4e180a3017a140c3b0820d02a63b5c0d681ab11761f3c01d86ef19420a04616425784061f8a059c0fd00fa3b6c01580b3055e172c3f140b38002054c07e807d1db624840bc86170d4a41a43f1802b0ec23b5c0de88bb0dde30b405989111c4903f603e80930002054c10380fd04ae0294162878705460c2c49480f71c5238ac3678263124e06ac16086891c410c2e015830b0b960d7a185c2a3055f269401542a3840e095c05287870ed20b1416085010ea215144008ed70a524dfa12bc02b00fa00040a9892d177a172c12b861b0a65095e000807d0056054c4968bbd0b96158c151859f13861b1c12b42a38002054c496807d00562ef42e585630b660a8c10382570e921b1c2ee85a284af00040a9892d00fa00ac0fec2571779035e03e853280df01f4000815303e6398c3b280a50f0d00ae1c6800102a6398c0528741056a231200dc3370b01000603e801b0782000403783bb288e045c000806f0056182c00d80d71c721964361875481af035c0fe83430a3a1ac2037c0010056182c338806f0d49006e015800101ae07e400d83bb288e1d6471c873f07561d740de82d321221a54157808d09650abe000801b0776511c01580d703f238e43ac83ab0eba1cfc0de90910ce22664305810b01921d5200dc0d703e20004015860b10ba09bc03780931dae3b6c3528921071a05e433790690ec215e40de88bb0dde006a154cd1b083210846dd42239e863d0420d8dbe8373111c00b8335088e005c0dc8dc908420c2a0dcc419083e372a015c00101ae00ac3ac8e190ce206e400b8e390446041437580930542080420f88968543185423e86a4844700040158759288e0eec1de8e390eba23340dc80171c321a5420c82010446042c15e80df08a60a842564223805638640dc80170d2a106410080010eb2511c1dd8e390eba23342298e8084033d6c1548e22837f00d415d805120ca047435941b980560eec0008759288e38e43ae88cd037213b414a84e1134e519a0dcc1b900561d640009447077638e43ae88cd052a111c08580df08a6269c2bc41b980561d640009447077638e43ae88cd052a266406b810501fe020403a81b90b4608040fc81bf0d3a141c4d341bf93321d64a2383bb119a0a5401181b90b4638e433881be84031a5caa889a6837f1a9423d81bf023a2efc3aa402b8002185c10085a104020004015838d055e13b427c8eda8057080401584f909b100ae000876101260ef410082230c2e035c15784ed09c23b6c352892112c21ebc7969069033e3b5c2d48947145206f4377802b102e220c61685fd0e261c4468687330a161be41e589b316950abe100844707a20aba1dec1f901ad0cde049801720c23b6c19b43359eee373420d8f708403000419a883d000201bc4b08edb0cf6533c1004335800201bc00b83350832107c1de83cf1b961ebc76d86eb1ba50f3e41e8000877b000441e8092866b000441e82af800201bc76b89471db608043758f7484030004338810b014a080414c400181ae0ef400b800105720f3c76b85bf055d00061de801701ae07e415c820704c60ff40008ed710ba112449481030dda13f42998e51257e410c19a43bd81ae07e415c820704c60ff42d483bd09f21d543a48927035e14fa1dec2b90b5217c442e8263040e042c0528787077917c606b81f903e217c410382b904c60ff43aa8749124e06bc3d387a50a6a1aa449a45f1857213e4378810b011a3b422eec2970fcd16fe20c841f1252041407e80928b5315d437140d79332251402781c3077e06b434c80d68b43023447745818c2e3b6c3528e5112c1147e23e8cfc86d705fc01a836b0405141e06f84e10809136676b8446897312e422082cd09b113764f9875489730b3461c449b818211762658c34880b17c44598873080a408425188b911ca1b1c2ce86150c26266c37a42af855e) (ReplayFast.packedGroup 6 0x45c2da907d00b61252091c5cb038d045e3aa84f9130502a6054827a819724cc7a940a98c6a0edc2a885590eb609f4054872d047e0c3c3c240a98aa209f431a855900021dc43b9823b0c8e048a008c20d0c3a00fc83080a3003600443a680a90ed2143c31a827b20e102a610680010d1a0b74324849f0eaa172c3548e9480232e8401f861d28020834830801b0002032c16e875d12e6045c215907d023200442e580a900a5004600d803f1742418430e940101961d7400082dd12e6004408bc0010aea0834844844b0efa102408e8023035e1f7c053810b925a02e608581528023000416e8ba1007e50041069061085641f408c80110153015405c802280232e84830842b20fa000415882dd007e0834051801b00a6045c00d8ba120c215d48ed94010146083400081bd0fbe1e649fb827b002202a418682410ef9045e672820329861aea065d401041a1da42c987490a1e101c83e8119080e41f42ba9089134a172c0298055022d02de24a81c70b960e02051c01b007e08dc5d090610c3a02dc05194010e2a07442ba820d01960664465855302a2008c103800120620a4c3ad89710a5609ec31983c6819702dc06581338b2a0712065c01b041a00fc11b8ba120c2074405b9401014604cc24682650196081c38a857513a2058c33b83590269058e00d820d007e08dc5d0906103a202dca0080a30266123413280cb07860f1c2e589a48197081c000936d019616d433b8771026b22941db40cb8196101c393863882672e84830820d0f2d045e10381d900a5028ea00871503a20834000868d0ebe10c42958407022e06542c381352566064c029802304ca028c91a8638822f500438a820d000210c420381d10d1a14ac3b082b10aea08340008d791e5e38bc04f811702ea429208bcd791ba6093c13d8f1702f60a143178f8c81fb16d4393855a817316f405380b2816f04ec5d040b38eca25cc3ef401b803600e47088079016605fc099899929b6008a059c01b0072384403c802b9332125200dc02b00360ae203dc2ff05f900ae740842f086e00e400088130d1a006c4cc807b0ec20edc059802b0d523d62015d241133215d4286800105ba19243de802b011a0d0428e84b91f3d00ae92089990a1a03f4101802a81671d8492080010d1a26641db85750a1a0d0c29a808d0f7a080c752407b80f602cc04683428167266400085350c920b7407e907d0f8a056a03dc07b0166054c22085750d523d3c26584d3185e21c461a40b38aea1aa403a800121ee266428682dd0bee3d643ae897320620aca054d0f71452058a03dc0010d3e15d487b89990a1a192403d808d06821474a4a80a901a23e7c3de82cd194102a64cc800100ea023428682dd0eba25cc2fb90310e6d01ee4cc80010c9215d428682dd01fa226483e815f02b6045c920875d20621d6200dcf0100720004106861d046e2e84830881b0a2a15d4217801b05ba0ac4054815301721adc436824f00f602cc07e86a90c9241f40af811710e249043b080b7093600047938f771e2639747be85fd0e6a17543e041178406162a07ec5b10b22164c2ca85b300de0dfa059c00105ba02cc2d885b305ee35fa059c15312aa0834059907d016f12542c585f703aa029c10188db0eba4902059c1530002255416e8575041a1564324848f092a17dc05388db08aa1d74317924109420bdc7cf40a98002006c15890610072023439b40938d8a0ffa037c5b70b62080a015c8990b15006e1039061174200e410680010f3201ec4118494800300ac10382b900360004049806f0ed21e1c71685a902dd01be049802b040e0ae413187e700de12f400d885d112a2034000875b1002186c4c18495044e0cf42e585c9070224a424184b7145d024e01582b9097a006c44a880d02fe546424a876900ee186c113406f87fa00ae00d80b7005601bc338829901521f9c00d875d107a0eec1e6402b80561d62037c01b107a1d3c03783bb288e1d6470c867101261a5403e80b301fa1a9430a8613040251fc20c80171056100ca3340fd8166024c34a87590ce201bc70c944707761d3c00d80010d3a1cfc4758579056a06c40df85c908f6080420c801712ae266c13b840706ca218a059c07d01261a543ac82950ce2511c3a789990036000407e8e39036e0e54059869d0eaa23f40ee82e306d61cfa059c001070e0bdc07584048127024c3758e3881271d6414a94471332006c00080b30126140c07e839501d60bb401a873e81fb1d6433894470036000439f88eb02fe080a049c74f0eb219c405986a50c26024c3b2406f8036182c42e83bb288e1d64338806f0dd21a9423c9467003621743ac94470776045a037c07d003621743ac86710c161a94a2380010e7e23ac0bf806f0f3648c421e8e2c80df006c42e87590ce223aca23873f037a00d40bf860b0d4a0eec4cc80010e9e0ad414a82d300de0b140b9878311f6080a037c01b10ba1d6414a8001052e01bc92f8837009a03b414e899680df006c42e8693121a1aa4358402b907a006e00d807d00020ae41dd94470eb219c403786a50c1618540dc802b16d6140c71c85450eaa1d7444588cc8057006c15c87590ce201f403786a50c1618540dc9447077600ac3ae85cb26ea2332037c01b05721d64a2383bb022e006c15c806f016711e405940938b962512037c01b05721a743ac807d0002))))) (q (q (q (ReplayFast.packedGroup 6 0x4e44cc81c3091e07c40c343798386017460281c7024a219c384810f0b362f9c5ff92ad04ea06dc65f836a834706dc2ad410f821e068c4cc83ab180a07c40078b0906f21fb46558ead03850f9e4c280c0866b31c422041a3821e3014177844112a61f0c6388c088343099427584868093219c024870907a20cd2087ca7f021e30120cfcc09008e2c22087c07d02e103d6404910b25fa05a2078c729073a1ab411c86ff0b31001618f8379075a2f946588379063e0eb44029045021e030c05e87f7024e20248858807105a38fc5f2936f034606842c68585033e0b6c0e482ef25fa464c4be856500ca03d40788005193202cc72083e70745001623984710c060f1400243e799461b1c1f1c9ad094d0f3e18f83e306f20f3c0fc903903f20f948c4939287cb15742b783e181ee173a1e7cc0502e30f3c0b8831f07c20f8c1bc87ed0a7a04940e2819f262e32aa1f1c3ab16110f8606083cf075605c418f83e107c62c9c18b825706e22cba1f1c56b282e214c597872123ea06fc70a43e1818205c42b5831f06f21fb429e8125038a067c7eb9045109e505c27381bf0a52099464c41718ad60dd418f814702e2018406083cf07c20eac1f184ab097602e406f8b1087c70dd40e743e186ea0c7c87f818f024a12ac05c80df038a167c19182cc87af037c05c43cf828e030418f8589024a16e40b283cf02a6071a1e7c0c1063e051c2c4812503f50f364d684a281df03bc75f409581de02521e5c0ef135d0f1e07784fe878303bc6ef42d381de0b4a048c0ef0121080e077850281db03bc076415381de080a088c11102a504260848152821b04340a9425784ae054a122c24502a50206040815285e30bc40a9408d811a054a03ac07502a5022e0458152877b13cc0a943bb89e2054a1dac4db02a50ece27281528207040c0a941018202054a082c10502a501fe03f815281bf037c0a941f183e2054a0fcc1f902a501ce039815281b303640a940db81b6054a038c07102a5035606a815281ff03fc0a943ab9452054a1cac13b10f9082e2d384ae82c30584105438d84221eda1c4c78d12990e1e21f8f66870300043be431785c60c5a024c55f00910dfe2d383ee869700041a541b5ab1e06d2068c00101a10dae000875686d3000439e4193842a064a1b2c001137507d630081f486b300041eb434180021ed219ec001126d0cde00087fa866b0004456432385c6120a187c00111610c360008888861700043f24303800210c217fc00109150bf600088aa842b000410a42f785c61d9a174c0010d190b8e00086a285bb000416e42e180021a7a04ac41301290b4e2098504856b104c2bf42b388260fc2157c41307ed0a8e20983f28543104c32f40178896005a14cc443002d0a5e222801685270fa400b428589be005a140c435002d09f621b801684cb0f8400b426387ca005a12bc4ed002d09162708016846310e400b40818102005a116c42f002d08a62168016844f10ac00b408d811a005a100c64f002d07f6325801683e70f9c00b41e787c6005a0eec3eb002d074e21e801683a310cc00b41c18876005a03ac075002d01e603c8016810b021400b41bf8aea005a0dbc409002d06662038016832b1c94170400f801e054a0c9c0010d4636f47fd81c514021daa0bcc40b104105d618f83790c4a14f20b7c0010db9058e4e4815180021cf49b6413582fe1252091c28906d1045e000868481ef005c27b815281e716c401f82e902b617241188d930e16407a074c0010ef102260448152816f000435183b2816713a400b40a7a01e005a051c0a31b2e03cc6cd40a381ea03dc6fa406f9cce39040788de480b7000414440118022028c29a8ba1007e18743cc82650452418411b820d0036016c03780a7085602cc80a8983092a071c08183228167000415882dd0a6a0834a0080b70b22164c2ca80b2816f0004324907d0cea0c0c0af94db122e4da2053c0010d1a15d4106908908960e04085850f08620edc2a785f311b501be0088ba1007e18743cc822920c215d411b820d003601bc05b80a7211242f41c0850f11b6100c10340b78ed651cc80a81c4814f4184215806f00b600440518535007e2e8410680a7071214cc83e901502c21252053d0610856016c00880a30a6a18743cc820d09f21b944a1850f0ed240544c1406f807e00445d08229014641842ba801b0a9e164c2ca844b0ed21d9c80a8973038213e4037405b8b6200445d0803f0c3a1e6411490610aea08dc106801b014e42241c0810b0a1e125402d85f6814f16c40088001014614d401f8ba104521e648308575041a029c05b85cb202a4e1ca6d87690c9219d2053c5b1174241842ba80110002028c29a8237053a187410680d10e56477c18191f703fd026e2dc8c35171e2cc41258cb880232e8404d906100221e6430e820d0002193c38a83ff08620a34103409b8022357430e90611742083400d800128021e6432a864f01a2143c4b987690d1a042c04d849f0eaa0ba405381bd0fbd029e000868d014e118c07480a7082d026e01f879920c2195430e8ba1041a000432780d112e6143ca008575046e407c04d81190046016e05388da802318745d0820d00020044068801b09121e62008c01b00221e643b0827b00b6081c054c2bd0215016e00d80110f3209ec5d09015041a187401f9061014610ac054820d0246) (ReplayFast.packedGroup 6 0x64445b81c48323056437f815505c600044cc807d1fde070c24292cf0fd604749b2845705a6041408182b9040e186c01d897505221794011418585fa0c4a0acc2e302b105ce275875482ab0b8c0aa8159906a0c320aac2e3133205542b981590042414488280130929056617e85cb26e9055637f81550c321c620aac6ff0e320d6446185cb29f5048e8598ee0822f0c2c091838f26c902b604280ac821f086c00240f3806a03ba056c0790045029614480048147173c74e84d1134101ee28985970b3602b4011407782aa068a037c2ff0009016630b88ee80af095c0884029807a14b200cc0a300dd005603d810f1b3e015c00a8ea300323a84742835f0d963a94376835d1d3d006600a8ea300ae00a46cf80590031011600082b08033006475280c1002a3a8c014804f021e014c103835f06a208846fe8ea10cc61d540228ee10c5205ca022c281102a3a6a00ccd9f002a3a8c02b8029000201141588018808b00a403b804f0002087c1108ea5018203cc00a8ea300ae367c08784ab00a626641038351014a35147428dfd24b6056402286230cc6004474d846d0c06045c3b1886882b316c45cd80b31dc218ac3148753212603b200cc7e300ee0062079c10f01e6005403d8159040e15140298ea50eaa05ce16089f282b300a4027807b06be087c110810f1d4a1bb40ac82750aee0abc6ee415980f6014c10382c1009e043c00a807b00520d7c110821f02b23a9402b86ed04f614d410389691332143c2a385450a820c6c0b982b50ed21c541db82910cf20ab20b9c1bf059105662e28fe10af614b2079c5c51d4901ee6cf802900ae0054751805980ee000415880199d163a143dc8dfc802b015c014804f021e014c4cc849d01e61b84000821f05623a941658e99002a016400c89a105c6080a00cc2cb0dc20004335849d003221040c281730d9218c40c6405988fa004200cc06d000a00646a383491a85006624e805900f600640ac407b91360bac01187052059016644d801300b20154172807b13ad005602982cb1d321b8430b8001043e19ac24e899907960b4c2d885c5075e4dd48a18191002a424a0c2c76f0ee206d4718836681e70a94029405780a6013c01480f3057a185c3f1821f1d2e3a2c029805713320b1c11e82391d3206ec0b4402980a61d6415e80530eb201dc1628ea31d0a39fc4a28d9f110e01dc014415982b203b20b5c08d022105a61a48004827b00b484741359342173a098c185069e0012087c131022103ce197820680ef093c027406d91520d840024067877a1a42024c1f90269001603b87db00ce012408785b900fa030400283ce80cf019c024c04917cd019e3ed810f053a2c22024cc0900ce0f9c033924700ce1d243ed86cb00ee0cb42b8804901e630140368b2707b2169c263884f10aa20c48bb839d0f4a20443538b292b2e17d4105928903522b8c05e87090a72175c9b487691fa218ec76d8061179901b603b87db180a0cb40238077028a30140338749009220440e381251d721f442d384bb19250126033804901d23012024c0f3009201b409e80770fb60cb42b584ab077a095c90a80c10c820dc48fa885326d614dc4238825024a47c421181c70a2e0fda036c0490fb601dc079806712f62cbc0008985016e0b8c060813d04ae0ed40368ca316f60d6c4a780bd06ca0e743a18239206e178448a413d80ce02dc3848323062e0cf4a7d88f907ed01260798067027a214c423910b02d216e403b816502a61f6c03381c7024a02dc17180490e1234744178265195505a62dc807702ca054c3ed856b00d221ac429910b038e04940b4816b065a0514597413d80ee15ac27183e681e7019c14e8c05075601dc03e80c10f4a3f5442a91770279019e03387da813707e42e940178532006c00b406780ce301403b8165053a026c1dd807700ce30144bf8cb9053a2cc40b2809b268e03041a08ca505c6064c35a8005018e12fc0598c5b090e120c0f3859708b2116c10383651cba0b14079406780ee16e42b5810f000225fc65c8c5b065a0a6c59883ab03560714092837900c2019c0348b7d034230d41ec84c90b8e214c29d884726d61cec31d8709072a0b7419b876b0ed20884008850f045e06643729262872b16e406087550eca1dac3a5867b06063b940cc8c5c8343071409285b905c6012465681a107d10de603b856b02d21fc488585a70b4a214c64d8cad09c621ac17181a101810a6e19685b9008e0a6c81c853c86530c5c1a583bd0ea9067e4d683df14cd04f61d5829d180a134c06282c50d4e1b5c33d820680db01b427384cd0c8a214c412910b084e0ca209ac9a107c102664c283730e72030203bca7f00ee017460240838d8e054203bca7f027a026200ec08300ee04d400e40959132156c04a822c827b0fcc4cc83f1024a05fc02494db17fe13bc9568078813329fc2dc87db021e2f9c0cf8099027a071c092804917fd04f604c87db08ca2664a6d81c706f213ba04cc09929b6266460193f3072902660f183f7295a04ec2bb8d4f013204f44e8899920e20edc000838487ef32ac0238b2a87e7067ca578c0287e3071c0cfc1e3033d0fbe046805287d726b412284a687d31d541a54315818a06ac3a480b7038a49843f582c5062a11842e88758877707e41dd94fb064504e6266844080e326640f8813900e2007209cc1f1038e)) (q (ReplayFast.packedGroup 6 0xa040aa815d84f2013a0aac011057203a4178825702aa185433d82450eb20ba44cc828104fa0f443aa80c1093e05a41d5815c82d30afc15d84dc82bb36cc13c82d115de2604428882d06fe2bac0238b9682ab004415c861505d226643ac81550e9206220aac01101d2074413e82270502095c0aa83ab02ba4e7c5e68919029e34dc6d98d77060d057600880e904fa0a04122810304ae0eac15c867b0eb212ac1e8815d057636cc13c816082ab4c8498240e982aa03a4008828f05721d644cc86150ce20fd4159803d038e0714081859f00fa50a40bc83b721ee0dac2a1929282c32bbc16885a70b822144416837f173105767828e431cd23eec6f4809d1acd05662cf81ad0f9d055603e80e900220a3c1e040d181a21b040a840e98282185423e83f5007a0acc2b993f30b9607e498290f70072002c255801102aa0014a7681ef20a203a20aac5cb1cc500a601481c68283004415c4123803e0fd208ac49d0405004e0098137092903be039811081c7120c2d187010d4102ee2db80ba81c30e4c0024011803e0042067c7490f06048a05dc5b102a501663cc805902162074a8c82c7045e02ec18480cf120605a205dc2a90445016615e810b057e291c1e18059056102460288090803b00742ab854d017603842ac854704220ae401d81548177038410880bb003a05742ab9179075603ac07180ef1cc61b7c37584a681df00d407782850365038e00e80bb01c203ac108829d0756011455c87551c72398c14580350d75038605d801d1332038c35d803b0eb102ee05d801f003a05742ab854722f206ac1d5829d0eb200ec03e820301c207540e140e18eb2042c04880ef04e2005a05dc01d022a007c201801d02be04642ac85570a9a151c0d583ab0b6e168c05d80e1042205047b340e184220a7400f8403003a15642ab854d0a8e038401a81558ea6000414540e1875624b41e382030dd61bb415c818d00763b5c07087528283398c7a48f6d006a0d1c3a98295000904be00e811583aa450a05bc01f1741016e6ea8c9f1f3900765bb80eb00fa016c4c38225035645e405b9399003a0b642db85a3003e037620193f7040d00761d5807d00b6261c0d585b705721d74000801d00ee080c06e86f681fb43ec3aa40e780fa0074101405b83562ddc07380090016045407e805b022a06ac5bb80e70012002c10b80fd8b6e05047b380fd025e168c17585ed18ed05067488f67025f03a4002411581ce00f41ac40fd800a226c07e40e796ee04bc00281150282039c1b0414185120ff443d8e38825f3d9c7b68115068e3d24073c11d01cd045610982112b1e00141ab811506920d1c798411584260844ac780051dfa0d5a07ecd7b068e362a074cf6d068e3d2205bc1ab026e04fc4cc871c80ef030448884bf05f100fe4d08573055d007e03e801d803a0b8c4cc834b09060cf4958845924e2071430c88b7003e26840e08755007e113c06480b8807f007418b82e3256207142419271067a22dc00f8275069626843aa82311d1a116430c893929f600fc060401f85c600742419271062e0cf430c87190dfa53ec95881c5007a316474688b70b2e0d2c4b9855b0452007c074888d078500fe0a987ab062a1aa429a901c803f0d2c3aa801d05c6120c95881c524e205dc171801d256207142419271067a22dc2cb83170c321c6437e834b12e653ec01e8c590ab63a348e994930452007c3cc8364803f0b8c0ac83ed0785007605b83650c36064c07e8477007e007400f80b304ae09940c885b703564e842d1401f803a0d9407e8799007e02dc30d815902aa0b8c4cc8465116e0abc0e381c52a32289c24a87150b9606ac0c28917020a0ca411d801f04de14d40b08526804f009c08a812f046a1eea00fc415049e09ec1158b73003d00761b280fd007e02dc30d8999003a095c00782ae803b02dc1b2861b01fa00fc0558077003902ae13a8577055d01de000828b02b100764cc836501fa1e6402e803f032602dc30d801d0266125403b8265155a06d203bc2af0e321bf403b401d93320d9407e8799003a017405b861b0a4a22dc05584ef09d60a040d081a309ea08ec32940fd86ca064c05b861b05c626642428fef259e0d6468e859108ae25d42e580fd03e236dc0c1817f09de06040a086fd0e310506155807704f61bb416940fd86b20b8c68e85cb1fde02dc0ac80fd0a8a151c29182b504ae05cc0a983a10a022dda07ec36505c63fbc05b848508b2115c2c88d1d259e064c0ac846501fa06ec08281030c36050408c81371d1a06a20a0c975049e00ec30d89990282008c1db87150486103c1cc8a97091a08ac00fc6a9003d06ee07e82e306b234742e5848508ae06d603e82d2835326641db888f23ae1bf4198855a81fb0d641718d1d0b960d947f7803b016e121422c859f259e064c30d81591332095c2758153071a1aec0d4819901fa1d520d4c88f0eee1d520d1c1810eaa4dd412d41a1a7420bda0c8c1530a5902de171876b237202dc2e581c2816f0b8c3b580b7134906160e281c70356172c0a9415985c6081a0aac155042a0b8c0c24155832205641718155037e40dc15c415585c60ae40c8815905c605542428265206d05560c981590c36064427586ff02aa266423b845908b60ffc0cc8755206e03f44a4852902b64d920c9c2e30b2e08dc2424191832208cc0ac419182b2) (q (ReplayFast.packedGroup 6 0x64123801b0c6a092431b85eb0ab61d6442c81190929006e008851310b21d6200cc009002236cc1e182e30035004e004800d0016093c0598011070a004ca158db3080200640138339015605f4014899904bd00a62ad8095045a524c1fa80df1085009e008800d0016004c6d9800901660e1444785110eb2009c16a804d0329009e008800d001610046d9942b00120f0c05986a307f20fd40df822d115d0066059833b060a1c9445383fe80270024005824f016600441c2820f07fe004c39294ff2862042a009c0110012002c006807d002603040598385041e0ffc28883c3049e006401f8bf1053e1a8c287876100361c1c17d814e8033030402f836c8027030412785b10aa20bcc1b6830106750036005824f001202cc46b800d001202cc01383f51e02004c005824f002217ac00c40278016093c008802712b60a82013c0110016093c00480b3004e256c32c402783a6266400880130016093c00480b3003318b40fe825300f60932006c0130016093c00480b30022003401c8051057201ec12986e70499004e00889bb0022002c0098f010c5a093c02e851d0686163a009c00b049e002405988d68017006405482cf0012002c1e188a700220e14059825f01ee0a2c44f82d50026009c02a891900fa030414f8029009e1d540fc801b0ec252b41a1851d00b5015624f80e90c1a13142fb9518804f006405482cf0012002c1e180b3114e0b541458011070a097c009804f01ee009ca8c860d00520acc1fc800700fa030414f8755134207e400b89ad01d900a600486a30785009e004800b0786004409940138012004413b827919e600e40268951091e1254009811d005224bca96859901fe02ec23d872b01c5005603e8310801700441c280090166006405482cf114e0b5444f828b01ee005406c80550572002c01e85f72a5a13bc0ec92b9055e015c62c8513023a08c4114893d0b32156c9cf85350d5235f2005c011070a0024059801901520b3c45382d5113e0a2c07b801501b2015406f82b90cf654640e3877f03f203fc24a80dd0bce019c100864d0eaa002c9cf8f6c8017002473d800b01ee0064054889f0166004417782eb06ca0acc6508515059a372c78f80271f2d019e0fc83d100ce098c0fe816105a22bbc26380c080cf07e4150806702c20b442608aee81bb002405980a9114e006416a801501b212540e381f900220e14167828b01ee0154a8c877f01be0ae4004808704c60b743aa8ca1059a3dfa043c07d1dc1015615c85450ab2154424f86290e16363439687010e06173402a81c700fa1e140fc81f10a6a021c3eb4055807a54b408d81d8802b03dc00c80a9059e0a2c16a88a7001202cc0088385023e048c114812f0a1a005413282930026008c3c4805501ba05642a886290e16055422a81bd21ed056602a850d204a424c2ca8180825f08a400882b9025e04ce1b2952c825f002405980110572482425080ed000e1a8c1fc412380220ae407b801901520b3c14582d5001202cc09182b3025e1a6c3158ee082470024059801901520b54167828b01ee047c00888a7070a048c09990f7038a167c0aa80ed094218ac1db41558a1a0154849938b093e1c2c3964123807a048a00ac58b009a005208fc543046204bc290811f038d04be15982af2422001c076411f8ae615dc0a940f7803202a416a812f03f502a603d8091803600441b2407b80221d6400482c102150066008800900a2006402fc2bb0eb1014601c80a90eb1006602f820f001200443ac82bd00321254028810a803300443ac82bd0572002405987c5041e024411e823b0bee008c247807b09de0abca968029023211ec07b8019017608b40e080e30ab503de04680b8812300443ac82bd057200243e2820f009e024405c80510bee0c3a048c01902fe024202fc37300be03ae0d5801d0389017e0758247047a2d6c0b3805f000903ae1b9820f001202cc008838501d203ac11c939f05121d62075c373123211fc0ed40e9893e24c2059c6150c1e0f0a02fc21b02ed00260a080eb0a3e002402f829d01d203dc1ef800701da02cca9681c70b9609f473140eb80be0a7407480b30c2a0a0413e801101d605e410886b902c607fa075c5cb0eb20326197815c80bf05a40aa80e9050209f40088179051a0a2c144805f051e047c15e82790282185428f800701d60b0410880ed050a032448c87551ed903ae0758182823f05e4074827d0502004408f8279057e0a3c02f8155044e01f410184a90b3a061430a86190ed1047e074805f00220a3c0aa816902f20a2408f851f0571047e113827d03ba00f415c8e63030a5464375820309520b0c36381e1023d017e074826502aa01f4101801103a209f4140816902f20a34145828903e60a4c0c88211044e064c13c81590026071407287cf202a0b542ce805e832703a4132815500fa080c008827d050205a40bc828b05120a4c0c88211044e0af415d84a9089a167c0c0d3f10301064610882bf05860b1413c82ed00fa080c363811f9232096202fd0f70bee017c20a84c507fe1c1c08f839716dd06162cf93910389060e03e82028303054c0e1417980221d620bbc723132905a6074828104fa00446d9801101d20744113824f04fa0a0469b814f02d20c1c19d41699ade35441308d3482ab0554074827d002205a40b9c32f0eb105a600880e904fa) (ReplayFast.packedGroup 6 0x3fc74d4141822a000402286d1095601dc0ac8e2b1dee37446b380031169045606686d302823dca066c6d3095603340e682c51cc233bc71440cd883217fc368800102be38ac00080450bfe10640af8e070066387c0a783d1095618ec08a8e2112de0ec43ce87dd0fc206540d187ff0f660dbc1628377019a37ca0afc07708d200bc680414f9c5e3bec01680771a4d04563ba8115029e02ca08ac199135a04520a6c1f90115044613a8110828f06fc1db90e6824f3d3c1d28f5c8223023c6da40e9a6da054433d86a70321026603d806f1326315c1ba807715720e840738f6880cb1c84404884703ea20143fb81272216201c805882d00ee051c2b8877b01ea46947f182f50eda01940ee81e10df61e7c1e4837c80f701ec04c837500dd026603b81cf066a254c56f807d874203aa03dc031047a213c82285b9000202644d28111066a01f4074807a822300041b98375012f017c04b4099800202641ba810e813300c411e884f208a000419a810f00fb43c458c4031806201f400081d5021e0dd419a811080fb05d40ea814d0062017403e815f036205e40dd81e50ae202620afcc5703a905360ea803100ba01f4000814d02ed01f618f8321036900c603e8031036601740ba4031806206a2099c0e71d3904ae000810e806301f40d980310151031600f81531d3a2044073401f8e92057c0d587a5018a0e7c11482c5003e1092018c1d500ee1d2401894ad0ed207ac33d885522ee32cc0c8403193321c243a18077038208d40f585090abe219c28c885110aa45dc6598031000201f403b8191045a180c09583db030a06344748180825716ac40b88190f7e21bc34287470cca207c0d3812a822b04cc220401f803e045422040cf819e110207ec0fd088104be00f812f0881048e220801f0245047e220801f023d046608c84408147028c220424d803e0a8a124c01f0565005e00f8016848f007c16640f7803e03dc22040ed81da1102035c06b0881090e00f86508483007c1c4423f803e264211ec981088107ae00f81ea847315b422041cd839a110211bc01f194108d600f83248467007c199423188521102117c01f171d08b666d84408457007c4c64229803e219205dc441003e02ea113c9b9088108964de844084473abc22040b381661102110c9590881086e70b8440842f565c2204215803e100a107c5bb0881082e8cb84408407178c22040cb81961102100c01f275507fe00f923483fb4ee422041f5a25211020f9c01f2721079e9a8844083c318fc22041dd8c7a11020edcfd50881076600f8c6c83af007c5a441d5803e30d20e9c01f1a25074600f894c8383007c61641bb803e2d1a0dbc01f168506d600f8ac88367007c54241b1803e23ca0d4c01f17d9068e25884408343130c220419f898e11020cac4cb0881064e36a844083231b5c220418d8c8a11020c2c6410881060600f8b9282fb007c5654179803e296a0bac01f185d046e36c844080fb01f4088c01f186501f603e829d00fa044400f92471869044600f8b1f2b1a025461a407d803e04440b2807700fa31a463581750ad6170c0a9957f163d01f6220801f023605e42b8816500ee05f40a981810b86214c885807d0307007c587407d865a5634298812500f9060600f8b432b1a02a20bec01f08822e0408d4179803e01dc688817917022d1a0bcc18f0151044600f816500ee3a7461a811102a605e40ba417b82a605e61cf80ea82eb007c2208c6918d60cb44de817186e603aa088c01f088230d4923896318d60794196857106e61ce203bc0010882007c08884d3099605c40ba807703c601745a1894b18d20534688832102ef53cc08740778882007c0b8811102ee01dc55c815282ef11040b884d1095626844384175888205c408884d102ea07a402e819f0882007c25f84cb12be2d045618d0b2b1a043a0bac171003e110425584d100ee05ce36388110b3a018a0b8c01f08ba110209ad20900c626741e641118882007c25584d309a2132c09a8c2e81df266402781c703860444077838282d705ac027416f82c61bca0b4c8d1008e24fa06dc0db0bed059e0fa943682c7007c4a5804b092105860d5914302aa07120acc2c5021505560eb801c829f268414c414b836e0632099c6cb1c6904563658114819f1b2c06740fd8d9603f2097c6cb0781048e3659428823f1b2c1e5411b8d96080a002c175000904661a286cb02e101de3658076822f045c002410784da001207bc6cb020d03b6365832a80d71b2c03540e9896a0012071d065000900861a2802081bb0d1417340c1868a4e7a05dc6cb190d02ce36589768157480c00240a982de001204bc1db000902560a5800481174dd4002407da41a001203dd1070009019e185800480bf1d3c002405b8362001202bc2df000901561a282e480a30e3c002404d868a0e8a01fc271057100e66cc8e5b083e397a003c0070b6a41c424a848f04820b6448d4007800e08fc838402980e60e2a013c27501160a5a00dc40d01b6128a00cc1531d39004e0bf8e9c801b4c14002400b80120044005800d002600e40288db280270024006800b049e02cc00880130bce006431b8635048e006c0148027029e0ce40bd8172804f0044005800d0026006412380290492093c00480b3004e070405580968053093c19d82f2804f002400680b30016093c00985e70022)))) (q (q (ReplayFast.packedGroup 6 0x1d143a381e71e8a1764025861f0e1e3df4309893880cf016c033406d832a0062021c23d0009009e00291c51ef1007e3c580f7019a011c04580cd0392020c00f816f0f2a08aa00fc005010601b40d080270f16033400f85b30b72169c0238ab529b60224427885110a6411441281c7270e1da407d8709041e1c6c29b87210472018404388c910be209c29185f7027e056c05d8042810f06943e380bd00a5020e002878b019a020c68681c6810701b43c580cd003e16cc0418087008e53ec9c381c30b362664044803501be014a01ac073006a236a044c0050b72034a043c0cd0392007c0b7822b010e03340e4822b00da0b840b780cf0f061e2c0c28027003e07e400281bd0e9206842d9899902a2034428d851103fe168c8eb849901e624046f7408385d20b843c580cd0392020c0b7822b148a1e0c3a48975133206243ac40878d8e077a041c047009d01b603681010b72020c4d287490f1603340238569004e007c4088827044e0222036c005020216e404189a50f16067c066801f004e242c1b9806d01ae001438487490d8e20443bf871b0d5207f2036c005019a1e2c0808047033e007c48583730b72020c4d2874905c20ba4081806d0426021a081c211010f1b1c3064083800a1e2c080819f0ad21f3442880cd008e169c0008027034a16bc04187f912163a7475d8d4d069a0024043881e8107007c75380050e921d94384878b0202067c2b487cd10a6211c06680470106089c7f180888107007c4ae8082820303340e4801f02de08ac3c18474804f00143c580cd1a1a52bc3c980050f16033402e810102c6067c2d3890910a2402c2b4801f004e089c2f4801f108a125a080c005019a01740b1819f0f16169c48488511a1a03eca57879281f70f7400240f7819a072411f4027935a07c41228391004d03362c1801f1572125a00fc01f053a007c2dc822b01ee4a54895890503be2684165811f1332033207bc005003e01740fc893b01ee23b4464824b12cd03de2dc822b0f2a0ba417080950e921e0c0a8849f0d4e160c018c00508a206540d288c70a724b4a00fc005003e00c41d5816f033e03dc38f867f12ca022c1bd890b011103de0188001075605bc00f810f01ee1c34083849281ef00c4000810f075605bc00f80f70bd202240f880470a5d02261d594db009e0224083852e8113071c4cc84ef0112061a07bc00500620eac0b7819f0b4e242442790450002043c00f80f70d5634340a281a5009e3a740e58123017a0fba07bc00502ca00c41d5816f033e169c4848853108e00044cc87490b6a007c11091a51fc618ec384876900061d6429a80fb038653ec02780f7077e166c0fb88da81f700143908165033e169c48488532216211c02381ed022a0b5c092821f04761252018c03102de01f41d44031800a039c0ca8e9d000a00c40738195003e078c07d84cf0ff226944b283270a6a3e7a07dc07d0063040c0188004803f001407d8101124a228c0cf801f02d1040600281a3092e04040b7801f8756007c054410181f6125c08080a9000a068c08483ab0205045600285a70a5e1c34111883a8207040c3c54109803e054a07dc0050202045c0b185a7033e24ec07d84cf0ff22694484808b1a9a3aec42781a512160d342d640fb800a1ca449d811702c6067c099839d13e61a9c07d80f78d7a16d43a48201009e023402980f7077e2672080c1010212045408bd2690b05045600281a303c61c7c379870d047a21548bb88e90f4a20ec35382168223068474e4109924a3aa44684101800a058c0cf811102020422088c00502c6169c0e481f10e3e05a4394874910f10426088804e820f00141bd930d0479041608381170019040e023858280df01bc0a9410182463a72069c1a1025e3a72018c1950265003e08b8106800b074401883ab001e00140dd40c98f2a291448281df0cf61c2425586a7041500160078005036e03240eb400f800a003c0ba805d036a0174064817c819b009402940c98f2a0b843c1803103f201240c280cf1d9d003e0028031001e0534002800f0256074a007c17506ee00c40b281f907ca00b409282411f9900160c1800f0002032408780c9000a02a40ec40c9831e04642558139048e07540b981a8801f075400781a9006206cc394899903e2536c0e181c70bde061c277400f819200c40c187ed01a607040da8999001d032602d85b90062070c0f88242804b07e4012409d92a608da043cec708ce380a021c50d0b16424c084403d807a093201cc075029500b60fc81c68053189c04340258052013a001c001008a033431d80031de20024777802d1b5a107c1228215004a040c02282bd02b9009600080091dde36b477d87611df2381c6a88d531ca6014c01287b120a60d8c73893530eba3bea016c003008a033477881051cfd000e00180cd1c4a00b46ca81051bf900b60008003019a38940048e23083e098410c80431be6040c6fe4003800218ec016800303720564005400380020504000802d0012027401c80031cb6040c74d4039808a18ec1308db3057a3662001c09d000618ec000802d0012032420f80390206367a064c001008a08646cc8103019100b6000802d019a053c001809d04aa057c080811482bf397415e8f12829f00040a0c601286904560828e4c819b033408a8001008a05040488e231dde01dc30094371cb6) (ReplayFast.packedGroup 6 0x1064cc8043109e411401781430032216c40789b5001a0c7400582750082536c0cd81c3035a02b2020c1c9008a0e9c4228c3c801704bc044800b008a30f201ec00100a6010402280310086213c418802700262b4456f8749021e00640d281071e722a748d4803c80a7000402080450062014c3a48811021e041c54e40538082011456f40418062010c42790450082022c01f80bd006b070c2ca859b29f64e1c0e38999009e00d40294041805201044d28ea480830004087803100ea010c42d880f109e411400c802f001a050c53e831d19f61472018c029039208da014c5b900ba00cc03d87830f2a234c17082e906d2127c353802900fe00c40fc802d01363f8409283b315ae010456840318d4e1d240188cae80ff025403d402980f61e543c1805d0b7200cc46983690d4e0ba4170849f0e920724024807900ee2b4401480c724b200c452f80ab153901ee2dc805d039208ba03cc3df001500964cc802480cb018c354401f8132007a002c065000901d603d801e80e7046400f406d831e007a035c0ed003d018e3c7800480c32eec00f404b844a007a022cd0d000901066b88004807f22fc00f403da512001201dc24b000900de10180048067012c002402fa176007a015d07f003d00a62288004804f169c002401b865a007a00cc377003d005e0d080048027067c002400d875a007a005c005001606547bf800d0032004c1f1806303f60554a7d4013801a0a7400c8161079a4824059801c801b003400580190026005c4d088711635005e03680048027001400c89ad0016065413a8017052e004c00c89ad04ea005c14b808500f200aa00bc01b003209d44d68017016e006430781f30269006e00c813b002204d200cc005001600644a98195001a006c0088db716260f4c7b7401b800a002c00c895300ba003458a85a703ce21548bb8853104a159c0008165032a009c6db8b1307a64ab47838e450462049409e8ae1241207140898041003606bc2068560804f0064013813b0079009e002801f001a002c00c895300ba2c542d381e710a620942b383d104622b84048885522ee482400d854313a201ec583401b800a002c0ca84a109461a9c162816d03210066005800d0032006c006800b0032009c002801f1516065407583731b462e0435440278016003400c8b810016003400c8171003e002c16d821b17ed00660028195003200143c78005003e2eec0ca85351e9d006e0f480a2801700a44cc801b009205ac00583d700ea020407f849507d60f3422f80268053266400d816b07ae006c046803700ea03fc24a83cd12ea41cc938401b800a068400d803b0571006e0028029001a0eac0d082e11efe006c019824907ae00fc3b0802e807f001403581a1000201147bd8e251ede3c9c1ea83d3013e2bb405a82670f5a1e84789401b81be0b843b0802f008a02e4a618037003601cc39b402f800a00a40d080010eb2000c7238fc71e12181c06f94371cd5006e002866b034200a400d89990ec200bc07e8092805f04340f880b9133200fc3ac8037063200ba01fc0031eed00be01b865b092900a60308029005e00ce4cc8033026e04fc5eb80d501b500be0178033a412037c252402f800a06840308249000200cc4cc80df017201cc01f827104e609ac03f8759010e09443ae802e8067018406f803280c3182c30882b8803707e4077400d80360034041808700c2037c00282b905c206843ac8003000202e404880331e12391c0b38e6a80c3001400f801b057200343ac80030106021c050875d0342000433d899901be02e4030807f00e6125401786a7032621d443f90451052109c85d80a4805f16cc0179031094e1554011811d08160e02050c00503423dfa043c00503420ae43b08f7e8107006c4cc800d0092002c04183eb01720f3403a808108be4824013c023023a009c15c89990ec20b8407e851b1349020e00680de804f3a1c002400b8eb20004048800b0171006e008800d004e482400d9519054e26642d988db006e0f5a035c005034206347bb403384d21972013c005001a009c088816a804f001400681f9004e067c1414027804e3dfa017c5490f91009e00285b3001a07c40de8d0d004e001400f80450c2e00047b78f5d1ad635a47128f27005e11ac233809f0eba1d8405a87ad0fde00cc7bd81ff1cba02e443681271ede3df43028f271eba1dd40358082806719a484a8087050d003600281950066003401dc011004f009c712400d803e001401981950b5e01140088f5d1ad23dbc7128f27078a02bc058846b08ce082401d8e77241200341bb81a506aa021c40f867d017a030c3e983cd21760f4c0a4812c810f007c2d781a5117e0d54ac2403b800a007c0ca80330c2e0834043803b0b3a143c02f840b06ee4e047b4403b8076011410680a1023a0392050c005032a3c9c7ae81311e89021e00281950002011479380111ede3d7474e81c91cba042c0bf81531a1a3dfc3b08f7d28fe1814041c0a10cb63d12019c033000a065434a87590122372c480800b858a002a019c005032a3dbc15c8759000a007c0ca8ef100661a547ae80831ed20ddc7bf87611efa1ff410e4083800a065434a8ef11eba067400f8005032a1a54712846708d619c47788033040a18241e28d691eba16bc0d281ef12de39743ee87e1017e220c0a490bb0fa6411440f884f06a6)) (q (ReplayFast.packedGroup 5 0x1c00882b7001e0dcc03b800d101645dc0098b57001601dc00882b7001e0dcc006880b22ee004c02d800700be00140288b248027004c00140078006002c008805b001e0dcc03b803b000e003440280f5032e01a403c8c3c8023000c00a80110006003c3c18028802b000c4cc800f003209fc00a80288033000c03b94ef070e3a4c2e5833e802b000c3c1815105863cba009c78301d1003e0018067001e00644cc81e51635004603180dc801f000c03b80f8800f007403280038022003c00380030466007c63f40118016003c0088077000e000c03a806d0026006c02581711649004e0078075000e2fda008c01d00de022a007c0010006001c1d5801113161cbc026805f001d004600080970756000c4d2800701823db2003c007073603aa003c2370016004c054806d1636000e00e8749000601dc00380c5000e038400a40078016000c00381db10b6203c03e801100360034015812a8023002c000807500fa01dc591806d021d001e00880eb0042001c63e80331641008600e8011000601dc3a480c5002b0074001874901c6015c0bd883e80230e740038c7d000e00cc1d08b20800f000c00f823680070eac11b83ab0256000c2f585e70bb6002c039803100da1d243568b068007001c09583ab0e922664001801105c20ba4181849f0e0e1d840058031133208dc0368073190a2c1a008c00102560eac15c8207129e002c2da87490ed2186c09490310062266411b806d00e603c45834003803a001c09583ab0e92013c00187690572081c28e834311be376c06582bf08221f5a001c01d13321d2417082e90606127c38380150ec214741a18fa11f363e440018f34800f0eac11b800b003a0eac0958007006200841748125042601b4021806110a61f44423853b16324dac0fa80030eb200440a3865a800f002c013821302560eac3a481c52412071c0d781ad207a23042ef8769006200bc0018759046e01b4000801d002218ec1d58b19030a190c3eb821f011a008c00380d9077200e2018c013046d00be0058749038a06b446087690cf61e94353819310fe439490a8236804f04ac02a86bf0242071200ec1650017002c00e802714a900a6031804c803b06ac0e2801d07422a44013c00b004e017404e40278052055c054899900e2009c0f3895310aa45dc009805d163616d43a4881111d240fc1ce80e901ce1a9c35e8e9d02360644100863b0cf6035c46090ad122a062c02c8666805301c44a98075160d002e0148031007a0004005805f00b6043c082400b8086216c407884f208a0064083803f005e02f40a18035136a0104006806b063a2fdc005808f008e029a01ac1f10069) (q (ReplayFast.packedGroup 1 0x400180171d3a00243c1879504ba0b8406740078016000c0028049005a04940fc8b190036061401b80c911fe2d3c2c58025030d001600e800700c2) (ReplayFast.packedGroup 0 0x20a7400140018006002c00281f90092001c01d802518a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34388 : (runProg 6 (evenMask 217) (s34388,get4 s34388 0) p34388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h63 h64 h70 h78 h87 h88 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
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
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34388 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3603,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z823,Z4808,Z823,Z823⟩,⟨(R u43 Z1802 43),(R (R Z5601 u26 26) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2526 49),(R (R Z6926 u16 16) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z3842,Z180,Z180⟩,⟨(R Z1063 u23 23),(R (R Z4981 u26 26) u90 90),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z5704 u63 63),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2750,(R Z7297 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z386,(R Z4252 u63 63),Z386,Z386⟩,⟨Z1391,Z5218,Z1391,Z1391⟩,⟨Z2098,(R Z5806 u63 63),Z2098,Z2098⟩,⟨(R u113 Z2930 113),(R Z7457 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z603,(R Z4552 u63 63),Z603,Z603⟩,⟨Z1602,Z5376,Z1602,Z1602⟩,⟨(R u45 Z2298 45),(R Z6566 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z3292 126),(R (R Z7678 u24 24) u88 88),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,Z4850,Z922,Z922⟩,⟨Z1856,(R (R Z5619 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R (R (R Z6974 u24 24) u70 70) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3976,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1102,Z5003,Z1102,Z1102⟩,⟨Z2043,Z5734,Z2043,Z2043⟩,⟨Z2779,(R (R (R Z7339 u16 16) u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4424 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1420,Z5253,Z1420,Z1420⟩,⟨Z2196,(R Z5846 u63 63),Z2196,Z2196⟩,⟨(R u43 Z3009 43),(R (R Z7568 u24 24) u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4620 u63 63),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1618 87),(R Z5414 u63 63),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2327 109),(R Z6769 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3327,(R Z7762 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3716,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z971,Z4884,Z971,Z971⟩,⟨Z1882,(R (R Z5638 u26 26) u90 90),Z1882,Z1882⟩,⟨Z2645,(R Z7010 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z304,(R (R Z4072 u26 26) u90 90),Z304,Z304⟩,⟨(R u87 Z1188 87),(R Z5028 u63 63),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2060,Z5757,Z2060,Z2060⟩,⟨Z2830,(R Z7372 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4453 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1464 u124 124),Z5285,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2227 107),(R Z6134 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3078 u64 64),Z7613,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4700 u124 124),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z5453 u63 63),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6818 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3418,Z7825,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨Z1005,(R Z4936 u63 63),Z1005,Z1005⟩,⟨(R u109 Z1936 109),(R Z5671 u63 63),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2680 u124 124),(R (R Z7114 u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u87 Z340 87),Z4196,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1296,(R (R Z5195 u26 26) u90 90),Z1296,Z1296⟩,⟨Z2082,(R Z5780 u124 124),Z2082,Z2082⟩,⟨Z2869,Z7417,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z558 107),Z4480,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1513 u94 94),(R (R Z5343 u26 26) u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2244 43),(R (R Z6454 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3195 126),(R (R (R Z7656 u24 24) u88 88) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z776,Z4776,Z776,Z776⟩,⟨Z1768,(R Z5503 u124 124),Z1768,Z1768⟩,⟨(R u113 Z2509 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4827 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),(R (R Z6937 u70 70) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z184,Z3858,Z184,Z184⟩,⟨(R u87 Z1070 87),(R (R Z4985 u26 26) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2000,Z5719,Z2000,Z2000⟩,⟨Z2764,(R Z7314 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R Z401 u70 70),(R Z4312 u63 63),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1395,(R (R Z5236 u26 26) u90 90),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5819,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,Z7474,Z2946,Z2946⟩⟩,⟨⟨Z607,Z4568,Z607,Z607⟩,⟨(R u87 Z1606 87),Z5382,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2306 45),Z6606,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3299,(R (R Z7683 u24 24) u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z933 u90 90),Z4862,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1863,(R (R (R Z5624 u26 26) u63 63) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R (R (R Z6978 u24 24) u70 70) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4004,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1112,(R Z5009 u124 124),Z1112,Z1112⟩,⟨Z2048,Z5739,Z2048,Z2048⟩,⟨(R (R Z2813 u23 23) u63 63),(R Z7345 u16 16),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨Z474,(R (R Z4428 u26 26) u90 90),Z474,Z474⟩,⟨Z1430,Z5261,Z1430,Z1430⟩,⟨(R Z2203 u110 110),(R Z5854 u124 124),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u107 Z3044 107),(R (R Z7573 u24 24) u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z638 45),Z4636,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5433 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,(R Z7777 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z981 87),Z4894,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1887,(R (R Z5643 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2651,(R (R Z7026 u64 64) u70 70),Z2651,Z2651⟩⟩,⟨⟨Z315,Z4082,Z315,Z315⟩,⟨(R u87 Z1193 87),(R Z5033 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2064,Z5762,Z2064,Z2064⟩,⟨Z2834,(R Z7383 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4457 u26 26) u90 90) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1468,(R Z5291 u63 63),Z1468,Z1468⟩,⟨(R u107 Z2232 107),(R Z6270 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z724,(R (R Z4728 u63 63) u124 124),Z724,Z724⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5461 u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2480,(R (R Z6822 u24 24) u88 88),Z2480,Z2480⟩,⟨Z3434,(R Z7836 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3810,Z159,Z159⟩,⟨Z1019,Z4946,Z1019,Z1019⟩,⟨Z1956,Z5682,Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R Z7151 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z345 87),Z4208,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1304 u90 90),Z5200,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2086,(R (R Z5787 u63 63) u124 124),Z2086,Z2086⟩,⟨Z2878,(R (R Z7424 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R Z586 u16 16),Z4492,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1517 u94 94),(R (R Z5347 u26 26) u90 90),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2248 43),(R (R Z6469 u24 24) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7661 u24 24) u88 88),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4783 u63 63),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1772,(R (R Z5588 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R Z6862 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4831 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R (R Z5610 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R Z6953 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z188,Z3862,Z188,Z188⟩,⟨Z1077,(R (R (R Z4990 u26 26) u63 63) u90 90),Z1077,Z1077⟩,⟨Z2017,(R Z5724 u63 63),Z2017,Z2017⟩,⟨(R u126 Z2771 126),(R Z7324 u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4320 u26 26) u90 90),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1407,(R (R Z5240 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5829 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R (R Z7503 u24 24) u88 88) u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z611,(R Z4578 u124 124),Z611,Z611⟩,⟨Z1610,Z5393,Z1610,Z1610⟩,⟨(R u109 Z2319 109),(R Z6672 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3310,(R Z7696 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z958 u23 23),Z4871,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1873,(R (R Z5628 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u113 Z2613 113),(R Z6993 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z260,Z4032,Z260,Z260⟩,⟨Z1128,Z5014,Z1128,Z1128⟩,⟨Z2052,(R Z5744 u124 124),Z2052,Z2052⟩,⟨Z2819,(R Z7357 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4432 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1444,(R Z5267 u63 63),Z1444,Z1444⟩,⟨(R u43 Z2213 43),(R Z5865 u63 63),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3061,(R Z7587 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4662 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1657,(R (R Z5437 u26 26) u90 90),Z1657,Z1657⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6788,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3375,(R (R Z7793 u64 64) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,Z4921,Z991,Z991⟩,⟨(R u45 Z1892 45),(R (R (R Z5649 u26 26) u63 63) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2667,(R Z7063 u16 16),Z2667,Z2667⟩⟩,⟨⟨Z328,Z4108,Z328,Z328⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5039 u124 124),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2068,Z5768,Z2068,Z2068⟩,⟨Z2846,(R (R Z7397 u16 16) u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4465 u26 26) u63 63) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1472,(R Z5306 u63 63),Z1472,Z1472⟩,⟨(R u107 Z2236 107),(R (R Z6302 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3143 109),(R (R Z7647 u24 24) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4741,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,(R Z5478 u124 124),Z1731,Z1731⟩,⟨(R Z2484 u110 110),(R (R Z6826 u24 24) u88 88),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3460⟩⟩,⟨⟨⟨Z172,Z3820,Z172,Z172⟩,⟨Z1031,Z4954,Z1031,Z1031⟩,⟨Z1965,(R Z5690 u124 124),Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R (R Z7190 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z354,Z4220,Z354,Z354⟩,⟨Z1381,Z5204,Z1381,Z1381⟩,⟨Z2090,(R Z5795 u63 63),Z2090,Z2090⟩,⟨(R Z2889 u88 88),(R (R Z7428 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z590 u16 16),Z4516,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5353,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2252 43),(R (R Z6476 u24 24) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3242,(R (R Z7668 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z814 78),Z4791,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1778,(R (R Z5592 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2517 113),(R Z6877 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z906,(R (R (R Z4835 u26 26) u90 90) u124 124),Z906,Z906⟩,⟨Z1849,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R Z6967 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z192,Z3868,Z192,Z192⟩,⟨Z1093,Z4995,Z1093,Z1093⟩,⟨Z2025,(R Z5729 u124 124),Z2025,Z2025⟩,⟨(R u126 Z2775 126),(R (R (R Z7335 u16 16) u24 24) u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4338,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1411,Z1411⟩,⟨Z2176,Z5838,Z2176,Z2176⟩,⟨(R (R Z2996 u90 90) u124 124),Z7526,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z615,Z4604,Z615,Z615⟩,⟨Z1614,(R Z5402 u63 63),Z1614,Z1614⟩,⟨(R u109 Z2323 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3322,(R Z7735 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3686,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z967 87),Z4876,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1877,(R (R Z5633 u26 26) u90 90),Z1877,Z1877⟩,⟨Z2626,(R (R Z7003 u70 70) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R Z271 u14 14),Z4056,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),Z5021,(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2056,(R (R Z5751 u63 63) u124 124),Z2056,Z2056⟩,⟨(R u87 Z2823 87),(R (R Z7366 u16 16) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4444 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1460 u90 90),(R Z5276 u63 63),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2223 43),(R (R (R Z6054 u24 24) u70 70) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3074 u64 64),(R Z7601 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4676,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R (R Z5442 u26 26) u63 63) u90 90),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨Z2435,(R (R Z6806 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3399,(R Z7807 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,Z4928,Z998,Z998⟩,⟨(R u109 Z1924 109),Z5657,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2676 u124 124),(R (R Z7110 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4118 u63 63),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1278 u26 26),(R Z5046 u63 63),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2078,(R Z5773 u63 63),Z2078,Z2078⟩,⟨(R (R Z2865 u24 24) u64 64),Z7404,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4470,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1481,(R (R Z5314 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u107 Z2240 107),(R Z6400 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3151 109),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z772,Z4768,Z772,Z772⟩,⟨Z1749,Z5490,Z1749,Z1749⟩,⟨(R u49 Z2505 49),Z6844,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3465⟩⟩,⟨⟨⟨Z176,Z3828,Z176,Z176⟩,⟨(R Z1038 u88 88),(R Z4963 u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1972,(R Z5697 u63 63),Z1972,Z1972⟩,⟨(R u113 Z2726 113),(R (R Z7234 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4236,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1385,Z5210,Z1385,Z1385⟩,⟨Z2094,(R Z5799 u124 124),Z2094,Z2094⟩,⟨(R u49 Z2898 49),(R (R Z7432 u24 24) u88 88),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z596,Z4536,Z596,Z596⟩,⟨Z1578,Z5368,Z1578,Z1578⟩,⟨(R u107 Z2273 107),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3260,(R (R Z7674 u24 24) u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z818 78),Z4801,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1782,(R (R (R Z5597 u26 26) u63 63) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2521 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z828,(R Z4810 u124 124),Z828,Z828⟩,⟨Z1807,(R (R Z5602 u26 26) u90 90),Z1807,Z1807⟩,⟨(R u49 Z2528 49),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z181,Z3847,Z181,Z181⟩,⟨(R Z1064 u23 23),(R (R Z4982 u26 26) u90 90),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R Z5706 u63 63) u124 124),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R Z2756 u62 62),(R (R Z7298 u16 16) u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z388,Z4268,Z388,Z388⟩,⟨Z1392,(R Z5219 u124 124),Z1392,Z1392⟩,⟨Z2099,Z5807,Z2099,Z2099⟩,⟨(R u113 Z2934 113),(R (R Z7460 u64 64) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z604,Z4554,Z604,Z604⟩,⟨(R u87 Z1603 87),Z5378,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2299 45),(R Z6578 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3293 126),(R (R Z7679 u24 24) u88 88),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z930 u90 90),(R Z4858 u63 63),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1858,(R (R Z5620 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R (R (R Z6975 u24 24) u70 70) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3984,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1103,Z5005,Z1103,Z1103⟩,⟨Z2044,(R Z5735 u124 124),Z2044,Z2044⟩,⟨(R u126 Z2780 126),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z455,(R (R Z4425 u26 26) u90 90),Z455,Z455⟩,⟨Z1421,(R Z5255 u124 124),Z1421,Z1421⟩,⟨Z2197,(R Z5847 u124 124),Z2197,Z2197⟩,⟨(R u107 Z3037 107),(R (R (R Z7569 u24 24) u88 88) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4626,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1621,(R (R Z5416 u63 63) u124 124),Z1621,Z1621⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6771 u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3337,Z7763,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z972,Z4885,Z972,Z972⟩,⟨Z1884,(R (R Z5639 u26 26) u90 90),Z1884,Z1884⟩,⟨Z2646,(R (R Z7015 u64 64) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z305,Z4074,Z305,Z305⟩,⟨(R u87 Z1189 87),Z5029,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2061,(R Z5758 u124 124),Z2061,Z2061⟩,⟨(R u87 Z2831 87),(R (R Z7376 u16 16) u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z512,(R (R Z4454 u26 26) u90 90),Z512,Z512⟩,⟨(R (R Z1465 u90 90) u124 124),Z5287,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2228 107),(R Z6244 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3105,Z7618,Z3105,Z3105⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R Z4708 u63 63),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1678,Z5458,Z1678,Z1678⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6819 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3427,(R Z7826 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z146,Z3793,Z146,Z146⟩,⟨Z1009,(R (R Z4939 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1939,Z5674,Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z341,(R (R Z4202 u26 26) u90 90),Z341,Z341⟩,⟨Z1299,Z5197,Z1299,Z1299⟩,⟨Z2083,(R Z5782 u63 63),Z2083,Z2083⟩,⟨Z2872,Z7419,Z2872,Z2872⟩⟩,⟨⟨Z559,Z4482,Z559,Z559⟩,⟨(R Z1514 u94 94),(R (R Z5344 u26 26) u90 90),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2245 43),(R (R Z6456 u24 24) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R (R Z7657 u24 24) u88 88) u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u78 Z804 78),Z4779,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1769,(R Z5505 u63 63),Z1769,Z1769⟩,⟨(R u113 Z2510 113),Z6856,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4828 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),(R (R (R Z5607 u26 26) u63 63) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R Z6940 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z185,Z3859,Z185,Z185⟩,⟨(R u87 Z1071 87),(R (R Z4986 u26 26) u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2006,Z5720,Z2006,Z2006⟩,⟨(R u126 Z2768 126),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4317 u26 26) u90 90),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1398,(R (R Z5237 u26 26) u90 90),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5820 u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2949,(R Z7478 u64 64),Z2949,Z2949⟩⟩,⟨⟨Z608,Z4572,Z608,Z608⟩,⟨(R u87 Z1607 87),Z5383,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2308 45),(R Z6626 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 Z3304 126),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z934 u90 90),Z4864,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1864,(R (R Z5625 u26 26) u90 90),Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R (R (R Z6979 u24 24) u70 70) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4012,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1113,(R Z5011 u63 63),Z1113,Z1113⟩,⟨Z2049,(R Z5740 u124 124),Z2049,Z2049⟩,⟨Z2815,(R (R Z7353 u16 16) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4429 u26 26) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1431,Z5262,Z1431,Z1431⟩,⟨(R Z2204 u110 110),(R Z5856 u63 63),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3045 107),(R (R Z7574 u24 24) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4640 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z5434 u26 26) u90 90),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6779,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3359,(R (R Z7781 u64 64) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z982,(R Z4895 u124 124),Z982,Z982⟩,⟨Z1888,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1888,Z1888⟩,⟨Z2660,(R (R Z7033 u64 64) u70 70),Z2660,Z2660⟩⟩,⟨⟨Z318,Z4088,Z318,Z318⟩,⟨(R u87 Z1194 87),(R Z5035 u63 63),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2065,Z5763,Z2065,Z2065⟩,⟨Z2840,(R Z7384 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1469,Z5292,Z1469,Z1469⟩,⟨(R u107 Z2233 107),(R Z6272 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R (R Z7643 u24 24) u88 88) u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4736,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5463 u63 63),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2481,(R (R Z6823 u24 24) u88 88),Z2481,Z2481⟩,Z3436⟩⟩,⟨⟨⟨Z160,Z3811,Z160,Z160⟩,⟨Z1025,Z4948,Z1025,Z1025⟩,⟨Z1961,(R Z5684 u124 124),Z1961,Z1961⟩,⟨(R u113 Z2708 113),Z7158,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4212,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1305 u90 90),Z5201,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2087,Z5789,Z2087,Z2087⟩,⟨Z2880,(R (R (R Z7425 u24 24) u88 88) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R Z587 u16 16),Z4496,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1518,(R (R Z5348 u26 26) u90 90),Z1518,Z1518⟩,⟨(R u43 Z2249 43),(R (R Z6470 u24 24) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7662 u24 24) u88 88),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z810,(R (R Z4786 u26 26) u90 90),Z810,Z810⟩,⟨Z1773,(R (R Z5589 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u113 Z2514 113),Z6864,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4832 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R (R Z5611 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R (R (R Z6959 u24 24) u70 70) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,Z3863,Z189,Z189⟩,⟨Z1078,Z4991,Z1078,Z1078⟩,⟨Z2018,Z5725,Z2018,Z2018⟩,⟨Z2772,(R (R (R Z7332 u16 16) u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z406,Z4324,Z406,Z406⟩,⟨Z1408,(R (R Z5241 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5831 u63 63),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7506 u24 24) u88 88),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z612,(R Z4580 u124 124),Z612,Z612⟩,⟨Z1611,(R Z5394 u124 124),Z1611,Z1611⟩,⟨(R u109 Z2320 109),(R Z6685 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3315 u124 124),(R (R Z7704 u64 64) u94 94),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z959 u23 23),Z4872,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1874,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1874,Z1874⟩,⟨(R u113 Z2614 113),(R Z6997 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z4036,Z263,Z263⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z5015,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2053,(R Z5746 u63 63),Z2053,Z2053⟩,⟨(R u87 Z2820 87),(R Z7359 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4436 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1445,Z5270,Z1445,Z1445⟩,⟨(R u43 Z2214 43),(R (R Z5867 u63 63) u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3066,Z7591,Z3066,Z3066⟩⟩,⟨⟨(R u109 Z657 109),(R Z4664 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1658,(R (R Z5438 u26 26) u90 90),Z1658,Z1658⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6794 u24 24) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3382,Z7797,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z4922,Z992,Z992⟩,⟨(R u45 Z1898 45),(R (R (R (R Z5651 u26 26) u63 63) u90 90) u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2670,(R (R Z7070 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z329 87),(R Z4110 u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5041 u63 63),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2069,Z5769,Z2069,Z2069⟩,⟨Z2852,(R (R Z7399 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4466 u26 26) u63 63) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1473,(R Z5307 u124 124),Z1473,Z1473⟩,⟨(R u107 Z2237 107),(R (R Z6304 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3145 109),(R (R Z7648 u24 24) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z752,Z4742,Z752,Z752⟩,⟨Z1742,Z5484,Z1742,Z1742⟩,⟨(R Z2485 u110 110),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3462⟩⟩,⟨⟨⟨Z173,Z3823,Z173,Z173⟩,⟨Z1035,Z4957,Z1035,Z1035⟩,⟨Z1967,(R Z5692 u63 63),Z1967,Z1967⟩,⟨(R u113 Z2718 113),(R (R Z7215 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z357,Z4222,Z357,Z357⟩,⟨Z1382,(R Z5205 u124 124),Z1382,Z1382⟩,⟨Z2091,Z5796,Z2091,Z2091⟩,⟨(R Z2890 u88 88),(R (R Z7429 u24 24) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z591 u16 16),Z4518,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1572,Z5358,Z1572,Z1572⟩,⟨(R u107 Z2269 107),(R (R Z6478 u24 24) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3244,(R (R Z7669 u24 24) u88 88),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z815 78),Z4795,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1779,(R (R Z5593 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2518 113),(R (R (R Z6889 u24 24) u70 70) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z907 u26 26),(R (R (R Z4837 u26 26) u63 63) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1850,(R (R (R Z5616 u26 26) u63 63) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z193,Z3875,Z193,Z193⟩,⟨Z1095,Z4998,Z1095,Z1095⟩,⟨Z2026,(R Z5731 u63 63),Z2026,Z2026⟩,⟨Z2776,(R (R (R Z7336 u16 16) u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z437 65),Z4352,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,(R (R (R Z5246 u26 26) u63 63) u90 90),Z1412,Z1412⟩,⟨Z2177,Z5839,Z2177,Z2177⟩,⟨Z2999,Z7527,Z2999,Z2999⟩⟩,⟨⟨Z616,Z4608,Z616,Z616⟩,⟨(R u87 Z1615 87),Z5403,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2324 109),Z6740,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,(R (R Z7740 u64 64) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z968 87),Z4878,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1878,(R (R Z5634 u26 26) u90 90),Z1878,Z1878⟩,⟨Z2628,(R (R Z7004 u70 70) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R Z273 u14 14),Z4060,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 Z1185 87),Z5024,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2057,Z5753,Z2057,Z2057⟩,⟨Z2827,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4448 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5281,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2224 43),(R (R (R Z6056 u24 24) u70 70) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3075 u64 64),(R (R Z7604 u64 64) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4684 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5445,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R Z2456 u64 64),Z6811,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3412,(R Z7811 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,Z4929,Z999,Z999⟩,⟨(R u109 Z1925 109),(R Z5662 u63 63),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R (R Z7111 u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z333,(R Z4119 u63 63),Z333,Z333⟩,⟨(R Z1279 u26 26),(R Z5048 u124 124),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2079,Z5775,Z2079,Z2079⟩,⟨(R (R Z2866 u24 24) u64 64),Z7406,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4472,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1503,(R (R Z5340 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u107 Z2241 107),(R (R Z6402 u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3185 126),(R (R (R Z7653 u24 24) u88 88) u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z773,Z4769,Z773,Z773⟩,⟨Z1754,Z5494,Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z6849 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3467⟩⟩,⟨⟨⟨Z177,Z3829,Z177,Z177⟩,⟨(R Z1040 u88 88),(R Z4965 u63 63),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1975,Z5698,Z1975,Z1975⟩,⟨Z2734,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4240,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1388,Z5211,Z1388,Z1388⟩,⟨Z2095,Z5802,Z2095,Z2095⟩,⟨(R u49 Z2902 49),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z597,(R Z4542 u124 124),Z597,Z597⟩,⟨Z1584,(R Z5370 u124 124),Z1584,Z1584⟩,⟨(R u107 Z2275 107),(R Z6530 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3261,(R (R Z7675 u24 24) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z819 78),Z4802,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1784,(R (R Z5598 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u49 Z2523 49),(R (R Z6919 u16 16) u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4812 u63 63),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),(R (R Z5603 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z6933 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z182,Z3848,Z182,Z182⟩,⟨(R Z1065 u23 23),(R (R Z4983 u26 26) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z5716 u63 63),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R Z2759 u62 62),(R (R (R Z7308 u16 16) u24 24) u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z397,Z4280,Z397,Z397⟩,⟨Z1393,(R Z5221 u63 63),Z1393,Z1393⟩,⟨Z2100,(R Z5813 u63 63),Z2100,Z2100⟩,⟨(R u113 Z2937 113),(R Z7467 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z605,Z4556,Z605,Z605⟩,⟨Z1604,(R Z5379 u124 124),Z1604,Z1604⟩,⟨(R u45 Z2301 45),(R Z6590 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3294 126),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z931 u90 90),Z4859,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1859,(R (R Z5621 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u49 Z2591 49),(R (R (R Z6976 u24 24) u70 70) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3992,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1104,Z5006,Z1104,Z1104⟩,⟨Z2046,(R Z5737 u63 63),Z2046,Z2046⟩,⟨Z2783,(R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z459,(R (R Z4426 u26 26) u90 90),Z459,Z459⟩,⟨Z1422,(R Z5257 u63 63),Z1422,Z1422⟩,⟨Z2201,(R (R Z5851 u63 63) u124 124),Z2201,Z2201⟩,⟨(R u107 Z3041 107),(R (R Z7571 u24 24) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4628,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1625,(R (R Z5431 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u45 Z2330 45),(R Z6772 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R (R Z7775 u64 64) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z979 87),(R Z4886 u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1885,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1885,Z1885⟩,⟨Z2647,(R Z7016 u70 70),Z2647,Z2647⟩⟩,⟨⟨Z307,Z4076,Z307,Z307⟩,⟨(R u87 Z1190 87),Z5031,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2062,(R Z5760 u63 63),Z2062,Z2062⟩,⟨(R u87 Z2832 87),(R Z7377 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4455 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1466,Z5288,Z1466,Z1466⟩,⟨(R u107 Z2229 107),(R (R (R Z6246 u16 16) u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3124 45),(R (R Z7637 u24 24) u88 88),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R Z4712 u124 124),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5459,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2478,(R (R (R Z6820 u24 24) u88 88) u94 94),Z2478,Z2478⟩,⟨Z3432,Z7834,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z152,Z3794,Z152,Z152⟩,⟨Z1017,Z4942,Z1017,Z1017⟩,⟨Z1943,(R Z5677 u124 124),Z1943,Z1943⟩,⟨(R u49 Z2687 49),Z7133,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4204 u26 26) u90 90),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1301 u90 90),Z5198,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2084,(R Z5783 u124 124),Z2084,Z2084⟩,⟨Z2874,(R Z7422 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z565,Z4484,Z565,Z565⟩,⟨(R Z1515 u94 94),(R (R Z5345 u26 26) u90 90),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2246 43),(R (R (R Z6458 u24 24) u88 88) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R (R Z7658 u24 24) u88 88) u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u78 Z805 78),Z4780,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1770,(R (R Z5507 u63 63) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z6857,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4829 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z5608 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R Z6942 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z186,Z3860,Z186,Z186⟩,⟨(R u87 Z1072 87),(R (R Z4987 u26 26) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2008,Z5721,Z2008,Z2008⟩,⟨(R u126 Z2769 126),(R Z7321 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4318 u26 26) u90 90),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1400,(R (R Z5238 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5822 u63 63),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2960,(R Z7485 u64 64),Z2960,Z2960⟩⟩,⟨⟨Z609,Z4574,Z609,Z609⟩,⟨Z1608,(R Z5389 u63 63),Z1608,Z1608⟩,⟨(R u45 Z2310 45),(R Z6649 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 Z3305 126),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,Z4868,Z936,Z936⟩,⟨Z1866,(R (R Z5626 u26 26) u90 90),Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R (R (R Z6980 u24 24) u70 70) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z244 u70 70),Z4016,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1114,Z5012,Z1114,Z1114⟩,⟨Z2050,(R Z5742 u63 63),Z2050,Z2050⟩,⟨(R u87 Z2817 87),(R Z7354 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4430 u26 26) u90 90),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1432,Z5263,Z1432,Z1432⟩,⟨(R Z2206 u110 110),(R Z5859 u63 63),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3047 u124 124),(R (R Z7576 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4648 u63 63),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5435 u26 26) u90 90),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6781 u24 24) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3372,(R Z7782 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z986,(R Z4900 u63 63),Z986,Z986⟩,⟨Z1889,(R (R (R Z5646 u26 26) u63 63) u90 90),Z1889,Z1889⟩,⟨Z2661,(R (R (R Z7056 u16 16) u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z324 u23 23),Z4092,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5036,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2066,Z5764,Z2066,Z2066⟩,⟨Z2841,(R (R Z7387 u16 16) u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4459 u26 26) u90 90) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1470,Z5298,Z1470,Z1470⟩,⟨(R u107 Z2234 107),(R (R Z6289 u16 16) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7645 u24 24) u88 88),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4738 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5474,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2482 u110 110),(R (R Z6824 u24 24) u88 88),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3437⟩⟩,⟨⟨⟨Z161,Z3813,Z161,Z161⟩,⟨Z1029,(R Z4951 u63 63),Z1029,Z1029⟩,⟨Z1962,(R Z5686 u63 63),Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z7162 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z348,Z4214,Z348,Z348⟩,⟨Z1306,Z5202,Z1306,Z1306⟩,⟨Z2088,Z5791,Z2088,Z2088⟩,⟨Z2883,(R (R Z7426 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R Z588 u16 16),(R Z4504 u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1521,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1521,Z1521⟩,⟨(R u43 Z2250 43),(R (R Z6472 u24 24) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3238,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3238,Z3238⟩⟩,⟨⟨Z812,Z4789,Z812,Z812⟩,⟨Z1775,(R (R Z5590 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z6868 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R (R Z4833 u26 26) u90 90),Z883,Z883⟩,⟨Z1841,(R (R Z5612 u26 26) u90 90),Z1841,Z1841⟩,⟨(R u113 Z2554 113),(R (R Z6962 u70 70) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z190,Z3864,Z190,Z190⟩,⟨(R u87 Z1082 87),Z4992,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2020,Z5727,Z2020,Z2020⟩,⟨Z2773,(R (R (R Z7333 u16 16) u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z414 1),Z4326,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1409,(R (R Z5242 u26 26) u90 90),Z1409,Z1409⟩,⟨Z2155,(R Z5834 u63 63),Z2155,Z2155⟩,⟨(R u126 Z2978 126),(R (R Z7507 u24 24) u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z613,Z4592,Z613,Z613⟩,⟨(R u87 Z1612 87),(R Z5396 u63 63),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2321 109),(R (R (R Z6719 u24 24) u70 70) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,(R Z7711 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,(R Z4873 u124 124),Z960,Z960⟩,⟨Z1875,(R (R (R Z5631 u26 26) u63 63) u90 90),Z1875,Z1875⟩,⟨(R u113 Z2616 113),(R (R Z7000 u64 64) u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4040 u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z5017,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2054,(R Z5747 u124 124),Z2054,Z2054⟩,⟨Z2821,(R (R Z7361 u16 16) u64 64),Z2821,Z2821⟩⟩,⟨⟨Z489,(R (R Z4438 u26 26) u90 90),Z489,Z489⟩,⟨Z1447,Z5272,Z1447,Z1447⟩,⟨(R u43 Z2216 43),(R (R Z5982 u24 24) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3067,(R Z7596 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u109 Z659 109),(R Z4670 u63 63),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1661,(R (R Z5439 u26 26) u90 90),Z1661,Z1661⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6796,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3392,Z7798,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,(R (R Z4924 u26 26) u90 90),Z993,Z993⟩,⟨(R u45 Z1904 45),Z5654,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2673,(R (R Z7108 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z330,(R Z4112 u124 124),Z330,Z330⟩,⟨(R (R u87 Z1199 87) u88 88),Z5043,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2076,Z5770,Z2076,Z2076⟩,⟨(R Z2861 u64 64),Z7401,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4467 u26 26) u63 63) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1475,(R Z5309 u63 63),Z1475,Z1475⟩,⟨(R u107 Z2238 107),(R (R Z6356 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3147 109),(R (R Z7649 u24 24) u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z755,(R Z4748 u124 124),Z755,Z755⟩,⟨Z1744,(R Z5485 u124 124),Z1744,Z1744⟩,⟨(R u49 Z2495 49),Z6840,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3463⟩⟩,⟨⟨⟨Z174,Z3826,Z174,Z174⟩,⟨(R Z1036 u88 88),Z4958,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1969,Z5693,Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R (R (R Z7229 u24 24) u88 88) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z4224,Z360,Z360⟩,⟨Z1383,(R Z5207 u63 63),Z1383,Z1383⟩,⟨Z2092,Z5797,Z2092,Z2092⟩,⟨(R Z2891 u88 88),(R (R Z7430 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z592,Z4522,Z592,Z592⟩,⟨Z1573,(R Z5362 u63 63),Z1573,Z1573⟩,⟨(R u107 Z2270 107),(R (R Z6480 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3246,(R (R (R Z7672 u24 24) u64 64) u88 88),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z816 78),(R Z4798 u63 63),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1780,(R (R Z5594 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2519 113),(R Z6893 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z908 u26 26),Z4840,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1852,(R (R Z5617 u26 26) u90 90),Z1852,Z1852⟩,⟨(R u113 Z2558 113),(R (R (R Z6972 u24 24) u70 70) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1100,(R Z4999 u124 124),Z1100,Z1100⟩,⟨Z2032,Z5732,Z2032,Z2032⟩,⟨(R u126 Z2777 126),(R (R (R Z7337 u16 16) u24 24) u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4368 u63 63),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,Z5248,Z1413,Z1413⟩,⟨Z2178,(R Z5842 u63 63),Z2178,Z2178⟩,⟨(R u43 Z3002 43),(R Z7537 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z617,(R Z4610 u124 124),Z617,Z617⟩,⟨(R u87 Z1616 87),(R Z5407 u63 63),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2325 109),(R Z6747 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,Z7742,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z969 87),Z4879,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1879,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1879,Z1879⟩,⟨Z2633,(R (R Z7005 u70 70) u94 94),Z2633,Z2633⟩⟩,⟨⟨Z300,Z4064,Z300,Z300⟩,⟨(R u87 Z1186 87),Z5025,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2058,Z5754,Z2058,Z2058⟩,⟨(R u87 Z2828 87),(R Z7370 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z500,(R (R Z4450 u26 26) u90 90),Z500,Z500⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5282 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2225 43),(R (R Z6066 u70 70) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3076,(R Z7611 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z698 78),(R Z4692 u63 63),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1674 u94 94),Z5446,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R Z2457 u16 16),Z6812,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3413,Z7818,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,Z4932,Z1003,Z1003⟩,⟨(R u109 Z1930 109),Z5664,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2678 u124 124),(R (R Z7112 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4120 u63 63),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1292,(R Z5053 u63 63),Z1292,Z1292⟩,⟨Z2080,(R Z5776 u124 124),Z2080,Z2080⟩,⟨Z2867,(R (R Z7411 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z556 107),Z4474,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1509,(R (R Z5341 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2242,(R (R Z6404 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u126 Z3186 126),(R (R (R Z7654 u24 24) u88 88) u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z774,(R (R Z4771 u26 26) u90 90),Z774,Z774⟩,⟨Z1755,(R Z5496 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z6850 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩⟩,⟨⟨⟨Z178,Z3830,Z178,Z178⟩,⟨(R Z1041 u88 88),(R (R Z4979 u26 26) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1981,(R Z5699 u124 124),Z1981,Z1981⟩,⟨Z2737,(R Z7294 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4244 u124 124),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1389,Z5213,Z1389,Z1389⟩,⟨Z2096,Z5803,Z2096,Z2096⟩,⟨(R u113 Z2921 113),Z7448,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z599,(R Z4544 u124 124),Z599,Z599⟩,⟨Z1599,(R Z5372 u63 63),Z1599,Z1599⟩,⟨(R u107 Z2277 107),Z6540,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3262,(R (R Z7676 u24 24) u88 88),Z3262,Z3262⟩⟩,⟨⟨Z821,Z4804,Z821,Z821⟩,⟨(R u43 Z1789 43),(R (R Z5599 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),(R (R (R (R Z6920 u16 16) u24 24) u70 70) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4826 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),(R (R Z5604 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R (R (R Z6934 u24 24) u70 70) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z183,Z3854,Z183,Z183⟩,⟨Z1067,(R (R Z4984 u26 26) u90 90),Z1067,Z1067⟩,⟨(R (R Z1995 u70 70) u110 110),Z5718,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u126 Z2762 126),(R Z7310 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4284,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1394,(R (R Z5235 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2101,Z5818,Z2101,Z2101⟩,⟨Z2942,Z7468,Z2942,Z2942⟩⟩,⟨⟨Z606,Z4566,Z606,Z606⟩,⟨Z1605,(R Z5381 u63 63),Z1605,Z1605⟩,⟨(R u45 Z2303 45),(R (R Z6598 u64 64) u94 94),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3298,(R (R Z7682 u24 24) u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,Z4861,Z932,Z932⟩,⟨Z1862,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R (R (R Z6977 u24 24) u70 70) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4000 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,Z5008,Z1105,Z1105⟩,⟨Z2047,Z5738,Z2047,Z2047⟩,⟨Z2787,(R (R Z7344 u16 16) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z463,(R (R Z4427 u26 26) u90 90),Z463,Z463⟩,⟨Z1423,Z5260,Z1423,Z1423⟩,⟨(R Z2202 u110 110),Z5853,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3042 107),(R (R Z7572 u24 24) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z637 45),Z4632,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1626,(R (R Z5432 u26 26) u90 90),Z1626,Z1626⟩,⟨(R u45 Z2331 45),(R Z6774 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,(R Z7776 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z980 87),(R Z4893 u63 63),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1886,(R (R (R Z5642 u26 26) u63 63) u90 90),Z1886,Z1886⟩,⟨Z2648,(R Z7022 u70 70),Z2648,Z2648⟩⟩,⟨⟨Z309,Z4078,Z309,Z309⟩,⟨(R u87 Z1191 87),Z5032,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2063,Z5761,Z2063,Z2063⟩,⟨(R u87 Z2833 87),(R (R Z7382 u16 16) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4456 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1467,(R Z5289 u124 124),Z1467,Z1467⟩,⟨(R u107 Z2230 107),(R (R Z6260 u16 16) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3125 45),(R (R Z7638 u24 24) u88 88),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R Z4720 u63 63),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5460,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2479,(R (R Z6821 u24 24) u88 88),Z2479,Z2479⟩,⟨Z3433,Z7835,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3800,Z158,Z158⟩,⟨Z1018,Z4943,Z1018,Z1018⟩,⟨Z1950,(R Z5679 u63 63),Z1950,Z1950⟩,⟨(R u49 Z2688 49),Z7146,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z343 87),Z4206,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1302 u90 90),Z5199,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2085,(R Z5785 u63 63),Z2085,Z2085⟩,⟨Z2877,(R (R Z7423 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z579,Z4486,Z579,Z579⟩,⟨(R Z1516 u94 94),(R (R Z5346 u26 26) u90 90),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2247 43),(R (R (R Z6460 u24 24) u88 88) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4781 u124 124),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1771,(R (R Z5587 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z6858,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4830 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),(R (R Z5609 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2551 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z187,Z3861,Z187,Z187⟩,⟨Z1076,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1076,Z1076⟩,⟨Z2009,(R Z5722 u124 124),Z2009,Z2009⟩,⟨Z2770,(R (R Z7323 u16 16) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4319 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1401,(R (R Z5239 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5828,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7502 u24 24) u88 88),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z610,Z4576,Z610,Z610⟩,⟨(R u87 Z1609 87),Z5392,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2312 45),(R Z6669 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 Z3306 126),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z957 u23 23),Z4869,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1867,(R (R Z5627 u26 26) u90 90),Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R (R (R (R Z6981 u24 24) u64 64) u70 70) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z251,Z4020,Z251,Z251⟩,⟨Z1115,Z5013,Z1115,Z1115⟩,⟨Z2051,Z5743,Z2051,Z2051⟩,⟨Z2818,(R Z7356 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4431 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1433,(R Z5265 u124 124),Z1433,Z1433⟩,⟨(R u43 Z2212 43),(R (R Z5861 u63 63) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3056,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3056,Z3056⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4656,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z5436 u26 26) u90 90),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6783,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3373,(R (R Z7790 u64 64) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R (R Z4902 u63 63) u124 124),Z989,Z989⟩,⟨Z1890,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1890,Z1890⟩,⟨Z2664,(R Z7062 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R Z325 u23 23),Z4104,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5038,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2067,(R Z5767 u63 63),Z2067,Z2067⟩,⟨Z2843,(R (R Z7391 u16 16) u64 64),Z2843,Z2843⟩⟩,⟨⟨Z533,(R (R (R Z4460 u26 26) u90 90) u124 124),Z533,Z533⟩,⟨Z1471,(R Z5302 u63 63),Z1471,Z1471⟩,⟨(R u107 Z2235 107),(R (R Z6290 u16 16) u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7646 u24 24) u88 88),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4739,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5476,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2483 u110 110),(R (R Z6825 u24 24) u88 88),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3439⟩⟩,⟨⟨⟨Z164,Z3816,Z164,Z164⟩,⟨Z1030,(R (R Z4953 u26 26) u90 90),Z1030,Z1030⟩,⟨Z1964,Z5687,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z7166 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z4216,Z353,Z353⟩,⟨Z1360,Z5203,Z1360,Z1360⟩,⟨Z2089,Z5792,Z2089,Z2089⟩,⟨(R Z2888 u88 88),(R (R Z7427 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z589,(R Z4512 u63 63),Z589,Z589⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z5351 u26 26) u63 63) u90 90),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2251 43),(R (R Z6474 u24 24) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3239,(R (R Z7667 u24 24) u88 88),Z3239,Z3239⟩⟩,⟨⟨Z813,Z4790,Z813,Z813⟩,⟨Z1777,(R (R Z5591 u26 26) u90 90),Z1777,Z1777⟩,⟨(R u113 Z2516 113),Z6869,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z904 u26 26),(R (R Z4834 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1847,(R (R Z5613 u26 26) u90 90),Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R Z6965 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z191,Z3866,Z191,Z191⟩,⟨(R u87 Z1083 87),Z4993,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2021,Z5728,Z2021,Z2021⟩,⟨(R u126 Z2774 126),(R (R (R (R Z7334 u16 16) u24 24) u88 88) u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u1 Z420 1),Z4328,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1410,(R (R Z5243 u26 26) u90 90),Z1410,Z1410⟩,⟨Z2175,(R (R Z5836 u63 63) u124 124),Z2175,Z2175⟩,⟨(R u126 Z2989 126),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z614,Z4600,Z614,Z614⟩,⟨(R u87 Z1613 87),(R Z5400 u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2322 109),(R Z6723 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R Z7722 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z962 u23 23),(R Z4875 u63 63),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1876,(R (R Z5632 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R (R Z7002 u70 70) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4048 u63 63),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5020 u63 63),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2055,(R Z5749 u63 63),Z2055,Z2055⟩,⟨(R u87 Z2822 87),(R (R Z7362 u16 16) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4440 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1456,(R Z5274 u124 124),Z1456,Z1456⟩,⟨(R u43 Z2222 43),(R (R Z5984 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3073 u64 64),(R Z7599 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4674,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1670,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1670,Z1670⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6801,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3395,Z7803,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,Z4927,Z997,Z997⟩,⟨(R u109 Z1918 109),Z5655,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2675 u124 124),(R (R (R Z7109 u24 24) u88 88) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z331,(R Z4117 u63 63),Z331,Z331⟩,⟨Z1254,(R Z5044 u124 124),Z1254,Z1254⟩,⟨Z2077,(R Z5771 u124 124),Z2077,Z2077⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7402 u94 94),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4468 u26 26) u63 63) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1477,(R (R Z5311 u63 63) u124 124),Z1477,Z1477⟩,⟨(R u107 Z2239 107),(R Z6366 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3150 109),(R (R Z7650 u24 24) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z758,(R Z4750 u63 63),Z758,Z758⟩,⟨Z1748,Z5489,Z1748,Z1748⟩,⟨(R u49 Z2496 49),Z6843,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3464⟩⟩,⟨⟨⟨Z175,Z3827,Z175,Z175⟩,⟨(R Z1037 u88 88),Z4962,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1970,(R Z5695 u124 124),Z1970,Z1970⟩,⟨(R u113 Z2720 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,Z4232,Z366,Z366⟩,⟨Z1384,(R (R Z5209 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2093,Z5798,Z2093,Z2093⟩,⟨(R Z2892 u88 88),(R (R Z7431 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z594,Z4534,Z594,Z594⟩,⟨Z1575,Z5367,Z1575,Z1575⟩,⟨(R u107 Z2272 107),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3258,(R (R Z7673 u24 24) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z817 78),(R (R Z4800 u26 26) u90 90),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1781,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2520 113),(R (R (R Z6905 u24 24) u70 70) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,(R Z4848 u63 63),Z921,Z921⟩,⟨Z1853,(R (R Z5618 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2575,(R (R (R (R Z6973 u24 24) u70 70) u88 88) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),(R Z3970 u63 63),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1101,(R Z5001 u63 63),Z1101,Z1101⟩,⟨Z2038,Z5733,Z2038,Z2038⟩,⟨(R u126 Z2778 126),(R (R (R Z7338 u16 16) u24 24) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4422 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1419,Z5250,Z1419,Z1419⟩,⟨Z2179,Z5843,Z2179,Z2179⟩,⟨(R u43 Z3007 43),(R Z7556 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z618,(R Z4612 u124 124),Z618,Z618⟩,⟨Z1617,(R Z5409 u124 124),Z1617,Z1617⟩,⟨(R u109 Z2326 109),(R (R (R Z6767 u16 16) u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3326,(R Z7758 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,(R Z4882 u63 63),Z970,Z970⟩,⟨Z1880,(R (R (R Z5637 u26 26) u63 63) u90 90),Z1880,Z1880⟩,⟨Z2639,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2639,Z2639⟩⟩,⟨⟨Z302,(R (R Z4070 u26 26) u90 90),Z302,Z302⟩,⟨(R u87 Z1187 87),(R Z5026 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2059,Z5755,Z2059,Z2059⟩,⟨(R u87 Z2829 87),(R Z7371 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4452 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5284 u63 63),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2226 107),(R (R Z6100 u64 64) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3077 u64 64),Z7612,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4696,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5449,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6813,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3417,(R Z7822 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3767,Z139,Z139⟩,⟨Z1004,(R Z4934 u124 124),Z1004,Z1004⟩,⟨(R u109 Z1931 109),(R Z5669 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2679 u124 124),(R (R Z7113 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u87 Z336 87),Z4194,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1293,(R (R Z5055 u63 63) u124 124),Z1293,Z1293⟩,⟨Z2081,(R Z5778 u63 63),Z2081,Z2081⟩,⟨Z2868,(R Z7414 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z557 107),Z4476,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1510,(R (R Z5342 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u43 Z2243 43),(R Z6448 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3189 126),(R (R (R Z7655 u24 24) u88 88) u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z775,Z4775,Z775,Z775⟩,⟨Z1756,(R Z5498 u63 63),Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z6851 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩⟩,⟨⟨⟨Z179,Z3831,Z179,Z179⟩,⟨Z1042,(R (R Z4980 u26 26) u90 90),Z1042,Z1042⟩,⟨(R Z1990 u110 110),(R Z5701 u63 63),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2746,(R (R (R Z7295 u16 16) u24 24) u88 88),Z2746,Z2746⟩⟩,⟨⟨Z384,(R Z4250 u63 63),Z384,Z384⟩,⟨Z1390,Z5214,Z1390,Z1390⟩,⟨Z2097,(R Z5804 u124 124),Z2097,Z2097⟩,⟨(R u113 Z2928 113),(R Z7455 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z602,(R Z4550 u63 63),Z602,Z602⟩,⟨(R u87 Z1600 87),Z5373,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2294 u124 124),Z6548,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3263,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z822,Z4806,Z822,Z822⟩,⟨(R u43 Z1801 43),(R (R Z5600 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2525 49),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34388 ok34388)
