import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s34507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358969585) (lf 6125057697579801018376) (lf 57349)) (node (lf 1035927981531660455) (lf 116553870237748) (lf 882798990016839722) (lf 1035927981531660455)) (node (lf 8486430125394151096454) (lf 1143997876692008984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 109957605818420) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325703) (lf 3309873) (lf 1153014972490792972) (lf 92919001325703)) (node (lf 34637904994343) (lf 1144030862041055267) (lf 1099005860212703288) (lf 34637904994343)) (node (lf 61028331806795) (lf 783718700582027304) (lf 61028331806795) (lf 61028331806795)) (node (lf 130307900154029) (lf 1135007169977778230) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745239183) (lf 3490139) (lf 8707610881700160389140) (lf 11745239183)) (node (lf 64325255864341) (lf 819734300642934800) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 11543511092) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363537) (lf 9150666030031676768320) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 31337759285257) (lf 918841536031588368) (lf 7231925407792333471780) (lf 31337759285257)) (node (lf 2064556) (lf 756688303771942936) (lf 2064556) (lf 2064556)) (node (lf 6241820749) (lf 1116988373153038382) (lf 6241820749) (lf 6241820749)) (node (lf 66527500640313) (lf 9372081032898448162936) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 873778601320824964) (lf 3227907) (lf 74770549178376) (lf 873778601320824964)) (node (lf 26940786647049) (lf 100062001127478) (lf 104457765847088) (lf 26940786647049)) (node (lf 114912455598217) (lf 7600977376260437671960) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 116554675683380) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379454317793297612932) (lf 3178809) (lf 140746884055052) (lf 7379454317793297612932)) (node (lf 131403384971431) (lf 1135043458626453624) (lf 1153051260938453072) (lf 131403384971431)) (node (lf 44535523156041) (lf 819747495050919976) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007367613317292) (lf 954873077803057210) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 26939175837705) (lf 3342697) (lf 8707664924895688933396) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 819734303461523472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038938879508502) (lf 138550008840250) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 1135017065582428232) (lf 16846315699) (lf 16846315699))) (node (node (lf 12819062927) (lf 864774695634100248) (lf 1153029267752779812) (lf 12819062927)) (node (lf 140200686117047) (lf 94568201322520) (lf 140200686117047) (lf 140200686117047)) (node (lf 827459) (lf 918829987938271278) (lf 827459) (lf 827459)) (node (lf 1153058410180968664) (lf 140751649538068) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 11074117765) (lf 3293455) (lf 8560226073697495678984) (lf 11074117765)) (node (lf 127554691580040) (lf 900827140743299136) (lf 1071986461069115440) (lf 127554691580040)) (node (lf 13893214411) (lf 9298113859841822457880) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 954863182198292534) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476885643) (lf 3522881) (lf 9002749776382260445198) (lf 11476885643)) (node (lf 62126769446959) (lf 9297843639466133225488) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 7379562412976084877352) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 138546787385402) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114358941221000) (lf 3375481) (lf 1153029266679037972) (lf 114358941221000)) (node (lf 66524816023607) (lf 7822284257551779889168) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 136350985551968) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028083) (lf 1144026463994642508) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 319523) (lf 878301994170105896) (lf 1071947978161651750) (lf 319523)) (node (lf 1597507) (lf 819738698689445912) (lf 1597507) (lf 1597507)) (node (lf 1089999768121016514) (lf 9372062977818008420398) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1711436586065756252) (lf 1071972721200316458) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 9002677717688710758412) (lf 13355835527)) (node (lf 128654538793098) (lf 112163273048140) (lf 1153035865762168882) (lf 128654538793098)) (node (lf 100344237589254090412032012) (lf 900814494748966952) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 8855337975369133785142) (lf 16040943787) (lf 16040943787))) (node (node (lf 774698310208405636) (lf 3440975) (lf 1153051256509267982) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 918828891647868944) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1080978823360118928) (lf 1144006672785342504) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856946257) (lf 8855355995265201438784) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 9002758795676143108132) (lf 83418980840614172431630340)) (node (lf 94300641405253634983526424) (lf 8855364976076177129488) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608356753915930) (lf 1144009971319865390) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800631) (lf 1117009263874277460) (lf 8523800631) (lf 8523800631))) (node (node (lf 125355869642884) (lf 139651064365182) (lf 9002866883166711824422) (lf 125355869642884)) (node (lf 117111747289221) (lf 7600878297068635340824) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 6442926132) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544365527102) (lf 134154579509304) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 548875) (lf 141304224751809) (lf 7674584199774221926408) (lf 548875)) (node (lf 1384489) (lf 13087014964) (lf 1153029268155433002) (lf 1384489)) (node (lf 57729259970569) (lf 7822284261949826400280) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 1144024264971190324) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 92918464454789) (lf 3227955) (lf 936825693676109836) (lf 92918464454789)) (node (lf 61027123601455) (lf 131948912312387) (lf 140753461166136) (lf 61027123601455)) (node (lf 100949364644900102929432590) (lf 819747494782468136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 9372026953419035902006) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892706443) (lf 3440993) (lf 765693304271880212) (lf 13892706443)) (node (lf 11363716797751741415444) (lf 918813493921480720) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9002984002601856041108) (lf 139649520484404) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419314385) (lf 918844281589432392) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268868744) (lf 79171280199696) (lf 8781451909986754379812) (lf 10268868744)) (node (lf 69823350956091) (lf 7822176175558769311768) (lf 69823350956091) (lf 69823350956091)) (node (lf 761933) (lf 864786792409727022) (lf 761933) (lf 761933)) (node (lf 13872496543862660726840) (lf 936823495659749384) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 801715504221143048) (lf 4630585349)) (node (lf 57727112224777) (lf 107215269134394) (lf 129749620293680) (lf 57727112224777)) (node (lf 128107132035209) (lf 9150503878454858579992) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 1144030862041055284) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1006739467) (lf 3326265) (lf 8707800028486463782924) (lf 1006739467)) (node (lf 105015105872015) (lf 6420151563962208682000) (lf 1153051262549065832) (lf 105015105872015)) (node (lf 53331750412361) (lf 8855256902879259574312) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 112156629106746) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473609) (lf 3309933) (lf 936830091722686484) (lf 3288473609)) (node (lf 135802505322663) (lf 9371765723749927010320) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728711) (lf 1135017068803883080) (lf 1728711) (lf 1728711)) (node (lf 66528306159669) (lf 9372081006510169096264) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1556622) (lf 918841536568459288) (lf 9003074047650059616292) (lf 1556622)) (node (lf 12819292335) (lf 1144008873553674264) (lf 12819292335) (lf 12819292335)) (node (lf 942187) (lf 9150512897748741242926) (lf 942187) (lf 942187)) (node (lf 8523833459) (lf 1098994318561935396) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221798021) (lf 3424537) (lf 1153035862943596552) (lf 13221798021)) (node (lf 58827831894059) (lf 107215269396544) (lf 855781789896474674) (lf 58827831894059)) (node (lf 13893197963) (lf 1134990677303361560) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 1135007169977466934) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5167489035) (lf 3293509) (lf 1153014972625010702) (lf 5167489035)) (node (lf 62126769446929) (lf 6715371526736136437776) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912858317001) (lf 8855301938875533361192) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485231) (lf 1144050653250650170) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403094675) (lf 3473785) (lf 1153049057888632852) (lf 10403094675)) (node (lf 35737953542185) (lf 9298023783451228373008) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368537) (lf 1135043457082949752) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028053) (lf 8855392031758801862734) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10773132748219717271556) (lf 1080971124227833896) (lf 7674647266661679644710) (lf 10773132748219717271556)) (node (lf 1663171) (lf 918817891967991832) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 927841584031383604) (lf 7047258181) (lf 7047258181)) (node (lf 16980599029) (lf 140748897640490) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 40133852209159) (lf 3260711) (lf 6567779557548658819084) (lf 40133852209159)) (node (lf 15906218155) (lf 1144026468625399884) (lf 1153051258925187122) (lf 15906218155)) (node (lf 112713566560397) (lf 94569275064360) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 8855355989767643299894) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401540) (lf 3375445) (lf 6567779561946705330196) (lf 918828891648401540)) (node (lf 16241836211) (lf 1116987275252531216) (lf 16241836211) (lf 16241836211)) (node (lf 679955) (lf 95669054767150) (lf 679955) (lf 679955)) (node (lf 62129856716849) (lf 7822347334334842257472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954846693886673028) (lf 3506559) (lf 9002776810074652622884) (lf 954846693886673028)) (node (lf 34638576050203) (lf 9150539902853831098384) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810587) (lf 7822239238048180518958) (lf 1810587) (lf 1810587)) (node (lf 16712130791) (lf 9298239993616737894484) (lf 16712130791) (lf 16712130791))) (node (node (lf 56628540203047) (lf 878307492130979886) (lf 8781587019075087368230) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 9150404799263056248856) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 139646432919604) (lf 16443547813) (lf 16443547813)) (node (lf 141304358953151) (lf 1071984262045827155) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1204357) (lf 1157564759124410560) (lf 747672308155727880) (lf 1204357)) (node (lf 57727112241189) (lf 139651063988276) (lf 1153051258388316202) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 9298023787849274884120) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 1080976068271767604) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110512261111941) (lf 3506485) (lf 801717703244398604) (lf 110512261111941)) (node (lf 34637770743823) (lf 136352529055840) (lf 1153035866970128452) (lf 34637770743823)) (node (lf 131405532717199) (lf 918826688061014056) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 927847081589604410) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7600842263877932630150) (lf 3162467) (lf 81367618945044) (lf 7600842263877932630150)) (node (lf 65424767508531) (lf 1080943082922737680) (lf 65424767508531) (lf 65424767508531)) (node (lf 974937) (lf 1144014372453990454) (lf 974937) (lf 974937)) (node (lf 1153054011731804368) (lf 8855365006862502707272) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14496768136) (lf 1135014318145765392) (lf 936838887815708708) (lf 14496768136)) (node (lf 34638576148527) (lf 783720903363379224) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 7600959373956556062766) (lf 16980353229) (lf 16980353229)) (node (lf 141303956283625) (lf 1098994316951322636) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 936823494652919816) (lf 2483200005)) (node (lf 57728185999369) (lf 116561319460922) (lf 140750642249776) (lf 57728185999369)) (node (lf 8560262138234951729288) (lf 927825092565123096) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 139646433230900) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5033517067) (lf 3506491) (lf 9003074034455920082956) (lf 5033517067)) (node (lf 855780147877691534) (lf 7084234350616960499728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412305) (lf 900812289283145768) (lf 53331750412305) (lf 53331750412305)) (node (lf 61029808201775) (lf 1117005965339246650) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 114908697059469) (lf 3375473) (lf 1098959680723943444) (lf 114908697059469)) (node (lf 135252682399910) (lf 79171280125968) (lf 135252682399910) (lf 135252682399910)) (node (lf 1777753) (lf 113261241172046) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 954875277631717452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 794649) (lf 83569326710808) (lf 765703199339659302) (lf 794649)) (node (lf 1144019871287656622) (lf 7084333434206809341976) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990885) (lf 8855392014166615818286) (lf 1990885) (lf 1990885)) (node (lf 17114833147) (lf 116009885630506) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 1152999579327774732) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 1135014321366990912) (lf 1062947375842525234) (lf 10994736874783047434250)) (node (lf 59928551710789) (lf 9372026936926361485336) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 7600923349557583544374) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797105876965343236) (lf 3424585) (lf 8781451897892126474254) (lf 9887797105876965343236)) (node (lf 11216124835161333678096) (lf 7822176171160722800656) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 114912858284177) (lf 9150503887250951602216) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372026984762366017742) (lf 900825485033406528) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1220629) (lf 3375485) (lf 1153052356423565332) (lf 1220629)) (node (lf 66524279119913) (lf 900799096754339856) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117012018828214424) (lf 95661404356654) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 1135043461982863572) (lf 1080977167783559246) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10773348927598900822020) (lf 11543273524) (lf 855775192826708006) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 1080947480969248792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1116992771199516724) (lf 7315693605) (lf 7315693605)) (node (lf 17249050845) (lf 97862105366578) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 79790579942186610048679940) (lf 3195179) (lf 8781388846397831544844) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 1135020368882270286) (lf 1044939574134423608) (lf 130303739076749)) (node (lf 121510062301325) (lf 1144008874627416104) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429788193594314408036) (lf 8855364996966898057270) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 43433863536647) (lf 3490133) (lf 8781388850795878055956) (lf 43433863536647)) (node (lf 31339638579237) (lf 6715398548333900709904) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 1135002775152721966) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 954868680561950784) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 116558434312324) (lf 878297594512916496) (lf 936838887815643172) (lf 116558434312324)) (node (lf 11585104751532957909018) (lf 1116971880478933008) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056395) (lf 9297978763947629002798) (lf 2056395) (lf 2056395)) (node (lf 17114783975) (lf 9372081013107238862932) (lf 17114783975) (lf 17114783975))) (node (node (lf 88859811084653856798556166) (lf 1080971124630487086) (lf 1153052357631524902) (lf 88859811084653856798556166)) (node (lf 4899528711) (lf 900803493190123544) (lf 4899528711) (lf 4899528711)) (node (lf 7047274535) (lf 954868679756480564) (lf 7047274535) (lf 7047274535)) (node (lf 1153061709118619886) (lf 7674485120582419595272) (lf 1153061709118619886) (lf 1153061709118619886))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 8560036922513145774088) (lf 1597575)) (node (lf 31338833174537) (lf 918841538581725238) (lf 1062947375842476080) (lf 31338833174537)) (node (lf 128107132035271) (lf 8855337958876459368472) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807456308923179341512744) (lf 954876376337989684) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261243017) (lf 3424567) (lf 1153019370537369612) (lf 110512261243017)) (node (lf 91277957943850287122137102) (lf 139651063988320) (lf 8707908152260916215888) (lf 91277957943850287122137102)) (node (lf 1071971074416656526) (lf 1080956277062271016) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9298240007368016167084) (lf 1116998268757737530) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1140973577) (lf 3178857) (lf 1098959680723877908) (lf 1140973577)) (node (lf 34638307680295) (lf 819734300911386640) (lf 34638307680295) (lf 34638307680295)) (node (lf 679959) (lf 116559775957050) (lf 679959) (lf 679959)) (node (lf 16577896691) (lf 9298113886230101524552) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 83567380430872) (lf 1098968476816965668) (lf 1269907)) (node (lf 11732417495893935570990) (lf 900814493675225112) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1040479) (lf 9150485876150976970798) (lf 1040479) (lf 1040479)) (node (lf 1153058410315284712) (lf 950352989795991572) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 10000343173) (lf 3195149) (lf 140746615619592) (lf 10000343173)) (node (lf 128104447402121) (lf 131954482479162) (lf 140751447654448) (lf 128104447402121)) (node (lf 5302231115) (lf 9371873814539030609944) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 1144050653250650164) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3375425) (lf 1153002877996924942) (lf 13624254603)) (node (lf 35737416622121) (lf 7822104113566684741648) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535388905489) (lf 1080956277062320168) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090831) (lf 1135023662652096570) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936828446616682632) (lf 3178869) (lf 9002866873271107174420) (lf 936828446616682632)) (node (lf 31339772813337) (lf 1143993478645497872) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385241) (lf 1117009267364134996) (lf 5973385241) (lf 5973385241)) (node (lf 68727329300533) (lf 9371900864724097204300) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 6509764625) (lf 1135014318682636312) (lf 91263223595046) (lf 6509764625)) (node (lf 4362543153) (lf 783709904489005080) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 1080959575597514798) (lf 1892547) (lf 1892547)) (node (lf 17114816747) (lf 950367284923760682) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 666609714423037964) (lf 9597689991)) (node (lf 95669055742090) (lf 1080973874818842696) (lf 9002866889763781591090) (lf 95669055742090)) (node (lf 59928820162573) (lf 94569274703912) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 9150449851752004452406) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 3457357) (lf 1098956382189060110) (lf 95117487743109)) (node (lf 32439150206995) (lf 9371702673355143708688) (lf 32439150206995) (lf 32439150206995)) (node (lf 132505178579089) (lf 9371900844932887904296) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762097385646) (lf 9371846814931498893376) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801155093) (lf 3473789) (lf 747687701855387684) (lf 46732801155093)) (node (lf 66524816023577) (lf 918813495263854608) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007699) (lf 927837185984856110) (lf 1007699) (lf 1007699)) (node (lf 2023543) (lf 9298276019115222040654) (lf 2023543) (lf 2023543))) (node (node (lf 94569275629700) (lf 11543511107) (lf 1071947978161717286) (lf 94569275629700)) (node (lf 112713432342661) (lf 819738698957897752) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 109955995090996) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345131228) (lf 1062965522482430002) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 79791760605869320014209028) (lf 3457327) (lf 7010510422517748121612) (lf 79791760605869320014209028)) (node (lf 26941189349415) (lf 116561319559252) (lf 1044949469739221048) (lf 26941189349415)) (node (lf 8707800064226900869260) (lf 7084333443002902364200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 9298113876334496874550) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113809185431691) (lf 3539287) (lf 6567788569145960087572) (lf 113809185431691)) (node (lf 64324987412517) (lf 783705506442493968) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 109962706092084) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 9371900858127027437632) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1253401) (lf 864770297587589136) (lf 1098968476816900132) (lf 1253401)) (node (lf 16980123821) (lf 9298275985030361579536) (lf 16980123821) (lf 16980123821)) (node (lf 6510321749) (lf 918829986595946542) (lf 6510321749) (lf 6510321749)) (node (lf 2039929) (lf 1135043453861691488) (lf 2039929) (lf 2039929))) (node (node (lf 100616656707719) (lf 107215269134388) (lf 801734195918815274) (lf 100616656707719)) (node (lf 13893181639) (lf 83569326637080) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 1144019866924613684) (lf 16577798375) (lf 16577798375)) (node (lf 1148555360443678910) (lf 7674512142180183867400) (lf 1148555360443678910) (lf 1148555360443678910)))))) (node (node (node (node (node (lf 90117) (lf 141304358969537) (lf 738665108900970504) (lf 90117)) (node (lf 1035923583082487942) (lf 116561319460916) (lf 1071950177184972842) (lf 1035923583082487942)) (node (lf 1646665) (lf 7379562404179991855128) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1080973869248479284) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370119) (lf 3326257) (lf 801717702841729036) (lf 110511187370119)) (node (lf 26941189316623) (lf 1144030862041055299) (lf 140753058463800) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 9150368779262130241576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 1144014369366736950) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892722831) (lf 3318163) (lf 8781397857995132813332) (lf 13892722831)) (node (lf 64324987297813) (lf 79168729939984) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 131952938975284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347177) (lf 9372062987713613070400) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410057) (lf 927848735286345744) (lf 7674647265562168016932) (lf 3825410057)) (node (lf 1564735) (lf 6715371531134182948888) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 1144009971319914542) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466164312) (lf 950352988990685192) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1089541) (lf 3252619) (lf 936823494652854280) (lf 1089541)) (node (lf 57727649128485) (lf 107214598307894) (lf 107756703383600) (lf 57727649128485)) (node (lf 128107668906181) (lf 7822338305145354944536) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 1080980466318344244) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767399558) (lf 3211577) (lf 8707718963693170966540) (lf 7379454317793767399558)) (node (lf 105015105904783) (lf 1144052856904466556) (lf 1153052360450097232) (lf 105015105904783)) (node (lf 53331750412365) (lf 7084369471799921393704) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 109957605818426) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 3178861) (lf 9002812830075578630164) (lf 44531361882121)) (node (lf 105015642841255) (lf 8855256889685120040976) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 139649520484410) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 1144024264971386952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261710) (lf 864774695835664408) (lf 9002947946860493013028) (lf 1261710)) (node (lf 12953575599) (lf 1080958478770372632) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 7822347324439237607470) (lf 876647) (lf 876647)) (node (lf 2056315) (lf 950352990869733412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221601413) (lf 3391763) (lf 8707800026287440527368) (lf 13221601413)) (node (lf 127554691563656) (lf 918841539252813888) (lf 140753326932016) (lf 127554691563656)) (node (lf 15772262603) (lf 9371900836136794882072) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063144) (lf 100062001053750) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624500363) (lf 3547567) (lf 1153011674090078222) (lf 13624500363)) (node (lf 62125695688721) (lf 9371630615761105649680) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750363153) (lf 7527136365566029725736) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735727) (lf 139646433230906) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 3408249) (lf 9002947938064399990804) (lf 1204243)) (node (lf 31339772715033) (lf 864770299735310352) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901657) (lf 138550008840288) (lf 8120901657) (lf 8120901657)) (node (lf 136905641320661) (lf 9372026965513663807564) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 352291) (lf 107213658472488) (lf 140748628820006) (lf 352291)) (node (lf 565315) (lf 83566776451096) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 9372080992216517935150) (lf 1876069) (lf 1876069)) (node (lf 1711436586065690716) (lf 1098994318964588586) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 1153002877862707212) (lf 13356032135)) (node (lf 11611234469) (lf 1080976073842098252) (lf 9003056040948131495986) (lf 11611234469)) (node (lf 100344827939109294114947084) (lf 918828893258481704) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 9298059833138968330294) (lf 16846250155) (lf 16846250155))) (node (node (lf 918813498284261508) (lf 3457359) (lf 1153052356020912142) (lf 918813498284261508)) (node (lf 92487031319406406267060242) (lf 954857688666898448) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1080978823360086160) (lf 9298275998224501112872) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129856946225) (lf 9150503900445091135552) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235091) (lf 3408255) (lf 1153012775078117412) (lf 117108257235091)) (node (lf 94300641436780481776779288) (lf 9150512881256066826256) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1810643) (lf 819750793585803310) (lf 1810643) (lf 1810643)) (node (lf 7986798647) (lf 1135023662652194900) (lf 7986798647) (lf 7986798647))) (node (node (lf 1368103) (lf 107214061076526) (lf 1153025969352065062) (lf 1368103)) (node (lf 8412670172896167502018) (lf 7822239225953552613400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 131948912001076) (lf 15906676933) (lf 15906676933)) (node (lf 14093884494345342271550) (lf 17180549176) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224686273) (lf 8560027915313891016712) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 131954482479156) (lf 1153035865225297962) (lf 26940786663461)) (node (lf 57729796874249) (lf 864774697781821464) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243881) (lf 927853678659469364) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 110510650499205) (lf 3375413) (lf 1062926485121531916) (lf 110510650499205)) (node (lf 61026184060943) (lf 131954482479200) (lf 140753863868472) (lf 61026184060943)) (node (lf 100949364644899552838074382) (lf 92362869473320) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 9298276005921082507318) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745222791) (lf 3473761) (lf 9002776801278559600660) (lf 11745222791)) (node (lf 1499191) (lf 927820693310439440) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 954863188104085558) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837160) (lf 8855355999663247949896) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118757524668552) (lf 107212048171024) (lf 9002812838871671652388) (lf 118757524668552)) (node (lf 35738356211759) (lf 756688306724732952) (lf 35738356211759) (lf 35738356211759)) (node (lf 1024093) (lf 8855301942174068244526) (lf 1024093) (lf 1024093)) (node (lf 13872496542763149099064) (lf 950340894631034892) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 7674647250169005228040) (lf 1409392645)) (node (lf 31339370061833) (lf 109964249595962) (lf 130849266139184) (lf 31339370061833)) (node (lf 8560262142083443769540) (lf 9298077831044803428376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 131948912312372) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885787659) (lf 3359035) (lf 1153035863212032012) (lf 2885787659)) (node (lf 131404458746023) (lf 684626311687372816) (lf 1153052362060709992) (lf 131404458746023)) (node (lf 62127843434569) (lf 9150404808059149271080) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574767) (lf 954876376337989690) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44533509398537) (lf 3342701) (lf 1044916484390191124) (lf 44533509398537)) (node (lf 104465887019174) (lf 864770297587777552) (lf 104465887019174) (lf 104465887019174)) (node (lf 2023635) (lf 1144024268058640456) (lf 2023635) (lf 2023635)) (node (lf 68727329415221) (lf 7822347340931912024140) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12751945870) (lf 927848735823216664) (lf 1153051257985663012) (lf 12751945870)) (node (lf 140200551833775) (lf 783709901536215064) (lf 140200551833775) (lf 140200551833775)) (node (lf 106994141370981130044981282) (lf 9298086850338686091310) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8523833403) (lf 140751649669156) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 1153052355618258952) (lf 7231862348606289805445)) (node (lf 58827831861259) (lf 1080971125838446656) (lf 882803388063350834) (lf 58827831861259)) (node (lf 8634004080183119200394) (lf 1143997876692320280) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052578913616040) (lf 1144014369366425654) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1140957189) (lf 3342661) (lf 1098956382188994574) (lf 1140957189)) (node (lf 11215908654132681310224) (lf 756683906128085008) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 132505178595533) (lf 9150449844055423057960) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 7527172407557188288576) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013707411) (lf 3506553) (lf 8781713109969049321492) (lf 12013707411)) (node (lf 35737953542169) (lf 9371810759746200797200) (lf 35737953542169) (lf 35737953542169)) (node (lf 16711885001) (lf 1144050656337707128) (lf 16711885001) (lf 16711885001)) (node (lf 136905641205973) (lf 9150539936938691559502) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10773348927599102173218) (lf 1116999921246863400) (lf 8781451911086266007590) (lf 10773348927599102173218)) (node (lf 1613893) (lf 927825091356950552) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 954863182198259764) (lf 7047258149) (lf 7047258149)) (node (lf 16980599021) (lf 127550328823856) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 40134925950983) (lf 3326247) (lf 738667308461096972) (lf 40134925950983)) (node (lf 130303739125901) (lf 954876383787122766) (lf 9003083062545895768114) (lf 130303739125901)) (node (lf 130305886871693) (lf 1080958479844114472) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930667) (lf 9298077847537477845046) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3391829) (lf 738671706507608084) (lf 1171471)) (node (lf 133053122240658) (lf 1135001673762045968) (lf 133053122240658) (lf 133053122240658)) (node (lf 1745107) (lf 95669054816302) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 927847082797678656) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 116558434312338) (lf 3539327) (lf 1153014974101405732) (lf 116558434312338)) (node (lf 67624193450027) (lf 9298113855443775946768) (lf 67624193450027) (lf 67624193450027)) (node (lf 1728715) (lf 819750796135940142) (lf 1728715) (lf 1728715)) (node (lf 16712130743) (lf 9372026969911710318676) (lf 16712130743) (lf 16712130743))) (node (node (lf 56628540137479) (lf 900827139535339566) (lf 1153035864956862502) (lf 56628540137479)) (node (lf 8412670172895966150788) (lf 9297978751853001097240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 900825483422728244) (lf 15369543845) (lf 15369543845)) (node (lf 141304358887615) (lf 1099008065611399276) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1597573) (lf 1157564759124345024) (lf 747672308692598792) (lf 1597573)) (node (lf 31339370061863) (lf 107214597996598) (lf 97860293378096) (lf 31339370061863)) (node (lf 99135754527527676485861384) (lf 9371810764144247308312) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 1117004865827602484) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92919001391241) (lf 3522869) (lf 8707664920497642422284) (lf 92919001391241)) (node (lf 61026049810447) (lf 138551552344160) (lf 1153049061109858372) (lf 61026049810447)) (node (lf 131405532684431) (lf 927833887449972776) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307497500845) (lf 954868679756480570) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1187857) (lf 3228003) (lf 855765297221992468) (lf 1187857)) (node (lf 34638441930791) (lf 1116971880478572560) (lf 34638441930791) (lf 34638441930791)) (node (lf 729111) (lf 109962706092090) (lf 729111) (lf 729111)) (node (lf 1153054011597586640) (lf 954873078608461896) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1269787) (lf 1144021517400522768) (lf 1044925280483213348) (lf 1269787)) (node (lf 69823216705591) (lf 94568200962072) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553297895628) (lf 7822320302841473335342) (lf 138553297895628) (lf 138553297895628)) (node (lf 141303956283609) (lf 140746884276236) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 1044909887320424456) (lf 4630683653)) (node (lf 89464347826477860678582280) (lf 6442926115) (lf 1044949469739221040) (lf 89464347826477860678582280)) (node (lf 8560262142083443769480) (lf 8855364980474223640600) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 1117024657037197364) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9597722763) (lf 3522875) (lf 1153051256375050252) (lf 9597722763)) (node (lf 1071961176664260774) (lf 7379382255796850196496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434513) (lf 918826688061063208) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826438094895) (lf 116554675683386) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114908697059465) (lf 3457393) (lf 140747420925972) (lf 114908697059465)) (node (lf 1107989974220161190) (lf 1080943082922786832) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288981) (lf 1135020367338766414) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867061) (lf 8855392030659290234956) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 532497) (lf 107212585041944) (lf 8781415882289246978086) (lf 532497)) (node (lf 1581121) (lf 7379481339386699038744) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 9150539919346505515054) (lf 1876163) (lf 1876163)) (node (lf 16980599027) (lf 950357389318963242) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617368583) (lf 3490077) (lf 6124985642184786214924) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 1144021520621748288) (lf 1098976173398360114) (lf 10994736881380117200906)) (node (lf 59928551710733) (lf 9298275989428408090648) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960491) (lf 7822284278442500816950) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743115) (lf 3457353) (lf 9002812826777043746830) (lf 95117487743115)) (node (lf 11216124835161333628944) (lf 756683908678221840) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132505178595473) (lf 954855486422417448) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017710) (lf 8855337980866691924032) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5704425491) (lf 3391869) (lf 1153055654958497812) (lf 5704425491)) (node (lf 66524279119897) (lf 8855337954478412857360) (lf 66524279119897) (lf 66524279119897)) (node (lf 761931) (lf 864786790262145070) (lf 761931) (lf 761931)) (node (lf 1117027414004498644) (lf 1117005965339394126) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 95119098552453) (lf 13087637556) (lf 936839987327336486) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 1116976278525083672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1135007169977434164) (lf 7852564549) (lf 7852564549)) (node (lf 16980549869) (lf 116010422566962) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 79791760605864921497911300) (lf 3244331) (lf 9002749775282748817420) (lf 79791760605864921497911300)) (node (lf 15906218125) (lf 1144027568137027662) (lf 1071961172301299768) (lf 15906218125)) (node (lf 130305886822541) (lf 783718697629237288) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749317144652) (lf 954863183003811894) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9961448974183116652550) (lf 3539285) (lf 9002749779680795328532) (lf 9961448974183116652550)) (node (lf 31339638579221) (lf 783705503892357136) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 1144009974407479342) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 8855392024062220468288) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3691192343) (lf 107212047810576) (lf 1044925280483147812) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 1134986279256850448) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1663131) (lf 9371765740242601426990) (lf 1663131) (lf 1663131)) (node (lf 17114783927) (lf 1117024657037197408) (lf 17114783927) (lf 17114783927))) (node (node (lf 88859811120682653817520134) (lf 1135014320159031342) (lf 1153055656166457382) (lf 88859811120682653817520134)) (node (lf 6912860231) (lf 918817891968040984) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 105559559241780) (lf 7449927719) (lf 7449927719)) (node (lf 1153061709118619838) (lf 6272559592575707807752) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1153012773199069192) (lf 1204363)) (node (lf 57728185999399) (lf 927848737836482614) (lf 1071954575231434800) (lf 57728185999399)) (node (lf 114912455614601) (lf 9150485864056349065240) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 113256140750900) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 6198790635083801870468) (lf 3473719) (lf 1062926485121597452) (lf 6198790635083801870468)) (node (lf 91277957943849737030778894) (lf 1117024662070427760) (lf 8781695128555888640080) (lf 91277957943849737030778894)) (node (lf 1071971074416623758) (lf 1116985074618105896) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8855504637150434525356) (lf 1135012667535654970) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 26939175854089) (lf 3211625) (lf 140747420860436) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 7084369458605781860368) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974943) (lf 11543511098) (lf 974943) (lf 974943)) (node (lf 16846332147) (lf 9371900862525073948744) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269899) (lf 107212584681496) (lf 140748494667812) (lf 1269899)) (node (lf 11732696719620923899950) (lf 918828892184739864) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 12986944728738600517712) (lf 9371846805035894243374) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153058410315284696) (lf 116008409301012) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 7674701293364533772296) (lf 11074084997)) (node (lf 128104447385737) (lf 136352529055802) (lf 1062977062656868400) (lf 128104447385737)) (node (lf 5167996939) (lf 954846690329395224) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803241) (lf 1144052852273938484) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403045515) (lf 3408193) (lf 738668407435853838) (lf 10403045515)) (node (lf 26941189333009) (lf 684626314640162832) (lf 26941189333009) (lf 26941189333009)) (node (lf 62128917192781) (lf 1116985074618155048) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 1144030862041055290) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 936828446616682632) (lf 3309941) (lf 1153025968144105492) (lf 936828446616682632)) (node (lf 66524279136309) (lf 7379562399781945344016) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288969) (lf 1135023665873649748) (lf 6510288969) (lf 6510288969)) (node (lf 68727329169461) (lf 1080976068271931468) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6510092313) (lf 1144021517937393688) (lf 936839987327270950) (lf 6510092313)) (node (lf 1441187619047669808) (lf 9150368770466037219352) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 1116988373153349678) (lf 1990891) (lf 1990891)) (node (lf 1144052860663513322) (lf 950373881993625642) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 7010429357724455305228) (lf 11208302727)) (node (lf 128654538801323) (lf 1135017070347386952) (lf 9002893911361545863218) (lf 128654538801323)) (node (lf 59929625468997) (lf 819749701456150568) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 9371810780636921724982) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 3490125) (lf 140747018272782) (lf 112709673787525)) (node (lf 63225878454323) (lf 94567664091152) (lf 63225878454323) (lf 63225878454323)) (node (lf 132505178546321) (lf 1080956277062631464) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372022478413690945710) (lf 7600977398250670227520) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3556941829) (lf 3506557) (lf 7010510435711887654948) (lf 3556941829)) (node (lf 66524279021593) (lf 8855355968876922372112) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007691) (lf 954858784151732270) (lf 1007691) (lf 1007691)) (node (lf 8121147507) (lf 9372062995410194464846) (lf 8121147507) (lf 8121147507))) (node (node (lf 125355869667493) (lf 13087637600) (lf 1098969576328593446) (lf 125355869667493)) (node (lf 125908377215173) (lf 7084369463003828371480) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 112155286782004) (lf 16443580645) (lf 16443580645)) (node (lf 2089087) (lf 1098994319501459506) (lf 2089087) (lf 2089087)))) (node (node (node (lf 84122371432583) (lf 3178801) (lf 8707610877302113878028) (lf 84122371432583)) (node (lf 34637904994347) (lf 1080980471888609364) (lf 1071971067906097208) (lf 34637904994347)) (node (lf 8707854109071898132620) (lf 7379481348182792060968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 9371900852629469298742) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956871) (lf 3359067) (lf 747678905762365460) (lf 9731956871)) (node (lf 64324987412501) (lf 9150368766067990708240) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 112161729380404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 1080969471202164800) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759301641) (lf 864770297789153296) (lf 140748494602276) (lf 31337759301641)) (node (lf 1573036) (lf 9372062961325334003728) (lf 1573036) (lf 1573036)) (node (lf 6510321741) (lf 927837185984905262) (lf 6510321741) (lf 6510321741)) (node (lf 66528440295481) (lf 1144050653250650208) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 127005875314855) (lf 109964249595956) (lf 8781451913285289263146) (lf 127005875314855)) (node (lf 15503794375) (lf 1080947480969297944) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 918844280247222324) (lf 15638257863) (lf 15638257863)) (node (lf 141304359002361) (lf 8707529810309797806088) (lf 141304359002361) (lf 141304359002361)))))) (node (node (node (node (node (lf 90119) (lf 141304358904001) (lf 6567779555349635563528) (lf 90119)) (node (lf 1035927981128999046) (lf 6442876963) (lf 1098971775351849002) (lf 1035927981128999046)) (node (lf 57729796874309) (lf 7527136356769936703512) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1117002666804314164) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261111943) (lf 3162419) (lf 76969572433932) (lf 110512261111943)) (node (lf 61026184060967) (lf 1144030866671910996) (lf 1099008059235991608) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 9297942731852075089960) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 9150666024534118629430) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113811198713999) (lf 3375457) (lf 1153012774004375572) (lf 113811198713999)) (node (lf 11363446580124630417428) (lf 864770297587728400) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8117540287063797563540) (lf 136350985551924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 7600977402648716738632) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84628054252196339615170568) (lf 954870333050617872) (lf 8560090981101837107236) (lf 84628054252196339615170568)) (node (lf 35738356244535) (lf 7084306412609045069848) (lf 35738356244535) (lf 35738356244535)) (node (lf 761941) (lf 7527136368864564609070) (lf 761941) (lf 761941)) (node (lf 13872496543863466164280) (lf 936823494854443016) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 872488965) (lf 3285391) (lf 1044909887320358920) (lf 872488965)) (node (lf 31338833158153) (lf 1080971125167358006) (lf 114354578456624) (lf 31338833158153)) (node (lf 128106595131529) (lf 918817893310365720) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 1117009263874179124) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454317793767399556) (lf 3227961) (lf 8781505939988143390732) (lf 7379454317793767399556)) (node (lf 131404458746027) (lf 6198790635077291409424) (lf 1153055658985029712) (lf 131404458746027)) (node (lf 62127843434573) (lf 7822239234749645635624) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929871) (lf 1080973869248479290) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473613) (lf 3195245) (lf 1153019371074240532) (lf 3288473613)) (node (lf 135802505322675) (lf 9150404794865009737744) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777863) (lf 927851485944463432) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 9298276015816687157320) (lf 2007157) (lf 2007157))) (node (node (lf 1556634) (lf 878307490654584856) (lf 1153035864822644772) (lf 1556634)) (node (lf 140200686117039) (lf 1116987275789402136) (lf 140200686117039) (lf 140200686117039)) (node (lf 942183) (lf 927837187193028654) (lf 942183) (lf 942183)) (node (lf 8523849851) (lf 950357388916310052) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074183301) (lf 3424531) (lf 8781587002582412951560) (lf 11074183301)) (node (lf 1400875) (lf 927848738507571264) (lf 140753461166128) (lf 1400875)) (node (lf 13758980235) (lf 1080947480969609240) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1080963973643714614) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 8781397854696597929998) (lf 7453250302387237781643)) (node (lf 62126769446953) (lf 774711504548462608) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843385361) (lf 7822284270745919422504) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507191861423) (lf 1117024657037197370) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3422724115) (lf 3424633) (lf 1153035863748902932) (lf 3422724115)) (node (lf 66524279136297) (lf 8855301925681393827856) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368585) (lf 139649520484448) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576213) (lf 9298276018015710412876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 417827) (lf 878307491728326696) (lf 801731996895559718) (lf 417827)) (node (lf 1614019) (lf 864774695634239512) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 100059450884148) (lf 7315726437) (lf 7315726437)) (node (lf 1711436585663037532) (lf 140748897542186) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 891803995215036551) (lf 3211559) (lf 6125057699778824273932) (lf 891803995215036551)) (node (lf 95119232770189) (lf 1117004870861127756) (lf 1153049059901898802) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 927836092513239080) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 7822338321638029361206) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891648401546) (lf 3490127) (lf 6125057704176870785044) (lf 918828891648401546)) (node (lf 133602945163411) (lf 94567664451600) (lf 133602945163411) (lf 133602945163411)) (node (lf 1080978823225868432) (lf 9372062974519473537064) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129856913489) (lf 9298077853035035983936) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235077) (lf 3441023) (lf 6567806592340562624548) (lf 117108257235077)) (node (lf 94300641436780481642561560) (lf 954842292282884112) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1810635) (lf 7379517380278345973806) (lf 1810635) (lf 1810635)) (node (lf 16712130803) (lf 1144030862041153620) (lf 16712130803) (lf 16712130803))) (node (node (lf 30239724216359) (lf 878301994572759086) (lf 1153029267886997542) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 819738701508034584) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 136347495383092) (lf 15906676901) (lf 15906676901)) (node (lf 115457101795695841518534718) (lf 17181597752) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1106053) (lf 141303956250817) (lf 9002749773083725561864) (lf 1106053)) (node (lf 31338833174565) (lf 136352529055796) (lf 8781695107665167712298) (lf 31338833174565)) (node (lf 99135754527527676485877828) (lf 8855301930079440338968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500755017) (lf 954875276826345524) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 92919001325701) (lf 3391797) (lf 1071933684510490636) (lf 92919001325701)) (node (lf 25841409253391) (lf 136347495694371) (lf 8781587032269226901566) (lf 25841409253391)) (node (lf 131405666967751) (lf 864783491727261736) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057627309) (lf 900825483422728250) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13892706439) (lf 3490145) (lf 1153014973027663892) (lf 13892706439)) (node (lf 34638441930803) (lf 954842291477315600) (lf 34638441930803) (lf 34638441930803)) (node (lf 729171) (lf 100067101638710) (lf 729171) (lf 729171)) (node (lf 1085498367919587536) (lf 7822347338732888768584) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14496768148) (lf 1080971122617221136) (lf 1153019372147982372) (lf 14496768148)) (node (lf 69823350956087) (lf 9150341748868272947224) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 9150449847353957941294) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554793) (lf 950352989259120652) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 9002812823478508863496) (lf 2483134469)) (node (lf 57728186064937) (lf 112163272884282) (lf 134148203675696) (lf 57728186064937)) (node (lf 7969930299079227113608) (lf 9371864807339775852568) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 136347495694388) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033271307) (lf 3391803) (lf 1153049057351761932) (lf 5033271307)) (node (lf 131403384938639) (lf 6715299469142098378768) (lf 1153055660595642472) (lf 131403384938639)) (node (lf 44535523123217) (lf 9297978760649094119464) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856700463) (lf 113256140750906) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5436219409) (lf 3162479) (lf 1062930883168108564) (lf 5436219409)) (node (lf 135252682399922) (lf 918813493921529872) (lf 135252682399922) (lf 135252682399922)) (node (lf 2023623) (lf 1080976072298594380) (lf 2023623) (lf 2023623)) (node (lf 64329148440629) (lf 927853679867445324) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 204817) (lf 954870333587488792) (lf 1153052357497307172) (lf 204817)) (node (lf 17114325175) (lf 6715398552731947221016) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 9371873826633658515502) (lf 1892581) (lf 1892581)) (node (lf 8255332411) (lf 950352991003951142) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1105927) (lf 3391773) (lf 1153055654153191432) (lf 1105927)) (node (lf 10994520702000933650442) (lf 1116998268757737507) (lf 936846584397103154) (lf 10994520702000933650442)) (node (lf 1679437) (lf 9150666008041444212760) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 7379562420672666271798) (lf 1925227) (lf 1925227))) (node (node (lf 5167521805) (lf 3375433) (lf 140747018207246) (lf 5167521805)) (node (lf 11216124835161333678120) (lf 7084306408210998558736) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 114912858316945) (lf 900812290893873192) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773452463) (lf 7600959383852160712768) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013756563) (lf 3187075) (lf 9003074038853966594068) (lf 12013756563)) (node (lf 66524816023605) (lf 7527172381168909221904) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564270233) (lf 1144052855360962684) (lf 14564270233) (lf 14564270233)) (node (lf 139104664461525) (lf 9298113889528636407886) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10773348921001831055364) (lf 1135014319756378152) (lf 9002812839971183280166) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 954846689523826712) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 100062001020980) (lf 7852630117) (lf 7852630117)) (node (lf 17249050869) (lf 134148203896880) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 40134926016521) (lf 3457321) (lf 7010501415318493364236) (lf 40134926016521)) (node (lf 11611185293) (lf 113262784675918) (lf 1153052358436831282) (lf 11611185293)) (node (lf 130306155323589) (lf 1116987276863143976) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930661) (lf 7822347328837284118582) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 43431850270727) (lf 3424597) (lf 7010501419716539875348) (lf 43431850270727)) (node (lf 16241811602) (lf 1144008873016803344) (lf 16241811602) (lf 16241811602)) (node (lf 1728707) (lf 900815594529030190) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 8855365002464456196160) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954846693886673028) (lf 13087014947) (lf 801730896981262372) (lf 954846693886673028)) (node (lf 11584834533905444192282) (lf 9371900831738748370960) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2056403) (lf 8855256906177794457646) (lf 2056403) (lf 2056403)) (node (lf 17114783987) (lf 9298276022413756923988) (lf 17114783987) (lf 17114783987))) (node (node (lf 88858040197222780681601030) (lf 927848737299611694) (lf 1153049059096592422) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 9371765728147973521432) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 918839882200645684) (lf 1892455) (lf 1892455)) (node (lf 140204578824383) (lf 140753863868499) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1138823) (lf 1157564758855909568) (lf 7010510420318724866056) (lf 1138823)) (node (lf 26940786663433) (lf 878307492667850806) (lf 936846584397054000) (lf 26940786663433)) (node (lf 114912455614661) (lf 7822320290746845429784) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 1135019264605519924) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110511187435657) (lf 3359031) (lf 8781451896792614846476) (lf 110511187435657)) (node (lf 61027123585063) (lf 139646433230883) (lf 1153051260133146692) (lf 61027123585063)) (node (lf 1071971074416656582) (lf 954855485616848936) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104127393965) (lf 105559559241786) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140973581) (lf 3309923) (lf 1062930883168043028) (lf 1140973581)) (node (lf 31339772698647) (lf 1134986279256490000) (lf 31339772698647) (lf 31339772698647)) (node (lf 680007) (lf 112161729380410) (lf 680007) (lf 680007)) (node (lf 1990771) (lf 8855392028460266979400) (lf 1990771) (lf 1990771))) (node (node (lf 483355) (lf 107213927677976) (lf 1062939679261130788) (lf 483355)) (node (lf 69823216705583) (lf 819749700382408728) (lf 69823216705583) (lf 69823216705583)) (node (lf 794719) (lf 900815589428756526) (lf 794719) (lf 794719)) (node (lf 141303956185305) (lf 140746884374540) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 1062924286098341896) (lf 4630814725)) (node (lf 92919941079177) (lf 6442999866) (lf 1062963868517138480) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 9150512885654113337368) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899561) (lf 1135039055815114804) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403029131) (lf 3162431) (lf 1153055654421626892) (lf 10403029131)) (node (lf 1071952929991475342) (lf 7526956208386795044880) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395977) (lf 954855485616898088) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834670) (lf 1080980466318344250) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 114908697043081) (lf 3482023) (lf 8707718968091217477652) (lf 114908697043081)) (node (lf 35737953558581) (lf 1116971880478621712) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 1144027566593523790) (lf 5973385289) (lf 5973385289)) (node (lf 66528306044981) (lf 9150539935839179931724) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 794641) (lf 1080971123154092056) (lf 1153014974235623462) (lf 794641)) (node (lf 35738356228145) (lf 7600842268271616311320) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925351) (lf 9298113871936450363438) (lf 1925351) (lf 1925351)) (node (lf 16980599019) (lf 116009885696042) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2617434119) (lf 3522845) (lf 666609713886167052) (lf 2617434119)) (node (lf 96218878664843) (lf 954873085252239432) (lf 140749434191922) (lf 96218878664843)) (node (lf 59928820162629) (lf 9372062965723380514840) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 864791190456238134) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 3490121) (lf 1153019370671587342) (lf 112709673787531)) (node (lf 1466419) (lf 9150341744470226436112) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 9150539916047970631720) (lf 132505178579145) (lf 132505178579145)) (node (lf 8855513644349823500462) (lf 9150485886046581620800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3556974613) (lf 3416479) (lf 747687701318516772) (lf 3556974613)) (node (lf 35737953443865) (lf 9150485859658302554128) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 900815587817979950) (lf 1007709) (lf 1007709)) (node (lf 1135041812513980628) (lf 1135020364117311566) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 125905692598437) (lf 13087637562) (lf 1044926379994841126) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 1134990677303001112) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 1144014369366392884) (lf 7852564517) (lf 7852564517)) (node (lf 16980549853) (lf 950367285460631602) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 79791760605869319544422404) (lf 3309867) (lf 747674507178983436) (lf 79791760605869319544422404)) (node (lf 1062944631225090188) (lf 116554675683363) (lf 1098986069003108408) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 6715398561528040243240) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590604) (lf 8855392018564662329398) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9731956875) (lf 3359063) (lf 1153011674492731412) (lf 9731956875)) (node (lf 64325255864371) (lf 7084333429808762830864) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 100067101294644) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488242360368) (lf 9150539929242110165056) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3691175955) (lf 878301992559493136) (lf 1062939679261065252) (lf 3691175955)) (node (lf 11585104749883086422042) (lf 1143993478645809168) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056347) (lf 864786790262194222) (lf 2056347) (lf 2056347)) (node (lf 16577781943) (lf 1135039055815114848) (lf 16577781943) (lf 16577781943))) (node (node (lf 100617059377319) (lf 1144021519413788718) (lf 93462246850602) (lf 100617059377319)) (node (lf 5302181895) (lf 927825091356999704) (lf 5302181895) (lf 5302181895)) (node (lf 108203214782563847118569510) (lf 1080969471201902644) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 1153061709118554302) (lf 6567707497755597504520) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 1597579) (lf 3195139) (lf 765686707202113544) (lf 1597579)) (node (lf 57727112241161) (lf 954870335600754742) (lf 1098976173398310960) (lf 57727112241161)) (node (lf 128106595147913) (lf 9298059816646293913624) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487591464) (lf 1117005965339246644) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7379382255801213173892) (lf 3506487) (lf 1071933684510556172) (lf 7379382255801213173892)) (node (lf 105015105904807) (lf 1135039060579942512) (lf 1153049061915164752) (lf 105015105904807)) (node (lf 1071970524325265550) (lf 1134999473396023336) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9298240007368015970476) (lf 1144019866924613690) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3288473615) (lf 3228009) (lf 801722101290909716) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 7527091316375616405520) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974919) (lf 131952938975290) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 1080973869248675912) (lf 16443662515) (lf 16443662515))) (node (node (lf 172045) (lf 878301993096364056) (lf 8781505953182282924068) (lf 172045)) (node (lf 106115691372719) (lf 927836091439497240) (lf 106115691372719) (lf 106115691372719)) (node (lf 843877) (lf 7600977388355065577518) (lf 843877) (lf 843877)) (node (lf 1121531563521933528) (lf 950367283447365652) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221568645) (lf 3293453) (lf 7674728314962298044424) (lf 13221568645)) (node (lf 92919873962120) (lf 138551552344122) (lf 1071984262045827120) (lf 92919873962120)) (node (lf 7181295691) (lf 8855392002071987912728) (lf 7181295691) (lf 7181295691)) (node (lf 132506789159081) (lf 864791188308705334) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476787339) (lf 3440961) (lf 6567779558648170446862) (lf 11476787339)) (node (lf 62125695688745) (lf 8855121781696298680336) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750395921) (lf 1134999473396072488) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735783) (lf 131948912312378) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114358941237388) (lf 3342709) (lf 7674728321559367811092) (lf 114358941237388)) (node (lf 35737953558569) (lf 7527136352371890192400) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967257) (lf 1144030865128407124) (lf 8120967257) (lf 8120967257)) (node (lf 64328208916533) (lf 1117004865827766348) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 6510092305) (lf 107213927809064) (lf 1044926379994775590) (lf 6510092305)) (node (lf 17248559295) (lf 9297942723055982067736) (lf 17248559295) (lf 17248559295)) (node (lf 1925315) (lf 1135002771931267118) (lf 1925315) (lf 1925315)) (node (lf 2072701) (lf 1044951123436044330) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 8707529812508821061644) (lf 13355786375)) (node (lf 1053937981860438154) (lf 1144024269602144328) (lf 1153029268692303922) (lf 1053937981860438154)) (node (lf 59928551661581) (lf 94569274753064) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 7822320307239519846454) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552868493) (lf 3359055) (lf 1153029266276384782) (lf 112711552868493)) (node (lf 32439284424723) (lf 819749699845537808) (lf 32439284424723) (lf 32439284424723)) (node (lf 1080978823360118984) (lf 1116985074618466344) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1974385) (lf 7822338327135587500096) (lf 1974385) (lf 1974385))) (node (node (lf 5704425477) (lf 3539325) (lf 7674593222366639472676) (lf 5704425477)) (node (lf 94298575369917379513745432) (lf 9371864802941729341456) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 614427) (lf 95663954493486) (lf 614427) (lf 614427)) (node (lf 8523817079) (lf 9372081009808703979598) (lf 8523817079) (lf 8523817079))) (node (node (lf 1026915284316102788) (lf 136352529481848) (lf 140748628885542) (lf 1026915284316102788)) (node (lf 117111478853765) (lf 7379517368183718068248) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 113254932627508) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902529118) (lf 140751649783858) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 92918464454791) (lf 3211569) (lf 8781397853597086302220) (lf 92918464454791)) (node (lf 26941189349391) (lf 1117009268907638868) (lf 1098992666072973368) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 7527055300772736909352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 1080963973644025910) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96216999387271) (lf 3391835) (lf 7010510426915794632724) (lf 96216999387271)) (node (lf 31339638464533) (lf 9297942718657935556624) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 113261241024564) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363561) (lf 1116998268757999680) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1677893641) (lf 878307490117713936) (lf 801730897383931940) (lf 1677893641)) (node (lf 16913006764) (lf 9372080975723843518480) (lf 16913006764) (lf 16913006764)) (node (lf 8389402717) (lf 954858784151781422) (lf 8389402717) (lf 8389402717)) (node (lf 66528306077753) (lf 1144052852273938528) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100617059360903) (lf 113262784528436) (lf 9002812842170206535722) (lf 100617059360903)) (node (lf 13490512007) (lf 1116976278525132824) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 927851479636181044) (lf 15638257831) (lf 15638257831)) (node (lf 141304359002353) (lf 9002677715489687502856) (lf 141304359002353) (lf 141304359002353)))))) (node (node (node (node (node (lf 155655) (lf 141304224751857) (lf 738665109437841416) (lf 155655)) (node (lf 1035927981531652230) (lf 6442999860) (lf 140748897321002) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 7600923333064909127704) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1135017065582231604) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432581) (lf 3195187) (lf 855760899175481356) (lf 84122371432581)) (node (lf 34637904994319) (lf 131948912312355) (lf 140753326932024) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 9371729708147047514152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 9298239977124063477814) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222795) (lf 3408225) (lf 6567806583544469602324) (lf 11745222795)) (node (lf 11363716797751741530132) (lf 900799095143563280) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9003002018649834406036) (lf 138550008840244) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347153) (lf 7822338331533634011208) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 119307280490633) (lf 79171279937552) (lf 8707664933691781955620) (lf 119307280490633)) (node (lf 35738356244527) (lf 7527028270378879615000) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389369933) (lf 7822284274044454305838) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466033208) (lf 950373879711924232) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 140746615554056) (lf 2483101701)) (node (lf 57728185999397) (lf 1144021519950659638) (lf 127550328602672) (lf 57728185999397)) (node (lf 128107668971721) (lf 8855355973274968883224) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 1135023662652096564) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1138699) (lf 3277113) (lf 1153029266142167052) (lf 1138699)) (node (lf 131403384971407) (lf 774702708455309328) (lf 8781713156148537688168) (lf 131403384971407)) (node (lf 44535523155985) (lf 819747497601056808) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856897103) (lf 954875276826345530) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 44533509398541) (lf 3244397) (lf 882786895388934164) (lf 44533509398541)) (node (lf 135801968418983) (lf 9297978747454954586128) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023641) (lf 109962706288712) (lf 2023641) (lf 2023641)) (node (lf 68727597867123) (lf 9372062992111659581512) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12751945870) (lf 900827138058944536) (lf 1153049058962374692) (lf 12751945870)) (node (lf 17114341567) (lf 1135001674298916888) (lf 17114341567) (lf 17114341567)) (node (lf 843843) (lf 8855364992568851546158) (lf 843843) (lf 843843)) (node (lf 8389615675) (lf 116009483042852) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221666949) (lf 3293461) (lf 9002947931467330224136) (lf 13221666949)) (node (lf 32438747488267) (lf 954870336271843392) (lf 140753863868464) (lf 32438747488267)) (node (lf 15772278987) (lf 1116976278525444120) (lf 15772278987) (lf 15772278987)) (node (lf 9150634525732254580904) (lf 1116992771199549494) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155085) (lf 3227973) (lf 1153012773601722382) (lf 1155085)) (node (lf 62125695639569) (lf 756683905725431824) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192721) (lf 864783493874843688) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485263) (lf 1135043453861691450) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 9003056024455457079316) (lf 82814444134824463330082835)) (node (lf 66524279136281) (lf 9150449830861283524624) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885013) (lf 1144046258291196016) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028069) (lf 954876377143345230) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351717) (lf 107213658783784) (lf 7010564480006927826982) (lf 1351717)) (node (lf 1630403) (lf 900803493190074392) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 864791188308672564) (lf 7852597349) (lf 7852597349)) (node (lf 17249050875) (lf 140751649718314) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 1122313) (lf 3227943) (lf 738667307924226060) (lf 1122313)) (node (lf 11611234445) (lf 1135019269370642508) (lf 9003074055346641010738) (lf 11611234445)) (node (lf 114912724082829) (lf 954857690277511208) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 918834385984782390) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 3539279) (lf 738671705970737172) (lf 918828891447050372)) (node (lf 12215279762) (lf 1080958478233501712) (lf 12215279762) (lf 12215279762)) (node (lf 696403) (lf 9372080988917983051816) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 9371864829330008408128) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83572884127876) (lf 3473791) (lf 765702100364902436) (lf 83572884127876)) (node (lf 34638576115755) (lf 8855391997673941401616) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 7600878309163263246382) (lf 2056413) (lf 2056413)) (node (lf 17114800375) (lf 9150666041026793046100) (lf 17114800375) (lf 17114800375))) (node (node (lf 30239724199943) (lf 107214061125678) (lf 8560226090190170095654) (lf 30239724199943)) (node (lf 8412634141899923931268) (lf 8855256894083166552088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 138546787074100) (lf 16443547845) (lf 16443547845)) (node (lf 141304358953199) (lf 1098994320709419076) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1138821) (lf 1157564759124410608) (lf 1153011673687425032) (lf 1138821)) (node (lf 22542605918217) (lf 138551552344116) (lf 1153049059365027882) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 9150449835259330035736) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 112156629106740) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110511187370117) (lf 3424565) (lf 140746883989516) (lf 110511187370117)) (node (lf 61026049810471) (lf 136347495694403) (lf 1153052359242137662) (lf 61026049810471)) (node (lf 131405666967695) (lf 900812289283096616) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 918839882200645690) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892968591) (lf 3514795) (lf 801722100888240148) (lf 13892968591)) (node (lf 31339772796967) (lf 79171280076816) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 1135007173199233078) (lf 729159) (lf 729159)) (node (lf 1153054011731837136) (lf 927851480844189768) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118757524668552) (lf 1116999919636250640) (lf 882795691481956388) (lf 118757524668552)) (node (lf 69823350956079) (lf 9371702677753190219800) (lf 69823350956079) (lf 69823350956079)) (node (lf 16980353237) (lf 7527172397661583638574) (lf 16980353237) (lf 16980353237)) (node (lf 141303956300009) (lf 950357387305697292) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 4630618117) (lf 3358983) (lf 1153019370268934152) (lf 4630618117)) (node (lf 57727649128457) (lf 113262784528442) (lf 17180327984) (lf 57727649128457)) (node (lf 8560226109437932765320) (lf 7822347312344609701912) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 138546787385396) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885804043) (lf 3440955) (lf 8781713105571002810380) (lf 2885804043)) (node (lf 131404458745999) (lf 684626312090026000) (lf 1153052362329145452) (lf 131404458745999)) (node (lf 62128917192783) (lf 9371765736944066543656) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 1080977167783411770) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 79724190736521) (lf 3285391) (lf 1071938082557067284) (lf 79724190736521)) (node (lf 135252212596902) (lf 954842291477364752) (lf 135252212596902) (lf 135252212596902)) (node (lf 135254427451590) (lf 1117004869317623884) (lf 135254427451590) (lf 135254427451590)) (node (lf 68727597867109) (lf 8855365009061525962828) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 532505) (lf 83569326448664) (lf 1153055656032239652) (lf 532505)) (node (lf 17114325167) (lf 783709901938868248) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 954858784957300782) (lf 1925349) (lf 1925349)) (node (lf 8255266875) (lf 140751649685542) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 639588116121894924) (lf 1006706695)) (node (lf 10994736881380318601250) (lf 1116999922857476160) (lf 1044932977064607794) (lf 10994736881380318601250)) (node (lf 44535388921869) (lf 9298239960631389061144) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976939) (lf 7527136373262611120182) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167489029) (lf 3408201) (lf 801718802756026382) (lf 5167489029)) (node (lf 11216124826914795094032) (lf 7379454313390888255504) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178595529) (lf 7822338313941447966760) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773255855) (lf 7822320312737077985344) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 945853788618653843) (lf 3219847) (lf 1153051256911921172) (lf 945853788618653843)) (node (lf 31339638497305) (lf 7822320286348798918672) (lf 31339638497305) (lf 31339638497305)) (node (lf 16711884953) (lf 819750793317351470) (lf 16711884953) (lf 16711884953)) (node (lf 1135043461982863588) (lf 9371900865823608832078) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88255274414891845003001860) (lf 1144021519011135528) (lf 1153019372282200102) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 83569326587928) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693637) (lf 1080963973643681844) (lf 7315693637) (lf 7315693637)) (node (lf 17249050861) (lf 134148203995184) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 8707601870102859120652) (lf 40134926082057)) (node (lf 15906218149) (lf 1117005970372755534) (lf 1153055656971763762) (lf 15906218149)) (node (lf 114912724033677) (lf 1135001675372658728) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 927841585239539766) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43433863553039) (lf 3473749) (lf 8707601874500905631764) (lf 43433863553039)) (node (lf 133053122240658) (lf 783705503489703952) (lf 133053122240658) (lf 133053122240658)) (node (lf 1990867) (lf 95669055127598) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 9150512907644345892928) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 116558232961156) (lf 878285499884830736) (lf 90163711967268) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 1080943082923098128) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728667) (lf 9150404811357684154414) (lf 1728667) (lf 1728667)) (node (lf 16577880247) (lf 9372062998708729348180) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811120685952419553314) (lf 107214061436974) (lf 1153051258119880742) (lf 88859811120685952419553314)) (node (lf 5302198343) (lf 864774695634288664) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 927847081589604404) (lf 7449944167) (lf 7449944167)) (node (lf 140204310388927) (lf 7674476113383164837896) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204359) (lf 1157563659344281792) (lf 7674593206973476683784) (lf 1204359)) (node (lf 57727649128487) (lf 900827140072210486) (lf 1044932977064558640) (lf 57727649128487)) (node (lf 128106595147973) (lf 900803494800850968) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820840) (lf 1144026463994478644) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 110512261177481) (lf 3408183) (lf 9002812825677532119052) (lf 110512261177481)) (node (lf 61026049777679) (lf 139646433230915) (lf 1153052359644790852) (lf 61026049777679)) (node (lf 936862535504150670) (lf 92365419610152) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9298240007368016167116) (lf 1080969471201902650) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 26939175854093) (lf 3457383) (lf 1071938082557001748) (lf 26939175854093)) (node (lf 65424767508519) (lf 1143993478645448720) (lf 65424767508519) (lf 65424767508519)) (node (lf 974931) (lf 113261241024570) (lf 974931) (lf 974931)) (node (lf 7852679219) (lf 9150539933640156676168) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959644171) (lf 878297595049787416) (lf 1071946878650089508) (lf 3959644171)) (node (lf 69823216672815) (lf 94568201011224) (lf 69823216672815) (lf 69823216672815)) (node (lf 778319) (lf 8855337970971087274030) (lf 778319) (lf 778319)) (node (lf 9445854497302812360920) (lf 950352989393338382) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 1098953083654176776) (lf 9463472261)) (node (lf 128104447402149) (lf 13087014970) (lf 1071971067906097200) (lf 128104447402149)) (node (lf 1663051) (lf 9298086838244058185752) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 1135043453861691444) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476770955) (lf 3350935) (lf 6124985643284297842702) (lf 11476770955)) (node (lf 1071961176664227982) (lf 7600743184681767469072) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843418185) (lf 92365419659304) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 1117009263874179130) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 79724123619464) (lf 3506545) (lf 8781505944386189901844) (lf 79724123619464)) (node (lf 31339772813353) (lf 1134986279256539152) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901717) (lf 116559776055380) (lf 8120901717) (lf 8120901717)) (node (lf 66528305913909) (lf 9298113888429124780108) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 794689) (lf 1116999920173121560) (lf 801731996492890150) (lf 794689)) (node (lf 4362592313) (lf 7822203197156533583896) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 9371900848231422787630) (lf 1990887) (lf 1990887)) (node (lf 17114816755) (lf 950363986388828202) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79187223900077411688054791) (lf 3178789) (lf 6567707499954620760076) (lf 79187223900077411688054791)) (node (lf 129204361732267) (lf 109964249792584) (lf 8781505960878864318514) (lf 129204361732267)) (node (lf 44535388872717) (lf 9372080980121890029592) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 8855301946572114755638) (lf 16846266603) (lf 16846266603))) (node (node (lf 112711552835723) (lf 3391821) (lf 1071934784022183950) (lf 112711552835723)) (node (lf 32439284441139) (lf 9297915697060171284496) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724066449) (lf 9298113868637915480104) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372026984762365821102) (lf 9298059838636526469184) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5704458261) (lf 3441021) (lf 6567788577942053109796) (lf 5704458261)) (node (lf 66524816023593) (lf 7600977371862391160848) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 918829986595897390) (lf 761883) (lf 761883)) (node (lf 1135043461982748884) (lf 1144027563506270286) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 125905692565637) (lf 11543511075) (lf 1062940778772758566) (lf 125905692565637)) (node (lf 117111747322053) (lf 1143997876691959832) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 105557411708980) (lf 6778560549) (lf 6778560549)) (node (lf 16980484317) (lf 936846585403932722) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 79791760605869320014209030) (lf 3326251) (lf 747674507715854348) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 116554675683395) (lf 140750642249784) (lf 1433647)) (node (lf 8117504253868195217548) (lf 783718698031890472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091627) (lf 9150539923744552026166) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96216999387275) (lf 3424599) (lf 747678905225494548) (lf 96216999387275)) (node (lf 29140480991253) (lf 7822203192758487072784) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 105564659515444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 9298113881832055013440) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3691175943) (lf 107212047859728) (lf 1071946878650023972) (lf 3691175943)) (node (lf 94905178124557991190806554) (lf 9150666003643397701648) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020867216195738) (lf 900815587818029102) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 9372063017957968363702) (lf 1144046255204073568) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 96218610196615) (lf 13086703668) (lf 140748897255466) (lf 96218610196615)) (node (lf 6912794631) (lf 954846689523875864) (lf 6912794631) (lf 6912794631)) (node (lf 16040927463) (lf 1116998268757737524) (lf 16040927463) (lf 16040927463)) (node (lf 1153061708850118846) (lf 666607515399782408) (lf 1153061708850118846) (lf 1153061708850118846))))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 7674611221371986198536) (lf 1597587)) (node (lf 31339370061861) (lf 100062001020963) (lf 140749434142768) (lf 31339370061861)) (node (lf 128107132035269) (lf 9371846792941266337816) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 1135020364117164084) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7379454313395251101828) (lf 3522871) (lf 1098955282677432332) (lf 7379454313395251101828)) (node (lf 96218744414351) (lf 1144046259834699888) (lf 8781713142954398154832) (lf 96218744414351)) (node (lf 1712209) (lf 1144006672784982056) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 927851479636181050) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140957193) (lf 3260777) (lf 7231925398996240449556) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 7822239221555506102288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974871) (lf 136350985551930) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 1117002666804510792) (lf 16577880243) (lf 16577880243))) (node (node (lf 1279072873453092876) (lf 107212584730648) (lf 9002893903664964468772) (lf 1279072873453092876)) (node (lf 12953575607) (lf 954857689203769368) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 7822338317239982850094) (lf 876645) (lf 876645)) (node (lf 1153058410315186392) (lf 1062965520469164052) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 1153029265873731592) (lf 10000375941)) (node (lf 127554691580068) (lf 139651063988282) (lf 140753058463792) (lf 127554691580068)) (node (lf 5302214667) (lf 9150539907251877609496) (lf 5302214667) (lf 5302214667)) (node (lf 136904835670185) (lf 927841584031416374) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624270987) (lf 3473729) (lf 738668407972724750) (lf 13624270987)) (node (lf 35737416622097) (lf 9150269686876188377104) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843418129) (lf 1144006672785031208) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058031) (lf 136347495694394) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114358941237384) (lf 3252619) (lf 9002893894868871446548) (lf 114358941237384)) (node (lf 35737953558553) (lf 7600923328666862616592) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 131952938975328) (lf 6510288921) (lf 6510288921)) (node (lf 112434528969722038816768052) (lf 1135019264605683788) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 303139) (lf 107213658423336) (lf 1062940778772693030) (lf 303139)) (node (lf 17181450430) (lf 9371729699350954491928) (lf 17181450430) (lf 17181450430)) (node (lf 1990851) (lf 1144009971320225838) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347548) (lf 1062965521945559082) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 8781316788803793485836) (lf 11208351879)) (node (lf 128654404575370) (lf 954875284275494988) (lf 9002947954557074407474) (lf 128654404575370)) (node (lf 100344827939109294114947140) (lf 864785697729937448) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 900819987475267638) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 3408207) (lf 1153035863346249742) (lf 112711552835717)) (node (lf 63225878470707) (lf 94567664140304) (lf 63225878470707) (lf 63225878470707)) (node (lf 941365585509941392) (lf 1134999473396383784) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129856946281) (lf 918839883542921280) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704687637) (lf 3359103) (lf 8560036937906308562980) (lf 5704687637)) (node (lf 94300641436780481776877608) (lf 927820694518611984) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1007643) (lf 1116988373152989230) (lf 1007643) (lf 1007643)) (node (lf 8121147447) (lf 1080980466318442580) (lf 8121147447) (lf 8121147447))) (node (node (lf 125355601207428) (lf 138551552737404) (lf 8781505954281794551846) (lf 125355601207428)) (node (lf 125908377247941) (lf 7527091320773662916632) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 116553870164020) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902398014) (lf 116011630624824) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 110510650499207) (lf 3244337) (lf 1153012773467504652) (lf 110510650499207)) (node (lf 61026184060971) (lf 1135023667417153620) (lf 140751447654456) (lf 61026184060971)) (node (lf 8707854109071898083468) (lf 7600842277067709333544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 1116992771199860790) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113809185431687) (lf 3440987) (lf 8560036929110215540756) (lf 113809185431687)) (node (lf 64325255864357) (lf 9371729694952907980816) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206549) (lf 116559775957044) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192074449) (lf 1144019866924875840) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410069) (lf 900827137522073616) (lf 7010564478907416199204) (lf 3825410069)) (node (lf 2064576) (lf 774711505085333528) (lf 2064576) (lf 2064576)) (node (lf 794717) (lf 95663954542638) (lf 794717) (lf 794717)) (node (lf 66528305946681) (lf 9298276037806919712880) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 819750800968704134) (lf 116553870114851) (lf 1153019372550635562) (lf 819750800968704134)) (node (lf 13893165191) (lf 1134990677303050264) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 954873077803057204) (lf 16040911047) (lf 16040911047)) (node (lf 141304359002305) (lf 1153002877594271752) (lf 141304359002305) (lf 141304359002305)))))))
set_option maxRecDepth 524288 in
private def p34507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a86983825085c7407c811864b04fa0b8c02f8ff085c7407c81182770c9609fc10186012089075e171879303ae411c137871483af0b8c0eb81df008a3fe40208fef004600443c99355207a0f0c98985d305f640ac173826304de4d1480f90430d4202ac22e825126524c320ebc79326be1e4c17185e52616407c81185df2082410c37685e9208e1a840eb85c30b5a4d5481e83c3262600bc055845d0ce6248c493881b104621bc463825107aa09dc32584f309ea080c7fc9339802e05ba171c2e30f2740c49a9902b261e411c180934e85c70b8c81846598e664b42171c2e309fb09bc82142e385c640ac27e904706024d1a27ec263203e0b8c815826d1fde02ac32881d504124c4c811871d05d24d14128886f103621ec9a1933885c740c417a904705e63fe4989826305c60b5c80f826d1fde02ac13790430ca20d9c81d81d303aa408c7c3935926c208dc82085c50dda19cc491881b10de094413b827d04fe3fc4822805f0c024b3419484fd0cb21d4c3aa87cd0f3e153c0b846599f0e16ec32c87130f9a1fac3ab86db0f26124c29746598b7619629b0d01f0ca2082480b864b04a221bc438881b103e248c432933903de07b42db85bb0b3a17cc0298673208a3fc436e82af0cb124ae415892aa6af253443153138386407c13181c520564c4c9a7cff9008a052c9a7530b84c64c2a171c2e326ae179413781daa6af0b8c9aa903d0786410c38a90470b9a1a849858263203e4d5c0ef8023008201147f78ff901561174986932904a54d5e1718715208e4c2c131901f0d42410c2e69355207a408c2ef90410dda4d5c9afc26d1fdd4d5e055845d260e094a9aac0490bd6077a99ec5cd078600bc22e83d50e7619d2985c715208e0764022933d1ff11a8682190230c9a193c3289045203e098c99081d9207a003c020825d1fde11e4153845d0d411c5682185e903b6077c0118041009201147f7903d1ff24c4498586510e294c4682190230dba1bb495d9041209217dc3c88642a617410c2e7845d078619cc4938823118e4c2a38ac263203d0b8e8118209262240ac9ab903105e60bd49aa93531ff2411c80f81d503a609b4137824d1fde410c437887110e6194440d881f104621ec491886511124d6417182cd0ce60cd42ce85c503de410411b901685c7082481186ed2082412411b9337202e1c5418782e3000e07b29aec9230ce5219e41188669a5b07842f5903d0bca410c8118fef08f2117469686a0a6b701040f0535385e60bd47fc9353208d4d5e988902b20464d5c80f864b046e40c482082f305ea3fe482380450bd20784136826f1fde410c05585c50dda1944129886f1036248c3399359889a1174975903ca6af40c49aac2f305ea3fe4823826326a701149a8c5e903c113f627e85010a5e10bc030c3c700c2124c2ff8400a69f07842d882eca69b1944127534b8dba196636987eb2091195e32b86590aed4d261e9903ca68b407c9a29022a6234c449a3d3271ff14d16325827b064640ea993c14b008a4c9a9a1c2370646410481d86ed076a0b329a0c2cd267f218c4a6887aa6234c4480f826326254cf6180903085d717a438e81e100220baa99dc71d0e9d4c46988933b20610936126824f1fde19441389042a677075410490230602411c136826f0e3a3fbc82180ab0ca2094c437881b1232248c99c82372082171437686710ce61ef4226845d0e9e40f43bc932f0806187299cc24120924cde3e687910e9d4c46818830126210936055824ca66b19548215333929e21c2998c885129a2282997c3c5009217ac1f3532d8fd62052995c3c5009217ac1f448478a8e1422414c829108d4ca64a6886ea64f05bc0b393258a92064223fc00705c111e623f856508f120f6481883ca64724fc4635321809217ac0ee531f861e40c298ec927263724fc42d53198ba200c40e853178cca030c12f53158e3a0bb2989d03105e60c048159311a08e4c3e2f4871d05da00440f04d2d817a181c0f085af0bca097482182a70dda1c34696530d918a4c2e0af83d49227208c48985aaa6130a0c1428ff1208a02f4330825ca60f19cc437894d12454c1617382e9002216c40f046a19fde3fc409d811715c11a76139869d0b5e1a82981c1c300a60a340f853018bee190297fc5e30fb14bf638e8752a5f72c4c5b4873b16f14be6120823d0bbe190297bc0c30aed4bd605e865b04c14bce4a289471179234e49a88d28c97405c8118279203d192632585ad0c91108e21184170a5d4bc633086d4a5df16ec13052eda59e06ac21ac19b004110be21a8525085d4bae1e285010bce0faa974c7e91029197632f865d0aed4b9e2a6818ea5cb15340c852e3920e187e4aa88ea8c3b187c2ce861ca5c3066c06252df92aa241a472c43908c120b641688e4a5bb0fe422084c9092d4b6e1fc849aa5b34044810821b20491b6633082608daf1b642da86d6a5af153c0c852d5832a0dc2969c0c104bd4b463288670a59f06640d552cd855a081a965c5db0c8119f633e868f0b8119fe33f86910b814b2619a8385258f0b5c18f52c585ae0c1a961c543068e1e1a960c1a5257f06640b3433fa57e0cfc72c83391bed4afe6078be9066a2f4a19fc34b067e374295ecff902fe40c295dd04520861b8c81140b9816a02e42bb52b98b5e4ade02281e0a56b052c17552b3837e0732958c03f01c5) (ReplayFast.packedGroup 6 0xee481846a1905624f22d4c7990a4e1e8227ec2e3009a40c481184fd2076097480f827b03ae33a40fa8cf5061a4c1481544fda062408c1dc81d719ee0ef4824447f927e24721bec04d04ba407c1be902287a7013412e901f204609fc822860104ee0b8c11b90410dda4cd49a5437d84fe09f48228ff10497180402f92cc809b09743259017203e070c1718209206209042ef804d049640ac18781ef10ca207c438888706fa097480f81c303ae4adc7fc814505c216a412880ab26b63fba1bec25d203e11fc9bd424b809a40c412e864b202e407c0e182e30412092c81d831303de219440f887106fa09b41378fef208602ac328825086fb0b8c1049031202e092c81d831303ae408c1da825d203e070c325804d03de218c40d88a106be1de443d82cd0dba219440f8871118a09042ef89d119d2078415980230082012402285f71fde40f47fc92f90156100c128859f261e0f4c27a904684970b8c12085df04ba192c0eb824b06fa33a40f082af00824c221bec24b05c609042ef825d0c96075c1be84fc8bdb070c431886f03e2169e002825089fb4c14674839d19ed0df612e901f076641240f0837d008201243e78fef207a410c95d824d8b9e1a82125c04d206209743259017203e070c17182092046092c8228653049a07c4002825110de206c43d83b904ba0b8c325820920460b3416592bb04e204947f7424d84ba407c82286530386219440f88710bd9092e171804d206209743259017203e070c104824b061607bc432881f10e209347f880af09f90936185932684970974325901f0386169c126883904964af241cc25d0c96407c0e185a709f9208e4a788388b4f0b8c120804d04ba405c80f820910e2207c43293031fe20abc17485bb03d74d1c824404da06209743259017203e070c2d185a725fa0134185830f03d640ac95e88731046208413682e71fde050c0a580ab001600ac7fc52bd84ba407c0e185ed88fe0942026d2fd04ba407c026847f81564d7a026c2e325fa074c80b85f3208a17b42d385a30b3a40c498f825d0c96407c0e1820903ae408c23f8251205621bc438881b103e21ec45088c510ca07b4000804d00a63fc4993903b076a4af4166835f06ba3fe436e877902f2052c0b692f9004213cc20183c526914c9e12e864b03ae408c1578d4f07720e7c6a952bd82a20974325901f03860b8c10485a304a221bc40d88a12062075c81183b525794bf680b85f3208a17b42d385a30b3a0b8c12085df20620974325901f038608240eb9023264e008c0208049008a3fbc984903d1ff233a405582af08fe094481d902b10de0ed4189881b10f6228446282cd06be1b743bc92f908060f4c27984f525fa411a98fc00f263e4c9e17182410bbe0782444d045055e3fc223fc25d0c96405c80f81c305c608240eb85a30b4a09444388873103e208c8188865111211fa98fc0a704ba192c80b901f03860b8c10481d7264e40ac9bd887110e6207c411886511124c7c2d2903108ff0c3c23f81eca63f097432580a7264e40ac9bd8871103e219480b901f03860b8c104931f03dd4dee12e901f038613f6128865109f94dde439886726054c9e1719327014e006c12e864b202e407c0e18209204609b41378fef20861944128886f10e2206c40f887b10ca0b9c18581ef03da40c42f98053208a3fc4157903b076a04941655327a0620b8c9bb80a704ba192c80b901f038608240eb932720560c3c13790430ca209444388873103e208c432888903de07b42d2847ea64f4ddc99382e3014e006c12e864b202e407c0e1820904de410c328825110e2207c43281ef06160b9a993c0a700360974325901f0386168c128886f1036228481182e7264e0c2c1dc82e30412075c95ed2bd06b94de62dd86d2a6ef0974325937690332064005537783ae33a2696c66104b50bae08b82ca84bb098c12e82eb0bbe07840209309054e0a8c81d8d2d2576196c38a53099fde075c8118ff10276045c56d4d2d85c60bac11b901704ba09dc818820920460ed49bc42eb84ba098c81882e303ae408c8208241053a07d4150903b19ea41141da830d0dce33dc8158d0305d61c44823880d0efa341212ec26305c6075c9849017046e4104696825d0cb6198495d93769a5b098c69653478bee1bf49a35379859a4cfc9b7537184ee4dbc029903b26e207c2696c00f016e34b2984c1d720464c2467453778e1a340a9bad32f20794dce0e0827703de07c418c805320760a8c7f853718be60a94822536f84ee070418981ef03da17cc0299045054e3fc29b6c6e70c2d4dae3318576a6d324fc4935367823a3fc29b2c3c507d711cc1f553638786174c27a83d4910b253444253618ae211ea9acc64f0bde19c42d58923129a24429a9c3c507d54d3e031852ea68f1fac36953458bee190a989d30b12491c56007825e85c71c5482381d720464d5481e85d32626177c2f2904120861bb49a18fef08f2117467d8263203e0b8c3505343808209b40ec46a18ca2070c055845d0d414c4e38a904726aa40f42e983c303b6077c131826d04de008c022901f05c63fbc8218ff9038602ac328845d09ea09441ea886f129a231238ac5e90e2a098c0ed531180be080a985c94f10f94c1e8228ff10f2702f436c47158bd2076c80f826f208619442f4931105c6070c13693551fde40f4055845d0b9e)) (q (ReplayFast.packedGroup 6 0x734011803507d640f482192bb25d61134339411d801240ac026900907a6047480f804d201202c443888571fe2253415785ed20890476004902b054a41142f9937310c6253442b80092056013480480e987a602c60269009037e07240e58023006a00c401685d10baa40f47fc8fef2086411c23992ea8013013480481bf2062408c10f93591056215c4a688630012405c05880e92076047480f82a326e23fc208ec0e9207602c4004901726b220ac42b894d206201348049023043e17b4438888881d302c413b8009202e4d644158857129a21bc4319031009a4024811821f037e0c4c9b781ef03da407c2d185a6816300249ac9031009a4024811821f016208f43258c72816302c47f88009202e4d644158857129a24b44319031009a4024811821f037e221c05e92f52076098436c92bb0c9a411414285f326c607bc35a83b306162472058c009202e4d644158857129a218c818804d2012408c10f81bf050621c4029901f03e2221c2f985f120764114820866103d500269ac882b10ae2534437804d201206fc004903b064602c4462883901d209847f8901f257a4114300820103d6090a058c00920764d644158857129a21bc0269009037e0a7415582a92696407a004d359105621644a7887d10ae25344379031009a4024811821f037e0ed4058830b104a0b2c0048fef022e3fc407482ad053e411480f865301560942074c05f26be090c0ff4009a06201348049023043e02c41858825076a4d644158859129e21f4165800918e6090c9af93668013408c058830b104a40c41da9359009a402410f81bf1056215c42c885f129a253c481886f10fa232416682cb0dba0d7c80f811d1fe20ab482292bb0012194c37382512082412400182730bb21e443e78795208e1a749ba844d08e603a47fc411d823a408a1afc2a104d64aea058d03120460ed49ac804d2012087c0df80b104ee0d7c80f829f05423fc41b48fef04d6410c95d85d1059a4c2c0e54369a6b240c402690092046087c9be426b8cb602dc135825e86bf02c413b903120460ed49ac804d2012087c415885710b2217c4a6894f120621bc451887d11920d7c16682cb0ef20024156936680131b74811804d201206fc82292bb0ca61b9c12890412092000c00480ab0bfa17643e78fef0c821a74201844d08e640f42eb83d0816340c481183b526b20134804821f037e221c80f827b1056215c42c894d129e21bc451887d06be0b3416587790dba044c9bf80b1208a4aec32992bd0dce09447f89041209202ac02f81110bfa17643e78fef0c821a741fc846b092902c6818804d2012408c10f8887203e09ec1da9359105621644a7887d059a1b74451835f0ef2217c48188c910ae253445a886f037e3e247c38f850d46180498390430ba21bb4328934d208209441b4836b0006002405880af1fe24d7c193839b0fb61d7436987dd0b5e258c32089550806108c47e903d0ac2116c1e853078c02408c443901f04f640c41da804d2012087c9ac882b10b2253c43e82cd0dba215c4a688b50caa4c1a9bfd023110e407c13d9031076a0134804821f26b220ac42c894f10fa0b3436e8857129a22d443781bf014e09443268653208a1804983c6d30fb60e6a443d03120460ed49ac804d2012087c98393631fe2221c05b8fef26fb045c415937ba6160b2a443d359206201348049023043e1b64130865b110d4d8e9ac9031009a4024811821f017a4bd436c8887a576221c415530ba6162162983d02305120a1c98352cd862617cc966535f8bfa4d7a34fc7d30bc21a7a415d031009a4024811821f105503a69b1903c81cb039400780e89057013480481bf039607242ea882b208d4dd60a5932705da16ec38f86990f9e1e6a9afc05f040d22860df88a1114e2534497886310ba07bc0f6859d0002073a9acd031009a402417e82ff1ff24c9c82345ed8ca617b29a5d0451fe24af63298293015e0942438c053051a06fc43881f10b3a168c0e592bd261d21c60df886310ca25344a7885710e2072c2cf930ea69306d45c5533583622b4a993c14b26294c7e42c894f11454c3e057828d04a117b614785f30bd94c263b592fd8a9618fc3ce52cd837e083414a81ee87ab0f0c22e83d4a57b4ca442b4cf79206232267ac03f02cd27463288674927b1b7c9ac491f87fa008248ec7db076123162da85bb040e005c177488790b24c2c166482584ee209441cc0150036081c2db82ee904b09dc41c8207002e017c1778ff10b7609f4412483984ee16d43008261208a09fc80f482b809a40240118035006240f47fc8501029605ba1f5c5e1009a40240118035006200b481e8ff91fde0f1428083ea904b098480f481f8a8a14ba40dd0230f43087c81847998bb6191227ec04d20120f4e178903085c7018c102425d8e3a0ba20ebc2ab040d01360eb82e309fa013411b90412062097480f81c30412408c137826d20863fbc32886ed01560944437881b10f60df61dc82cc83af13f4171804d046e4104818825d203e08240eb902304f60df481d830b07a61e643d0824904de09b48218fef0b8a20ac1af88a3114e207c4128925123e19cc30e844d08ba100c9ba482b84ba407c811827f208a09ec81d82e3009a08dc82090310ef21df482390490f9a0ef43f588108f431e6412e901f204609ec81d837d03ae0e7c6eb4799a046) (ReplayFast.packedGroup 6 0x25426d813ea72f243c47848dd92c22372498c5990eba24c29c0c397270124c635586f50fc622d449853958ece1fec7c285a18f2e40ec2d052df89d64b7a9c9c5130a220c829c8c4e70a6e057c39b858509f5405e275901686d713ac1b5538f8c2a150403683ef095a104296cc1b725b14e363fe938b8d861fd2499c93512654e262c886890fb14e1e2bb87d90d6a1a2422553858ed218843cb45038b221f621edc3db0a054e0e3fd87670fe54b7e3a492dea5b306bc5d04231a37a08c496c538183ca0c829bfc93510f14dce3c38953a6e6254a9becac50f0d4dd6220857691d7160c475537392aa250a9b8c853121e256a475c7a50eba139c29b873111d54dbe3d393678e661f0262cc77318b14b1e2a4818c98b31ffc62c4c7189ce1cc427d4c698ad206925bfc09525c923ae27d88eb11e22554487894312c6256c3c187dd0dbe1efa562c61f128526f6043807b004120ae39b87868c0b20ac6348605125a06641cf81a9137a06c40da8b7f158a040407d8c63010e0644293832d06620bb42db820298df1d7440e4c6d863e31ae1b88c67912e31964aa88ac912b258444a46c98d92317a630c8b5128123d64b088f50a41317e3b687710b81141e2a485069183230c4604c5d92ce238e49a88e298b71a2426c847a98b31ec43f948718ebe0cec96348258b161cc43e0460598b63164634882518be31740ca85310a4e14943028c6d0b2a15fc0d881b516fe2b142a4854d18ce31842738c6518e241143ff880518de31ac3d3873110e24d2a632c5950c0a31b43af87ab07261f7c4af896312c2255448288fd0b36158424f84a9086e40ac6324c59905631a462d8c5918e20e9c4de81b1036a2dfc56281a503520e640cc80fb0042021c0c84c598b321814636875f18ba1eac1c987df12c625544568c5926c70b5c96a53598a824d363078788a69714ec260859aa60f040c96e449b89a6126a97ac76b0f354bae31685c10d6b19dc3da87d88c0b1ad430250498bbe076a818c39f18c601640d446b5a09231c441586b5101231bc3d28c690afe2034635854f0b3226f40da8ac5031a064401c807b012a318429d84c10b3624144b0895f18c6316c3b087df07263172631c39f125a0e640cc80208d6b412463886b50a9e1e6c3b58c5b18ba0e4c3d581910eb214b42cc8c690afe06d4562809518c214ec3ef895f12c224142cd849f096a12a4631903118c94b7e2c78506a57b02543224899928e2262424c94710914aee3b487650b81116e22d895ea0931d9c4128c5f10064112823c6c1092941161d390438fe641062ba81a4a07b1ee43db85c0a07713bc3db8722908f13ac4235031888240ae0818496a04713ac2c68506a03f13ac283501787ae140a804c4cd088211da7fcc43708f93fc62758502921b243c4864fef82960b9a7c4c3af014b1b0c3fb40a38146003405245a18c5a1682366c6c90d9a17027c2c8010ece1d043a387b11f093e1e3d387c09f0b1fc4639c6b70d7a17024a5c339063d24b61cf81a4923b066c07a81a2913f230c44f48ed8a9618e43cf48c98f4223aa462c905116b25844af48a38c721c4a444c5990ec20e343ef46b58d6a319c3a48380910f1d841c6881c90e3169c3e0486f92aa254a431c957107213ea42dc8ed0f82251c4ab46b58d6a31a2426c8eb12aa233a35ac58509ce1c9429986b5109a13ea35ac82b0d6a31c427988e912c222ac0d88b7f0a9e06340c8803918b205bc0a481a507060e7c62e8c5b032a1eac16b8370909b05440ab860316fd20e64a388ec9057317c412c1b718d120762cc87a507a61f7c40dc9530f4325544b146b58ece192c63787cd0f920dec34dc3a70fe5192e3de83808c0b2dfc0d88c688c07153c0c645ed8bee1fc22d3d2df12a516863b386210b821ee435b87f089fb1d043a385c088e72554426446b921a243c4a5445b92c222e21f5c77306590f4e3d287c08737151c3cd4399833606920e6c03503990dae2c683d70a090d9e30286030a5d0d7e33086d285c71dcc3f9411d8c0a0b8a074c5bb029a0bb2058c05b040500261af80e92046047481d8277001240ac026900920620c3410f83b50162215c4a688b507310d7e00484fd20550a762ec864281d3408c02690090f4203a20f5c5dd0846191a074c0092056013480480e92046047481d800920560d9c80f835f053e3fc40f58fef022e02a40269009005a0a84822827710b2216c4a7893f10fa20ec16780d10dba4aec373844d0cb609a482085d90d3507ae08e903b001240ac1b3901f06be0a7c150804d201209ac1b49043257619342e881eb10b624fc4938673089a099c09f80e483d70a74811804d2012047481d800920560d9c80f826b208617441b4864d06be0a8495d826704ee07ac492894f10fa0b341d9837a86bf047481d800920560d9c80f902304ee013480481bf202e0c64105836b1fe20a9c82285f303de218c4a6885706bd0dae811804d2012405c10580092056047481d831906ce407c13b81bf01d6014c15b81ed0cc2218c432894d129e215c40e80b105b20da47f7802d015207342d0800a86d302dc133825e86bf40c4004902b009a4024178820d0161047608e829d809a206c804411d801240ac0269009037e047480b829d05560aa480f90451fe24af4439893f10b603a20f5c0092056013480480b105f2411c17b8ff9037e))) (q (q (ReplayFast.packedGroup 6 0x1b2c36385c0a92b407c7f887d902ca178c1f3549382be24daa48c19b0212068aa47c4010a5d5206562878288232344a408410a597176c96585b70e9d52362f383e2a9170dc4459895ca913111423e54878e361d3aa42c6890d060f9aa41c33b0f0d52060338190a8ff247446d467d8cfa4f1c3ec547d8ab6118aa3dc439108951e63b28722a8ef1a2426c8712a8eb010c1f254738ae611eaa38c5e707d151be2a792eaa8db0fbc4a2546b8a9e51a631d879ea7ab15e429984b5079a4f52a33c63b0b5151961f485e308f54bae40392ea820f041c0858020a8c718549da535d8b564d72a30c8010ece1e7aa2fc5ed0c8951760498188a8b71fec3d894598ece1fc2a2bc067031151560498190a8a7122408d86f4a8a314940c5544f8ec24fc2a26c0eb0911512e31a85c0a89317ac9a9544791c6242aa22c4a31289510e3b282e8a88322d446e87a50d521f7428e8488a87f016c11f543d87961c947f8543b875a0692a1cc3530f0d4df69be84faa86f120c62e87dca80b133ca0254358ee60eb41965433807a0272a18c773075a1fe2a17c059013950b63d294218eba5082a15c09d2853005c0b35427a78e15daa12c6ab0fc1508e28f8786a8431aa43ee541f807a00dc23c541d87524c3aa0dc67d088611d2a0cc55b0fb9505e2e09415888e1ae424a541392c621bc98c54118a860d4c9e8540f8f4a50363ae87dca817006c0b344138826213642684f6a8131eaca03c75d0fbd124632e849108954ece1a393b2a80b0fe424b5403888a11daa00c3ef09094ffe01e83e4a7fb4b8c27b53e1812e152c31f93e0a7f73174241445f879a4e9c22f88d911dd40d60be9034a7f3225443853e78af21cdc9f353f7891231743f053f5875e4e0a9ead3a70c3e241c2cd49378b020f349ea93a6905b20b449b53f38eba4fc63d287dea7df15cc24e53ed8bce0f9a9f5c3ef09111d5e35684888ea31d5c2d88750a6174acc98582d2a7d315e439893e78b364b8c27d53cfa6364aca413c82711f14e062ee83e6a633162c7c3530f83ea0cc2986c1f90661253e4a7878292c3198412f4955809217ac0f0494f8a3a10324a6c7b10fe1251e9b487f0928b10e4241493f9fe224d602383e6925f110424b49258d560e5c3f1492183ea0caa48bc76b0f39245601c803d0a09017602e852e8de7165c379491187864c3246dc54911b5243e2be93ce92071d849c04901866a4b120e6c5d7039923fe2c583d28383070498743d58b9e0f52461c1bf263107b60e081ec85c3071417041f1838207c20f7c1c103dd09460e1825084a7070c129424f8386093a1e8c3c307a1072e0df81ca83a306fc0e844858b2e121227dc4e709f513de27384f68b3716542cd47df8b321f7a3f0c5990fc11f762cc87dc8fcb16643f2448b8b2e122a244c5970911120e2cb8482890f165c24341cf837e073a0e4c1bf039122ce46188b29127230c44948f7921e23da429c90f10a5235648788d4801724fc0054833927e20ca452c93f114921664a7885891fb253c49245f5926a17d246cc93511b121b649a886c905f251c4174147928e051a47dc9471289223e4a3888e90872554421482192aa208246bc95511ad22364aa888c908b2584422405792c2015a455c961115522de45b8920919722dc46548419206210241ac9031069229e49788a68b5725342d54819929a20622fac9170be916ae48885aa91f324542d5456191fe158247bc9010ac1211647d8560908723f42b0452191f21482417c8f70a41051e42281469043210c0a34057905e015a005c82100154f0e2f881f3838207ca9a5c59526954cde2ed9336a02f15142c690168fc716643f152c38ebe4b0a1edc58f07b54ee62a793b8a75315349e15385899e4ea21f1c3c507c50fa61e283e88e4713bc391414f89e2053a285c4eb0a15141627585048a1313ac284444b8792112a1f2c3c507c90f9e1e283e688030f1c20053838f624e0a62cc3a118b140ee3b6903aa5d71e6c2d493850eca4baa9f2c3a903554f8e1fd852ea7c30fe42688432a7bf152c40393dd8c721e5a630cc610f0d026e01b809aa7b70eb463453d98b6e190a1edc4eb0e9a0f6a2f6c7710bd94da63a6874518e523c61fc852e91b706340c881631379218e39d8862918f0b1c37a44f9a6d2231a232c53509ce162c33783cd08ca13e4478890f12b61f0a232c58b033a1f0c232895b121e236a431c4e70b16218a9ebd39712b5218e3e0815f10c54f56426840c81eb03d407d8020a79f14f49e753d3868a1d7c3c353d18eba1e942c58733279f4dcc3e053cd92861e0a979d2f307754f2e26086f4a793116c1dd53c78f6a1ecc2e048d1928e23429e2c683278921564618854a78b19dc2e053c3812a062a9d4c6c527514e363d883af27194f063ae87ab07124efe3c4894112bf25842cc895f0fbd4ef608e852ea7774c9c3ce48ad8f5616641c987610fbd1e863d088aca7731dac3cf53b78f560e4c9b14ff9820210d609f81a300f6021c0cc84348de71bcc24186691ff140ae1fc84d120554ed61a293b38ebe1e229d8c09503214ebe1d682e2a75b1b0408187f10a5a126a9d5c0db00414ea608792daa74f139c27c53a58206068a9d1c3ef082121e649a887905314b7e2a392dea7431e7c2fd852ea73f1fec9cec7670f354e6e3928506904f002c48188268a0f13ac2c78506a733) (ReplayFast.packedGroup 6 0x192b0ac25f0b7a0082b09c0b704b107762ef804103b95846151825a939b27344de560f8c76204ab06c5df047600ec0ee56078472581ab05d60b10bd2b8622c8ae0ac1720d403856098852027ab03c5fd2c0b016c10256038ca209426d5c6a91b5558063008200abff017c0ff55fd8072027aafdc05b03fd57e699982d0abef17f410155f5824a0b4aaf9c04f00e157c699f82eaabdf14ec76755ed840600642e055eb818e091413a55e980a207ca329c65304a1579e0d88d7eabcb060c03855e38d021702af0c0af04fa575eaeb82caabbf180498855dd805a072218ec54f0f3d0c6e18e851f0635527601392b28df7195430086fb091e5272aedc02d25655766210932eabaf4ccc12855d585060b3c99f81f0919716742d18672906f232c41b55d3815609e412855d186720c7aae7c3a32a31573635987e0ab970fbc2548484ab931ab42578486aac300dc09795609e233c4478584a91e5d2e9e0d88ba69e0b12ec78255c7894a12ac7844f05895e13047824f11894612d47885145a28a469417e927eab8b151c2c787491fe1570e2c6844109961a141ef8474a84f1644a1355c1884a177401e83e8ab7f14ec254859a8177052405d8020ab7b14ec2be859a927b171449e55bb9806405c60254258f565092aaac05f2aa956e61cf81a8ab6f12bc35495b50fba144428e859b288e120aadac96712d2238c48684830a1e166aad9c549010e05940c555b18a7613044af55af8c6a1e72ad6c03d0bba10941f3426584ca0104073558195162a4451189c713de1844808c34503ca4752805c1b11521400e801919322be08648055003a00608341129018a00740cc10791d4a00332643078c8e845308a41118217045e4002114d003045208448085003ab02400aad5c40307a156a668681b11729569e01c80a0ab4b346c0d88b96ab4714f425d94d8ab432b7c0668d14ab3f2a443078a56ab3b2a2c52b84ab14d9566e0da8b34ab332c440da8e2aab2f2b1c0da8c9686131cdc1845595816e2582ac9c66106d1564617d90faa40313d4900558f854234b297fc58f0e9a4bfc7f8558d836a2bc2449c1b515910c269c8815f11e6224c184551faa3e2f92ac5d3170cc24b4c2bb5589836a2c8aa6bd4d70f11561eaa18140ab0b07948ee5583811a02040105581843a4552abfce2d1d7e0b5c73f557d803605baabdc1b117592e465c88ceeaaf302e4aa180e0972306c45c8557795f206b45dc55758ffe0efa874d5752aee462c18090e8aaef0bfc17e9122aaeb494c88e830322f955cea8a81030da955c62f281daaadf00fc0b754fb8fb65354a7d556d97fa1ccc5ff4ab5956a12f42638c26956b2af425d8ab4aad715ec2cd5569874e03d2ab3c57b0976166aab2c10d02120082ab1c0432ac302cc071555f8e4a405aaaec713091e1c2aaadc0450a15556602280490a09555e2dc85bd0da9555610387710c021fe2aa9c57d0af63852aa8c55b090555367f8954d203d553e80f8ff1029655360238166aa970d9c10355498ae606aa1b5c54506d5551e13c8372aa8b16d43205543807e010c28253fb8d660fbc21c93fb0fc903d6a9a80f50351550662f87f6aa7f022403e802084e3010413847f581660442364c7f30d921fd2a9ec5b105d1233e1f78937081a233c46b819d11c954ee3d5895eaa730ffc07f8496aa03025ca8055378eba539aa9ac1990349525ea4b83d0aa67136c0a055318042053e0cc814e8f8b1e1c4a987c4aa5f06b45b852c5a722057c962552d97d60b5c5ff552ba76e1e844565529833215daa93c48f09c1549601b80e2aa47128ca90c439090d547e0d681b1164154760d6951b83622d92a8cc101034d119625b8464aa2f3d3c3568db6aa2b0e8ca89c101035154462939044aa1f15a4a86c3a70349542e1d181a8881f233420755098d861c2a459c7a70cde1f0a290c8b30a41541e2258576aa0b15f463354d191ee256a183c4fb29a20c1aa81c2a704b14b16a6892c4aa0318f426d842e98cf1ccc63354ff8e661cc471054fd8c1e24c2213c53d084d53ee3b08be8a9f31f8c462c8c50b35109e29b85431875106621384190a5d53de2fd85f90a5d53d62bc84faa9e714cc29c8535182d14fe61f853f1ec153c656284faa9df0b5c59054ed83860732a75c76112bf257c2cd42718bca09c40f054e98eba1d7c59454e78af24df2a72c17310e1538e1e693a6a9c34f5c1e954df8e6e2c52630c7a518c21f7aa6ec75d0ebe39eaa6dc90d0b3553663c394d788d6166aa6ac75d0ebe2fb2a69c75d0ebe3a0a44fc89f12d553469cb8890a6e71cdc3998c4098cf4dcc9b7431f82e60b5c1c98761276e319c18f5333a66621f2a67c09925c953364958672a95b1daca56495f92be2412a65c853116153261a9913082e31644344847482d705c4008816aa98f511c24454c58e621e1aa61c54b0c7210aaa60c5fd040d117e29a845ea97f1aac3f154bd85861aac37a54bb898234aaa5cc10f093919ae3358826a96f1e9443154b58f560e543ef54b391f64b0aa58c3c90aed52be46e93eaa8731ccca1c54ad901a23b2a55c73b1f0d52a63cf87b90f6e17dc2ed85c0a84b0e54a1254a78eba1e1aa52c62b0c6e1702a51c5e10caa1702a50c1f50481527e401939c91f323e467b83d0a93b0ab436a549b8c7e1e7aa4cc221245d525e46588608d9748c427a911a8d8f)) (q (ReplayFast.packedGroup 6 0x488260ccc3328da3062b89c5132e255c96307854111f61e2c28e935891df12dc477572386820d341ac8bc0ae2f0d44b8b57218c22183c660571f9c9a0d14660571d960a0cec58d48ef8b020f3430788ee929f253ca7f8e2e8bc71dd49f143e38bc60f8a477c54111dd5c6e3fe93acae330264973494fa9fe1cdc7b148ef89ee23bc30f88d31286253ab8bc6110f095c56468840cae2723eca1156ed8e661cc46ad47bfadda1efc71a491f878e247ab88c353068e371aa1ec60f1bd51e2e47d88d10f1650f420643ab8ee60eac3fc570f8ee60eac052570d83ea08f2b85c1d304e95c2628a8842ae0f1dcc3f8564f82b2593a3c3c75f06821e1ab82c5d90c815c0e69f82c119dd5c06b808db9058a3202b80c2b90582336ab7fc75b104d5bf63b887f88e9b1d3480f52db89a24b6ab7dc60f096e1bd2b7cc43911ba2114b7bc51512895bd62d7868704c209d2b79c1f504c1522ea458f86ade309d43838140addf16cc2df874eaddb1efc39b8f68add70d9c10256e98b6616e432146978b5a1a5ab73d119229a1bb48a356e58b7216fc3bb9682ac9716fc2de83c92c955b8e2d985b90c815b86a7b8640a6bf08f49af8242adbf38ec3988e28ac8716e41e385bd0792590a9bec53726f95b761c19408adb702340c456d9874a0292b6bc33106561dbc17656d5812a54caa24c04928915b4e1f283e3265e00f42ee8242ada30984b67c5af0b6a190a1bbc04503bd071604b82408387070c0e28376ad9b0114b5456cb857a46e2b64c14b05d95b1e3ba876f0cfd5b161ff852e9263183c49856c386ce0802061c0c304c10ff61fe881ead8301f40fc823ca06b22d4a034ffb9ff640d25c4cb8906b60d1c6524931858624c237bc2c70c221bda159c1f505660cac12282d506e9400636e861120014e0620f938098e314dc63856bf8bca077a34bc5b50d2d2e265c4834517c55af6293832c8e371c6c3dd56bb8b5e16ec3a7562b8f4a58aa171c3a105c5520e3af9482ad731e9c3d28cbe9ff705fc0c18ffaad475a8c5e7835117155ade2f3804326a55ad6192852eac5758ac9f956b38b6216ec34b5035a06a44b2b58c5370a823c4ab57c43909461accada87e2ad5b07948f556ab894655aab54c5e503c103fe07f813ead4f20141df56a58bd2077ab51c35306b6325aa59d4b312ad5a861ff849cad3f0fe440f569d91ae1182b4dc3510f0d50fea1f8242a7fb14f42bd873727f95a6625a84bd160d5a5e39887331b955a561ca895e8cf719ec2e0543fa87e0272b49c75d2969520e3ae8e8881f30fe407c484d8ebe520a228c86f0c3e161c29b873109ee114442653fd896a0f349fe859aad23126424e83f909c95a3e2a288f08f7f1cc43998e2288a311443df4b53896a2d4ab46c3a52ae95a2e48a818aad13254c3c248bf85820e1c35683bb0dea24cc45f56878d5a5482a3ec7c30aaa51f2199c2ed06655a1621c83ef2ccd40f631286312079396e3af875d1cb55a0e1e384ed0a5d5a0606980d9004159fe2a48163031559f61ff84dcacf749dc943845d214159e6291818aacef421422b9224aceb148c0c656738a4e063207ec0fd07fa585ab38c3cd0c2a4a4ab2ac52b09de0bb41975653acaa0642032c3fd00c958ee04a96532c7520ae29b882aacdf12fc25d84a516bd59b64b18c6506e121362738581108501e62a08587079a1cc4426840c80ef01dc00080788f0b1e14288878aacd71f8c62e9520a61f0eac3b9930eacd31ec41d787f2accf1d743d586a9286d59963d887f30d92149c97f5663875206a2ae3c5730345538e2c094e2aa6f14f4a9b48b38b0e22ca9a6c53b26994f9e29e93e6926f14d449b4f119e0a3c429d9c4af2b8d24963b0892484430884a4e453f884e14fa274c5432765051e2748146904313a441045018af214021b7c5e706dd22263d2888884cb02dc13241cd837e07321eac02f07a9598638f85bb0b6e1b5439087f891d7166447543db8a8a0f6ab2fc7ab0712501a40fc4eb103d120e25483ef090512462bb80bf092159760c8891d1379596e21c95caacb313b41e3854f0ece14bab2bc7ab2b6d5956293832e94ff1c240a04a0394fe280c3988a0eaca716e42d986472c7a190a53fc7370e6629fab27c73b2c9d536ea6d895aaca314cc2c187312c9f216c27d562b92c621bc3df527989ae58aa8f3d2792466084c8f3564d878a16fc2d985490e9e3fc2b25c7bb0aed527e2a7949eac931eac3d28a3cac8f0264b1d5299a53248cc371929a94b358ac52c5645a1d244c417890f2ac871b4c24e56418d5a1aa44fa563f8ebe0cecad1c57b2b45567eacf8a8aac7b136cb15563b878a0f1c2a68430ac7306b44c556378026007407080e702e313640b85635835a26cab19c855033d58c627683c72c5f1dcc297562d899605c61e283c902e158ae1e283c7012a1534216562989a65892b13c3c507921644344847cac4b0f241e39046a9870f141e394c2ac47151c28256218a9e587e27683c70ed614bab0ec1b11349586e1d083eaa00749cc8ce82f124ad112652183cd148d03e607c8449092d157e40094588a0314cc2cd42298452400a1b7c50107d10db61b7855f06d9512e314944aa9531fdca5487f2a7d314f49f45503817a540a9b2c0430bc64d9235fc6bf0d7617024f9c9f30b812bae57581b51a85586633385c0abab014caea561783ee) (q (ReplayFast.packedGroup 6 0x5d1c2ba8573032615a438387ff101637f46ab87cf08f9355e7068dfb1bb6385c70885790eba1eacad8934b072a24146ab88b5021e50343548e0a9bfb15ec6fe8ddf1bfe38a471184b50eba1eacad89685072a38640878d5a9bfb15ec27393d51bb23824701875d0f5612ec2cd895f120a0e54bec8d55021e37f2383c6fb1c2a554c6ff8dd90e0e381aaa9c4b52ad64f5448289071c4e377c455886f0f4e22cc0da83751c462c3467f82452de138567068e151bb61c1e3d396508df711dc23e86fb0e0e1fe4407485b9bc238842c29001129e38bc27d87a710b540061bc8d00919b24b40cd8199073e06a4b6b805f2ff65ff4010974701d615d4b3981892d620cb4043808d05da16c42db86472622043c156829f0ff20efc8008e1b1c022c3c64b8e310c2a12b49c7875d119a234c24389490d521e0c715880b129d400601d80372d624004407838104ea1a34aa996992fe22c22aa9d5530b36241446e81b5160e2c2cb2d8b08a003202c1bc87cf09c6507c7888d0320024a62bfec5bf00260bb40b7967306595fee1cf81a9125a0664b6b805f0ade15a42a4968b06ce318c50497f92a2a515410157f9836a25cabfbca0d2fea51fc58957f5836a38b2b45c54902ca5a2abf9c7b10ffa4ebabf8c4bd098637eabf7c00f0221124624881aaafdb198c12f57eb85ae0cdc8e24fddaf2a3f72243c8dd116a121abf4c1e505315eb63b487650b8213f4bd657e78d821ec42af57e5a47249fc10f91a4afc7153c3cd40a981520342bf0c053050607c28c9d16f2326085c8ac57dfa1d60bec8cc57dd86ce523ab91c3b32e460cfabedc76106415f662cb857b28f55f5e2c787b10fb15f568a9928b05fa46babe9c4eb09de1d52a5fc38f297d5f463b987f8890f1224243851d28315f3e26084b5095238d470a90471c3d029640280a498bb1f8c62e848aaf9b0e5c0f291de9223173c22e8910af970b9c17480170b6e081abe4c1132f3a3b442628efa903b144440e55058a7a5412ba3d2e5011e40c2b15c57d0a7a1d749f9895f2c562594375974691f33e149c445d38ba61cb447c57c79d3a1aa474b48ed900e23b207ec09701f95a1e2529686a7170e949c554f58a6653d2b58c53d2d61538e29a94e2af8b06640d140c38cca030a208c54108214e1ea589386ab035ba4ac054538966514aabcc4eb2af152562c79494922300bc48849cd812627329fdc4a127f5539e29b94e6a92714d4a4944138a6a104ab6cc76710065b62052c3a527161b0c05287b90e1e1a1462f57c38886199abe0c749202d5efe39d8eb6af7b189c1fd842aaf7718e42d457b98ed21e7abdbc5e10ea95ed61e483c508f95ece3d287c2af631c941e957998d9e5e62bc2c8012739240e1a189029ddb5e147768ed2af0b1304bc257afa896090a9c5c8052715408e2a39022af5b18b42d457118e6a209a317d711178a0cec5ed40f989a203e2311c62f0c455eae2be936e8c47188c2e057a981d6572abd3ce19095e388aa58c4ed29615e9659d84b11d995e76bce8b3b098e3b4a4a3c7b10ffa251abd1c47d08f2110427157a1898612a459f579f8b6616fc3a9579d898613045a2579b8afa0f4ab4dc75d2d355e660829797899a110424c52c3a58621345e25697ad2e39e439b8dd2af2b13c427782ee89971104265847aaf271354386579187c21412bc7c36b264e405abc6c04504795e2e0e9823ca08f11042659046958b1cdc9c88ac50f09316e2c88c5aaf131ab43794eed89823bb2a40d48109f55e1e39b8537109a250c30f9390af0b12bc76648ef8e6e23ba15ac6a305695e0e3249282af0318541a88788ad5f15ecb5754f18a7a15e439b94f12e2d5dfe3d593beaefb18449da577b82ae13eabbcc0c72eb95dde0ab8df0ae371ec4b8d541baa9e40ea315c0972eb510be2c884d7012e405c1eb8745085e18aca0d94a4aeeb0fd44135773898212ec7654eed89523bb21adc35b170a0d445e2435b86a60d6c6465771804e17440e75653aca608f4bb7c14b008a05ba1acc34106b22f92bb6d681026d0dbe023836eaed71d7c9ac5769848208f431881e0aecf149c0c857658bd60fa29e5c60f27955d8e28293ed203d4efe3ae93beae63164406e86952e615d8602281d8aebf0d341ab83591701012e2a6816500955d7609b814101d6127c242406583f201921d5c74507555d6e26b8570a7131ff43d89388aeb30d449e85757833e031cb6a575580be0812ba9cdeb191a518c6e357518e662132ba7c06727455d3606e837aae971a8ca36492f899a24ba757c60f0c2a3322752c1b117dd3a7e74f84c109523aba74fce9f095e3a92786cf0d098212a47a44f0d9e2a12bc786574987425a9aba3c8fb0f055d160498140ae8712d476748c9a7e62324638475787de1d5ab27c5832c9d5d064ad890d26955cfe3078e5e81ef04f40a080f72e7b016401054c58a6e5312b9dc08703114e660759398a8c71504a31573989b20502a32d46508ed51d62379474ae6f01ecb40813cae6b136423c57338b660082b98c441099a11eab97d54301c5012e1ee89152a865564025547d90a2215446c895d28f95cb6063813ca8db1284a3643ab8d9a0eaa638c58318e1521e13a935508f14bce97987848ae303740a043df8ea215c42b3948707be178423a54d98a7a5362a11c51328455cae246852eae53136c38957278572) (ReplayFast.packedGroup 6 0x499a719cde52f7e3b1a5b6c65126ed155e3d38733069a0b5c3af8b6d0aae4d9c63389510a264fe25b6c75f06e231b4b8988ae96d71cec79a4a0394062daa5b4d2fb16d226125b5ca7d141a1cec55047bf8f7e3dfc719873b1ecd2da639894de90571d744154b67820656e25b2c73126324f5c6384b4f8336068a209c4b9079a104a38bc54f29350d861b093310e2d2d062e895da8a3b237445a89450a3a1f72597c76b06592c7e30192d7007205ba586c81b11652bde1d381a52d6206a255cc5a72ad5261659797f516822c3458f8ab92a365b6c5b6898515ee0e54bad4985afea2d044c2839d125a2b8e70b81a895a30e741df4ab996d22d9455c8ae316d52ae65978b0d163e2ae45b6853d2fea2d042bf8195073e4f441a8953530065b5c56883952ff52ae629e97f5168215fc4c296ed0ee62dac9b781b112b62ae4822890d2e8e20142cd8b4f09822d9a58fcb0d165e2c7c0ca980b16d22d9419d97f516825fdc5b596ed3011602e5868b2f032a5fd45a08b1f2db660265b698078f560e4cc02551baa362ae2c02c2d72cda22b2badcae316d62cbc0ca858b2fea2d044c2980316d25b6c2a7860316da064401c9031163e5d6ca2758038f4e5fd45a0936f0e662544bf8948b116a2c7c16a9407073e0fac5b64ae3afea2d041bc8ae2b0031e9c96a5221a45e0ef491057ff8d6610e4ada95ccaff707d457b4515a75e15d4a1d448b9086238c28a848aaff30b04a7e47278e4e06a2031c06304055fde3af9504afeb06dc5b2548b8f4e522abf8c7a705ae522abe7c4871209116e22d88ac8d0b1a142e057a781ae037c010577f872a5dfabc6c4a32ad65f644825377a6ee0702bc5c7eb055e1b5abbac29f0bfa4c42b0cc4ed09de15ac2b69618ae6717741f4569788aa101c1e842538ca2094a48fc68d08f11096212891e816b02d40d152af806a00c48a04161828a058238bc71705c1073e2ea83030062073a671c5cb039d20de187883690d708340e741f190d621dc0f8800504a133562ba81aa923f177432340838a9a247c01080830859272e4e58cdc9907011c23b49cb939606c45c649cb99ba272c0da8ad493973374b9981b7199654546418cbb13964abc655839119c6326c16b969719ca0e9cab495352b660b9c66a87510e764962b4bc9cb255e32ac65d96972eb7258c63293b6a55f5454957573399ba5ccc0db8ccaa55f4abcadc573386f21812b76c3a72ae95a5e4568cbaac67040c2698434aaa72414a77c8b52849532e9b194cb033d535e0c8965d280704ccbe252af873e06940cc8e152dae149c988832d0b6e0bb28f0c0950a9a16341eb836b09ae012c2168163123e0354a0141dd84da077271ace35157606cc6054e35836a06dc5584e199c3206cc0da8df29c332c140db8b0e9c233b3c0db8f129bab375417e82f724a9375689982f12249372e59894ef161d1d3e2ed878d0e9d372600b801b0221326637386ed255d22760cf8853113923ae64e8c9b1932327c4758c949abf58cc47946979fde062a14ec6970539283e29e94d681ff134407f4a01817a09824ffc243047e016c1034837a6ae2214af485a505c117262e4840900ee20dc1e849cd8eba1d7c6ea47078e0e149cb6d83a7034a15a4a9a95751c2a59cc009964d02dd1cbe1d396a68e4f38540d2446b8a7a183c9a5846b0f051c1eb9996db1abe1c1c1d381a50aea1fe412586a3208a20142b983992a6a55d43938e2f141e374c71a857f0a7a1cbc484890b11f624ccbbe8c9d1c223854292854d1c0e5f3c30786f50586341c58a89cd2f1603d2397c59b2696131c2578e07162a40ac70f4727adb60e9caba97330ea2357c38381a50aea1fe4125953505ce1f6c3938dcd1c4253fcaa9875f26320e444ab91e124b223ec18794c48e4f5ccc1d381a50aea1fe43519045100a5b6c6af870703260e64a9a957501d606d4bad95150206555c4de80f500461c9c6e596971b92373c98c84af12b6243428047278a7a162c3d3978d0e4e1cbc39896ed140227fc70c97a70722166c48288ab11ba0dcc1b884890492091c16e83f32ee95e3629e858b0f4e4c644ad890d03124b942cd81512ca23c32badc58b12e62c3458887312632256c4868e15269615345835733874e06942ba87f90ade15a41cc95350a925a2c297891f00c15b6e40196998ece41126afd699074e06946af88052d63411471bc5271c29357e6af83a7034a5fdc71284e71c5a55d471b87a72d32064c1cc953501d638ccbfa8b13020626f470e84af0d5a140448288dd2fb2122470983ef1a0a5d6c7024d5f9c5a357ca8a81b516255a66b2c8a0c9c6f38dc5078e169c230e64a9a81a52d32004c70897f8ad3315d470a85270ff2092cb4c802102de01640c45699811a5e340c45553834a15d42b495351c6228246ae95751c2e041c9c58e2f1c5a5a2c71594ff1c424c6429b895b12ae4e5c47d8c712efa0544b6d8c969c2f153c70ac191031a016401c80ba9c23545407d89e30041382eb9981de9c1300ec701c5df03bd37f60f28c969bf702f412c4ddba8ba024c95b823c9aaf13c4275816e919b48fc3be924690b7517404992b704851c1e1cf83bf125a06641cf819b03525b5c02f97fb2ffa00844668039032214c40a8885b125a0e7c0cd819903525b5c02f97fb2ffa008446680392ece0cb416a81910a62011c022803f02a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3492675c5b90ed25c4a4a0c605305a344468a853d068a340c308977d277e25043d588b5124a33aa681cd031a12347268bd4d70869345668f8d091a0933f611e94c1048533a610392f893a7274c1bd8cf319d260b467e81b1172e34245c9449b8206126a67ed82d1a2133a64ef880b306127560d88b9293a7277c1bd880b19e61d84a8a982d1a2215fc4ea89d319d258cc67e8e5716fe33e24eac57f305a1d8468489d519d658cc68b96af1cae345468994772752478431c81511a3233c468f4d119a363404684c19529cd33ce4ef8d451a56351c0d88ba9123a52ec6888cf301264b5c6a589e111b651746848d3d02a233c2679d4bb1a2218141bd880b2a2a348c6798d0903ca0b5c19b91dd2f964952a5dc37b1a6b202cc154d2b9a8a60246a28d350dba15fca5d86052ff24d2c5bf8d2aa977247436e89e101264b5c0c48b7f11b6352c0a894bb1a7a4f9c68457f9921223ec6918d1113c22dfc69594bb28c6352c2a7860329ae34247f798189a6b15fca0c8cf303622ea41bd86dd13c256e45b3974701d634d469594bb298f1ab4adf83ef298d554619d9358a9cf1eacc025469895e1aa4743528f8c761c4a44fc761113e22b2822c3972d5d35360d18573205535264b388e328d9350e0b591329a770fbc25586a92aa25032699c1550b0a4112694c20d244d34861ca928e9a1f197436d4d078ed651a25d3c75d0f564fea575c38f2ff1227e44f894a93bf350c4ef8ba6929705cc16b894a93bf277c5754cf18e6e1d7c19d94e693bf34a41bd8cf11a9a0e9c0d481031a66350c2bf89df2ad256cc69d96db1a9256fc483861f2722341a678c37b1a4233c45b38d0f115a258c63293b71a0d33c66a1857f06f63484a8a8cf1072a1eac69995cd12d22434adf8d2996fe34a2c22c04727015bee1d79512905b0fbc25082c10d5a5bec4168944ae13026496b54378f4a1d742528439285a1aa4b849436b08703340cf56678d52599ca065841a9a222cac1fc951116560f60d281a302020ec2b33d6672e135c244b1541d8ed65072beed34f2fb960ee19b82d72fd660e68be820b242560de0da8984aa5313c4a94441380da181c20947e5915e20e4a7147a18ec21eac9db87a10fc960d619781e30531476e8ed915905f24712b06d327065d528e0c88ad1016118863b486210f3d46ee1ce80b0a2e31da43b28710a2bb457491291d3041646428aed1bb22e2084c8ae51bb841a087c8dd404dac1a0132388c71329461c42c19c1731205401e81090130416401ac18c3a3077d225e4468896b05f225496457fb8b1e13acae2874925be16a41cd83c50bba011c3b48765257e17049e397fab05b0e5c1c98ceab0570e7c1df58298b6e1dd4c13c2ed065950ae01c942ab04b02cc95854bba976351a975c58f0a8e1d2497552c58e6e0cec96254a9874e5444a54939cb0471db41745821874e0efac0fc3a1066160762a3879eb037475411191b8b0330b5c19b924ca67300fc99c5817ac025b0c2b69458b01b0794c06581585565802c09c04707c9471ea9a82e7238d2ba60da8ae8a0830e9c820938a98d731ac18d4201840258043b8894cb02357fc0d4580f8a92542cb4596e5020d60361c891c6a58316dc32344138b02104a1eec5451fe2407c1ee92c0b01706c46a2580983622ea2c01c1b117495ffe3a18c72aff7195c3ec57f588de4e02be7c16f106f15247f84145828a20dabdfc09325ad5dee08392ec8f0b250c3c25779836e3d02730ce6129c55d6e40683beaab70124aad570f865a5796b3082ecab1306b45e75483a87615d4a1854198202598a9fbc76b0a9e4ee43cc879aa72b1dcc198537187de10e4bbc88e4a4f7024c09b51e987de12b42444e898d664fda743d7cf0a013a163d594ea9cfb153c9ca45a18ece168273ac7611cad154e29e84a90aa6572c46e88e3120a259c2cd8555280d154e29e875d0ab6154c4af4e718eba395a734c53d18c31cc43ae8c609caf56fc359890511ba22d4654d41909052f9e6548e5717cd398647488dd28d9245608080f52a86245409b4e57836239f2722c5852ef52c8e6548be7035a2c8a6e7c58f0aed32a65128e7c98e34dc40cf4a2598e23a24512857f195206d459181a3035239140cc83830f5635b4742853d2906257c24f84349adb153cb2e4ca9ab1215fc6388dcf19523a1429e94830b36241445a8c711d12040472294b51ad932a66e78c711d1228942a781010206535c0c88d6d1ce21b5c04995fb0d6647a46549237042649ea6e7cb7f1cc212a40818e7098e32894b878e57074e5bb4b6d81a5035239147438e7d1d0a15a42c5853d1b9e256c48693970b3606d4591956902065a2c7388e752b7e128c6388e612bca39a2b89c54f012a024c4de879f0f3613c42ed94f70c895c3e0db8e7ca8072474a0189bc9b9f162c9b78dceadfb152c47856b18af6128cbff560faac60dac8f092beaac715cc2b484d707b2558aaf2c15127520dac5f381571ce9558e06d8476aa370e5435987ab0fc9537e2379562a607123c36b43778bd20dda94bc11f2bc9168e9ab93292606168c0e0504ba0964aac2049296a9371d743f153f984025804b7e53d78b1a0f5c23a4cd5875e043c66a87f886c30bd41b0537d8e6e4df29bbc5830e6231ba9b3c39b2c1e1e72998c8052e1d4beeb2c8a52a08b1cdc1a9937c918f18444634f7f85e2) (ReplayFast.packedGroup 6 0x5efc10289cf0c8a184c68c4c618dba0cac68a8d1d18c25b6c534c4af14d22a8c53881952fb222cc2868ab898c30f1400985b90b6657144048c6128ba59cc0c492bd063934761e28a491a3a2944ae28a470af2348c52092792c7a290c52584392cae4bea691c3c51a3a2944ae28d23116a153cb0f8a15115a4bea691ca490952291c48285009a3f15d43ec4d1d9492347c5219279148214ec2548d1c9a3f29240ca8d1f0f4e2924286853b2fb229044a8963d1166292a68fc4a31a3b15f43d3854f2c3e285497d839329d5345e00e8019034a06441d181a30266044268ac1b7035e26ccb2c8a991a0758845118b91aa562822539c73b110d29c63d587a7154529be0d9898a94db0cf416283ba94d70e245174a4589b6530a517c7ab0d521f8250dc3c51526571453c49fd875a4e0a4d5c76710023e224c1c5472c3d0cae536832b036e2912195c9fd145e16fc00f82ed1a0629ac53685bf0b6629bc50d85bd0b720e7c0d881b51356260c2a494552a2a57b41954a6f972229bc19d82d714e629c4b77873324a529ceb76952b14e5340e00f85bf05da28bc6818a710f4e2e44537815f2ca229b2689d0e92c8a0bcc17b91989a072e44279979f14de1cdc009801f0b6605bc0af912322620bc41bc81e121e533b611d8e08972333b46818013003e2e42688c53310c534263558395226d340e2a38d032c3e286a681ca2f13fa54acb6d8a7299db29b40d889aa990f158ca7b4c7f81b631ee045814098ef193c2e88671263a527263ac58f1fe119ee343867a974b1dac3b9881497331944ae94aff824a41da44fd453274514860b7800d2fdd0c561d185211afe0e8c18a889e8a430e7c1d183a7070614846b58dbf1a123572578d3f30e62504a44bcd6b112e36fa4f5c73b29e9227e0da8af28a430e9c1d183150a4206d457f4521836a0e8c1cf831507062bc46848aee862b14841d18d7f073e35ac1d38dbf062a0e0c44f8d5c862b148418a83a317711486290831507460e9c1c181b1175e2efc6848baa92c306c45d74521862a0e7c1d1957a862b27ac279839f07460e9c1c18b992f7e153c3018b7f12c206447f780872bf62e9463094d71a2e040c18a8c7522ba380cb528317877a16a218ac3151aba35842c285331d090c5627382d7303247247eb924d18f631fc6438317062a14d41f78521276d318600f816e974b0644afd80871ac6279c6a88c7729ae0cdc8ae922523a6380c10b91e6973327ac1cf83a3074e2e646b18d831b02354439b833b02be54dc6bf4b9993d60e7c1d183a707062e646b98d6f1a9e1eac9c8903511d12e664f583a3074e0e0c5cc8dc10ec21eac63085790a662e92630c3a31b752e661d18b991aba27ac5cc83a30b0a0e9c6b087ab0ebe14dc1c18ba592c2257a5ccd2c513d52e460b7860293d72e4448e839f07460e9c1c1896113d614ec5cc8d691b6e35f43b087ab0afe257a5ccc91d073e0e8c1d383831732236a5cfc33730712e664f289e713ea34244f149eb96fe27ac46d8d92972324741d189ef13a7236c6d7496196fe0e8c5d28961173e36546d284a11b4203746774961923a0e8c5bf8ba513a60e9c5cc849f073e0e0c21a8961172231842548d671af634246ac4c61874633b24b0cb7f13a6236c0978189032205442a7896118c212a46b28d9319e23552630cd671b4633c46ac4ba5893e040c0d185730332125c29283c72cb92e7e24f83a3173e040c4f78434973f2e4424f8b7f123a0e7c1d183a707062e646b589ef1b2a369446d84ab094205046d78db91b42021c049853519022e7c1c094770d125ccc23c4b9f901620346de8dbb068a31825c8c49f027a0e8c48e810317222e7c5bf839f074e0e0c1de8b991ad635fc6ca8d5d095612843d08db91b421a8c346870e973f040c1d18da49723127c0a0808716fe274c5c88d9111b6130425a8da71b3a1a345cf84789723127c0a0808716fe2e4425484af1b2e236c5cfd7652dea0fa25cccd9b1b5a12a46df4b91893e128c25484af1b1e247c6cb49edaa7a077a4e9c9eb095227b24b0cd99095236a244bcbb92ba23572325c8970609047608e864b2a2a2e42481c1012b9e0ac415b819b12c104763258605061609dc0f2811d3022274c8e88903072206c468d49038c0a192c08e830b04ee60440f289030c0a192c08e830b04ee60444e981e517320e5c5d488052d962e8a5ccc11d0c96181418582773022274c0f291d093a7079413b8343068a2e94481880d1012200c5d08ba313be2ea42be86ab0f4a1d841cb95b12f9a2e6436b81032a9240aa481d1e307222e5a08ec6050c960e0c1d38903023a0d0c19b8b9292072e5c6918173120622644b28925289e274c68e411d874e192c08e980b175104761c1860503ca09dc325830b0ec222b44b28969113224349c9832102e62e7c5d28d03023a57fcb0081a30ade15ccb61849d1742152c5ce857f0b3612a45cc4b9f84ee18140f28761070622b44b288990642192c0b9939311f60e9c18594632efa2e645d18ba113a639a45cf84eb0a8a5b0c681c3bd2b09250610f91c28c97192c4a04cf398ca6002675d4f70f392506a8a891d0c0a0c2c4ef96ed19e6274cc1689411012153c3018b7f0322021cafd8d111a063fbc0ec8ceb1a2a191468c86131a26342467c4d19a4ca4a0c18791ec9a2b2dfc2d994d71a2e457408184c1095e)) (q (ReplayFast.packedGroup 6 0x298420688e593b6234e26c80dd123d1036537829a85271634b26407983820cac14d8a6f152215042dc85b30526191c4e383570c2a1034a3686a300f24f0454c40799522271c30a84a10a820fbc03c948314f2288ca31894911a64e8c033806f264a26ca206ca910c2a12842a083ef11c2238c47d88d112ce4ed49d1840d2cbe288c03783cd15324f6cbf989b32c9a29e2242c4ed078e1524b1740798c2a0f14b3880790ffa2a4a149ca91094210e41f785bd003a16e400c8195035e26cc049895311ca237c4b1946d090a597c35180eb1532520c0d483af04c227bc103829291cb11cc46b88e492a706bc4d9809308720fbc063819d2eba237c30f94e3264a29e2472c5890942067c4728151079a062c2a48a788527128421c83ef28da0a4c242466d836e2a422bcc4d50d1a4f5a14dc29b0cd9112639894c512a64c6214dca490536070419584490af215fc4f04579895215e24f0ca4f14a61d743d5853d12be0e4c1ca8a1688930704527853d053627141958449149612bc2bf859b121223ecbbe8a150c1716f42dc94190daa520a224c4490af32904b1d961c8893293c254844914a215f451395bc889316cc2dc84030c8e2714527861500325fcc9c68a15040a40444f4429b8382293c195860b12fa0a6c4d28a490af21122149c29705160a4c8d84579878a540452084a90a7a27844828579116a294c4568a19142f2854a0c89e893c315fc2cd4579878a540452085790b720064482890711ba21bc4f08a51271a27a41038a1693c315f44f04a1787de05c43fe8a43288a596c14b828b238515e627683c72c5e5fcca2e854914a205445b28a468893112419581c11492292c2578a550af22942224c32b0382182c4be829b134a11242de8a4f1496292429e8093078a16e452986d1142e1aa4b71904b14812956527853d0afa166c513c90710de27869b789f88af30cac0e0860b12fa0a6c4d2844901260644293894d2cd2555a224ca49149612bc52789e10a7a024c1e28815102e1ec40c885490a9a291c52085790a020fbc48289071212242c46e847311a224cc20684490b2252c40c9945d02a2067c06381370de6040435689e89437055c5b24a198f561d7435987dc942f0cac0e086dd149212bc2de8a4f0b72294c36888150f561aa4a0692a312d2135c486956b148527963e0886f27992786303860f2c8e290244fc4b30a82183c1f7889e8d430ab4088428d82260cac2de801d0b72006418a83a301de1acc36d8111040e27920e0c1c1051a58d40da828d83820a3435089bb03622a62350d6db0d41269e887910704f243e24c1cd1321d20bd417c97de92970ebc13046a183823454350428d8382345414686a1ac3a292214dc1b114910a3614d81b105360a344c589ef2832288cae88a0885370a340e0829b12dd143e4069830853707044cb9419133a54ac4cd428d8fb6070419585bd0b7209dc35986db0a1e26cc14680eb0536587c4c1854b135a269c2548e8685371acc1ca82770b7e007c2dc801905de267410387612a36259c9bf829b0d42472c16b899a8d4309e490d830f24550a6e2de801d04ee098414d86a123f50a362de801d04ee09842df801f0b720064adc82ef133a081c4f2828d23f646cc350c30f24050a36146827d2381143e3ed85b90b7a09dc36d832b03821acc1ca850f0026007c1cf898324e605a40bf91368a1f0e5428787612a36259444c894b03622822287c1b1144507060e0850f0d425b6c4f089930726285c3d08972942f5b6c4c9832b0d661aa418a898d101a15724f2d0d121ae0c3c86249e18d425b6c28781b517222a62454d1df061e49ca350cd15038219b64be860b836a29222fac80d28d5157600e8019306214ee08881a88a1f143cb108a228a1f0704b1081b512e907062a78d15065634740e081c30a1e1574bdf85f50a76587c5f3453b870616e4b1e8365142e12a4b1e8a170a76153cb2c8a270f565a0c3ac895e8beb5d6c2df801f17ce1dacc13455d83820cac68a8d1d0aba0efc4068803153e54ac505455d8656345468e855d2f7e004c2d981df0bea5b6c50845f5861616e400c8205003e16fc17782d72db6273c5cf97ea8abb153c2ae93b10be9157619581c30a1e0e0c3b087ab0a7615722fad52b13f51576254895e8a1f0cac68a8d1d038216fc00f85b900322a2cbdf836505de288c10289c7002616cc50481df30750d96406854f0ed6180ca51960d25e9070e2bf858b0b0a286a0e0c1c10afe070a0e0c1c113ca2a620e1c1c113c224141958d151a3a4d2c5bf96db14b907064f08951120a0cac68a854f1a0615fc9a59657038210e4b0f8a1724f228620e0c8ad12ce238c25785010d52166c9a595b50a26143c2ae843d091205e43bc83c103822dfc1e28a552b8a296a0e0d52b115a258c63283930f56070c4b2889912ce1d8498c98010f860dcc16f866d0e7e24e435093290b5622a40e097db0bea182c1b249e18a9e22d44f089e5153222b4630d61f144527961958d152db634724f0c32b1a2a347425789e50afe27824f2c8b50b7e007c3d588ad145e1aa4a128383090e1f740758759304e542c4f249e18656345468e854f078a318493c96db14ba56fc483886f1a4620245518a710f86278433480dd08f25ed42b48d169a471b742a785b91a4651549fb4d2394ba1b742df801f0b7216cc00c82ef144e) (q (ReplayFast.packedGroup 6 0x16cc1499279087e296c1f79515074e27cc0d486ad289910fe5019318879f05c4037832b02f612bc0e0857f0a7a166c483886f079e0a4c0da8991130a1e9c41243cf836a2644459898082e301e4b76832b00de05ec2bf853d095e166c48288b5051a05c40da8992878315341e283c7085610b404c96e882e32dfc195807900de05ec2bf853d095e166c48288b5051a5bb452e806f065615fc03c81710a7a05ec257859b0c1e0fbc0e096e3120a22d4146890b126623742de85b90da254542de801d04c259044fa86f5091209f4906428d8f5650820bdc06f0afe0cac03c81710a7a05ec14683c112d224342cd95bf093e29644f043c1adda2a7c3ae951b13e254540da898c851b05c4146806e82f705c4195807900de070454e83c114c605ec54f828d153a0a4c53d8af1036a0e544c6951513e10f0629e96ab120e21bcbd58a0a82f705c4037817b051b06c44da417b82e22a743d3807900de07040ae829317ce29ec50b875f2ca2243c0da8151068a2634a2e89c882bb0e9c9ca948303520ab4aab406f82e201e40e0832b0b2e2a2c0ca806f051a2a4c3d3858b09d22a640bd86a70d4a1ab44f783a50aba29e427385370e622d9498c815102a605744a8895b12ae211446a939711f610fc24084f70782288c3af93d313ca271cb8c959e878314dc4b683c109da0f1cb17930f0a9a271cacf8a5727461e0c1e7806b2dfd1576634964c82f70a34549858b0f4e01bc0ca817115160704195859702f629e41498a61094a5be4c1f417b851a2a4c2c5806f032a05c454581c10656139c29b873116ca254c98c815114c2256c4ac88d5126605ecacf959d14ae515c9d144e99526165ca16943712c6298443782930f821cc453c428d80de05c4545807906560f14b768a99051a1eac354942114f225944b385490b1e23ec46888e312663fc450487252e2e271ca2a898b113e533c52b428d8b0a139c03781950b7a05c454581c10656165c1e285b90da22a643d586a92842258c4b3884311c624cc21c8a610b2205ecb71959f2b3a295c94d83ef09c613a4379417ba4f2262c25988c7299e271a037c5bd02e22a2c03c81c1065616e44d9806f2dda1b4454c87ab0eba1aa4a10896502f6157453c8d33141105ee46888fb0a860cac2cb96e32b3e567452b8fe927461e241f7817b105d01be195807902e20a344d981c115261e9c50d8a790b1a58e454983c5079216f42d9806f08ea11dc06e869880df162c545849f09ae5b8cacf8a5700de13a606e89da80df0fbc2a183c5079211f433487c312a2256c4ab895911ba235447d8933274613a4379806700de288c35689c7294227ba146c9b30a8606545458a61087212942c4828d15325bb454988b312a6255c28b88fb28722822146c5970f56599a0b8c0790656165c1468171136606540d6898b11ca298421c858913c65bb454c87ab0eba26744cb8a7909ce158441c93911411278e54989b30e5e2a64a088a0891cb0f14472499d87260e54511941913dd265e2ae8a572a2a4fec4f74171851a01e419589e313f605c42bf853d036226a4b7684a313761eac3ae895f12fe0e4c4cb9419133927ee29e81b1137227ec4d496ab120e21bcbd5899a93f70f14469899493c70a340da81b112dd15762a2858f078a004c00f81670a0914ee3ae897e851b070403c801f051a0e7c63483bf10165934bfe428d851a01e4a8a81c10e5e5b942a4832b03820a34b1e80790a7615fc397801f0b7e0bbc2ae49cd8f560e4c4af497f8a7a1eacb4a455d8026007c2d9816f2f3e51740ef8983139a28444fd8e5713c514ee03c828d03820caca8a89ef0a760e7c63483bf2d4e202c54c8a932c9a0e545788a788a7754544f7872f14460e443af963d14ae0f1454c96e50f564fec2a48a6114f205c44698af113bd0a3603c81c10b7e007c513898b0a762a642ae82ef14465b941c9854914f22bc4549880b051a290a2aec97f144e298403c81c1003e0e7c2ae880b05265ff2513c1b5144d290e2ae8078944f25fc03c81c1130214ec4c98a272c4e0de4b1b4a278f5614f41498991130a218c4b9453b803a006429d497f92fe153403c81c10656294c4c58195148614f451389910ad21e9cb26978d09ce2612529c97f0a9a0cac21c80790382165c5218a270ad2064cb2681b5152629e42c487a70e62139c47b895b2631290e03c880b14a9289ea868a2692ff0cac03c844d09be290c529897f003a00645379831022129be25381a9062a03bc86f453b874e410429d497f878a262c4bf84a3079a4a42529c80b100a29c4279844d0b26160429b84e70872165c276964b032623dcbc6895b104a2a4a521c0790382290c2a48a5310162014b268569144d294e52180790382294c2a48a5580f20704b7696e5073e1572529ca4314a359342a485692a1e289a521d83714f1289e49696e494332a143988aa2942f29ec3988a9c93c312c4257898c85371cc44f24079853606dc03c440d8a9a5154b1d4079853601e420681af16fe26ca206c9e1081922fe0d989848cdb1534b17460baace511ca364079853601e433681c12dc60cac0db959f2b3a2a2c50b81b31316182c5118341117e5bec4f74a178b7a16e4545832b15321b4440a86a9255519b60e0866c93c306dc14d49538f4e165c21c9840923f04040d14079853601e40db8a5680f30a6c0db83c500f2) (ReplayFast.packedGroup 6 0x21742b087dd02aa1b3cad0889f11422c8ca958f4291431bbc3709116913f01340c191288ac313844c1856102aa1b3c22c845d22791b3e82c906105ea415a2b0c4e10d9e158455a84a72cde3d422b0c561009921760c48ffb0d9e1f74066908b025a42a23eecbdf17e654ac61647938ba25272367caaf0d4f2b0ca958aac8d3306c45b7457b8392069c05e825f0cb616d42d782972a6a37ec0859615021e0404a8193170af615740d286a503121a642b4870d006e00f426fc47d09bd1a9630186990c8d15ee0e481a7017a097c2dd82972a6a37ec08596152fda0404a81857b0c06063429387f9077e203c0c487cd0076565c4c1833105d11a662a6808f031515ee0e481a71bf604042ae45618252047c84441a7852e07240d385690ade15d40cd958b056e09622aec55d035a4d222aed3351549120623d84e307b30f6423e429783920c541d183bd1bf634b414b848123e20a2c8634481850a0a0c8714297a386433414b924485130a248b1828523590a268aa9177052e42ea0e4c48105120724133829506320c541de819d20a20a0c847448185120724133829503520ef40ce907e85130724131848121ee0a248724481852a0c6418a83bd22360a0c85c431983520a5615387928513072413482670766414c8808125005a174487d821f25664c2c42c86dd0dda21f487f9105059617dc1de827721fa1b649788287021242da0e4c26904c6099c1d981c9052a0a2488190e520a644043718125005a1744985821f21f50a26133826303920a5414482f7833a4192144c267033a41f414482fd20ed0a26133826920f61b8c1d988c310b221f417b907905120b44166821f15fd0bde13383bd20fd0a5683a819d21ed07261348267063212040e4831507460e7c1de911b0766491414b8295033a422c842904f118608340bf80bd10ba098445385bb06ba0ba41879082852b0bdc18182fd2426097491641c98632099c0e4908d033a445a0e4d53509020c6413383b32dae0b9c0e48295033a421a14ac295033a421417e8313041a05fc450835c8393444c8889055221e4b34106802d05e2219442c81c889030c64131826720ce0674873431984d2098c133831904ee0a041428481233a0ef48d6448184d2099c1d98481073e0ef42ae82e705d2006c977455d8ac2082c2e8855d20be427484a803105fa0c3c0bf92b3263e0d722aec19d22a11206852819d226d0c661d983152a6a120418c855d0ac342bc0ce914a8abb082c1d9855d024a4dec5a0455d8ba2082c1d9905f214a00c4959885d114e427417e831302fe0d7218cc20b2a6a17cc2ae85610af61b8c5a0843f20b60c2c18c82e720ad15ee105913520ba0494aed82cb0baa21fc8a68867262a07bc18c91208ac3082c01881c925660bf42e8819d213515762f9885710b24d5c43e81ef05960b3418581250dc60b9c8498319214512062ae848121de067483744818be60c541d986e3090243b48758213062610fa2aed0f1033a41c2240c4810426067483544818be610fc18582e7033a41b418c9068887f0b3499f81ee881b19143c78418865716c49ec41c38d9e0ebc0878cd5035614b49f7407991b605ba037c06f00f228da0aec8e112ca34ea03cc0790ef201bc0e1843f02ba0cac515840d0901057603c806f0eb21d7c3ae9683142628fca88880502b90cae037843f0aba279c03c832b095214f43bc857f0b36395c4828907147e237443783a72dda06940d48a3d0ad203acb2695cb1462156c412455d80de5454240443f80de10fa0e1c06f038513a6359838f0fc50706482859a83771aa43f1417b8b0629ca03cc07900de28da03cc07902f601bc51f81bb2db628a20ddd6590376267a0bdc079038213a42ae81b7065601bc3ed84a3078a004c2de801f0b7228a42bd851d2c9257144048a3113ee15845158a4502de1b440bd457b8d521acc51c850f13cd15860af8e608abb01bc516451d8af610e4ada851d0fba2414288859a89ef15ec21c87a52b6d07060e0807885271d8414941c1838213a60378481836a25da0e0c06f038210fe0d8899e85271aa465441c180de07040e1c1b7145107062a7961f00de070c93c8a13065601bc51581c12cb228fa0e0c7611cae54544f3417b82be45420b8c3c50026007c0b3858d2c4501e651d806f80de070403c817106f227720b8c1c100de01e4195817115362a440d889b714a22a840ca87a7078a29f427385332f1a29940da898f11a627720b8c1c100de2a842c58195065605c40bd829315222994459895312b614341e7c90d2acd05ee0e0806f201626da0b8c1c100de2a445508a7d0f4e14cc4318a0c80df0cac03c806f0a7a15fc0bd84af0b36241445a828d02e20f3c0d896ed13750f3e0b8806f0afe0cac29e817b095e166c483886f079e10fc98c8731036226b21e7c32b00de05ec0b8857f0a7a12bc2cd890710de0f3c21f88b3036226a21e7c4af079e10fe0d889b8879f16342bf853d0b36241c43787a7036206d43e1899512de19a406e97b482e30cac037817b0afe14f4257859b120a22d4146890710de07040b883cf154629a498c829314310f3e0b8806f065601e40bd81c1079e12042bf853d095e166c483886f120a23742de85bf0b7216cca8a83a7034a06a42b480eb2c9a10fc533968713e512062bf853d095e166c483886f120a23742de85bf0b72)))) (q (q (ReplayFast.packedGroup 6 0x1c2eb85d10baa172c7dc8fbf1f863ef49b295c11f1a3e0c0168051023e01cc038840303020dbc7cc4007800e0c3c7d984ef06160bba003c1231f1a05a403a8fb9006a217c41a885726ae001c10681e3038e083c15781f31f060144af481ed0be63f041ae8f9705063ec21aecf831f720d747d88f830ade08f41db848f0dfe1b5ca1d812915910ede7c18fb90a52148c7dd842d080e04ac567435d822604c403984071f7507ce7d8835d03da014c0f9435d850607ca157c27703de07b42f980531f820abc7cb420f9f7a17c49e195e900a63e0c0f9c99d1f2d048e09181f3033a3e620f9c0391aad072e27784f105d9048e0b480751f7200d442f8835041a07cc7c1407590be20d403a8f8d0396218445b820d09d6048c1078f832b8210849ff8fbd28e211b42f88fc31f7e1df430b86ed1f61083e016820d03e7014494b41cb807a011c7c18f9900a2047c107412380ea3e34016820d1f76072c01e80471f063e640288123041d072e7dd8f8d10c222dc42f88350ad613ac2b181cb1f7a17c40f9840328ca0f920f9c6190de23ec20e5c4eb2b825ccc7c1840300a225ba03ac861116e217c41a820d09d6010c0f98fbb03963ef4ae097331f06100c0138051030601d20f9c04309d65fd42378fbd2d6e0f942f88fc308061df430d41cb89d64d947df80430be21bac30c861708061df4a388fc282d308340e5820d09d607ca003c20d03c613ac295833105c2001c432885902d207ce2eb85d11f723efc9b295dd1f1905a60038869114e219442c852b03c60cc41708fb70626083427584f110d6008c0188f99076e0d740bc8168800f14ac0f1833105c23edc189820d09d6001c44288570b4a4f0c0f98fbd0b3a21ac01a80271f7257047c145a5841a13ac000805110d6338c7c185d71f7a57047dc42e185e25e547d940079f6e0c4c1068007133e07ba003cfb7062608342d289b51f660b8400389a8936b14ac0f183312f290bbe27882ee935307b44cfc2811f61267601b84ed09e202ccb9e49978a4615da107c20f004e0bf40c0960b10d526562c6847a93230bfc7bf45e18bc25f4a1aac3551935130e26184c71e1526364c684bf09762d424c6cb4d098e3c2222bc457214e4a4422c929488af263495084572165263622a845d215526062ed875292e324ac33a496f824601ca15fc96f057e0b246dc496f95f20b045b7496d9206302c0d68b42920706bc71a48c58afa14f4462940e8f0f27bc3c381b713d11e1e3c3806f02060c540d4478793de06d44b846a1816604c4247805f0d4102963c380a48b9300a42e448f98f4a58aa472c58b2f65235626b8c7e8f430e4c3d048c78102585a461c6a511f1228e2e7969691430cecbfb40ff80fe03fa44fc5d113a1217627896548fbb04c4a6f474f8a72391238cc7190e9d1e2eb21806e8f0f589403746cbac5201ba352d62d00dd1a662a0878a8cb7594c0b546458f0e4b0a2c0c537290115ee25296848ac31524a4a44e18a825e0222fc58108bd0d6e2c194aa810b5d7c1ad4065810a0192206c04502cd0f669a7820686d317f411c91bb2c0d0bde2d685b70ed218a4c0e8754856f135440688a2855b074c1214289ab6603d2135c2ad2bbd02be13e80af2c0508c60a69314845f03a432e421d835a0872113c985036a30ea0dcc1b916de06b462241b9837206d455e41b983721a6210ec1b116e507460e88b0f03622aaa0e8c1b52b11072610a8213200d03862c69790816f1b2c923401d8392007405b891d04b102de1d18902809b04046fd401d843a013410880b7003a08240e48227077a15ec070825904be16bc2da865b0cc21a9415b810f04d6457407281d104620a248dc90f7237e08bc83a4289843e475c83b8aff15c108c617b90e483a30744118426b8e121382118c23104264654835812515c108c68b790e720ce45d4117c17f08b22e6a0e8c02304220824107820b041a401c914803d01461744911840308520744b3b9496844f09ac1df421d809a08240e48560816f02dc2b482890349086610c821d046208b41159018843b086480991b9045e475210cc219043a085410b9032843b0864810821d244d0866109821b04324092108c2270422464c109821b22e5089e1b4981b043e089c8de4369a2b24554116915e8423082c1088d28851307241d18dfb034502de0e480b701c209ae1d182299bf62d3c12c40e1aa6a15ecb0a8259021606a205bc0b7009a08240e49317001e096412f83a30b5e16d432d847d08f60f64990803d077e08a43848644816f07240268209262e02dc1b4826b04b216bc2da83a3120603840218037008211d40d2856f077e08a4384840d0c8500760e4804d0412158400e898307021f3400e83bf062a0e8c6fd8d2d1baa0a2238ac4a316c115ee05e81a8803b007412c825f074616eca9a82ec803b0054007801b003a318c173456183b607642d787148903497c8a182f324f90a5e81b8ffd05e640b20d3c73316d501360e48297034e37ec0878101017a54d4085961504be16bc2da85bb0cb615ec98b9503009a0e02048c1b5154d0136a9a957505da0efc40487d10f9a202cb6b8561012200ec0268189155606d45e7404d809a5662048c23d047e0244320404da6b600ecaad848104823fec27087dd009a05f444f47ddacde22840ab8e0c8ac3260c9ad8049007612040c4824109c2) (ReplayFast.packedGroup 6 0x56fc64949cf995e33944e78c9f0c060544515838326c622bc0da883915b2247446d89eb19b128ae57181a4944f285c29e8a27145632bc4508c9e945714f451589c1191252dc0da8ca528fe2b22515ca170a7a289c4508393137e565c578891d11b63252513cca1191632fc50dc33b27a1285ea8696db0b161cbc50d89cb144e32844e18c8b19721d7c399833b08d6568c50b8cb11966558cab44a27adb60e9c0d489cb0f4e1c1c4508d11036a270456482891949286e1d381a92a1a06640c985692db6329c65b8cdd192e271c2c58733258a5fc466983912d16041c6404a17942e28660da8aca942f0e9c0d495050e0d284e0af84fa94231c941c197f0941b54ac64b45098b1a52221f3c3e70a11282e0498ddb047a177c12049f785d2097438f97e28a433724290496193e20c543c380f512c235e46bf95352ac635dcaf38baf1ada27dc6c0403d8ae615a406d84cd020611dc01e813892c30c544b08d7b1407040c0d449619afe0c543c38a0312c235f2045c5450116136cac34a039aa210e450188e11afe0c540d88baf16fe06a4bd48d7694070c54a9a87871072579c5d78d6d272236024b0c28912c127ee081813c93ef06dc6ba81b1175e1e1c0da8af3062a0a2407a81a91afa021c08181891af6054425493e71aa127d67c289c893e7560c0c449f1862a06924f7d7dd065d13e62e7899f09f219d24f4c1b71cfd279e17882f5235d10ce2198c9693c706bc62349e18a561242347c68f08f927764ee89e1243a0bc48bc49e185fe0bd48b649dda45a45bc17c92128e9b163c3a649c98a961d9c40093dc93770d244dcc2b9077526de295865d257526d6406946722e21e7a4d4ce35036225b24cec2a700b2123c099899c933f173c01783d0933b02f408849998b2211ea4c0c5470a5d1a7613e80af26660b3a29fd2a10d3a42aa29cc53f084e14cc29c8c468f7355340b546cd8f6e1ee4366954092df14e4b2748a7979e38b450d8e209147184439986fe910b0474ad4486b866e21a616b881890cb0034a14483182be0c1a40cc39103ca31aa37fd6892631194e8cd82f32319186e25d8ab9116517ce0fd83308bdf057c0aa8c088bd7003ca0545e7835a2cc22f0c8052a1105661a981590e6e44c22ebc6ad24ad172e16b833b249117263d8837e8b4b17742ed8ff089eb1ec41bf85752a1913b6008809e88db0d9c1ec4433994e0b5c65b442d87660dfa203c9bd03150f962468400876f162c0ca8c7126310d760d88bf685df011470142e1a9ee1002157c8ab11710a8e9e4944e841f5f7419841f3854637ea0ebc52b0659073e2e781bf8dc6193c22e867282db0a840584119842e04620b4c23f042218120a9c48f0e025e2a0a2c1252bad048e2f785c7045a1df49b6411f8c02075a03bc235016101ce13f8652800f001c7d1807319da05140038fa302463f0c7de8fb50efa3ec411685230a561e7408f8f8d00ee3ee42b585630bca3efc23e845d19a207546974145800e3e8c03981231f863ef47da877d0a4614ac3ce811f1f1a01dc7dc803b0ad6158c0f0826f1f7e11f40e5845d1f660bd4709412389de13ac29585230bd21d543a987cd0f3d047e0038fa300e600ec13693511f8601dc7dc8fbd09d614ac29180751f323ed43ce84f506021df47124077800e3e8c2f5815309d6001c7d1932b00e61084a24856b0ac611ec137895480e73ed47c180071f46148c08f8f99031e06040a28fbd00e63e34020826d024601dc9a88bc706023f0a039c1451f7a3e0c0038fa3023e3e640c08523031e3ec42758529024201cca24932b12aa10cc13784d509ae3efc3768abc80e73ec47c18121028a3ef40038fa3023e3e640c08523031e08ac2948fb908621724204845d178e3efc18080731f8505167c180071f46047c7cc81810a46063c7d8822b02d23e340a282371f1a001c7d1856b0ac641249aa826f1f7211f47df845d170d047e27584f10a46011408f41459f5a01440128fb1024208ac0c080711062072c7d982f3028905a60038fa30bbe054e020826d03c104ae109830f1945048e27585290a4610c4219846f2891047e0c8816c823317c4bf040ed826a09d2053c6ff2a4d001e0038fb480ef13ac201840908163ee4a3a8fba8063232c30b400782d23e640bf81692cea047c4cc84eb179a001c7d680771f06016c0b48f990062071c0df856b09da13c47d8821f170208e47de812319c601cc42b8fbf03e61bb401b899d17262f440108f972d02029c555943f280a054c5e580ed103101de0b48f99023e001c7d684ef09da13ac2918067044a06040c78b81179a04647e181cf09ea217c7dc8835024617f42ee8fb1025617040f98f8d024201dc5c984030d025b4a0f9c1c704ea2e4a095c4eb00865cccbfa84031f7604ac03b41239f8614ac2918fbd0f3a1df45e94119823e148c0b48067031e3e640c08225170200c40038fad038e01cc7df977110be33dc41a81231f1a07cc7cb804f023201c20f9cfbf00ce15b42b584ed09e2017c059802100863ee44518fbb0d42199c27784ed09d6090cbd789808247047c03981c7018e09d4091416989d605ac29184f102de00e40c8412380e63efc7c6856b0ac63f1c3e697d30bce3ee423e845d19f5047e27782fd05e23e64b648fb280eb00fc6ab40738fa61782003c1e3000e21741704007841a13ac0b4885f106a)) (q (ReplayFast.packedGroup 6 0x1ad631d89b48d3f0e7c07a468386525f7233bc6771eba1ab46e146778d5636aa188d77717890836188820c8443040c12f84d30442193609f80370279125e12f953f027d11b6ac891c4869711b41a58335170511b6651833917090f8e01d827486ab444491682fb24250c46042834b06922e32154d28124c60bcc8a342718206134cae384988443040c01095c72a7108360428bd306aa37da0eccc97191e12d4648404d901601041bc81d9009a1364a3b86890e1e29641df820d0126282c09f839f049501360ec8379009a202c02087bd044209c44058041077e08840ec837914b24adc53d804525721c4c38585ad1416355c26982ab08da1b6a138c3bf02f20ecc36e8113041a08240498a0b048618c449a8271234246ac8bd900f0b9e0b4c014887f10fa20cc47e807125a219c4027916b0c9a5844861427184e20b4c43f931b039a40fc3c9929484e3490c81385d10f2631dc43092451256563c96891f6841b0efc1c1860504b2021c03d81871aae09c41549221041a2984a51820485530efc1388259043e082c11191dd25062984a51960684e309648cd917b045a084c8d3836922c508863e580e70cee0de434f8041009a202c2b081d92d9a1a0c0a883bf0fae08840bf8fef2d92216c19185b70c8e05a2110c3791a0233ec67f93d519f105fe0bf9255231a0bfc93741d9901660ac11080e706f20104a2e880b2ae219dc344869f009a18140ec830306f21a2433b869f10161f2c2b083e319f633fc67c87d72ce23412110cd3510160884385804106f2517453d83bf302a05a2110c80b3056202c02081d986f251740ec41db8b624b020ecd04903e61812026cb7f00830de40268d3510160ecc36e81130f7a01040ed81d9110a082413891ff231a487c169887f10fa4c6c47e82a929da088495992d124ba40bc0119269012e5212154c5d10baa49a493786890cee1a7a138c25d04cb3fbc18141db93aa34020ecd5a505ae56a20bfc9e723360be494540e780de040c12f40419a6a202c4aa93050082039c82481d903b655c4571976128ee00ec2f2826481cf2554a8080411a6a4c1440583bf01ce003401d804502825ce409b84d304ca19dc382869f048216a428582a90aa2081c1b3817f1f4109961df827102ff0e0cad496ed062a067484c90a1062205fc1324271a2663ffc8a0914f20c6060c22e8b9a84cb2e845cd8ba92d5e2e72073c80b03c25aa42d685af0bbe1c4c26996ed10161c2c1df83a30db5010669a880b00824d0c9ad82710bbe1c2c3899477026a039c00a83bf023e5da212fc3c9092d096e11b85fd2ea907ce12d81f32c0e0834917820b23b90836106894084b7466c8bd822b0426403cb03916284b307cc8cd917b0456403a0f9c1f32072087c81341f3844a5262026c04d06f234d46808ba104be343468d880b170d01361bc880b009a07cc2c786b525a6573c12d41f386f234d412f81b11722202c0b58259077e07cc5cf8ae104ca1c2c6768136809b0de4405804d04b334b415283be809b202c3e9870b009a0de43ea87c917224c5c40587d316c2136c5a7983104b101360b5804c973f194c5c94b919016136434493170e1e565462d4b8786722dae16b925496c31c3ca81959302792d3e00780c10bd6265cbb1404d86f234d4405804d003a581c09b98312c252d0638785f70e252c8e8ee8279240d125e1e3849700dd1b162a897dc8d7f1b1403786be961b36bc7b08f651d663cc47a38ba71e252b861388ae12d5117962ef85e52ab92bfe2758dce8e471dbc01082e50e450cce2db877506652b8e9a181d915c300ec09b449789a6125a42dc6830f961f4c1bc80931416216c312976706461c8c9e24acf8a9e188427e97ad2fc51f5e3eb87d328dd2af60c38d570a5d11b6aba968d18b20de4a2e809314165d9c4a6846d0496047c2a4933924f52ae600b800d02dd2ad62a792f50c064c9c5974aab82be16146af9390954f13045074aa5820e06a2551cb6700de03d2550caa506a22afa54fc03f0082260a54ec1f52dad2a6e49081f52dae0cc40a5967294fb05440cf4a7b83b25d84b9d417d94f605f40bf901c94f73fcc0c1910894e720241df4a718182068a537c3bf10161f3c0a0847d09b929a609781a28a17163c2854a6794ce442490282fb23f1299e533910b05e647f2533c30105ea441a532ca651aa20e4c6a74a65872a0e5c6e246539baa194c87a4a638ed60cc2530c36729ee084252ec00f2af9296e17a8fa494a3072c5284303afaa0c0c17f830121e90c0e8998303233529662ef92b694af00ec0ec4a558a9e4bd212fc2e905ce16ec00d825e94a7494417c928494a308c42bb425599fa095413a4a458ebe11aa521c5df0c8528fe40189ea947717f40588a3a947b0e849ca4a3ba5ae4b94324471b8ee60cc4340d48304d606a2284c191031215240b740d78b1a066c06b84450a1215dc34a86810e350dde1bb8a3999da16a2516c5b726f1289e02296c90b62077a50cc1952915285ea9a81a92dae60a498849eb8ece410a4e7c4d70d2a11e24e1c5cd26b9270658688ac937f289c50b96b9112632ec4e18c8b0c06344465a81631ada2862449c9cf13d6224c4df952b138127ae655952b1935224e96b860313d632246888ca502c635b444949eb82a206542be952b115a258c4b48473121a067cacb80c72806025409e8c8f0206) (q (ReplayFast.packedGroup 6 0x241448388dd10de19e4bd587068cf33da46da8f4d0eae3c621b2cf0d1ece36cc7a594c71e2d047606e850f2e71036e0d386db014a0d9408e98370afe545406d86b11ed639ec7b7853d29ba19e42cd890911f65df466c94cf1e364d3419d8e288cf33dac24f84af0cf23d3a06dc39f125a2dfc06d95b916ce31a45518573026604c4b9d8047077e29bc40746b1aa2a15fc1ce853d086a25a4486859b093e19e45bf8f0c8cf3247422081032a721e2c0d1803d833200f40104435915a31c46b4439d8f5615fc73b8f6707261d84ad88b7f1e2d0476c1b81a7014a136408e80db873e24b45518c690ae65cec06d8c82823b1b6c0268c6b034e136405286dd06ca06542bf9515023a2a145418a811ee239ec6db84352c660e440758f4f16fe3c6cadf84a907de241448388ab11ba21bcc00837309121f0c3e082df04921ac44e1411daa2a15fc08e8a1d1cee35a4b19875d1cda342c72b85711cb9047602684d9032a15fc1c9952b115a258c2398c6510de0e740a88e270f860dcc0cf8669048a031cb6a97452e6a04741d2d32b04e90e76456896511f654ac026945d27520e744df8e2528c637fa1cecf6d1e32518c66b4365b06e153c1b292d7010e587c34f4365873a19e41b292d70c0600e40b783bd2a690d9696b860300725efc5bf8c6b0a9e1de40b78377003e0664a6b81a302063c34bf28364873b19e4c1b8229873a20241bc854f0c064b5ca8a8b7f2f7e08a401c95fb14e605bc18a801f0332535c0d181030dae3c34951920b051e47aa1cec8090a9e4bd455a8741073a0e9233cd837101a216c96b83810a1f136434688d32b821c4a1d2c76b2772153ca2a860314765b2419743659126335a113d3b90c76153c3108364814b06c444286c50db6069c05281b1306e30f44d682270afe5e6461784af074a14e461f859b2ad20404287890901b6305446881370c1e5d3a1d2c3a5147d089e0d88c3d044e310a2f0cc430f561bd2113c57f0bc22f8ca0c82268bc31eac4d683930ec256c460a82270a1f0e8c4da40a58d8a15fc0d3850f036220141d286c30fee14b4823806f0ee21d649c587b72db24cc461f80a50cf2127c2f08607207a2e24507450f8d8a2e1428786db0d8a216c63581b10deb14e42bf89ad17c6310ca7d8393036a0e8c4af8985093e03d4080864c8a1f143c362c9410dea1b6c5fb81a718ee1a140d88773135a607c362983698ef31dc0d88bb698ef06c46114c71a84a52d43ae8f6698d71eac3d38f70984715fc61e8c430f5650941ca896312d20e7c632890d184614e42cd81b5095e06a44c28103185d308e59782d525a92fde37a86db036222145cd974917232e440d887ab176e30fc5e68395280e06d44b1898510de0104bd58c4097372034c15495589b2234c06e94772b82050237ac6db034e2e6c4a086f512aa06c45d3cc3f17c62f344508ba692ab06c429c857f176e2f8c6218c3d072253ec3d595b112be06d460a84af12aa261237acb8d10061bd25d3d6ed18812e6e5cd8940971b2e345c84b9f836e394a5cdc6db170f2e345c88805170d2e460d88c428deb1bd45c6c1b117c654ac5e64b8783620efc1d38c428deb06c4b4c8c428db71b6c37a46bb900e2b3c3da8689100e2b3c22186bb0cce095c1bd4b85a83260da568c80d15a12e0e14f827496c313d42af46db93ce1b6a571c4d91ff1279ea8a98368deb0d740d386db1afa28c42bf8ae31d6a297c75b853d16c2166c48289091216237445a88fb12662e0c72097471d42183c5c28ebb2906279c37a4b858c1e34eca5e8eab16ce26125c1c53d124a3aecb768eb92ea2377a37ac6a3130a0b0c37a4b61898e130425789851d424c1c7554a5f946215fc51596db073e3aec720892512d224349a58a5f1d412b8e5188ae115c60e7c4969535073206a470a85270662017c6318b61022226f406d973896c32d9cc1b4ae39d6e35f45188e4115c63aec5a7c80515ed2b8e3af8a310afe06d44c28b7f2c663a8472b8eaa95c360dc5188a2b073e4b5c301880d2f7e0ddc65a95fb14f707cc1084685874228fa33cc6790d092986046823c831f153c310946b031d297e5bf983694b303743498274831f080c058800d02de063a2b8c1b5130a135c04a8570941745c42d449e7875a28c4a1d9483035203d435180eb0206558c7558ea11d3e4faa4eac6b3281d1b163b9956916ce50ecab1856f0d89121e257848681ab03549d549b591aa03d24aad307185d25060d88885836e3022382c1b118811b6e0db8e92834f069c382457d821e5524b4841a78db6308c7988a5f0afe22144a08e65125a0e7c0d48e152d7a0b544aa8f371e623cd429e857d1d4e065479c8e0d034e5d64a458ccf072a2a6c6cf49559e6260dc52f86db1846250473297470afa3ce44428f350eba3cc42bf8ea728322d9c0268d9f1e2225fa4a0c57d1e72221479a875d1e6214f42bf86db18463a9c3d58a5f072606d44af8985093e2dfc78384a9086a040c79548858db6308c753857d1e72297c515839f1cca54ac706485b809a60da3ebc39f14e51c163828edc8afb3cc42be81b71db915f675396ed1e6e3cc43eb8f350afa39944508e0c8afb1f5c79a8f312dda3cdc2be83a71d4e297c3b98e0d09ea4dbc0d887f312b6308c402890d2e8e3ccc9a58f068faf1c14b6d8edc8f2720044f54705836e3cc236dc1b11e61) (ReplayFast.packedGroup 6 0x137428e928d072a368a2b8c3791a6d089e1b28041023a069c2f087db2a2a089c73c952b1c4d0d961b296ed06f234f21b4c5b10c810d96020811d034e16241b296db16fe15c47b843658082178408e81a706d20d941d38f710afa3dba1b2c4bb2a2a16240d480eb02062dfc1b2853d2ace241448388dd10de22cc33c436980820da47b045e1aa2a0e7c5b3953500de28ac1df86c5101d15f629e861a8ae33d9478d97411165122e25d84b71e25109e24584271e921aac6d1448baa2e3daa213c6b30d5236c21aec96312ce210c47196f68523166421c86b32b9a258c2458966844f2704459881b0d7503e63b090448083089c1ae82910082089cb6d8b8d1736308c07c42918362089e0208c3b1d661edc7598041044e39cc7b182911ebe109c37a8e20884f2034b4c429194f204740d389c11eca200c213422780823d8c759822717363d7a113cc3b023a069c459895111ba06b444989848083089c020835c81f32e145db40418522089c07c8705008260da148c22701f214e408e81a7052230fc61e8c412ace241445a857118861eac4569409284a5084a068be307062edc61786a3283215f22b8cc59174d0a460d8822781f23acc7b182271ebe010436d4227823a069c7b08c3b02d638840aa8353044e3d9437a951d16ce224c7a388e312ce0a32113c7ff226503e6113835d0ae2089c08e81a70b0e14e40da87a7130a0a444028931036226b461f8be3188653542f08393176e257cb58849f096a30bc60a810301fe03e4be2864d004124c6a0c8b90852314e41484571844e1ef429c811d034e15c41ae8751036a06543d38985170e06c461f8bcd0e663fb45b3978d185d15c608e81a706ba0a4630d81b11879089e61d8eb31ec2089c14888050ae23d92148cf61187604740d385870f7a3d7c33788b312a223740d68985112639cc1a38290844f1ef47b082271875224ea0c8b672b7236bc7a380eb2d0d2216505831c8f8b0c5451547b78fae5bb47398f652ba23882213c76729510dd621b8998823b047422680a51d650a46213875f129e1f12113c16b1c421d444a7815522a5047622680a506ea3d9408e82911ebe29e4113880b101a0ef47b18f610b161d740d281a91c2a14c4710952b2eb24dbc7398cd312a22a6c45a94b51b5d089e22680a506ea3d9408e82911ebe1edc7b08227102739cca958e208f6f113405283751eca1d74c188daf296a258c69b886f06f23d8c4a79318823b11340528c3b06ea3d941488f5f023a202c4068f631ec215c6a088e20823b113405286db089a02941488f5f023a34da1bac291089a02947af8375100a29e457b4375889a029461d82911ebe201469b811d2a390a4622680a5032a1edc1488e731a6e0de47b18e210b1654ac7b283691ec228fc508949e86d339cc710952b1eca0b5c7b1858b032a29e43af894f0676522c63383832a1a06a42988e1485231edc148876b0c064b5c58f814b165e0cbc1de836927710a4622680a51a6e0de47b1858b1c421edc36e8f610ea2253c9b7895112ae22d447d971719a60a447b29425281236bc1c18812852322ac22680a506f23d8c2c587a7032a29e43b983a107d613d4987930d05aa5f446d7980106ea0a4413d8fcf21963f3442293db2a6a0e6463184370d8a27cc06f857090270a347a387f3821e06a23dbc44d014a34dc61d816b1c4205543db8e730dea0ce416b83a72a6a0b9c88e47b79c4205541bc87b71eca1dcc1d084f50fe6200c7b08751129e53223dbc3791c4205547b186dd28223d843b5839f125a54d40d4832d01d260a40d68985283255cc6848dae8f6b0b0c53c83952e8e3c4c26294fc8e83131449846f598763d94ae88e728db726140d68c3a8d8b1dcc1d0970e8d7739eca128d68855f0e1416b82af077515c6023848f08ed063e33495ea81b71aec0c740a58db6069c05280db0dea15c436242af855e0dc2362c1b70d890e9634a87b128620eb42c880dd123a5becbda943b0db203d42b983a48d8b1d04362837a8e83291c3a098370eaf0eb407a943b010e15d496b8817275d1d0677b8ef30afe3be440998370eae50646c386ab284a23144b18ef510de1dacbd897e28d8b1b141d68741148e1ec4a1883ad0d2a16440da943b073226142b986d901ba03d41d2c47d2ac60e92362cef31df21b1448288b5284a2e146c34741aa2660da362c57f269606d476786c513091aee35286ba831f1a942c8854f0ed6201c0c7470daa6a2a920c7cacf0c4251acbf187b508862944197818f002e080a37ac0db06f615c436d80db014a069c0db8ef30dea60da2acc5590f5e209c0bb83f511e91bd65cf86f5032a15fc3868ef70f4e5bec6c387411dea22846f84757898212bc76793071dd11d06bdf8df110d63312386c6952e623ba4257870d1dea14f43af859b121223ecbbe8cc50c5637c4aa88ece8e1b1ec43fd93f52f7e08042818d871be2331412e82d703ca473a37acef92a5637c2362c69501ba5cc426b89991dd210dcb2b457181b60dec0d380a50d1a06d42b889848d031a342b8c4d911a603745bf83a5028204f4ae082950e19036e05286db034e036c39783a72a1a15c43b983eb303e520c34081fb306e06a4358c0e92ae515c6b7696db0e5e15c469c89df074e06a468588a10e0d15c61d381a9036a2614081951501d65bb4b6d857f0ae23c341b2853d0b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e23280570ae20eb49c1842c8ae3153c1d98585036638645988b2102be0cd428987250e764e7c5b94503867a0cd464b42c985920b1456944f78ff613da232c05708ca140c216453f8ade068a289c2d712020c1c44585130a2260ba281c3b30b9213de27b87472f7e153c3b3879f16fe517a27bc7672fc511963fd842c87eb37f46e6405780ae0ecc4d440f18b761b52035c6950a05015e0db81af09ee311402b8c490ff64fd4035815f179d01ae5dc82c109e605ac88d405797ca2fe41c296fb17720b045d0806b184a015c06e819d210e423c3f5908d0d5a30c4081979680d71e9c1c281950b0a139c459895312ba30c423288c1182e29b49f08b8a80af2f945fc83852df62ee45d087a7032a26c44d781130b0a309406e853f17160cf40f2881914da0b7445c88bb112a22ac239861f10de4e4c1b9819f274e1f0c12383cb005e19a406884791076133426b800b1862305c0bb83f501e201ac02b453f8c5614fa2aac00d03a6022467e4509820624ba27bc1b7035e2fe41d6938318921e9c4d984f70a1250ec07a95630a7f53cc4318bce8a1306dc61244f7836e06bc1d693830b0a139c6248c4517f206544a98a03186113763ca97dc897f180419844838d5a120a213c6870c621c4a1b2c44d2ac105d60ba801d1de606dc7af435d887212942c486ab0b320654a1287ab06b9089e07791e882eb00740ba8ef5036e3d820bac227036e089c1b288be82b710d418d836d0f5a1ebc0ba81772846056c0f482472e210d96113842706ca36bc0208e7305820e2c1a0875f077622f447d935916fe3c4a245c1e527265df221ac19507160b5c9649363060a240418d836d02ea05dc2aa87ad0f5e17540f48247033e00b44134427844e22fc1b28227008206dc6d78427034e2dfc789848b105a2bac7a38f6502060eb40d444279d660e1c1608a79003a109c6698357077622e445a94251eca1d5c1d28d36884f3acc1c382c1003a5154a6785311e26183c710834d2efe4bcc7b2894f079f0e941bd4365844e010445f801d283206dc739875f06825beca898f6507063accb2f896512d623ec460935914da3844a678cd284531ec440b4227803a089c77c8ef1014a14f4ab38905116a08a46c394251d2508a600e8ef1014a089c77c853d2ace241445a98372a265b747494227844e010400e8ef10452361cc1b80a50a7a559c48488fb120a23743d8801d06ca394cbbe837b198a024c1e78ee90206068c09b819901b214221e7c0a5003a1ab430594cf1d9d0d961d6943103521a8c07581032a463ba2114c01d1de25becc1b4227803a3bdc77880a50a7a559c483886f11663a4a08ecb9f1ce5010600e8941003a3bc40d78c3a803b089c00e8eb310b6007402082271d660474406983115c1047600e811d034e01041138eb314623adc1148e410ebe0d9475d89e71afa41140da8eab2c6626121b2ca31169d08a600e83651d6500761138229009a26140da8041044e08a469a811d034e01344c280cd2dda06542c48f650f5639cc1c9801d1ec2180c0a894cb1c41007611496ed1eca089c69a8e7307261eac08e81a7009a2614066880b032a1624c188daf1c420cec16b93630f4222bc458889910a60c6c0cf81e3050a0a3c0a8801d23e908a611383cf045260dc020860325ae00e42a7880d0c4204742c98b7f00f605bc1c08d57003e0524b1994d708022214297862d0eca26dc33d870e84530f3c1148041044e1cbc08e81a7036a2614a8a8b7f18d6162421384bf072a10d225fcd692a56356a21ad6b1086a1d84a958e251bfe12d44bf4435943a58cc73644279ee239ec7b788a11c510f3e113872f0452204c7b242298082089c397811d034e0d94114439dac4228aa1b2c041044e0e7c4f383bf306e0e7c4968399035254d407380f5137a3854b9d96bd007e01141c080e914025bc2114c39f035224b41148a7914563d8c53c8f651b5e3d8470a83952d7a4fcc16a8cf312c508a61cf81a901d624b4a8a8ad1021e26147b0806f1e8e129c70a97470872149c7898331280207d44708cd311a24e3a113c2271ebe60dc1138eb506ca5bb47b580411ebe04740d385892a2a08a46d88f670eba25fc25a8b7f1e290d961138f5f306e089c7af83651ed63ad402085e1144a54ac7114365844e3ad47b480412db63d9c0da89850bc228944508e22844f04740d38589044e0e741b298371d650d960208eb32dda3aec08e81a70976545411489611d6e1aac29e875d2ace53e4482838311ba0d940d4439d823a069c11380411d723acc25d839d1d7613dc75583cf062a1fcc6be43cf8d56297c4628eb6873b3accb6d83a71d6e06a429e9567120a2374c1b836581d6545408189612d0e3aaa113c041023a069c113898506ca0e741e787d7036a204a1e7c39d036a3d844098a79073e5d1c3da81a91e2636bc2bd810f1e8d0e76b7681b51ec90d9608e81a7044e26140208365023a01040d38985097e03341ce860302a20f3c0da8f62879f06542c4866f28fa067a1cec7db034e261425f80cd101e06d47b18a790cde270429f8e732e8e13921b2c1b5097e03340ca85891eca3d8c53c96db2a1a19bc4598f610332066ca3e8959033e24cc0a889f30dee334a113c041044e0d943ed9515023a069c2b884bb0452109c21a839d12d214f41e744278f561f6ca8a81a716fe0e7c5b384270dae) (ReplayFast.packedGroup 6 0x4d9a35fc76b0a8e13ac984820e8cf729e437b8c3a8a6b1acc6a495cc8a27588446d4503a62a553a209c5470e924e7a1b0c4d72f790b6645a93f082ef165ca3d4057836e05dc0d98b710af638b402b8ebf0712144c7bc87ab032a057c2cc858509ce54ac73f94191b760b647b9841312c611cc30f8843033e10dc0638c5b0d8a3cf216cc17700ae38b475f952b03662dc42bd81af07121eac0af8585284a0b044b1896b18ca187c46092d513760eec16c89cb06c2515429884fa88cb5f141104413ab9a1f847a986a304e1015e0bb8057036e3dea151c725082505ee3b487650cf505de232805702ee05ec0d982a288a7140c65383491b990c1e1c683891c850a8e1518453100e153c27983b30d7e1b0c06d876b14aa23b4a358725291a06dc2c28b0f16b22d44569815f0a6a0f341a483071fbe1cb616a80628d870ecc40989f7076206dc6e58b21161e0cd492446bf8546114c403854f0d7e1dac1d48a5511da0cb4198931503965f7408792ce8d7f06dc49745e18d7e0f24a5c806e854713cc1d982a288a717840db84528547153c0c68191010e05bc00f82a28bc306dc413417b82ee015c0db81b309e60ecc0bd8a9316e60a8e37b872c82f713cc0bd845307ee144c5048b0f0dee0a8a229c4f3153236fc5ba86f7118905ee2a784f308a605ec1c485131412079c587417b96623784a0c817b1c85114e1d98a99110a2dd221ad4912aca1d5c010433d8a9e0644080891d04be26f2151d7bf0a2610d464b82b9192e38bc6e6833d054505de23280570d8606dc0bb8599035e201c1d98bf90f5621042f08453179e057c48187e50c720dec34597288fcb13cc0b58c25182e52341e6914088a71dac6128bf9032a201c2c284f309ce0ecca3393df1716305c481941917720ae40b58bcf02be0deca71868b11d223cc88a884510aa114c0cf45e1835e2fe42c28be50bc206bc5f28841184a05dc5fc83890f56201c5e797bb02be4d8c3f28c16908306bc40384f30766240c4aa8ba08bc31c942f08bce905f357470d86b30c1520863f095cd0d4609c461843f7871e0e246bf4177835e1fda005c00b122605dc1fb882e8fef06dc6254465836e1fdc02b882110f22a2c27988410dee1192420ce2b10822f9c19a8ebd032a1eac16b81b310322dbcbdf8cda90f3208442d47f790421fdc0db8db89043222c3fb8057117e239c0db86ab071e0b0427988210ed6588437b81b3163e180c5988199029650940d1832f12ce03ac0f18878904313cc1d983b1036654d4410892f961e2c84a958b3090430ecc41048e7917e06dc2798a99118a1bdc3a348c59d8638c42a783b307623a0c16b81b3034a54d45ba856f05ce5efcb61980d19c122fe45f81b70f0e13cc6ae8d7f2a5635ac46286f78a9e597437b8199274923461c782c1124a140c9e448c583662be245fc1b71b7d224e0a8860280c7018c197488b8fee10b402b84f302d606bc0db8c4b17722f3c5fc838f0582057c3d5942512c625ac63288c125aa0eec17a91190f9a446a33ec5910cf92216a0c872c90b706bc0db8c44908306dc7bb47f783661fda413cb751532153c27981e78202068c48e8199137a062cab781e68fef1fdc02b81b709e6209c5988b0f16ea54ac590882d963e066431e482789e60ecca0c810103460664410c54f0e5a0634009816e903b2dd454c965c83fb07f4bbd4813871a0e2458c47ff80f606423fbc057076606bc3fb941912051fde0db87b797f2312c5f287b5aa562f3a3d6c13725c25f14a9f47998b2240223c9d2d70ed60e24632886f300223fc16a8725065e1e7411c8a3a8eaf14fc02e40638a5e0d9c031474783662dd239ec1b3036e2dca22dc45b14d91cb62a787058322021c07a94d71ff20ec237bc54f0ed6180c58f8b7f09e2052c4f746dbaa5638ba361c057035e06dc6248c4b17f20e242898bce8c7b0ea40d2451f8f361e643cf40f3908203ca289c5850e762074a5b44359ad605ec6ae41e9a9c213ea0f3c91d034606644de813680af06cc36d81b70d865bec37b815f085a1ef427a80570b0a13cc1d98a8f151a36ec75f81e91ee61ff4bf993ad0dea27a40f38f531e7a0cd415c84390a2635044e5872d0d160e9478f83ef0942117c49b893d1cc10e9631e972883d3015c36196fb1b763afc1c386f702be10b427a84f30582079c1d6943103521a8c07581031ea635041d28f3d2d0e39844738f1f1182533c4dd89ca83cf015c75f8387032a2a34547815f0b0a27a4abf833507760abc28988b911761ebc3d6873d112a22ac239888d063610d41b6819f060a07a40f3851f048e00b441088268def015c0db8e2c8deb1a041bd46db80ae06dc5b846938d26578a362c585033e538c06396d51e3d1b0e02b857a8d771dcc1d683308d0f0ebc0e1953500de2a92114c773075a1fdc11487f885630404158457b836e278a02bc0570abe15ea33cc6d9052a29c22e4c64d05cd11c623384710aed157e40083b30b92157c35b86c100de2b3c1bf464d802e523a2bdc057100227ac1d6857b00ad182e70d8e011cc2383a2bdc585035e15ec39281b7179e2f945fc85e18bc2057c28945e1979e0cd45f2457b835e0ecc2e4855f0d8613cc0b5880128ce06dc5e78bb9171615ec0af82b9222117561d687928af72e2c19e8be48ae3165ca3d8c2481e316dc0784057836e015a232c1b316dd)) (q (ReplayFast.packedGroup 6 0x3172110c91d1366068c2b981990f5a125c11080dd093e30c4a908c248f0b06dc02b835917f2597c4b1886f0b164dbc5e746f9836e0f8e5fc83590f6a2f921acc3b30fee06dc4b696fb036e2fe45dc838706b20b044d789b313620ecc4b687f700ae1b7407384f5179e0d341dd88b9117622f444a88ab08e6223447d815b17ca1dcca4193af075a19e41f1881701ea03640e986f882b7015c1a683870ebe0b5c438815b26c51d3620c86408df31f3c13a43e38dba1d2c5c5832d259e1844176832b24e10d660db83e31896311434587fd2fe62fe45f2805706b22f3c16b92c524aa010412e97d687c70ecc0db896d10b626cc625874d0a2a4f6ca0c83ad290650ec07a867903521c0437c857301b211ec1f181408e9b1d3402b475781ba5ce23a6cc4917f22f941c28bce8e9709ac198473f8b0a16240d3473dae6e04fa396c5370e6207a238dc35713711b363d394d126dd1b262c2815f26f90e3e16094bf071e4f2235ed65f071259b228ec4a30a39157e2af971c8d6f0abc7fc420d87660832357c3ad0e351a3e2c8868e8cf703744e742af878e0aba2f0c45d133d03862a480e08087010cbfa40e78ef2039a2ead45b0d6e1af4bf3806f09f9174e25093708aaf007cbfe43c38786174a1c2c3850aad17263ba85a08b6702e4b9745a18a5a1dbca0b438b870a0e2c579457b8c0e1e122afc341069a2c02255d6bb0da9116e28b817688a754ac5bd4161875e0582222d68b0e19101ea41806103510f9ebee960c80af06dc0d98056860f0ea438642278d66089a0f3c68909aa0e349eb405781ce2dc4183805701ce079c7b043e3aac20f8a1d5d5432ab209d21c6c44506d60f5c26a816301050cf648e8406860f039c2bd42c587c2234a157c5b30b7e17820c7c373031e1f0a0f3ca9128fd06ee1d7966483171ec42c7874d0756407a0b0c6cd0d91039e0dd805702c2153c0db81b3035e079c275818b055e039c4c58af9071e2cc40ca87ab058a2c843b5860325ae14bc975816502c601741f6873d086a00842c58b5f033657340d1896301d61fd405f886f05223a244728b59093e19a44ca42c58f5606541c781b3036e601458740e7855e1f6c0c583b3123a56cc28983b12a6a06a407d80e700410abe275854f036e06cc1628b7513161d9c2ea8b610fca0abc36086bd0b910b160c5854f036e0ecc48e95b30a260f9c0fe9659055f200415785a083fb0ec454c8288831706dc0d9818b03fa2c3c4c58b312a562c8430182b58d8a598a0fec91f03320cf20c5c9ab0a9e2dd454c8e311d860a247fc97bf2832040457181950706127c26d84d32806114c7418f411e463d5c0c5813705ae16241f78151018e067c42588951156237418d836d128a078c12282b483cf153c1d98a79130a19ecbdf8e731c42334c0f38daf071607942af8eb307620b5cc0891c682c306ec0db81af00ae30ec4d9816103fa06bc0db8bb907660b14625838f0a8e13ac48187bd0b161e94410896318ca21bc1e98725060e2f943b586c317f206543968370860f06dc0d7845b058b151c4d99785055f20043b3874b0e8631cc5b04161836e06bc4d98057187606ec0b081fda5d631220b0c1b7035e0ecc0dd89ab18962fe43d58195120650641838be5020209dc4d789b100ae162c44487572a56258c4b3847318ca21bc471837306e2239432882df0b9a1cfc49c893b265216ac41481fd027a031c0cf81610006580a0fec4d909b6134c6128c1718621abca3641bb80ae06dc0d981af104e2064275854f036e06cc15781bb0ed6588430192d70a5e05940b1805d07da10d40fe965d00422d7c57c83f716de2cc40cd8a6b0f56068c4b1835d01d61e4c5ac8e890e7a5f042558b5083770abc3ed84eb0a9e06dc1d9881d2f7e56cc48e8453060e06ec6308be71c86329c07a87ab058a0ec41dd891f1172066445a80210fbe28bc3ac96c51cdd06ee0db82af103a0c1cad997bf123a06ec54588da837706dc48e88d1071a35fc48f81010ae606640dd438d871a28320ddc761196e28dc0108a6d117222d40dd87e31d5a1a8cb50481d836e0b260d9892e855f13ac2a781b703660abc3b596210c064b5c0b2816300ba2074010819b28750abe0db81b3110a0abc54c947f16e90abe20982c9055d0f9e2a782e904ba1a5c7f785b1012a408c1f342c9923a596446d42af836e114c0d98b2116de2c3c598873d059206543d382ae910b06dc0d983b32f7e21e45ba48199ebe2614bdf867b19a639cc40c8f65071a3aca40cce212f7e334c16284531ce65bec7598daf032a0e1416b81e510320c6c3d3889b1ec64dfc3fd945b04021a8c14c80eb0346066417391b6904f06dc0d783b310b6240c61d89b309d6151c442876b28322fe45dc8195070e0b044438c4b0f565094355896312ce31949bf837106e60b5412292d900c60cbc41381e3053203ac0d1857303325a043d64887a8321dac27583ad29064f6c0d484bf02061b541178b2e910b06dc0d78be5110a116e6258887179d0e361c6845a910f06dc0d7952b17f122161d9887988260dfa420c5691229209e0fc832e9027162c50c47e58ece20045b089c92ffe1d2e2a3874b0c5a1e5a2b2c6672f86159449f901e81c3059407041fd8ed60ea40fe83308f6b06bc3da46db8db63b023abc58b110d1b160b18165020d0c7e5f38e2b063e3af2361c76b0a8e) (q (ReplayFast.packedGroup 6 0x28dc3f28de0834f1b6c74040e782b6039c11041a180de040c12f878a81cf06cc02b875d01ce1e1c6ae8af9069a07f2073c38507ee06cc02b875d0492039c6808d1b069a1b24b2f8d3712d6152446094550e361812073c91d07ee166402b80e7069a0d5c5bf8a091bc2380464b88db032a1eacb2f854101265154a2e8e2112c625a429181510cb6139c2c2937708e6319430f81fb11ee067c717837306e24e9ca718437018e091416a83cb1c1e1eb434796bd0342509a073c3f700ae1d743ed838f05b6259447d81a701265154a67945d0a6215240a887890c0e090c0e9816f0332068c08180e7105620bc3408e2a81cf039c586868102e9069e02b83f70eba0e3c16d896b11821c6c48e8c97138e069a16dc75d2cbe526c2748ebd0d4609c4756424980ae1d745728b0f130e262c4c48b31069a1b240ca87ab2cbe0e3c4c2896312ca25ac5b784eb0a92319443788fb11820dcc1b883e30e360eec12482db16e62b4c13c858f0d16533cb458191258e2d4404081630a820084bbf94a729220e643068b5f0d0614d44e191d6870b0fdc0d987db07660ec449781a503260e146b58d5d300e35fa1c2c1a503260e24a9a82e7070e0e121c4cd0d1a02601c68d438780ae1be43ae838f0352040c03780fb034a064ca9a891d07660dfc3fa87ab2cbe258c6328373048a0e1c71580212d021a2cb8543878352040c03780570eba0ecca9586c90fbd0e1602b86f924925c9c21941fd8d9224744e941a791b61b24669415b836e056c0fe81a7261e1aba0d3c1a704410d063469792834f070c03783af2df6015c0d98b3116422c3c0d392c5130a163c22242bfa02e38020fec15b03fa50643a341fd844206cc5ba891d1d06015c1a094d3153238c436481fc84034c940ba40e581ca1634abc41a7961e121c590415b8442039c0db81b302b6069ca678201075a1dcca1d948303520cb42b780612c5e152415f817505aa54d41d982ed071259840818e18857f0ecc15cd7f306fd080602b8a9916ea24740498e3111b60d347b2830927221cdc0e3861f0af6090a0d3c15b0d5e06cc0db805701ce0ecc6a28b7519c20d5c0d38f77102a18445bf978283fb236c7b241a7836e2a640d98b752c663d5c761819519c2015c71881fd1eca1a042c2939102be5de447981a710aa5d5c79141fd953251fa0adc1b3036e056c0fe41a78a6e18541e684a1119d056e15f891d1032015c0db86f901ce0ecc100809302b635ac3c38cef1aba0e1496282d71b7a36bc2a495b3103a59fc14486971b72008407d873d026e03741c587710eda4ba43f7867f243e49b4371926882b70afc40c891d0402024c0ca8057036e1be41d98387085a056c6868a231b9a069c5f382c1077622ec239861f272204742a495b32cfe0634010815101f604dc06380dd033e162473341a79a1a288450f87bd0126015cb8d87fd0d161d5c73783a51cce10e472f81a709420fbc73986c902be524c730845f0eb624f20adc819070e0afc48e82010126065402b81b70df21d7c0ad82b91a0238ac16083bb117222ec45e88dd08e623ec9ac8e01275218ac0a88e0f0b12067c063813701d6040cb438e1a85730e1c04980570df2039c1d992c505ae05d42a4869707ea275c4ec970305720eea1fac54907fa024c1fa43fd878e0f240379683020612743f781a887eb59fcad98549123a0a2401080fb026e04fc06e838b25d21fbc90f90d5051649b21c5c4eb07fa59f4297415b836e206415f891d040210b43de80932e361ff40ad8d011c361a2c3ab83a51c1e38042c484390942069c71083cd0716149c4a686a30c1651b40ce969d11bd0e2e7108e1b1c020fbc70784a1087228145038195031a0e2c0a882df0c161fdc49b41a78d9651fa0adc3b306f60b5c02b92c50ffa5c6c3658093032a06dc37c83b30d161d5c1d2881d1e8e29dc53a8e11034e12841f7838b0a4e2534351946d11be2384239888d18ca23ec44c815a87171cfc02b818d0d2e0544c09902f24ba49a4204845d0822213c0cf42b9917222ec45e8895115611cc44688fb02b508060db8057040235ac3c387ae84032dfc02b81b70df20e1c21682012e020eec45c88bb117a22544558473111a187c47d82b91446373446d93911ce50ae61c380570ebe1e4c24593591999080602b81b70df21b2c3fe8201245e477415c83f5194e4b1446d8cd2857f206402b81b70df206cc5908b0f15ca015c9628985090e262c57c838b103a0afc1dd88b9117622f444a88ab08e6223447d8496903b1ff434592c72fae0544392936912021c2c446857a903306dc0d987f516611fde49e845e8feb247472180570ebe378451b86f90fcb1b2446d8eb283fb015c1d98e831d862dd40fe8f65258a38c23efc28902390e262c280570a6e0d341c447b58b4a190a3d7cd5d11b64b146d7479395122a1c0ad8e2a8f0b1ebc12483728df30d341a08dcc892f2cc44c3898902b5121e598838516e50f8e2c5936e87131cdc4184221a5b206dc11043598d52121a110c38906b2088402b875d07c650645dc838f069a2f3a1c4c3b312d908860db87851892015c1ac8bf90712597c4b588c1076625b437c941917721c6c5c581950f56258c6328373048a259c471885b0eba2f3c1a686c90776010413f827d0442040c6188497184a162414844978d1626cc21780dd09b2305c4cc83ef086e) (ReplayFast.packedGroup 6 0x1364a0f903105b3534c6338ec285671d7469942a3964e54ac59b42998f4a1e9c76441b787da0fbc2848eea81b703ac1594065872a14d2005c00b00ca0b7406d8379048e035a06dc06500160b7402b8df314923bfc0db8e550ed60a6477886f70b0a057c5a18e9501b63bec151882d1b110a8e3d58195284a0b0c1ca86ab12c6259c2398c6526fe067c96a811505aa60d206dc0571de21dac2a7880701b6341c476831d14aa3b7c66382a31da10a663b58a490a9e13ac96f95c50e924bac15a81630f3a3a5477d8d892cba181c211942516865f244b38933297906de02b8eff036e37ca113c2bd2fd1019600582df00ca089c00e858501de0e7c69a85572e8e0de46a28d011a8234fc693875d05b1089e2a4858f2d1603bc0c8903106f2276a077c37901af351468d81950711020e7bd8ebf1c5a54ac73f406585be002c02b837b1be63bfc77e875d1d2a54ac72a80651de24e4436488e906a222d46639409296a0e0c54d8d8880cb015c6f98eff1d2a54ac72a8a4904be163c2a484eb00ae3bfc74a952b1caa1eac0ca8efd0eba29246c48395296a258c4b2896718ca23ec47192d506e609140778efb102a0a6476883db0096178c9e380831dbe0d74775969f0ede5b1c2e087d9088e1c9457f9717033606646638021021a0192041c3db278e163c02584eb0d2a01ac1b583d70e8a058c06b85c101065f0c26486d681df163c2a484eb0eba015c524968b044e3b441ed85e303ce3b7c2c483071dd603bc148939916850c1e26785a12d3d089e2a4875d14921384663945503224b1c5a1808102c6089c01094911dd503be35984a701de59aa16fc00b05bb015c605837917410b6ea958b1a85b3057c39b860f0b010ace3598c5c853315049ac860f05ea1e0a005c38100160dfc14c82b304ee180c4f8950b25ae043c085803900de02ea159c29906fe2fe46248bcf0f6e0e8ca0c8b2f15760acc00e816b0e76057c1db81250c7a08c488c42b3874631a42a383a3165e553ca9a931485330dfc13b83a305320acc4f8950b0ad2043c54d822100de007470a97470a620b647be8e2f1ef2337c3ae83510d910b662c282d90f4a52dc7168c971c021d74398861513c90b667618e3105931e9c43142b385320e8c6258bf918922f3c62387a5032a0f8c4a888ab116a503c35182b3179e0f8c4a888b5281e1a8c4ab88fb0e661d742c581950f4a5a8c5c593d10dfe5c5c270850d0c0e311460b9385068215c461842bf87462a7214cc2770f6e27c42b48199301e007414c81a7057e37846e68e2d07264dda15fc58b02be1cb473f952b1d7d0a667618e311d064b147bd425f875231a4b45830684931cec39b8f8083fb51044a8400b801607f41bf839f125a31a4a9a8399142e06a4b6b81f9077e091c40782210aae27cc70a80bb2ade061cb5e804501d2090c130870304e9091e1cf839c84431524b268e1483fb015c6058c4b17f231245e78bb9072a032c1cf81b3003a311c2a38b2f05aa60044098c650e4a258c97a9425101a3112065d4b706b6144416c8950801707f43db822100163a046e68a231ad6390c2c58395032a06cc73f860325ae054401c8d5701962f9ca12896308e63194437819f30020f4c1ad82f5003a058c6b6892f024a4882065cfef0a9e0e543d2880d0492188439283d312a222ac45a837327e21f843ac827f051e0f648e1400b84421b6c3b0858b0f4a097c6ae8a0914ca3784a5a819512c6259c2398c6510de4dfcc00837307a61f0c12287250cd2002c716854f0c064b5c0a8819f018e032c71586ab1166383c1238b0f2f7e535ca434247824a045414c830f2441032e4068a3904e9002e2c58de10ec23574a5a896310de0f4c39287a514ca06546328373048e0914c0082df05ba1f0c3c2896511f611cc2cc94ff0a92032c587800b1c5622cc3a082bf1c1d032e5bf94551c02518c219400ba9fe15245028de1140e1b742e68669032a162c0c6819102a2067c06381250196033413a8673244233b4493877f0efa3f2c005425f8f4a162ca958a371afe0e5ca27896312ce21bc471893307a61f0c39287330e763afc00e860325ae3fbc0b181651ada24bc1248ebd0cde3aa480b8ea3044e131475694bd2922184c0108081196d0926406946706ee05fa110cf7d1d8638c47418a991b7e0b5c1c888130e4a1ccc7bd860325ae28ac7f783bd0b5233b40bf41fd80ae37cc0fdce551dfe06dea958e9483671ccc0ad41af872e056e2c58c6e80af06bc02b411d8eea17ca07ed28921b60a5490340e78102062202bc1b702b6088407380fd0752015c08e834d06ae325c49082d51bc206543d586bc823b03f402b875d28320ea402b83b303663864b31953518d2262c36481072d16261207ec2c9123e06640c98101123a015c3ae83b30df20e2407e8a231b9a390c4de86c92cbe04dc08e8963018e03742a484731cce06342c48a7c81fb0b2408095130706247c2b4819300ae0e2421687bd0df206640fd8093026e031c06e80fd2cbe54ac4b18a091c1e11ccbb68589033e231c0a8945081fb024c09f849f026e037406380570eba28dc5198a351bc23aa4bb686c90b1203f44638eb31d4614941f6945107fe0544756819f0872212c427885111ba22d434c88d928da501c23187a9127907ee02b86f9123a1d745bf81fb2cbe54ac4b28c971c0223eca3141fb80ae)))) (q (q (ReplayFast.packedGroup 6 0x2d4a0dbcb5b09822d320d3ce551b120794663418f9dbe3bc41e68ed0830b4ecc78784b71e5905de25b8b5882e7161cbd9417181864daa0aec6630f75055e3ae87a50535051e0ca858b115a0e4c4b1847318ca21bc0c7819e823f17dc12040fd806e50fa077c03f00725ce2074c73b26e6314a06dc14b2add02866f683cd1bd5020e20a881e804f13ac2d9400b804e020c800800b004e020c1bc8d4501420e7c0bc87d718d235042a1835305660074c15875d0352346c40587cd1a7e0f74693860f26b25dfc47d8cef02ba043c69840a1804e03bc041c0571be60dec013800b0106015c77f815502f202840b58ef105663bf406d834f0672331c72a80fd1dd65cc49f08edf2da63b4474a83cd01d245044038efa81fb015c19c8e551dfe3bc41598efd069e331ca0e8d891d2a06543d583952b9a258c632861f06e20bd43a740db80ae3bfc0508ef105663bf40bc816b02aa44cc7cd88071d2a3becae88e550ed6036cb988edf01d25bf476840e980ae538c4749419116a50946c440db8ed6015c77d8eff1dd61aa489786d7075218f425f832d01d21b42050c17900ae13ac2c780a1069e0d4c19c8cc71dfa39542a392df2b8a1d243b5954f26120cbcad780fd065902862c784eb02f2028406d854725be57143a4876b2a9e14bc3ce832f065a105c2d280fd8d065cc449a40db80ae3bfc2cc81551dfa150c3ae80db1dbe162474a81950f5603f4768811f28323624a5a896312ca11cc4218849033e14647f180c7030a20540339532823f10dc21c902b1dd503f63d581950b121d742a1815500ae50646c48395296a5dfc9fd89630c1e3bac2398efb0206067c269972c81b7163c02b869501ba5cc47758e9501b63b441eb867a81b71d742a18057036e03f421b85730c7a36240d1839501b503f662d899908fa3bec24f83cb02ba183cb8a40a180ae07ea041c00b02f225b203ed7c71d21009e005837f004e01f41cf8e2f1c621e946808de1032a020c0508b2f283a0b546ae839510260dc43928c6512c6509471580d7901a519a050cde1032a0e7c7178e310f4a162c50480a12b7250645b383bf01ea03ac6ae8e1b101e02241ca87570522383a041c17903a20e7ca0c8a1680fb38bc6e68e310f4a34045048de1032a0e4c456896312ca319444c8373048a01f40418c97014203f407a953502020034044976c814305e40e840838ec205cc0bc834330660c846ae81e30562074203ec7a50b163784456896310de1f0c33488ff0e4a06541c98c6506e60914c008965113211cc3b08173062a0ef4c198c9700fa0d1c1878e2d0b52519c71589c11c1e020c0cf8183018e09d411b8ced2035020e0a881572046007203ec32104f24882013c00b06fe020c0138f7d034e1dac1cf832d05aa055476081950f5601f4a0e8dbd072a0dc46328963284a3dd4406913b264e519a03ec1a700fa50640d68b7280fb0e7c50b40278106002c1bf80270f4a25bc00e807d035a2b9406b839f0ed60cb4a0c8b672a6a4c5435f8a1680fb009c3d2896f003a06b403e876b073e0cb42a38179073e05da03ec92f0f4a25bc00e854702f201f4a9a80a101fa573c2b48915002601bc0b8816727c25d8a07ec1a1015b155407a40a1aa6a0b9cbad854709d605540bc80ad063e02842068167007e00e40a0813702024c0c0a396c30d5648ac801828123b10286a9a82e70a8e444488e8433057a051cae78569122a0f14b11407d925e1e944b7801d0a8e13ac0bc8383062a0e8c1de81a100fa17ac43280fd023e0ce472180a117ce50944b18c6510de4b5417a88fe8143188431d80a1040e071472f411f877a0e0c4979221041e0c7c3559289023e1b64591420f84121b74310863b0d6a081c9418241026647742f895d521b503f605696c3244247741418279050a03f203ec315070605540bc913322360ce40c180ad1c863ffc0ca809700fa397c0508be70d5650948a88963023e3194aa391048143028435a8e6709a614d47374177925a31a4a9a82312a99051e44b8d7e815b0d3c19c8ca6804f05540bc81ad16ea3b0c3d3896f003a13ac2a382c502ee3ddc0138e8300d30e7c3b58c692a6a140c19640278f4e065454b8a950b1605540b9833905ae0e44434948b26c631b467087250e561ce445788b111561d6428d85110a2e1d8c97e888f1092051c42988f712a23c8c1828185033e02b43e1802700d219aa0bbc80d02ee0e7c3b594ad16ce083a0bbcec31d060ce416b8176858b2a6418a8dbf1082573a0bbd1331fde4952050c80d0eae1a3426c80dd056e4a3c09e941f01f60282041c00b06fe06b404189df16e63de47be82b3003a05dc4078f751d821b6c740839f28322d9c36b8dbd0cee34820bbca931d821b6c3d58e81073e50645b3869f18d236f47aa808b072a3c8429a82c51e7d020e0d682dd101e05dca088f7316e2020c75f839f28322d9c36b8dbb0d5634820bbc2dd0b162a647bd8f7716ea150c1a9873305b23d5c76181950f4e0f8c63386ff12a2145ca69860f02ee1a7c4968f232ac63d0216ec2dd0f4a50444b78d4115222dc400e82df1e7a0c7478f8083073e1a7c634808a863b020c75f941916ce36ec0328f5285bf2a443ab868d09b2507c818808285bb162c6a28f7b16ea150c1a982dd1e820b647ab8ec3032a1e9c1f18c6708b6254216ccb6705b10b7654c87570d1a) (ReplayFast.packedGroup 6 0x301a065c37f015b06c4a8a81c1019602b407f8379175103fe0e0866f0afe05cc08180ff29f6169427087ab2b620eaa07fc1730206070433780ad0afe03fc1ac8bd9124a25a4486934b0757353433540ff901219bc2bf8bc1178629943b087ab2b622e4c335973109a24f8407f8bc903fe2e0425d96ac82e7070433780ad0afe125c1d585a52a562f840b98be8892f1b5c3378809092e0d641bc8b92892f1aac2bf8bf517b212bc07c876125462fcc72b84d70cd50d66a958379172907060d880ad03820de45d141c1ab7203aca0c87d7125a2d9c0e0857f177e2f5c61c8c550d5a12bc29e859b120a241c46e861f2d0e12249c88c2d07de0074b078c1e838315fca0c8b670fae56e407581c106f22e5c5ce8173300507065da8bbb095e0d6429e81c087572eac5e18bcb17a605ce257853a815b06c42eb80cb2a2a02b2065c67717cd02b62eb80ad0afe19bc0658c5718022fb45eb819505ae1e9c45083ab2fe260044358c550e4a22c45c7890d269616a431f866a8197175c337857f092e032c3b0952b075624945ff89630f4a21bc68895b102e61f0400e866b2abe2fca065c66f17b21384065466f8cde2eb224bc57f17822eac5e18bd514ca1d84355892513821eacad8896717262f24335937f01ba135c315813d092e2e022ebc0ad305514d63998534815b06c4a8a80ac89bb344400e40ad877a02b2065c57f17d62f645f38bed17825094065896312d20074437890d11664c649a58bdf0e4a405c5ee43ab872e0e4460040ad8342203c1c084dd075602b42eb867797a23144a958bfa8baf19bca9a82e714061b5c33b8c0117ae30e41c882d70bad19de35583971152495a056c0ad302119be5d58bbf2a562eba1d5c1a1101e0e0426e857f17d62f645f38bed17822eb43d3819501ea50946888963003a3194437854706e622ccbd9824517be19a42c683aa89bb0e7ca0c876b16ce24b4a9a8b2f0ade5b5c27c8a170462074c044930909ba090a335cbc7183e2f74a958bf08cc703ac0819523180d196e57a853b169519362bf8057181e304c6068bb10a7a554c119d34b046518be57e8b792d262cda2cbd0a10efa42d22accbad17c22f7c359851c871b0e345bd454b97d20e445dd43b78d464f2a1c6cb35115a2c9208cc21702310b7e10482de856318a415840e989e603a21c4c3c90719079e35281e6867f5c8c19f4185830a0eda17bc11305ed0a9e153838886c3152c1b043b38eca0eca162c765058909562cb855880f301e40b34015802a09522b2c5af0ac90e36070838c83cf03840f3460d89e21932305c039157917ce3b493a0845f072c11745e78b7e1c8a27cc39f1545078e22e84f88393078c0e44107821e01bc08345b3894630ca2d2d4fb0d562ff45ec853d072e53e425784bb09822fd45f9930717e11336355841e807b1104266953926ea066c01e4373872a0dca2d0c49f1dda040c2208139010e51922ccc59909823a322ccc4af09763a449838e8e8b0b127c35b44c5aa260e0ca0c8ed51d1a3b6472d86b70f5613122c1d4091a760e0c3f98b3e8467559c119457b8c1e2a9a1a1c68d01ba13641a14571aa5e311a274c0571491136e02b8e5481ef136c27480f68acf134c4fd40d78e4a035a2abc5e717f106be0da8b19166a2bcc39881ae8a83206c4ea4537836a06c45574535872a056a28dca7b2c0a096228cc393072a5632264c06f0222017c2644517836206d45614511ad5656fc61688d5183d13a626d8c7a89c30e4c1ca8bac899f015c74a44c99c6e0cc2262c49f12bd130e02b8c0c897f24740d089bc896f554c9a544ad901e60aa119cc050466300a250c5332bdd08968e8915b044a405224ed7430149125e0758226846706d42cd8ab1095e4c1c603406d868a518c30a806d129221b4119448bab7e300a1c7c1b508210e1e1c3838e890f52cc98c4463836a2c6a22fc3a1073227cc357445b8b0e254a223cb15166e4b1459344459bea50f46fb4433a11e10cc921443782a24b7c2f7443388ba48c2216c5f70e99107e3f087e30f4a1eac3b08e4886e71eac1b9441796365df4566427388ea09cc23b441180ae2caa206c05716750cfe317833e80cb1eac03244098b5e55121fed213025240a20b9c66f02e504060808136852306541ca829087ef14dc39881e98b0607a20abc61502ad0fd67938f5b095a2dea1f6c53702ad0f8e328867287b312ec59e43cd841e2dba0dfc1bf096a128c76643bb80ae3c021dbcf111e3a3cec2508f50830b3c140c243b38a8e1d0c3cb43b180ae3baa0dfced109423baa08bc5cf05161b8c08b81bf26260b421d2c1b5168d0d7e30082a106bd0e7644082ca871f06c4558438b8fe25f0c62f43898bee123c9784387836a25b2141c11b2bc10466141934102310e1601d96a486e306d45a243578ace4d821a3c0571dc10d0e2b494728683015c6c481b515e90cb602b8cc88643015c77d431f834606640b7431d80ae3622187d5ab09c50bde262898c85bf0214106834f181d0b76275898085b317c430b42c58e860e6a159c5df26890ac617b85a881fb03f412140a38a5615b43f8409f813e028c2a7805c82db17dc11c816c8537194413c94cd03e104d602d823902690a1620f932e81e703cc43a4135806e04d4b0441b7836e0a0625e84c2841f1c545ad41fb84f217c430c81c5916e07c20dbc1b70976)) (q (ReplayFast.packedGroup 6 0x6d4353406980d206d41cf808b00d62b045618abf0e661e9c3ae890f02b62a841ca9535057e2aa2034c0ad0a8e022c03581b50a2e54ac0348aac815b007403585370a66022c03582c9036a145c560952b155a0e7c3eb9535157e1d749c886c911d22a8445a82bf296a2aa2045c1d100d706c406b805701d2022c5ed806b181e5e1c604875f0a7a269419f80ad0afe2fbc4508c110b1e02dc081971b181a08cc2bd8909180623ec2a283db25b619143638725283502de06b805701d2022c5ed806b181e5e1c6048bef114230442c782d709d60cfc05684f5180e02dc26187fd24aa0b9c12e801b03324e1a05bc0d700ae03a40458bdb00d6303cbc38c09114230442c782d7032a1d7c29e89a313420cfc2bf82330af612bc48289071806283ca6c88d70a8a171c30487250e5231d4aa7954d2b760f2c7e8814308725e3423080c9019e0952035c1b101ae02b443c808b01d2035c0568057181214cc0b58057181217bc5ed84f517de0b5c1648c110ff64fd48928bb106f60ba417397cb04ba16c42dd801b00224414035826126a6443413c80b6811706c407f80ad075a035c02b8bef011605cc5018c0682e7035c02b8c0f01d214f42bf80ad2fe6303411989070c3e4e44604890511ba13d4a1883ad0ee612bc0d489a50d4603ac331874b0912301421783ef1805022e06b8057181e269405683ad09ea50c49d780e90afe205c60886c10f4e4dbc6038d1112b6302407a93db0116243424540ff836202b44fe83ad01d2035c02b8c1117de1e9c6888c090a8e03fc08181ab259e2cbc2b4850281ff02b43b980d700ae03a44fe8c110f4e344460482dd032a13d49d78801181a50c4603835d180a0eb4a1d81a92c1e0182074c17301af02b439781b1015a0e9c50180ad074e5bb451f80d701fe54d417380e9061a15fc0e081dd03e60ccc148836117f62ff4ab6963e86c3035c05683a7147e5bb42bf819506c231344508c4e86c315141d38a3f2a6a5bb41ae8c5306761d7ca6c872518d255321aec45b0a1a186a199cbe717d62fa42be8bd8861b02b41d380ff01ae28fca9a96ed05ce03a40ee960f0349077607f80d7015a0e9c51f96ed0afe07741868c4d189e22845fd430d815a0e9cb768a3f01ae15fc1868bfd2ada29145f8430d81ae02b41d38a3f2dda15fc186934b120a242445588fb0666314c19d976a8667035c16b80ad074e28fc45098012a2a152a186cc1b11423072148cbf5186e228461a41dd97ce2fac5f48bd917ba5d049b740e98afe00740b582b70ea2057c0748839226244e48918957061a54b47c38bd881ff035c05683a7147e5bb427a857f28324ebc3b9943b27b6520cadc8b670ade03fc0e081dd03e60a442a283dd0bc612aa148c0eb0d4615fc030852f0a62166c482890711ba21bca908c1917ea22cc61b41f397e630a4615853d29b64dba0eec01d056e4b8c28041c1838212ec2d941c1984e12bc61040ff96ce01bc34f95b901f615cc2b7953501aa558c030852f0aa20f8423e86fb0caa0cccab940d7815a035c3978bd081af035c5e080ad2dda2f541d38a3f17a614f44cd9569001a54d427a857f1786186c5e480d501fe007427583e10b1a00f45e584af0b36241448588d52a2a23744998bc71756183c1f7978881ff14f430d8bc90ebe1cc423581c081af02b4b768bd5074e28fc5e9853d133655a42bf943b290656e45b386a3178603ac5e5861b095e2f242cd9563120a52bc5e340ad81ae02b40b981b100ae03fc609417380ae06c45e240ad836205cc06b805717de304c3d58195015a15fc1a19419180e2ec435983950fc214744b18969180a3194486868906e656fc1bd82451806037446982750c564d520b9c37f01af06c4a8a8173015a0d0c0d081f3009a15fc33781dd18ae30045f687a7032a0e44450886b2fe2315406b8b8e83bb01340ee829117b22ffc5fe83598a7a286a1a1c103123a1192148c80d0cde01342bf829103ba2f645ff876101f21e946888e5717e6007433584d90c72405c1eb83b306c21c420eec66f05221acc2bf84e10f561e8420f855917d6258c4b48d1110de243400e8f872b7e1c940ee429197c254ac5fa41f3834205cc056804d0afe2d9c5cd81f318ae300462a8c390d3e14f49b785a70a2107ce5cd8b67009a07cc148834317fe55b45fe85412f350d0e5cd839f18d201342bf87ab072a57344b189690c3e21bc48695bf056e0d0c045869e8687306c9b78c1c856f15fc00e853901d2284a148c04d16ce2e6c0f9839f18d215fc5de8bbb175e1a7c3d28d1126de00744ad808b121a56fc5d941f3976a30dc5fa8535186905cea8a8172838323545e3417397ae15fc0568bab02e62f040268bd5072e513c4b1886f0f4a0f4c3928b9303822f4c412801d03e62f2c081856701a611920f9cbd717821d842bf80f91cae2f240eed0170cd507065eb857f015a2eac0b98bc1009a2f541cb944f12c621bcbd98669101a07045e584d30ace4a3c38981dd03e62e020e0cbd717821d842bf80f91cae2f2415b866a82e701345ea87a52b722d9c4968bc301d62f2c1488bc906862e4a056c1b10159032e6eb94251aa502b60568057178a304c07f941900ae02b46098bc5019603fe5ed952b17dd032e02b80ad01963a9402b8bb1181a304c2bf864d284a1dac4b4890d04664d2c2998c0318125f04b4f8c0506ba) (q (ReplayFast.packedGroup 6 0x7cc4e596b908a231f2113cd711a9e0b246b141fd966a2ce44648b3683e7241448488b511f622b47c08ce728c63ca20eece471c9223247254095836a02520ecc03b1c15041e0838972838306940c9837915b62b7c56e980715d906aebc38452816f2b1c5658ac92a562b6204ac013016e025405ec379017a2b6a07fc91d16fe0624324821902b607fa05bc0692a2a068448e8095016e004c07f94cf012651740ad8cfd008a33a42d6816986f207820adc00d002e01e20a3c1a901ea01149af40ff81fe0de404a40ff816e01a45bf86492a2a004c07f95fb14ae05a207fc0b700d22dfc324951500260624bb080ff077a096430240ffb02205a206bccab194214ec65740ad8dbe48da04ac381028e01a406b8081299e004c05b880f012a056c01c8d57030e5b947f78151077e0e0c1d1954b01fe08ec0d58143015a00740b180212922138c0ec81dd166a2ce40e08b3283bb0b5ca9588a107ea49820eccb2516522f9c0e0c73311f106ae5808b1116262c1c3078d1881ff08fc965817f162a2c0458b80ff1605035e0a38069002602dc407809501ae05ce0ad8187070205cc0aed83102b905ce01c8d57030e09bc136935503be16b42d887770c160174afe841b08ae11e45968b5d163a54ac584415d81d229ea0adc18d0a9200745b4875122a6057c58a8b01162e2c0c589839302b5051e05b8095101e02fa09eca65162d03a6aff853f2d85035e5638acb15922b544508ad6817f004c034857f03224b940c485310a92054400e8b690ea2413427d88e90c3e22d4483838d0b36111ca748581081602b45834095816e203c0098069017e02541c040c98332053c0d182e9020616dc38f860c812b024c04a86492a2a01ec0ff808703422474064818701ae09b40ef8e0b280616b42d8813d0eee040c30640d79fde054404980950c9201ec0ff8211097e058c3a8817f11d503261df8383031a152400e8751019227b40a78e0a819308441818c9f191632745788c9a8187327c6458c9b03b214ea05fc0692a2a004c2bf8b7f03220624298854902a23fbc00e80bf002e0664a9a89f107060e040618cfd04da050424f859b120a241c45a861f29ea1efc26682492dbe38e2061c751101e19240ff821911d605fc1368141093e4f9c4e540bf8ea23fbc0a8880f02de0034022817f19fa096447540b7816e004c03480d701d20de405ecadf15ba54ac57640b780d2180c96b803901ae355c009854f0186041c0a180ad003a058c39380b70346066c010808100ba0e043b480c8816f01a400980d70186041c2a787270c06050c056801d02c64b5c01c8d571fde15fc07580590d8a0084ab280b7017a02fc05997090702138c36b83bd0be60b1420082dd028e09bc0ea823b0b8216a4333872506de1e8c1ab84570f8206dc5ad8b5d03fa2d5a0a3c9ff0e3205fa05bc54f0c064b5c01c8d5700b257f405b81070e4e03241c040ad8a6602b20a1c2a316f9041e4c989752a5625da064c151077a0ddc28d8acb15922b6407f8ad6818701a496b95150192030c03440ff8f4e051a06bc0690026035c074837915b503a62a7860325ae00e46ab88090be65454bdf87ff06f2081c1bb8a7b0c09035e034860325ae00e4009857f01ae2c0458b959912e62c0c58a89c10f561d841c988ad0f8a2c24ad8896312ce1aac583886f26fe5c2498c95970e4a089c80b80eb063d035e96b9515018603260d18199097d030ea8a81a1123a236c96b812f0266040ca8a81a1123a2dfcbdf86030072153c0b780f51c2e035c0618593019211e41b79733062d03262a797b701921da4643879c81af153c2db87650c19030e09780391aae035c074815d018615da074c38104ea0ef41bb40d7af6e195c3dd8577089603243b48cea81931a4c1c040b78ed24f8a009c1b500d2004cb0d892d0aea50c41cf86af023a0b8c402806b18d2091c0d496ed04420074a678a3d00be1dcc2b983992a6a0bb498a8b69012216fc2f3815f08be53d4ab780470c3e1bec48381b70a0102463838b0280d70e7c0d486b11259004e034892d073e06a46349535048e01ac04896d7002634d4110801d036a057c2998b6929ea23a445a80ad16fa2de4045953703ea0d4456b40ad859252dc59c408b8c5e2df2009c069048e12b41cf953501225b5c0358399035231a4496857f036a022c009968b0e4e007429285312d7a057c17680ad03ea0de45738ae929e21812056c573099228b424a849f0b364f9c4828b7b16ee2beca778b34812301a4035839f073206a46349535048e24b42bf81b5012234d4110801d162e25cc5818b13162a5d1c5b283ed160e054430a89f32b2d0246035839f035203ac63482470116004cb459747003a2c5cacc8b0316262c1ca3484c1161614ec0878aee811701ac4968573073e0e640d49535048e041c26495650b720f1c2de87871326263c3698495093e14ec4bb406b873e54d4123951516fe12fc27c8a17305206440c4803f008a5af412183bf02820bb4384836880d3015c0358387036201ac29b809100d20e9c51f96ed011601ac0da8ac1157e2284556409180d614dc03484f505c620143b9806b01165bb41d38a3f012213ac2bf81b503722b0455f936f0a7a256c486859b269612bc559968f156d024600e82b71072255c0da853706b62b02034c06b0a6e01ac0348379012101a6045806b00d2) (ReplayFast.packedGroup 6 0x5bec3d880b71e0236340118e591bee0e440098057149e01a448e81950afe2dfc46d8ed509423bd49a5815f120a241c9ea88ab11ba11cc30f8ee326c6067c9d3855b018e0f2c24187991ddd008e03496fb0026015c6c68a4f149a15fc1d69431035203d41448df70d4603ac08180231dea3bbc299815f095e166c482890711ba187cae484892a4253d49d3843d07de0fcc1e140b7809a007c3d884f700d1025648e85ff00c2068c0cc89bd067a55bc55c83e502710246bdf87670a9e2dfc3cf85ed0a3d007e00980690afe015c00f8f011e061eac04a8e590ec20e4cad88090812b004c02b801f1e063c04034857f28323634a128969121a4d2c048cb7f1da9007e02680690026007a043c1031a99007e045854f032206340438705003e0f14ae2816e8117247428996210ded01361bf8013809a1cbc045804d002601a404a80b70122030c00e950d0ad25b6cb7683a7044206a2061c15f2f0e4f9c5f384c71631024604a8069009a0e9c0d481b5012102de04a808b009a5b6cacd4095811601a402683a703525bb42bf810300de025405b875f01865e1c144801c818706a4081806f0512379c6ee8de3003a12bc9f4873102a211ac9d48dd8816f01a402683a70352040c037808b2db65bb47628eb1051212bc6f2801d1c66057c28092e329e90256034804d074e06a4081806f01165b6c0098be71c8e38fc14484af1b8a00740af93e6811701341d3808b2d4e02da045c069009a0e9c0d487072a1a15a4b6d96ed012a022cbc380bd84420072045c069009a0e9c0d48707036a54342b496db2dda022c5bc409580d201341d381a90e0e06d4a8685692db65bb40098095164e088429e82c9003902de034804d2a1a066400982e7074e06a4383819b0aea5b6cb76951501f6040caaa806f017a02dc05f89cb0b9622841c88c84817f2dfc32480ff03b2084205bc069002601341d396db2a2a02f40d4810300de54342ba955516fe066c0cc96ed012a14f405b40bd8352040c0378093028e517205bc6490ad208844de801d04320b24656409580d201341d381a92a1a15a4b6d96ed00263a2c045c7a70442137203dc5490d920072026c1b5002601a4045804d012602f4034808b009a023400981b50126041c05f8081299e025403d80b70186007205fc3a30e1902de0348013020e15fc2a4818d0e4e058c1c183150042066ca4881a301d602dc07780bf028622841ac8b38817f2c1c58b8553161502de5808b27164a06cc594407ba99e153c301880d056218ec2fa86b528ce60c41c089ff0eca0dbc2f4817b04da17043aa870b0cbe13fc35c84de809b022c0da8095002601ec026880b016e60c4afd837914ae29ea03dc08b036a0254009806900f6041c05b80bf01ae152439380b7077a05ca06bc069002606d4083857f003a1d4429980c307461c34a9a8039011e00ec1738983160e2c5c58981571629030e0da80c3166e06bc59c40c3836a030c06b81ab162e2c4c5788b14818706d428c813d03562ca205fc0b70a9e180c406837702b901ee0458095002601a42bf9515123a06845bf80872bf601ec09f88db003a03d40b4831507021a040c98a7b1396030cbc3815f017e07720c9c08719da5afca01871282d301a40459515010e06841de80f4827f06841c180f480f75454043807b16fe0d0c0d0854f0c0620343108d570702100425f860b0332058c0bd94030a1e1c3c2c98d0e81df2dec5aa8e7516c5035e5938b2515e22ca205fc9cb195a2bc4657408b836a02540098069032206242a480bf011654541d182af3062542c0e095350e1a0e04ab78045048608f43818b82811701a40c8854903122ae404a801319fa01140b781990346022c026880b1b9217940b4408b80d206240c8854900262ae467e804502de54d41c1801d02a24b5c06b8b6903fa53d44748839116a255c98c808a81af01a40c481910a92004c55c8cfd008a05bc0cc81a301d654d41c189f1003e297400e81510a62148c97292d7012a58cc06b80ef040e5da4340813f032607ca09fc2271e4a4f547a240ef8b5a16d42db81e10f761a042c9950681af0774112819501de5ce46e98e8b018e2aaa05fc0690322152400e818902a214c496b81b5002602fca8a83a3016e07045b494f511d2187c45a8943071a4f4c22383f7165102fe03481910a9206240da8ab9012a004c0ff80d707060c541de80bf009a0de405b976114f502fe03481910a92062400e81510a624b9496b809500260e0405f8681027e08960ee80ef1d16374c73193fd1cd504fe09f81f31d8e5e1c6f341f383e62324bc38de883e7379414c8862827f01a42bf81a12c66064c0f9859b093e04fc0758225044f5e1c70f8e3b0aa6381a112cf252b7e3d620c9c57f05922d947028e391cea3872077c2c916ca374206bc069032215240c481b51572004c0ff801d02a214c497292d7012a0694a9a83bf032655bc0b7880b044e035c07780b703fa04f459a8b392eb22cda077c80b0b2a03bc0a0849f0e12140410c8907139632f465996b908a1035e1df880b01ae01141c88233016e07941124233901615fc0778141093e1c24280821903e6030cb5c886281af15fc06b8141016e2c045928b292eb22c9a06bc49f0e12086406b42279016089c1198d512f0e3602119c1b5046606ac5774233901616540778141093e1c242808219120e))))) (q (q (q (ReplayFast.packedGroup 6 0x2614164815f16924f544618b3c811f06d400980570942012c00f8069160a2d1c4c282c90ed62d24403860325ae51ac0114083af425e92032d621149d012e00f8069068601bca3f806916fe023c00f8343009614f4009857f00ae0194b7d82b90106394c24e8ecf014a3ba46f88d8705ae0cec2cd8391120a225445588dd06360db4147946c810701a41a1853d002615fc02b80c301065aac48289070272237446b861f01264e446f580a10ba5020e02b8e4f2f0e37b2032c04b0026015c0328df11df2020ca9594191ca50196034801f0686012c29e8779002615fc02b80652832544c26285851cb602541c193fd2a7637e2032c57f00ae01947658edb1dce3614254853a80cb14f42bf8057037e166c483861f272237ac6f78d5300ca37e204acecb1c9e3b6c77384a91399020e2bf8057093a361c29d8ef8809701a45bf8069003e012c1a1806f28fd012e00f801300d2015c0418095013e3b540258ef4813f01a400f834300de004c02b84a10afe153c04f80cf019212747298ecf014a3ba42cd952b120a3be446e974b16c10326034854f003e0d0c037801300ae0b240648fef01ae4f547268ed72a5639f476c40d780ae393c772952b1cfa3b9a067c1510193032419e409f80d2004c37a409580d2007c1a18083002615fc02b8df713f2371c6f5854f2f7e37bc64695bf120a22d44568df90ece5bec5b08801302e354c04a81e51f5e14ba047c01300d21bd400f40838026015c00f806901163b5477a8df70097057c9ea86f51dc5007e009805700960dc40348b7f0096004c034891d00ae37d4525801f032a0dfc46d801300ae3b4c3bc806902ea4ff4555815f1dc2031c9f385910b41012e0da8013032a007c04780d7010603fc2bf853d00ae01a43bc80eb0b36241c239890911f603bc083886f26de223448288b5115625ec4bc8b3d0abe2c6c04f8b4905ae1d7cbbe884d0b1e283c39287350e52012c304850702a2067c18280cf25661a1c42b8af50b560e443c241078a7a015c80b8725109a118a07fc08301ae007c3bc801302ea06d4074c057160a5e1c58d4083811e01a4a67857f003e14f402b806900261de404780d701d205d4075859b121223ec483886f0a9a13ac2f180ef26de03fc0da897d159a2d2415a861106a25c5c2c78af5141e1c943da8ff1057a48cc3ac808281ff004c0348057036a2b345a4939b2e2d03be02b801301ae06d458240eb898e03fc1b580e102c6041a074c1b501ae023c00f801300d2015c582815f29e2533c56640d7811e2dfc03440cb897612bc8f08eda8187015c6f797871ca1023e00f853d0ef2004c034857f00ae023cbce859b1212030c06580d702ea15241bf858f2e4a06d42af40d7803e023c2bf853d00ae004cbce859b120e187c9c88e188197015c00980ee818703a42bf801f0a7a015c009808f2f3a166c483861f0ef201a4065939102ea15240da80c312fa035a065c905116a2c146f580cb03ea4c3c1d48df92dae0a34967810f1bdd032e4858933120a22d43bc8d5301960b0c0848df881d315fc00f853d00ae004c047979d0b36242447d80e9036a105a074c08f0d5e030a047c01f0ef201a4086808f01260804034801f021a023c049801306fe14f43bc857f00ae13cc074859b120a241c48588dd116a187c499939113f2371c2228deb115a37e4b7d87b128ba06446a981510a464e9c1e580a10b2200f46f783ef0d5a5d3437940e9802601a402b849f1dda5dcc2608103088212642848a410a4a0252047c069123a14f43bc80130afe015c324808f027a05d42758549031a1ffc7f796eb01d2166c48488fb01d6236a074c0e909823464726413d80ae004c04787790c9215fc09c8501269603a4b8f92828273015c48389090c3e23ec9c89752821b01a4009801f06fe1de42bf8057021a5154a2e85250a9205440ba81392ee64f9c6f593d51bd904e6a0c85091dda4f9c6a9853b079e37e2086c0692832007c3bc813902a204340ba854902c604f41d69631051104f62a4941903425972086c0130afe015c086934b1bd653c4660413980d21de409c92c702e904e602b8013011e1de432494190afe0434280934b01d237ac0af9148821b1de40098057120a241c48588b50c3e24cc9c88c8d1bd6032c6a98df9057a04261db8228820f12bc07f8107167e043496e4107893e131c25780ff07822cfc010810925b903fe26383d881df06d459d40eb942a4ed44e240e9893e3bb4bb98103088212649968a02818715fc00f853d00ae004cbce859b120a22d446e81b501862d145a585830819023eb908eaf1da5007e0098057003e0e9400f808f01de03ac03496590a9e004c0da8e192e1203a41d7872681d3015c5668b1b168a06541a080e9057a21ac0f291c30f4e1fec5a440ef80ae004cbce80eb00d21d9c2a781b51c322c6c16b86031fde01343fd945b1fba4984297848d09c503ae03496590a9e035e1d68726811f007c00980b701d6035a031c76b2c42153c0c88603299e1c9c047860b0752355c20e93bb00c503ae034876b2c42153c0098057036a064430194cf0e4e023c3058acd0752355c1fd841d0162018c513821081af004c03496210a9e1c9c1d480c38afe015c0da8341168a2d2c25b840c816f015c0da8e1905b62d2a04fcb4b115a2c6a011c0392bfa027c02c853e803f004c02b804d003e) (ReplayFast.packedGroup 6 0x1340db8b5102ee2dba01ec3790079013614082f71e3a12e479d403d809a01ec009803c809b01f4032804d2e921a14041406580fa6084032880500f9019605e807b014a021c0098e811ef2312419d8064810f203c05b83bd2a1a021c0d440a580f6029205bc07b016e02f6401807c816f029400e80131d025e1c7bc40a5802638ba050c17104c1025631497b8811f02040c8407b802601ec0478a3f001501ee03e801300f601341d08773261a13d43fc97492a6a50d4041892d27b64c3c08e81a907320bb498a81cb0aae15cc33c8111091e124c2f3852f03a614c404a83dd003a0b2445340958b62190407e824304ea50cc13996b280f701f400980950aae0e9ca9a82e72a3e074416b80a1035a311c03d833b0722484c1fe9577024a1a1c01b909081432aec5b8809f8e66121a04ac3a7002613d402681a5012a15a40cc81a905ce088400e8751013e1c1c6f0409f82be1cec04f8e7f16ca390a04fd7871b7655fc75f839124b102561d1950b038654d4085806f2ef61c9c04681d30a4e08f412587f881070e8408e94350ee64c34a869535299e0e642ba823105da16c42f38641011a0ab2036c03b0421013603e86af00da1574009800b2db6013403e407baa6a0b9c2e581d0809b0e9cb53806d0026547c03680130ae201b40dc83a72a6a004c2ab834503a20b9c16b9213058e01345b9406d80da5b6c03e406d80da1abc03e404d809a0d44587406d80da272c00980830047271c393854900460072036c01300da3a040418a231c861c9c2988549003a0b246e6406d802601b47bc8ebf0f4e2a4403d82772a1627c470a85310a9238b4431801c80f706543d38dbb10d638b2036c3450ebe01b41d18013001601ec0d2950b0ad21c1c36480bc80f728dc6f0807b0e4d01b6036808f8026020e1d3800a80db0d143af801300da06940d48087003a11240258dbd03ca020a036cb31146e35fc39382bb03ca15340368ea2810f15a41104083b022474203ec013001501a639984870dfe5cfc5f340658a861d7c0d68b731662162c633404d96622c3c5b788a316e1012e7608dbd07223a0201ec21d1891008e64b9787194d007e00b84ec8027019401e801f0026015c74e80231d221b04138838e8047007c009803d00ae3a7427a8dd700463a64034804d00ca15fc0da853d1452012c5958e8d051256fc1d689091c7a23ecba8884d1d361c943fe93890ac101360328023003e004c02680632fe6015c74c8e931c7a5e1c6eb4065803e004c02b8e97071e007c0098057145201a448e88db0afe008c00f801300ae3a6429e85990b36241c30f8e932722375a031c013007a015c00f8e9c804706d40268069007a007c009805716563a743fd87b100460242025cb7f165500f60da801f0026015c3ed8069165600f448e8a2911b500f601e801f002601a42bf80571452104474c8e931bae5e1c0af8e3d27ce50642cc8b7f1d2e58cc025403d80d2153c026801f002615fc02b8a2908223a4c6eb808b02be60f471e85690ade15d40cc833d02de55bc0318087007a3a349ea8e8e80c71d840cc85730a6628a474880631d1a558c74780f92d5635d4482951301ee22d41c1807d0fc5018e9ea95bf1d1e241462d88dd116a0a4c74b404b9aea3a647468e711d21008e2a785d52739007e0da8069003e012c01180630ef20194041854d002615fc02b8b05167a023c58d855f11421d7ca9582d716922d2c2c784f50ffa009c1bd868b2fae1c9412e94d921321164934408f8096004c02b8069003e008c031877900ca020c59e8b0512fa13ac29e854d0afe178c0478b4907b65fcc1838b4b167e128cb55865b12120ad447d97190a0e2b34392969a811f015c0258013160a019427580630a7a008c034857f26de256c48694cf2d562b3459f975907f219b45a540838a9a079c26a858d07ae405c1c4847707be15e4072406580c6012c0098065036a03a44c2406580c6012c00f801300ca0dfcbf981b5032a15fc2ca8057130a2c145a58b3d09ce057c9c88aab0f564f9c474844f1089019603180230096007c009844d09aa029403297f30d1206d427381950afe165402b8b0516964e4455587ab11d2031c1ba884480cb1134052853d036a015c5a482c91609018e0da804b0026015c5a38083130a019403480630045020e025801300ae2d1c041853312fa008c00f8b05016e0b244fa8b48810714cc00f80230c7201a42a6804b0026015c3b594610f3a23b45a587251692224c0f44023836a0254011804b003e004c034857f00ae25f45828b1b0abe023ca9588a10ebe15245a58b4909ea1ff497f837b0d165f5c392894729b214b462f849f282a020a04ac1b500d202542a484eb013e0eb4203962e813f012c0098057012a01a44be825f15ea10342a484eb0046007c0ca857f1696196c3d5875d072a127c25a8083296a0dec59e84412922570c4b180e10b1a1a3423d85c908e63194063852f25aa067c1ff82d502a254c204ac0230096007c00981b5011f14f40ca8057160a10344c28aab27fa0b240af80c7167a2d249f385910d12132c04140238096004c0478023036a019602b8b05168e2c6ca9588791695008e0da805700d2004c032808f0096007c5a392eb0ed61524275860325ae1c9c0b1816500460eb421a83e70d85023e025801f0026023c05b81b500ae12845828b47081a)) (q (ReplayFast.packedGroup 6 0x18a016c6fd005900d64ee8003008e461c36e86ef0dc61bb48c680cf23124614016c02d042608ac8ab816d200900b633082a7217a00b405b8035054a0a848bf9157076a014c18995f103d900d633082a7217a00b49a3917f076a004c6c4402d84ee0a1c9a3917e80070bfc17880471322174400180e5005a1b7401a91fd13ba087c37786e30dda576c937925f24d6032442c8661054e21f4869805705d609dc143934724b100d60238245037100b600180e5008e264417882ff243a04942e8821f005a00d2001c0b700060dfa01ac3b92615000e17f82f1008e26444ee81c301c2087c00180730ca22a7c2e880f90f7a19c437786ed24de497c06487c70fa2010c05c925b01c600d4a76811301da04c442f902d21a620d40c195f280e71744491892726524c6c057949d21a655848164003808e26440e180e10ca2277410f8a9f1306174405b82f105fe03e4226837f0f7a164444f8923124e4ca498d80af25660734a4e90d30006496c81687dd00b20944039846924be02ec13d827924d61bbc2bb9259239a19743f687c70f6609ac300806303ba0472072c0e901c903be90d86df242d039683482f520e5032617882ff24c5011e0648047001d032e0e580fe80f71c7cb64404782c207040e980bf016e1f4c3e581af0f9e0c0c0bf81cb2d923fbc2db876f01ca011c087852f01de01b463a856103ca23c420a80f700f6032a077c0bf0fa61f3c181817f2d9216dc7f7876f01ca043c0e5814b01de05bc01c8259021223c4078894d00f90426b828108821f03bc181854d0a92061cb8282590213090c4e5832d00de0b040874047817e1f3c3e9817f0606052c077804702d621940b3854500725c1412c8243021201bc1018b2283d3053417340f781ee49fa0f3d24d232206de17c927c82c3004c00781b70f9e058400540c9816e03241bf41e58192018a0f0c22f0239058e0b18020817f004c05f406980ae331a025c5cf13a100f6034803d0dda012a0a1c5b50886050a075c7fd001d0356a94802101aa012423b40bd8a9e03ac48b944280c7018c0d540a5817a02920eec4270149076652c80a4802b005405240ed81da02920ead6f50149056e0ad80a483a709bc05241d184da02920e1c2670149037e06f80a4838309a405241bf84c602920ddc257014906e613a80a4836f1a4405241b383aa0292069c0d30149036606c80a4835f1a5405240dd81ba02920d6c013035702dc19041a1802655fa070c0e122ca45a417a9166833f2194ad3419b8cc2047205ec0bd2f4d064e05e9564831702f41c54161817a05820bdc0bd037505de05e947e81ab02f406a4079817a01e20b9c0bd0cf905c605e953e82d302f4a01415d817a188a0adc0bd2d01055e05e944a828f02f4b2e4143817a509a05dc0bd017503d605e80f4827f02f4a52413d817a26f209cc0bd09f9047e05e8c5e823b02f42e04021817a0082023c16702d6011c63a411184ca05fa087ccc1198a23bc661410d866e0d4472c410b86960cdc1a4834f17b5003e007837e8213059c16f803904860216042820d1995041ebce97c9168503fe07c8fa71fc20be47e940f981f2296c7d440f985e20bfc7ed40f7a34a0bfc95240efa2f648bc17f924681d7153c3ce40e981d2427c17c909081d30bc417f909681cb0e6cbf1816a81c3038490282f123f9038617f82f923f1035e06b80e124a20bec94240e181ae0c04179926681af453489082f52259033e8c191a305ea4642065c0cf0196035c25384b11e75035e1e680cfacde033c25784b316b1033eb378b57098e3cb2065cf51041e12f479740c98d160292007c00f0701030e32e8564817f015c05b8df2817b02dc00984e8816f003c05240ad8886195c23a40a58702004c1bd96ed001500f601e804a813f086c16c406d875a01b203dc07b010e12941d8408780ae3b7a03dc057019501b63b9807b2d3e152424297f300da0ad40c5406d8f625f44036858f0daa08bc1f5407b80f61fec2a484852fe6316401184eb2c5e021c1ff8229075a0184976408789d61524b17806d08021dcc02e8190810737cc1a88cc680f71ec49d7406f80ae31e2036c7750b6e1524275806d0a0e5b241b3832e80db152427583670eea0cbc035d327031901a6034923324761b8491e406980d21bac372924080d302b491a404ba5321ba437792a6807b1b9c378929e8047163cb4540198bbe4c02007c013001e1cbc005400f86f2004c005803d0032003c01e83a72a6a28fc17380131c5e3a047608f790b965454025400f807a003c00cc3a1286a54d4a0c8b672bc9003e27a800f10061d9c34d400f807a545400c803d001e0e9c2aa80130046282407a402381ea0f240378a91136628dc511902b067601a2007c01909ea00f41d398110046004cac0956900da003c035803b043101b64e58b8b194e325c04f8cb680d70acc52185f90ff1003e01e82112dd20a74ab4800f01b25b4413a4023874e00f400c8a0300de004cab488d50c92008c4e58b8b192e32dcb518068804701b410c4019adb613d401e80190742586c51e97d10c0201aa00cc03d2a2a00f4011945d012601ec13680d319fa00640ad4023874e00f427a93f9073254d40d4810300de03ec05f89cb0026008a03dc03d16fe13d4049927b2ece01ec1de87f104964be42f6824080f71fe4aaa811f25f101962c68836809b) (q (ReplayFast.packedGroup 6 0x1f2034c7fd00f9017602b802c809f5b24a1a4015817e06ac5f383bb19e205d2004c0b7001202fc2ed85df0b62046c95a89dd0bb216b400a87950f1e18d4319804f00ba03cc07f89dd04164ef48ed405d817e277402780ff232a4ef48ed80f3039201740cf860b035a100437186ef232e5cac8ae404f81fe03c400193bd05e2015c0959160802b002405f85df0bb616c408d92b513ba17742ec85c30c0e205440b84f50f7a1f4403482090c6e0054027800300be0682027c0bf009e294c8ca404f817e00a4bd181c301c2037c22680ff0ca219d4491892726524c6c057804f217e01bc27184710292064a037c0bf019e015c083404f839a01ba014c0bf09ca01340f34015841216c495a85ad017e00a400a806f039a217c67b8a53009e03840e180e507aa015c562802c809f294c4ee8245009e06e2037d27505f2492a027c1cd10ae2184994892b015e227c22a804f0262048a027d0d905f2433a00ac113041202fc2d892b513ba16bc8c79195002a03840dc81d90ca2015caf090bf026204bc067935f020a061200ac0bf13ba070c0728057232a044c1048015012605ac2f584f304c20f5413b8cf7073900568ca823d002a098414f82a1217e045c8cb40298226082405f89dd01e20cfc001805702f2024c41b82f1047a403455c91a9233e00a41038277059621fc43d8833265201c4002804f2c06430414f80e080d3002440b864907b60432004c0bf0bbe176c2d8811b256a27742ee85af0b5a1c24316815d0c6202dc0748009002e08148ed8127003e0724034800f0ffa01bc0de80d4824f05241bf87fd0141002605b8009025a0dfc3e88127106e297409e8140824f067c0a04009817e02dc074812d026a20443e88009106e26a2004c0bf0b624ad407289dd0b5a2ae452e82052bfa07548ed81c900de04840938008826b1ff41bf412d99ea55bc2a48c7506fd046e2ed85df0b62046a094c50b016e205a091c1b72499046e05f82e9130503c617f82f501e1043e087830105e64872087d11905ea443a031c063212e0bcc84f406386020bec848403d807a018a060c0c125ed043605f805702ea00b4bc38052812b153c04a40fd80ae10dc18840fb88de009a079c05701a903a60748349069a0cd465540e9821a332c19d8ca28063042c531803080df01bc56c40d58026331a062cced0f3d009e27a802680b30164010406f80261f6c005404984f20854037400789e213ac003804902de51240e8856b0ac6011c23d80b709d6512421092e701a901fe13e80af0236013c079400783a2001c01d85290a4633b421581bf00fe03a4b3a80f880ff15bc2b584f100fe04cc062802081f302dc4d44007816e03a40e88403037e001c07c81bf008e02fc07496790a4614a421885df09de13ac3a986270c7e58640ef800d01f6042cb3c810e81f713c427782ed03ae217415595f681f3011c05b80bf09de13c41bf82ed0f7a03e407d80fd0ca2078a087c4eb1f36042602b85ee81fb3e2c7c882fb1f1d03ee7cf8feb05f63f6207ccfe71f3a0bec7ea40f7813226a206ac56f0ada15ac2b189a909ae24740d180fb01a9007600e8057181103a60228d5681cb0394074906a81e3000c8be40ed864a1dda064c597215900fe01b803f031102ee48e97c502e1022604480f4814f16bc0a140a1816e60f2042c21703f501ce104851a80cb4424900920480c317dc0cd405f869a0cec029c0131ca9010e0098b42806b18f4050403185be0212016c0131df9000e001918b1306011c8c385cd005a03940e189dd01c200c436e86ef0dc61bb40679189230a010c8c08035200a00a4029887f10f64c8c99480af217a04c4053848f089a0c3a029d0050dc646248c6865104560ee40948283059642f413d815322fd00d602180ed085250ac27184e500ca123cbe2956e806300b407281c301c2277454f89830006462c02391870b9a00c48c280350412084c1a4822b22ae40142fe81350162033c13b8053025a0b42029c65110f621f499488fd015e19cc1b290bc806b070c07089dd2316011c8c385cd006a455c029827f04fa462485e86a104d6092c0678239061640141dc812d03060b4c43f887d114a23f432c836280a7014c495888306f900d602391870ca209e4029892312564d5c994888304a20b34002833503d900c602391870ca21734116877d0062462401a915704f2027c2f881c4806b181c0239187006a044c02f869d2179017e097824304d500d63038047230e00d430e840300a6248c99480af217a09ac02f80bb0496018412180fd0c160ca40d24053808e461c05b92d10f7a0dfa01ac6511232246c99488fd015e19cc85e844d304900c611686510b9a09fc0918919123622dc99488fd110602bc33982cf217a11340899824805b011c06381b90006011c8c3918b13ba00d401691890062461402980c91256220c09280728193193c8c585cd130619cc0e7844d08b24604c2280ce80e70b4c168820904260a2c8ab97752179014e1dc89dc8063048c45b8883077208b4afa402d806a2774001918b008e461c2e680b7005a4614116877d02fe00c4067870100ae3324121823f133a0d7c15090bd0fd6362c143917e80631164093803100ae0b4a018c87f10fa11fc47e8030805b05fc2fb8661006a27740018047230e1bf401680cf08b2015c06380b71dc211e42ee811d2076) (ReplayFast.packedGroup 6 0x1240348151017e057c3e6850702e901263e68049000e02fc40381ad02a202f403186ed05520bec180924e809305443e787cd000e02fc024804d017a035a026c7cd0f9e02fc0268301033a42c2026c0490f9a054428380b7017e013402b802d0e6e004c778404d8f9e1f349424049816e02fc022c05702aa008a018c0b70ff61ff40184035a57e068a018c177102a0eb408640238026302a00dc007017e006c0119327016e0092013c0470371009602b807d002600b4a1a84cf09b6017c5b54023801e006c0238007017e05fc7f7807b2d9216ec39087d90ad2163c52e80db004609840dc402387524f94198829f0371007e00981a6803b05940b1401b800e02fc18180118bb6001c00e933b0e3a1f543e482e9002217b40f097068023007411885db2676011c00387d50e3a0ba43a981cb05da004400d87c9006a29440dc801f00461514bc7850529ee1ed49c081eb0e1e03b44f040238c8e19242fb8b4108ce0144071401f808e00742ed933b0faa1c7417482310ea6072c17692c7003600d40dc87c914a2004400b801f0a0a151401180490139008e38e82e9046208f419181a4803f11a49f695ad08460c9c11e401d800e194c05f400d81265492001c04d00060bc40674009a02e009a003c01d000e1c7499b4007816e0dfc011801d003e07a40068007016e002417382e9002e16dc03488150c86190404b8cfd075e5462011c01d003e003405b80091fde0ba42db806100d2190200fc0b70062007c01194cf1351008e00f8007004a02dc01887c70fa21f3c00e80450b760b94011803f8172013a011c065007e008c010406583f208f404089a88047008c4d4403f80ca26a401f8a612de606e2032c16f0042039c4d44045803e001c01280b700621f1c3e887cf003a003400496c905da26a4283801b002205341f4818d132e01140378065023901be31285f704522052032c0ad0cca038c0dc401f80621f4400e800d016e01940a589a900de007c0c4406f816e007400687d100ca052c030c9a900c20632032c2ed0b6e076c03089a9031a4b9401c84252f9d01862a689a880a301842bb4031806201a402840618b6a17ec24d844a80a3003405b8009102a4d1411440318f8e003400380b70012009402280690061013e06081b88093006c0a6803514d206e2018c0b70f8e1f443e7801d001a001c004881528620eb42fb822f01121904018813e808b1c2440a8ba5085a50c2018d6c10b760b940ad81b902765c34500402b82924afc04780a4803b0074034800e803b003c05f80070f9a03fc4c1800d0012007401594cf2dc219040c385fd047900ae0048007001a003c3e680310f9e06e400e80bf130600ac32085fd047a50ac09780ba8057003c05f80070f9a03fc01887cf037202dc0068815130633d40b5802b18ea108c3f49534803b02fc4c186430c9200ac00e403180fa003c3e680070f8e1f4400680b700121ff401887730fd2047c0dd804e806340ec03080bf01fe260c3fc80312d9e1024332802b0aee0524a6787b8806340ec05f80ff130604742fd85fd0062182c11e86490a9a53da018c0bf130617ac4a5402b8a9a15140b54025819602fa00ec0bf0b6e53dcb6480fe801b003c3fd807c800f33b40038e03008a06240038e0300220094006801d06560bb200ec0f903a233b453f400d8f22001c9aa8e03008a211c3c7879501f2003401281d1037e33b405b80bf028204dc08081032bee0074085803103965ad420c82e0803b02fc00e8109222243ec0248ff6803b05f4032801c800f01f405b80df000d006602b8042800f00ac3f587e70dfa13d411b802503a2011c05b881700321f4400380510662108c0f4847909210146004802b0bee1bf400c80070fce1d32015c0eb016e009400787fb09ea00ac97487cd046e002435d81cb001e3fbc17485b70c82108c285810c80571fe4be89822804b02dc1bf8025008a380c02381bf19da1f343e887c700561e54a3c863f02ae06446ab92bf018605aa027c057017e00b40298013099e36241c885ca805700940228e03046e08240e881bf19da02dc034802b174a0cba015c057005a015c02380bf0026133c26d833b05ae49449099029212247e48e281210ca202ac037402580ae02fc023800f0f9a035c0df8a670ca2074402780ab004a33b405b807d0ff650d4016805300be0b5c9099253205201fc09090cf04b611b410a806e804b074402381bf19da02fc02780d714ce02ac328825310e621d443b9329264620cc41e892b005601447fb913122220094090933d01a2449c2268459050a44a2028c0bf008e035c0df8a670ca2074402780ab19da043c02882f5267a3fd488f822b02424d5411b8057134e575a028c297004a0484068844d08b211742408285227d00ae05f81d1009e011c06b8ced122200ac070810f06020bcc816925b045604840c0935500e208dc02891cc81c302fc0e8804f0056011c06b81bf14ce19440558ced01c20a5c9169275024203442268459050a1202070c0ab19da02fc17d9213249640a49aa8121041208dc236805700df09e4aeb4063821e0d52027c0630d9d002605b800900de013a06fc7fb06fd01be03e83ad2706003a027c009009e01bc0c4807d0d7608e4357406f809e015c00485dd0bb602fc03e8013005a0eb427a8c0b2fa2056437e81291de1013e00485b1009e)))) (q (q (ReplayFast.packedGroup 6 0x20ec41f932312560f4401492a90c260352014c007017e1944376933d255900760558047000e490c9188651005e0344007883f0f7a25c2005c05700024d540638047016e33b40038039035a136400584330051002e00380c719da02dc023800126aa015c01c8133022600140059295003a437201cc71308f2115c770401d815e09f4afc400b8226015c002803b0002077c2e185ad26aa031c02380b7000e00bc01c845d08ae04cc0ce914f006a000c005801c807302ac068883f107a24ac44082d104ee09e405883e323dd001601d800103be16b49aa8047016e33b400a8007241e48448fb800524121bb40178039008a015c02181332192046405491b5107a01dc440827705a1011600a8007024a47da01cc007002a47dc907804724221bb405b80c70e2611e41a34001818e011c6768067002a001c05f8209046a007401c920f1f8a3f2490891f7000246d2002c015000e011c908844d08b2117490595d9241100062e286ed0be204941dc82d310fe21f423f88671046185c30c833b0f021dec9e18001000a01541f880d111ea116422e840e8073031c00e82350412011c6768007009a00e491f91c3248617c432880450b8a013c3398927009211fc30c840306de067488d40398dba08d4003804d238633b491f85f1041202dc023924300722db437590cd247204cc24780f709c50136063801d041233b400380b7008e013413c80510772014c37686f125420494165887b0b464384099804280a709e402380ab000e4aa4328814480a3013413c80470156031c00e820919da001c05f8051255217c402e82510b3e014a02ec8732652219c43d81ef066a0b32029c5f100ae0b3421f887f067611fc04f4051809a09e4063801d046a08246768007017e01145cc887310ee4ca4433892b10f60b3419a81ef0b3a013c465404d808e031c00e8235041233b400391ed23de1bb42e28651008a013c339892b11060132024c0070091013e328844d08b24cbcaec8403253a47ac04292388093249c495847f11060124026c12507720b4a024d23f119a027c8e1404599da001c05f8209036608d40229231252647942e28b9904f221cc994847f10f6027c1a682cc808b02dc32886690156005400380bf049a173c017845d04ee19cc4938929264620f41ea85e101a213cc201811300ae057c00780450f9206d4092811500fa06ac0c7911b219a062c3608520808b001c05f85a900ba1cdc466827923e5007600a8007245e481c02381b9250e00ec67692830dda00740ef93550b5a49dc126827904ee02c48ee401da50e17143768651041208d48ee85f1010a0a6c201844d265e59ea00ac07d002a0a540d482a50cf10056003800f0f625c1c3f8876d05d21dc40518045000606fc02380b7017e006c0bf865300e61c2c01c87d502a20cb401f8015047e27fc0fb801c808b003c05b8007017e01f43d88515008a0124a2c802480930124003807d0a2a01140df80bf0db217ac3294049801e001c03e8515008a06fc05f817b02d6194a022c1bf04ba011201cc03925564aa4371923e808b001c08880be8083097418140399932490c36f86ed2489002e02b802d0026020a001c00b0006153c03540038072000c005800709ea003c2ea80908073000c2a780390142051c0a4814e8073022c001d2d70016003c3e9860300161f243ea874900060e142a780070072355c0b785f302925f1409c8577014e1994c1281b8807b42cc37690ac80634a5437692928053004c043400d8ad2347a005c003000e295405f97e30b521d94b3982ef256a05fa001c60300165d9c007800b0eca1dac95a8007012a02fc0498099011a0034a3385a90c6a08ec0b9802909ca000a006c7670a56001c3c687490faa04e43e9816f02921974053870b09ca00f2005c00f000e1c5c2a7879b06de51ac04a95c50faa04e43e987c914ba002cab7807502924b5c049800d26ea110c27184748017153c003879b0f921f4c04a81390faa1c5c1b795c525ae02340628d5702de06e40a486650aed00269e78926800f003c02b8009037e02dc3e787c70fa21f3400380bf00fa004c3fd87fd099e3bf40d5800b1352008c0aa83530062011402080531fde0b5c4ee924f0dda4942020c0412861011677e901f0a8a3b44307912a8083506433c403182d6010439b96e6801701f43fe87fb0026015c00480b70f8e002c08683ad063250c2005c7fd035602dc2678009037e1f3c3e387d10f9a001c05f84eb0a0e0594036803f1fde1a1c01880530db20c7402182d7058603bc90c4009816e1f443e680bf0016031c02b804500fa004c3fd87fd099e3bf40d58195155605d441b85070a9205940368fef0d0e014c18e82d70062010c07d800905865f2490a4031806203d2022c0570016031c05b89a901b2037407a807d070602dc01187fb075a00b402980bf002605542678087032a53942c4889c8017015c02287cf037202dc3e887cd000e02fc005807d0ff61ff400984cf1dfa06ac024806d02ea1cdcb73976f286901260ca81c7017e136c19d978705ae1d7c7788305106e2244446885312864d647688b7f07ae010c04385893085002e05b800b1d4a133a005c0450f9e06e40e380b70fa21f3405f80490362002c3fd8efd06a60c24778955b01f203d405f835307060eb426d82d70c965392024c0b70045011605b80bf008a) (ReplayFast.packedGroup 4 0x260028001000e02fc1818653046229a400380bf000a194c18180470002005400692071fca466c91792870ca24c5400780170f920024104822301360044941400d808e001400380bf001a46ac17e914e801b02dc006837f000a001c87a800122f63eac00a916b017e0c0c3298231008e00dc3de87d50f92294401f80e3089a11c42349145234200cc2e7804b1246249c9949323015e0f448618403080a50bc8d3801180060042006c007000a02fc181801505fa446c8868fa1043e194400787c90013174400380bf000a194c1818047000200dc3de87d514a200fc071844d08d219d49578008800b0744000c001002a001c05f8f931f2a42048508005007633b484790ad045a011c859803d001a41fc11a96a5019216a44e5400d8b8a194411682790be201740f8829b2c06093c49588b70876065c338809f0b0e1b32005c03701660162000c001018e001600a8026800302dc1bf8005000e00ec02380012d4a077c2e1800b003200a432880b7003a015c05585ad0f7a003433a89232652094413b80b1024a470c00f943b00f900a60929242803302dc00c401d80ae0334021400b800a00ec00081df0b864d54b5280c7008e33b40038113001600742198457006204cc22e819d229e05a401a401d80ae02ac02380b7000e0074018802f01a2)) (q (ReplayFast.packedGroup 2 0x17c8998fef0049000e05b8057000e01f428a80131caa02fc0018023001e0ce42098d42800302dc00689a90002001405980b4800b02dc0008009030e0014001801b001a00dc958800b033200ac010805b042203ca005c0b7000200240018007017e068c005814b004900360008009006e04bc06997c500f1) (q (ReplayFast.packedGroup 1 0xc05b800700120cfc0ce90a08013000c05b8007001e5fec07e40058006054400380bf00fa14540208652800702fc05b800700fa145402b8003005a) (ReplayFast.packedGroup 0 0x800302a2062400380050a2a01f2002c00503a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34507 : (runProg 6 (evenMask 217) (s34507,get4 s34507 0) p34507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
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
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h64 h75 h78 h79 h81 h88 h90 h92 h93 h94 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3295,Z6779,(R u1 Z3 1)⟩,⟨(R Z984 u81 81),(R Z4447 u90 90),(R Z7590 u92 92),(R Z984 u81 81)⟩,⟨Z1833,(R Z5011 u93 93),Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R (R Z5620 u90 90) u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z175,Z3550,(R Z6970 u64 64),Z175⟩,⟨Z1153,Z4689,(R Z7761 u92 92),Z1153⟩,⟨Z1999,(R Z5335 u112 112),Z1999,Z1999⟩,⟨Z2770,(R Z5700 u112 112),Z2770,Z2770⟩⟩,⟨⟨(R u79 Z334 79),Z3739,Z7211,(R u79 Z334 79)⟩,⟨Z1323,(R Z4826 u90 90),Z1323,Z1323⟩,⟨Z2201,(R (R (R Z5438 u22 22) u90 90) u112 112),Z2201,Z2201⟩,⟨Z2874,Z5783,Z2874,Z2874⟩⟩,⟨⟨Z579,Z4020,Z7437,Z579⟩,⟨(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R Z4939 u90 90),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 Z2334 45),(R Z5539 u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3072,Z5872,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3321,(R (R Z6819 u88 88) u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨Z1001,(R Z4495 u112 112),(R (R Z7644 u88 88) u92 92),Z1001⟩,⟨Z1876,Z5029,Z1876,Z1876⟩,⟨Z2659,(R (R Z5638 u90 90) u112 112),Z2659,Z2659⟩⟩,⟨⟨Z191,Z3581,(R (R Z7000 u64 64) u92 92),Z191⟩,⟨Z1187,Z4724,(R Z7839 u64 64),Z1187⟩,⟨Z2050,(R Z5352 u93 93),Z2050,Z2050⟩,⟨Z2786,(R Z5719 u93 93),Z2786,Z2786⟩⟩,⟨⟨Z365,Z3800,Z7244,Z365⟩,⟨Z1385,(R Z4844 u112 112),Z1385,Z1385⟩,⟨(R u43 Z2225 43),(R (R Z5462 u22 22) u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),(R Z5809 u112 112),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u79 Z764 79),Z4081,(R Z7473 u64 64),(R u79 Z764 79)⟩,⟨Z1605,(R (R Z4961 u22 22) u112 112),Z1605,Z1605⟩,⟨(R u49 Z2493 49),(R Z5561 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3104 u92 92),(R Z6230 u64 64),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,Z6869,(R u65 Z67 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4556,(R Z7682 u88 88),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z1918 109),Z5045,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,(R Z5657 u93 93),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z237 65),Z3619,Z7080,(R u65 Z237 65)⟩,⟨Z1210,Z4749,Z1210,Z1210⟩,⟨Z2066,Z5373,Z2066,Z2066⟩,⟨Z2821,(R (R Z5745 u93 93) u112 112),Z2821,Z2821⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3858,(R Z7277 u64 64),(R (R Z405 u80 80) u88 88)⟩,⟨Z1420,Z4862,Z1420,Z1420⟩,⟨(R u43 Z2250 43),(R (R Z5500 u22 22) u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2973,(R Z5831 u112 112),Z2973,Z2973⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4268,(R Z7509 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1678,(R Z4979 u90 90),Z1678,Z1678⟩,⟨(R u113 (R Z2521 u81 81) 113),Z5585,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6438,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z6915,(R u65 Z127 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z4632 u112 112),(R Z7722 u64 64),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1965,(R Z5318 u22 22),Z1965,Z1965⟩,⟨(R u113 Z2720 113),Z5676,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3683,(R Z7169 u64 64),(R Z294 u78 78)⟩,⟨Z1278,(R Z4805 u22 22),Z1278,Z1278⟩,⟨(R Z2099 u112 112),(R Z5411 u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2843,Z5764,Z2843,Z2843⟩⟩,⟨⟨Z483,Z3881,Z7409,Z483⟩,⟨Z1437,Z4885,Z1437,Z1437⟩,⟨(R u45 Z2312 45),(R Z5520 u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3018 43),(R Z5854 u112 112),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R Z4368 u22 22),Z7544,(R (R Z934 u81 81) u90 90)⟩,⟨Z1775,Z4995,Z1775,Z1775⟩,⟨(R u113 Z2553 113),(R (R (R Z5603 u90 90) u93 93) u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3235 u64 64),(R Z6562 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3303,Z6787,(R u1 Z14 1)⟩,⟨Z989,(R (R Z4452 u90 90) u112 112),(R Z7617 u64 64),Z989⟩,⟨Z1853,Z5015,Z1853,Z1853⟩,⟨Z2633,(R Z5624 u90 90),Z2633,Z2633⟩⟩,⟨⟨Z179,Z3557,(R Z6976 u88 88),Z179⟩,⟨Z1157,(R Z4695 u112 112),(R (R Z7767 u64 64) u92 92),Z1157⟩,⟨Z2021,(R Z5340 u90 90),Z2021,Z2021⟩,⟨Z2774,Z5704,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z341 79),Z3760,(R Z7217 u92 92),(R u79 Z341 79)⟩,⟨(R Z1333 u30 30),(R Z4830 u90 90),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2205,(R (R Z5442 u22 22) u90 90),Z2205,Z2205⟩,⟨Z2883,(R Z5791 u112 112),Z2883,Z2883⟩⟩,⟨⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R Z4031 u112 112),Z7441,(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨Z1576,Z4946,Z1576,Z1576⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5546 u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3077 u64 64),Z6007,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3326,(R Z6829 u92 92),(R u1 Z39 1)⟩,⟨Z1005,(R Z4516 u93 93),(R (R Z7648 u88 88) u92 92),Z1005⟩,⟨Z1882,Z5033,Z1882,Z1882⟩,⟨Z2663,(R Z5642 u90 90),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z195 1),Z3587,Z7023,(R u1 Z195 1)⟩,⟨Z1191,Z4737,(R Z7845 u64 64),Z1191⟩,⟨Z2054,Z5359,Z2054,Z2054⟩,⟨Z2795,(R (R Z5727 u93 93) u112 112),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z370 16),Z3816,(R Z7251 u92 92),(R u16 Z370 16)⟩,⟨Z1404,Z4848,Z1404,Z1404⟩,⟨(R u107 Z2232 107),(R Z5479 u22 22),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2950,Z5816,Z2950,Z2950⟩⟩,⟨⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),Z4092,Z7484,(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111)⟩,⟨(R u79 Z1615 79),(R Z4965 u22 22),(R u79 Z1615 79),(R u79 Z1615 79)⟩,⟨(R u49 Z2499 49),Z5569,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u45 Z3117 45),Z6342,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,(R Z6873 u64 64),(R u65 Z71 65)⟩,⟨Z1057,(R Z4572 u112 112),(R Z7689 u92 92),Z1057⟩,⟨(R u109 Z1931 109),(R Z5049 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2679,(R Z5661 u93 93),Z2679,Z2679⟩⟩,⟨⟨(R u14 Z256 14),Z3639,(R Z7106 u64 64),(R u14 Z256 14)⟩,⟨Z1221,Z4787,Z1221,Z1221⟩,⟨Z2076,Z5378,Z2076,Z2076⟩,⟨Z2828,(R Z5751 u93 93),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z437 65),Z3862,(R Z7286 u64 64),(R u65 Z437 65)⟩,⟨Z1424,Z4866,Z1424,Z1424⟩,⟨(R u107 Z2272 107),(R Z5506 u22 22),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2984,Z5839,Z2984,Z2984⟩⟩,⟨⟨(R Z904 u22 22),Z4300,Z7516,(R Z904 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4983 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R Z5591 u90 90),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u94 Z3191 94),(R Z6447 u64 64),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩⟩,⟨⟨⟨Z150,Z3503,Z6935,Z150⟩,⟨(R u94 Z1130 94),Z4648,(R Z7729 u64 64),(R u94 Z1130 94)⟩,⟨Z1976,(R (R Z5322 u22 22) u112 112),Z1976,Z1976⟩,⟨Z2734,Z5683,Z2734,Z2734⟩⟩,⟨⟨(R Z299 u78 78),Z3707,Z7191,(R Z299 u78 78)⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R Z4810 u22 22),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5418 u22 22) u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2850,Z5768,Z2850,Z2850⟩⟩,⟨⟨(R Z507 u78 78),Z3885,Z7421,(R Z507 u78 78)⟩,⟨Z1480,Z4891,Z1480,Z1480⟩,⟨(R u109 Z2317 109),Z5526,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3033 107),Z5858,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z954,Z4384,Z7554,Z954⟩,⟨Z1781,Z4999,Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R (R Z5607 u90 90) u93 93),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3244,Z6677,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3313 u112 112),(R Z6794 u88 88),(R u65 Z21 65)⟩,⟨Z993,(R Z4468 u90 90),(R Z7629 u64 64),Z993⟩,⟨Z1862,Z5019,Z1862,Z1862⟩,⟨Z2646,(R Z5628 u90 90),Z2646,Z2646⟩⟩,⟨⟨Z183,Z3569,(R Z6982 u92 92),Z183⟩,⟨Z1162,(R Z4700 u112 112),(R Z7822 u64 64),Z1162⟩,⟨Z2038,(R Z5344 u90 90),Z2038,Z2038⟩,⟨Z2778,(R Z5710 u93 93),Z2778,Z2778⟩⟩,⟨⟨Z349,Z3765,(R (R Z7228 u88 88) u92 92),Z349⟩,⟨Z1364,(R Z4834 u90 90),Z1364,Z1364⟩,⟨(R u43 Z2213 43),(R Z5453 u22 22),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2891 u88 88),Z5798,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z4044,(R Z7447 u92 92),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨Z1583,(R Z4952 u22 22),Z1583,Z1583⟩,⟨(R u109 Z2363 109),Z5552,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3089,Z6094,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R Z6842 u92 92),(R u1 Z43 1)⟩,⟨Z1009,(R Z4532 u93 93),(R (R Z7672 u64 64) u88 88),Z1009⟩,⟨Z1887,(R Z5037 u112 112),Z1887,Z1887⟩,⟨Z2667,(R (R Z5646 u90 90) u112 112),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z213 1),Z3595,Z7032,(R u1 Z213 1)⟩,⟨(R Z1195 u88 88),Z4741,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2058,(R Z5364 u93 93),Z2058,Z2058⟩,⟨Z2806,(R Z5735 u93 93),Z2806,Z2806⟩⟩,⟨⟨Z383,Z3826,(R Z7255 u92 92),Z383⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z4854 u93 93) u112 112),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨Z2242,(R (R Z5489 u22 22) u112 112),Z2242,Z2242⟩,⟨Z2958,(R Z5823 u112 112),Z2958,Z2958⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4103 u112 112),(R Z7489 u88 88),(R u16 (R u14 Z790 14) 16)⟩,⟨(R Z1620 u93 93),Z4969,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u113 Z2508 113),Z5573,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3134 109),(R Z6402 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,(R Z6900 u64 64),(R u1 Z91 1)⟩,⟨(R Z1065 u22 22),Z4584,(R Z7693 u92 92),(R Z1065 u22 22)⟩,⟨Z1949,Z5053,Z1949,Z1949⟩,⟨(R u49 Z2688 49),Z5665,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3654,Z7125,(R Z270 u22 22)⟩,⟨(R Z1225 u22 22),Z4793,(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨Z2082,Z5394,Z2082,Z2082⟩,⟨Z2834,(R Z5756 u112 112),Z2834,Z2834⟩⟩,⟨⟨Z459,Z3873,(R Z7291 u64 64),Z459⟩,⟨Z1428,(R Z4871 u112 112),Z1428,Z1428⟩,⟨(R Z2294 u112 112),(R (R Z5510 u90 90) u93 93),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R Z2995 u90 90),(R Z5843 u112 112),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4319 u22 22) u90 90),(R Z7523 u92 92),(R Z908 u22 22)⟩,⟨Z1754,(R Z4987 u90 90),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z5595 u90 90),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u94 Z3200 94),(R Z6493 u92 92),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨Z162,Z3519,Z6943,Z162⟩,⟨Z1140,Z4668,(R Z7743 u92 92),Z1140⟩,⟨Z1984,(R Z5326 u22 22),Z1984,Z1984⟩,⟨(R Z2756 u22 22),Z5689,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z319,Z3713,Z7199,Z319⟩,⟨Z1309,Z4814,Z1309,Z1309⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5429 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,(R Z5774 u112 112),Z2859,Z2859⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z3996,(R Z7428 u88 88),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1489 u30 30),(R Z4895 u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2325 109),Z5530,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3042 107),Z5862,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z959,Z4408,(R Z7565 u64 64),Z959⟩,⟨(R u43 Z1793 43),(R Z5003 u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2579 49),(R Z5611 u90 90),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3258 u111 111),Z6742,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,Z6801,(R u65 Z27 65)⟩,⟨Z997,Z4484,(R Z7639 u88 88),Z997⟩,⟨Z1869,Z5025,Z1869,Z1869⟩,⟨Z2651,(R Z5632 u90 90),Z2651,Z2651⟩⟩,⟨⟨Z187,Z3575,(R Z6991 u64 64),Z187⟩,⟨Z1173,(R Z4708 u112 112),Z7833,Z1173⟩,⟨(R Z2046 u111 111),(R Z5348 u90 90),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2782,(R Z5714 u93 93),Z2782,Z2782⟩⟩,⟨⟨(R u16 Z358 16),Z3793,(R Z7236 u88 88),(R u16 Z358 16)⟩,⟨Z1371,(R Z4838 u93 93),Z1371,Z1371⟩,⟨(R u43 Z2218 43),(R (R Z5458 u22 22) u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2921 113),Z5805,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z4071 u90 90),(R Z7451 u92 92),(R u109 (R u79 Z657 79) 109)⟩,⟨(R Z1593 u15 15),(R Z4957 u22 22),(R Z1593 u15 15),(R Z1593 u15 15)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5556,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3100 u92 92),Z6182,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,(R (R Z6847 u64 64) u92 92),(R u65 Z63 65)⟩,⟨Z1025,(R Z4540 u93 93),(R (R Z7677 u64 64) u88 88),Z1025⟩,⟨(R u45 Z1892 45),Z5041,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,(R Z5651 u90 90),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R Z7052 u64 64),(R u65 Z227 65)⟩,⟨Z1206,Z4745,Z1206,Z1206⟩,⟨Z2062,(R Z5369 u93 93),Z2062,Z2062⟩,⟨Z2816,(R Z5741 u93 93),Z2816,Z2816⟩⟩,⟨⟨(R Z401 u80 80),Z3842,Z7270,(R Z401 u80 80)⟩,⟨Z1416,(R Z4858 u93 93),Z1416,Z1416⟩,⟨(R u43 Z2246 43),(R Z5496 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2964,Z5827,Z2964,Z2964⟩⟩,⟨⟨(R u16 Z795 16),Z4116,(R (R Z7502 u88 88) u92 92),(R u16 Z795 16)⟩,⟨(R u16 Z1642 16),(R Z4974 u112 112),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2513 113),(R Z5577 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 Z3145 109),Z6422,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R Z6907 u92 92),(R u65 Z115 65)⟩,⟨(R (R Z1089 u81 81) u93 93),Z4608,Z7710,(R (R Z1089 u81 81) u93 93)⟩,⟨Z1959,(R (R Z5314 u22 22) u90 90),Z1959,Z1959⟩,⟨(R u113 Z2713 113),Z5669,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z3675,(R Z7135 u92 92),Z285⟩,⟨Z1260,Z4798,Z1260,Z1260⟩,⟨Z2091,Z5407,Z2091,Z2091⟩,⟨Z2838,Z5760,Z2838,Z2838⟩⟩,⟨⟨Z475,Z3877,(R Z7401 u92 92),Z475⟩,⟨Z1432,(R Z4878 u112 112),Z1432,Z1432⟩,⟨(R u45 Z2307 45),(R Z5514 u90 90),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2999,Z5850,Z2999,Z2999⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z4351 u22 22) u112 112),(R Z7528 u92 92),(R (R Z930 u81 81) u90 90)⟩,⟨Z1770,(R Z4991 u93 93),Z1770,Z1770⟩,⟨(R u113 Z2549 113),(R (R Z5599 u90 90) u93 93),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3205,Z6518,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z167,Z3540,Z6951,Z167⟩,⟨Z1149,(R Z4676 u112 112),(R Z7754 u92 92),Z1149⟩,⟨Z1992,Z5330,Z1992,Z1992⟩,⟨Z2763,Z5696,Z2763,Z2763⟩⟩,⟨⟨Z330,Z3724,Z7204,Z330⟩,⟨Z1316,(R Z4821 u112 112),Z1316,Z1316⟩,⟨Z2177,(R (R Z5434 u22 22) u90 90),Z2177,Z2177⟩,⟨Z2868,Z5778,Z2868,Z2868⟩⟩,⟨⟨Z565,Z4009,(R Z7432 u88 88),Z565⟩,⟨(R u94 Z1560 94),Z4901,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 Z2330 45),(R Z5534 u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3052,(R Z5866 u112 112),Z3052,Z3052⟩⟩,⟨⟨Z970,(R Z4432 u90 90),(R Z7578 u92 92),Z970⟩,⟨(R u107 Z1815 107),(R (R Z5007 u93 93) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R Z5616 u90 90),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3263 u111 111),Z6758,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3297,(R Z6781 u88 88),(R u1 Z4 1)⟩,⟨(R Z985 u81 81),(R Z4448 u90 90),(R Z7594 u92 92),(R Z985 u81 81)⟩,⟨Z1837,Z5012,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z5621 u90 90),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z176,Z3551,(R Z6971 u88 88),Z176⟩,⟨Z1154,Z4691,(R (R Z7762 u64 64) u92 92),Z1154⟩,⟨Z2017,Z5337,Z2017,Z2017⟩,⟨Z2771,(R Z5701 u112 112),Z2771,Z2771⟩⟩,⟨⟨(R u79 Z335 79),Z3756,Z7212,(R u79 Z335 79)⟩,⟨Z1327,(R (R Z4827 u90 90) u93 93),Z1327,Z1327⟩,⟨Z2202,(R (R Z5439 u22 22) u90 90),Z2202,Z2202⟩,⟨Z2877,Z5787,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z582 16),Z4024,Z7438,(R u16 Z582 16)⟩,⟨Z1572,Z4940,Z1572,Z1572⟩,⟨(R u45 Z2335 45),(R Z5541 u93 93),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3073 u64 64),Z5978,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3322,(R Z6823 u88 88),Z35⟩,⟨Z1002,(R Z4496 u112 112),(R (R Z7645 u88 88) u92 92),Z1002⟩,⟨Z1877,Z5030,Z1877,Z1877⟩,⟨Z2660,(R Z5639 u90 90),Z2660,Z2660⟩⟩,⟨⟨Z192,Z3582,Z7012,Z192⟩,⟨Z1188,Z4732,(R Z7841 u64 64),Z1188⟩,⟨Z2051,Z5353,Z2051,Z2051⟩,⟨Z2787,(R (R Z5720 u93 93) u112 112),Z2787,Z2787⟩⟩,⟨⟨Z366,Z3810,Z7246,Z366⟩,⟨Z1397,Z4845,Z1397,Z1397⟩,⟨(R u107 Z2226 107),(R (R Z5463 u22 22) u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z5810 u112 112),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),Z4083,Z7477,(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111)⟩,⟨(R u79 Z1606 79),(R Z4962 u22 22),(R u79 Z1606 79),(R u79 Z1606 79)⟩,⟨(R u49 Z2495 49),Z5566,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3105,Z6298,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3403,Z6870,(R u65 Z68 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4560,(R (R Z7684 u64 64) u88 88),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z1924 109),Z5046,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2676,(R (R Z5658 u93 93) u112 112),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R Z7081 u64 64),(R u65 Z239 65)⟩,⟨Z1211,Z4750,Z1211,Z1211⟩,⟨Z2067,Z5374,Z2067,Z2067⟩,⟨Z2822,(R (R Z5746 u93 93) u112 112),Z2822,Z2822⟩⟩,⟨⟨Z406,Z3859,Z7281,Z406⟩,⟨Z1421,(R Z4863 u112 112),Z1421,Z1421⟩,⟨(R u43 Z2252 43),(R (R Z5501 u22 22) u112 112),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2975,Z5834,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4272 u93 93),(R (R Z7511 u64 64) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4980 u90 90) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,Z5586,Z2522,Z2522⟩,⟨(R (R Z3182 u30 30) u64 64),Z6442,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,(R Z6916 u64 64),(R u65 Z130 65)⟩,⟨(R u94 Z1126 94),Z4636,Z7725,(R u94 Z1126 94)⟩,⟨Z1967,(R Z5319 u22 22),Z1967,Z1967⟩,⟨(R u113 Z2725 113),Z5678,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3684,(R Z7171 u64 64),(R Z295 u78 78)⟩,⟨Z1280,(R Z4807 u22 22),Z1280,Z1280⟩,⟨(R Z2100 u112 112),Z5415,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2844,Z5765,Z2844,Z2844⟩⟩,⟨⟨Z489,Z3882,(R Z7410 u64 64),Z489⟩,⟨Z1438,Z4886,Z1438,Z1438⟩,⟨(R u109 Z2314 109),(R Z5521 u93 93),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3019 43),(R Z5855 u112 112),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z936,(R Z4372 u90 90),(R Z7545 u64 64),Z936⟩,⟨Z1778,Z4996,Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R (R Z5604 u90 90) u93 93),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3236 u64 64),(R (R Z6565 u64 64) u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3305,Z6788,(R u1 Z18 1)⟩,⟨Z990,(R Z4456 u90 90),(R Z7622 u64 64),Z990⟩,⟨Z1856,(R Z5016 u112 112),Z1856,Z1856⟩,⟨Z2635,(R Z5625 u90 90),Z2635,Z2635⟩⟩,⟨⟨Z180,Z3563,(R Z6978 u88 88),Z180⟩,⟨Z1158,(R Z4696 u112 112),(R (R Z7768 u64 64) u92 92),Z1158⟩,⟨Z2022,(R (R Z5341 u90 90) u93 93),Z2022,Z2022⟩,⟨Z2775,Z5705,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z343 79),Z3761,Z7225,(R u79 Z343 79)⟩,⟨Z1360,(R Z4831 u90 90),Z1360,Z1360⟩,⟨Z2206,(R Z5448 u22 22),Z2206,Z2206⟩,⟨(R Z2888 u88 88),Z5792,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),(R Z4032 u112 112),Z7442,(R (R Z613 u75 75) u80 80)⟩,⟨Z1577,(R Z4947 u112 112),Z1577,Z1577⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5547,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3078 u64 64),Z6034,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,Z6833,(R u1 Z40 1)⟩,⟨Z1006,(R Z4520 u93 93),(R (R Z7649 u88 88) u92 92),Z1006⟩,⟨Z1884,Z5034,Z1884,Z1884⟩,⟨Z2664,(R (R Z5643 u90 90) u112 112),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z200 1),Z3589,(R Z7026 u64 64),(R u1 Z200 1)⟩,⟨Z1192,(R Z4738 u90 90),(R Z7847 u64 64),Z1192⟩,⟨Z2055,Z5360,Z2055,Z2055⟩,⟨Z2796,(R Z5732 u93 93),Z2796,Z2796⟩⟩,⟨⟨Z372,Z3817,(R Z7252 u92 92),Z372⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z4849 u93 93),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u107 Z2233 107),(R Z5480 u22 22),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2953,Z5817,Z2953,Z2953⟩⟩,⟨⟨(R (R u79 (R Z776 u75 75) 79) u111 111),Z4096,(R Z7485 u64 64),(R (R u79 (R Z776 u75 75) 79) u111 111)⟩,⟨Z1616,(R Z4966 u90 90),Z1616,Z1616⟩,⟨(R u49 Z2505 49),Z5570,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 Z3121 45),(R Z6346 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z87,Z3451,(R Z6882 u64 64),Z87⟩,⟨Z1062,Z4576,(R Z7690 u92 92),Z1062⟩,⟨Z1939,(R Z5050 u112 112),Z1939,Z1939⟩,⟨Z2680,(R Z5662 u93 93),Z2680,Z2680⟩⟩,⟨⟨(R u14 Z258 14),Z3641,(R Z7116 u88 88),(R u14 Z258 14)⟩,⟨(R Z1222 u22 22),(R Z4788 u93 93),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2078,Z5379,Z2078,Z2078⟩,⟨Z2830,Z5753,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z440 65),Z3863,Z7287,(R u65 Z440 65)⟩,⟨Z1425,Z4867,Z1425,Z1425⟩,⟨(R u107 Z2276 107),(R Z5507 u22 22),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2986,Z5840,Z2986,Z2986⟩⟩,⟨⟨(R Z905 u22 22),Z4304,Z7519,(R Z905 u22 22)⟩,⟨Z1731,(R Z4984 u90 90),Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R Z5592 u90 90),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u94 Z3193 94),(R Z6473 u88 88),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨Z151,Z3506,(R Z6936 u92 92),Z151⟩,⟨Z1131,Z4652,Z7730,Z1131⟩,⟨Z1979,(R Z5323 u22 22),Z1979,Z1979⟩,⟨Z2736,Z5685,Z2736,Z2736⟩⟩,⟨⟨Z300,Z3708,(R Z7192 u92 92),Z300⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z4811 u22 22),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5420 u22 22) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,(R Z5769 u112 112),Z2852,Z2852⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3886,(R Z7422 u64 64),(R (R Z508 u78 78) u90 90)⟩,⟨Z1481,Z4892,Z1481,Z1481⟩,⟨(R u109 Z2322 109),(R Z5527 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3035 107),Z5859,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z956,Z4388,(R Z7556 u64 64),Z956⟩,⟨Z1782,Z5000,Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R Z5608 u90 90),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3246,Z6694,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3314 u112 112),(R Z6796 u92 92),(R u65 Z23 65)⟩,⟨Z994,(R Z4472 u93 93),(R (R Z7633 u88 88) u92 92),Z994⟩,⟨Z1863,Z5020,Z1863,Z1863⟩,⟨Z2647,(R Z5629 u90 90),Z2647,Z2647⟩⟩,⟨⟨Z184,Z3570,Z6988,Z184⟩,⟨Z1164,(R Z4704 u112 112),(R Z7826 u64 64),Z1164⟩,⟨Z2041,(R Z5345 u90 90),Z2041,Z2041⟩,⟨Z2779,(R Z5711 u93 93),Z2779,Z2779⟩⟩,⟨⟨Z353,Z3769,(R Z7230 u88 88),Z353⟩,⟨Z1365,(R Z4835 u90 90),Z1365,Z1365⟩,⟨(R u43 Z2214 43),(R (R Z5455 u22 22) u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2892 u88 88),(R Z5802 u112 112),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z618,Z4048,(R Z7448 u92 92),Z618⟩,⟨Z1585,(R (R Z4953 u22 22) u90 90),Z1585,Z1585⟩,⟨(R (R Z2381 u78 78) u112 112),Z5553,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3090,(R Z6097 u64 64),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,(R Z6843 u92 92),(R u1 Z44 1)⟩,⟨Z1014,(R (R Z4533 u93 93) u112 112),(R Z7673 u88 88),Z1014⟩,⟨Z1888,Z5038,Z1888,Z1888⟩,⟨Z2668,(R Z5647 u90 90),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z221 65),Z3596,(R Z7033 u64 64),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),Z4742,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2059,(R Z5365 u93 93),Z2059,Z2059⟩,⟨Z2807,(R (R Z5738 u93 93) u112 112),Z2807,Z2807⟩⟩,⟨⟨Z386,Z3829,(R (R Z7256 u64 64) u92 92),Z386⟩,⟨(R Z1412 u75 75),(R Z4855 u93 93),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u43 Z2243 43),(R Z5492 u22 22),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2959,Z5824,Z2959,Z2959⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4104 u112 112),Z7498,(R u16 (R u14 Z791 14) 16)⟩,⟨Z1625,Z4970,Z1625,Z1625⟩,⟨(R u113 Z2509 113),Z5574,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3137 109),Z6406,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3456,Z6903,(R u1 Z100 1)⟩,⟨(R Z1067 u22 22),Z4588,(R Z7695 u92 92),(R Z1067 u22 22)⟩,⟨Z1953,Z5054,Z1953,Z1953⟩,⟨(R u49 Z2694 49),Z5666,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z276,Z3656,Z7126,Z276⟩,⟨(R Z1227 u22 22),(R Z4794 u112 112),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2085,(R Z5403 u112 112),Z2085,Z2085⟩,⟨Z2835,Z5757,Z2835,Z2835⟩⟩,⟨⟨(R u14 Z466 14),Z3874,(R Z7292 u64 64),(R u14 Z466 14)⟩,⟨Z1429,Z4872,Z1429,Z1429⟩,⟨(R u45 Z2299 45),(R Z5511 u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2996 u90 90),(R Z5844 u112 112),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z921,(R (R Z4320 u22 22) u90 90),(R Z7525 u92 92),Z921⟩,⟨Z1755,(R Z4988 u90 90),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z5596 u90 90),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u94 Z3202 94),(R Z6494 u92 92),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨Z164,Z3521,Z6944,Z164⟩,⟨(R u94 Z1141 94),Z4672,(R Z7745 u92 92),(R u94 Z1141 94)⟩,⟨Z1988,(R Z5327 u90 90),Z1988,Z1988⟩,⟨(R Z2757 u22 22),(R Z5693 u112 112),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z321 u15 15),Z3715,Z7200,(R Z321 u15 15)⟩,⟨Z1310,(R Z4815 u93 93),Z1310,Z1310⟩,⟨Z2155,(R Z5430 u22 22),Z2155,Z2155⟩,⟨(R Z2861 u64 64),Z5775,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4000 u90 90),(R Z7429 u88 88),(R u43 Z522 43)⟩,⟨(R Z1490 u30 30),(R Z4896 u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2326 109),Z5531,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3044 107),(R Z5863 u112 112),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z960,Z4416,(R Z7566 u64 64),Z960⟩,⟨(R u43 Z1801 43),(R Z5004 u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),(R (R Z5612 u90 90) u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3260 u111 111),Z6751,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,(R Z6805 u64 64),(R u65 Z28 65)⟩,⟨Z998,Z4488,(R Z7640 u88 88),Z998⟩,⟨Z1870,Z5026,Z1870,Z1870⟩,⟨Z2652,(R (R Z5633 u90 90) u112 112),Z2652,Z2652⟩⟩,⟨⟨Z188,Z3577,(R Z6997 u92 92),Z188⟩,⟨Z1174,Z4712,Z7834,Z1174⟩,⟨(R Z2047 u111 111),(R Z5349 u90 90),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2783,(R Z5715 u93 93),Z2783,Z2783⟩⟩,⟨⟨Z359,Z3794,(R (R Z7237 u64 64) u88 88),Z359⟩,⟨Z1381,Z4839,Z1381,Z1381⟩,⟨(R u43 Z2220 43),(R (R (R Z5459 u22 22) u93 93) u112 112),(R u43 Z2220 43),(R u43 Z2220 43)⟩,⟨(R u113 Z2924 113),Z5806,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z4072 u90 90),(R (R Z7452 u64 64) u92 92),(R u109 (R u79 Z659 79) 109)⟩,⟨(R Z1597 u15 15),(R Z4958 u22 22),(R Z1597 u15 15),(R Z1597 u15 15)⟩,⟨(R Z2456 u64 64),Z5558,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3101 u92 92),(R Z6194 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,Z6857,(R u65 Z64 65)⟩,⟨Z1031,(R Z4544 u93 93),(R Z7678 u88 88),Z1031⟩,⟨(R u45 Z1899 45),(R Z5042 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2672,(R Z5652 u90 90),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z231 65),Z3615,(R Z7070 u88 88),(R u65 Z231 65)⟩,⟨Z1207,(R Z4746 u112 112),Z1207,Z1207⟩,⟨Z2063,(R Z5370 u93 93),Z2063,Z2063⟩,⟨Z2817,(R Z5742 u93 93),Z2817,Z2817⟩⟩,⟨⟨(R Z402 u88 88),Z3848,(R Z7271 u64 64),(R Z402 u88 88)⟩,⟨Z1417,Z4859,Z1417,Z1417⟩,⟨(R u43 Z2247 43),(R Z5497 u22 22),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2965,(R Z5828 u112 112),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z796 16),Z4120,(R Z7506 u88 88),(R u16 Z796 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z4976,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R Z5578 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3153 u93 93),Z6426,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,Z6909,(R u65 Z117 65)⟩,⟨(R (R Z1090 u81 81) u93 93),Z4616,Z7716,(R (R Z1090 u81 81) u93 93)⟩,⟨Z1960,(R Z5315 u22 22),Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z5671,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z286,Z3677,(R (R Z7136 u64 64) u92 92),Z286⟩,⟨Z1261,(R (R Z4800 u22 22) u90 90),Z1261,Z1261⟩,⟨Z2094,(R Z5408 u112 112),Z2094,Z2094⟩,⟨Z2839,Z5761,Z2839,Z2839⟩⟩,⟨⟨(R u14 Z476 14),Z3878,Z7403,(R u14 Z476 14)⟩,⟨Z1433,Z4879,Z1433,Z1433⟩,⟨(R u45 Z2309 45),(R Z5515 u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3002 43),Z5851,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z4352 u22 22) u112 112),(R Z7529 u92 92),(R (R Z931 u81 81) u90 90)⟩,⟨Z1771,Z4992,Z1771,Z1771⟩,⟨(R u113 Z2550 113),(R (R Z5600 u90 90) u93 93),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3211,Z6526,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z172,Z3545,Z6955,Z172⟩,⟨Z1150,Z4680,(R Z7756 u92 92),Z1150⟩,⟨Z1993,Z5331,Z1993,Z1993⟩,⟨Z2764,Z5697,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z331 79),Z3733,(R Z7205 u92 92),(R u79 Z331 79)⟩,⟨Z1317,Z4823,Z1317,Z1317⟩,⟨Z2178,(R (R Z5435 u22 22) u90 90),Z2178,Z2178⟩,⟨Z2869,(R Z5779 u112 112),Z2869,Z2869⟩⟩,⟨⟨Z573,Z4011,(R (R Z7433 u64 64) u88 88),Z573⟩,⟨(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),Z4902,(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 Z2331 45),(R Z5535 u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3061,(R Z5867 u112 112),Z3061,Z3061⟩⟩,⟨⟨Z971,(R Z4436 u90 90),Z7585,Z971⟩,⟨(R u107 Z1818 107),(R Z5008 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R Z5617 u90 90),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3291,Z6760,Z3291,Z3291⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3299,Z6782,(R u1 Z8 1)⟩,⟨(R Z986 u81 81),(R (R Z4449 u90 90) u112 112),(R Z7595 u92 92),(R Z986 u81 81)⟩,⟨Z1849,Z5013,Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z5622 u90 90),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z177,Z3553,(R (R Z6972 u88 88) u92 92),Z177⟩,⟨Z1155,Z4692,(R Z7764 u92 92),Z1155⟩,⟨Z2018,Z5338,Z2018,Z2018⟩,⟨Z2772,Z5702,Z2772,Z2772⟩⟩,⟨⟨Z336,Z3758,(R Z7214 u64 64),Z336⟩,⟨(R Z1328 u30 30),(R Z4828 u90 90),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2203,(R (R Z5440 u22 22) u90 90),Z2203,Z2203⟩,⟨Z2878,Z5789,Z2878,Z2878⟩⟩,⟨⟨Z589,Z4028,Z7439,Z589⟩,⟨Z1573,Z4942,Z1573,Z1573⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5543,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3074 u64 64),Z6005,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3324,(R Z6824 u88 88),(R u1 Z36 1)⟩,⟨Z1003,Z4500,(R (R Z7646 u88 88) u92 92),Z1003⟩,⟨Z1879,(R Z5031 u112 112),Z1879,Z1879⟩,⟨Z2661,(R Z5640 u90 90),Z2661,Z2661⟩⟩,⟨⟨Z193,Z3583,Z7013,Z193⟩,⟨Z1189,Z4735,(R Z7842 u64 64),Z1189⟩,⟨Z2052,Z5357,Z2052,Z2052⟩,⟨Z2790,(R Z5721 u93 93),Z2790,Z2790⟩⟩,⟨⟨(R u16 Z367 16),Z3811,(R Z7247 u64 64),(R u16 Z367 16)⟩,⟨Z1399,Z4846,Z1399,Z1399⟩,⟨(R u107 Z2228 107),(R Z5474 u22 22),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,Z5814,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),Z4084,(R Z7478 u64 64),(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111)⟩,⟨Z1607,(R Z4963 u22 22),Z1607,Z1607⟩,⟨(R u49 Z2496 49),(R Z5567 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 Z3108 45),Z6306,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3405,Z6871,(R u65 Z69 65)⟩,⟨Z1042,Z4564,(R (R Z7686 u64 64) u88 88),Z1042⟩,⟨(R u109 Z1925 109),(R Z5047 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R Z5659 u93 93),Z2677,Z2677⟩⟩,⟨⟨Z244,Z3632,Z7092,Z244⟩,⟨Z1219,(R Z4784 u22 22),Z1219,Z1219⟩,⟨Z2068,Z5376,Z2068,Z2068⟩,⟨Z2823,(R Z5747 u93 93),Z2823,Z2823⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R Z7282 u64 64),(R u1 Z414 1)⟩,⟨Z1422,Z4864,Z1422,Z1422⟩,⟨(R u107 Z2270 107),(R (R Z5502 u22 22) u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2978,Z5835,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4276,(R Z7512 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4981 u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z5587 u90 90) u93 93),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z6445 u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3500,Z6932,(R Z139 u75 75)⟩,⟨Z1127,Z4640,(R Z7726 u64 64),Z1127⟩,⟨Z1969,(R Z5320 u22 22),Z1969,Z1969⟩,⟨(R u113 Z2726 113),Z5681,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3686,Z7188,(R Z297 u78 78)⟩,⟨Z1296,(R (R Z4808 u22 22) u112 112),Z1296,Z1296⟩,⟨(R Z2101 u112 112),Z5416,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2846,Z5766,Z2846,Z2846⟩⟩,⟨⟨Z500,Z3883,Z7412,Z500⟩,⟨Z1439,(R Z4889 u112 112),Z1439,Z1439⟩,⟨(R u109 Z2315 109),Z5523,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3028 107),(R Z5856 u112 112),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z941,Z4376,(R Z7551 u64 64),Z941⟩,⟨Z1779,(R Z4997 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2555 113),(R (R Z5605 u90 90) u93 93),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3237,(R (R Z6566 u64 64) u92 92),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3308,Z6791,(R u65 Z19 65)⟩,⟨Z991,(R Z4460 u90 90),Z7624,Z991⟩,⟨Z1858,Z5017,Z1858,Z1858⟩,⟨Z2636,(R Z5626 u90 90),Z2636,Z2636⟩⟩,⟨⟨Z181,Z3564,(R Z6979 u88 88),Z181⟩,⟨Z1160,(R Z4697 u112 112),Z7805,Z1160⟩,⟨Z2028,(R Z5342 u90 90),Z2028,Z2028⟩,⟨Z2776,(R Z5708 u93 93),Z2776,Z2776⟩⟩,⟨⟨(R u79 Z344 79),Z3762,(R Z7226 u64 64),(R u79 Z344 79)⟩,⟨Z1361,(R Z4832 u90 90),Z1361,Z1361⟩,⟨(R u43 Z2210 43),(R (R Z5449 u22 22) u112 112),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2889 u88 88),Z5796,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z4036,(R Z7443 u64 64),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨Z1579,Z4949,Z1579,Z1579⟩,⟨(R u109 Z2360 109),Z5548,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3080,Z6050,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,Z6837,(R u1 Z41 1)⟩,⟨Z1007,(R Z4524 u93 93),(R (R Z7650 u88 88) u92 92),Z1007⟩,⟨Z1885,Z5035,Z1885,Z1885⟩,⟨Z2665,(R (R Z5644 u90 90) u112 112),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z201 1),Z3591,(R Z7030 u64 64),(R u1 Z201 1)⟩,⟨Z1193,Z4739,(R Z7848 u64 64),Z1193⟩,⟨Z2056,Z5361,Z2056,Z2056⟩,⟨Z2797,(R (R Z5733 u93 93) u112 112),Z2797,Z2797⟩⟩,⟨⟨(R u16 Z373 16),Z3818,(R Z7253 u92 92),(R u16 Z373 16)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z4851 u93 93),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u107 Z2238 107),(R Z5484 u22 22),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2956,(R Z5818 u112 112),Z2956,Z2956⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4100,(R Z7487 u64 64),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u79 Z1617 79),Z4967,(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2506 113),Z5571,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3124 45),Z6350,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨Z88,Z3452,(R Z6883 u64 64),Z88⟩,⟨(R Z1063 u22 22),Z4577,(R Z7691 u92 92),(R Z1063 u22 22)⟩,⟨Z1943,Z5051,Z1943,Z1943⟩,⟨Z2681,Z5663,Z2681,Z2681⟩⟩,⟨⟨(R u14 Z262 14),Z3652,(R (R Z7117 u64 64) u88 88),(R u14 Z262 14)⟩,⟨(R Z1223 u22 22),Z4789,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2079,(R Z5385 u112 112),Z2079,Z2079⟩,⟨Z2831,Z5754,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z449 65),Z3866,Z7288,(R u65 Z449 65)⟩,⟨Z1426,Z4868,Z1426,Z1426⟩,⟨(R u107 Z2277 107),(R Z5508 u22 22),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2989,Z5841,Z2989,Z2989⟩⟩,⟨⟨(R Z906 u22 22),Z4308,Z7520,(R Z906 u22 22)⟩,⟨Z1742,(R Z4985 u90 90),Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R (R Z5593 u90 90) u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u94 Z3197 94),(R Z6485 u88 88),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨Z160,Z3512,Z6938,Z160⟩,⟨(R u94 Z1138 94),(R Z4656 u112 112),(R Z7731 u64 64),(R u94 Z1138 94)⟩,⟨Z1981,(R Z5324 u22 22),Z1981,Z1981⟩,⟨Z2745,Z5687,Z2745,Z2745⟩⟩,⟨⟨Z307,Z3710,Z7194,Z307⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),(R Z4812 u22 22),(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5422 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,Z5770,Z2853,Z2853⟩⟩,⟨⟨(R Z509 u90 90),(R Z3954 u112 112),(R Z7423 u88 88),(R Z509 u90 90)⟩,⟨(R Z1487 u30 30),Z4893,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2323 109),Z5528,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3037 107),Z5860,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z957,Z4396,(R Z7560 u64 64),Z957⟩,⟨Z1784,Z5001,Z1784,Z1784⟩,⟨Z2575,(R Z5609 u90 90),Z2575,Z2575⟩,⟨Z3252,(R Z6709 u64 64),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3315 u112 112),Z6798,(R u65 Z24 65)⟩,⟨Z995,Z4476,(R Z7637 u88 88),Z995⟩,⟨Z1864,Z5023,Z1864,Z1864⟩,⟨Z2648,(R Z5630 u90 90),Z2648,Z2648⟩⟩,⟨⟨Z185,Z3572,Z6989,Z185⟩,⟨Z1166,(R Z4705 u112 112),(R Z7829 u64 64),Z1166⟩,⟨(R Z2043 u111 111),(R Z5346 u90 90),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2780,(R (R Z5712 u93 93) u112 112),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z355 16),Z3773,(R Z7234 u88 88),(R u16 Z355 16)⟩,⟨Z1368,(R Z4836 u90 90),Z1368,Z1368⟩,⟨(R u43 Z2216 43),(R (R Z5456 u22 22) u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2893,Z5803,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z4064 u22 22),(R Z7449 u92 92),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1587,(R Z4954 u22 22),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5554 u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3095,(R Z6099 u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,(R Z6844 u92 92),(R u1 Z45 1)⟩,⟨Z1018,(R (R Z4535 u93 93) u112 112),(R Z7674 u88 88),Z1018⟩,⟨Z1889,Z5039,Z1889,Z1889⟩,⟨Z2669,(R Z5648 u90 90),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z225 65),Z3606,(R Z7036 u64 64),(R u65 Z225 65)⟩,⟨(R Z1197 u88 88),Z4743,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2060,(R Z5367 u93 93),Z2060,Z2060⟩,⟨Z2809,(R Z5739 u93 93),Z2809,Z2809⟩⟩,⟨⟨Z392,Z3830,Z7268,Z392⟩,⟨Z1414,(R Z4856 u93 93),Z1414,Z1414⟩,⟨(R u43 Z2244 43),(R Z5493 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2961,Z5825,Z2961,Z2961⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4108,(R Z7500 u64 64),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1630,Z4972,Z1630,Z1630⟩,⟨(R u113 Z2511 113),Z5575,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3139 109),(R Z6410 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3458,(R Z6905 u88 88),(R u1 Z102 1)⟩,⟨Z1071,Z4600,(R (R Z7696 u64 64) u92 92),Z1071⟩,⟨Z1955,Z5055,Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R Z5667 u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,Z3658,(R Z7127 u64 64),Z277⟩,⟨Z1254,Z4796,Z1254,Z1254⟩,⟨Z2087,Z5405,Z2087,Z2087⟩,⟨Z2836,Z5758,Z2836,Z2836⟩⟩,⟨⟨(R u14 Z471 14),Z3875,(R Z7399 u88 88),(R u14 Z471 14)⟩,⟨Z1430,Z4873,Z1430,Z1430⟩,⟨(R u45 Z2300 45),(R Z5512 u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2997 u90 90),(R Z5845 u112 112),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z922,(R (R Z4328 u22 22) u93 93),(R Z7526 u92 92),Z922⟩,⟨Z1756,(R Z4989 u90 90),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z5597 u90 90),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u94 Z3203 94),Z6506,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨Z165,Z3524,(R Z6947 u88 88),Z165⟩,⟨(R Z1144 u88 88),(R Z4673 u112 112),(R Z7752 u92 92),(R Z1144 u88 88)⟩,⟨Z1990,Z5328,Z1990,Z1990⟩,⟨(R Z2759 u22 22),Z5694,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3716,(R Z7201 u64 64),(R u79 Z328 79)⟩,⟨Z1311,Z4816,Z1311,Z1311⟩,⟨Z2175,(R (R Z5431 u22 22) u90 90),Z2175,Z2175⟩,⟨(R Z2865 u64 64),Z5776,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z528 43),Z4004,(R Z7430 u88 88),(R u43 Z528 43)⟩,⟨(R Z1491 u30 30),(R Z4897 u112 112),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2327 109),(R Z5532 u93 93),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3045 107),(R Z5864 u112 112),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z967,Z4420,(R (R Z7568 u88 88) u92 92),Z967⟩,⟨(R u43 Z1802 43),(R Z5005 u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2600,(R Z5613 u90 90),Z2600,Z2600⟩,⟨(R Z3261 u111 111),Z6753,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3319,(R Z6808 u92 92),(R u65 Z30 65)⟩,⟨Z999,Z4492,(R Z7641 u88 88),Z999⟩,⟨Z1873,Z5027,Z1873,Z1873⟩,⟨Z2653,(R Z5635 u90 90),Z2653,Z2653⟩⟩,⟨⟨Z189,Z3578,(R Z6998 u92 92),Z189⟩,⟨Z1185,Z4716,(R Z7836 u64 64),Z1185⟩,⟨(R Z2048 u111 111),(R Z5350 u90 90),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2784,(R Z5716 u93 93),Z2784,Z2784⟩⟩,⟨⟨(R u16 Z361 16),Z3795,(R Z7238 u92 92),(R u16 Z361 16)⟩,⟨Z1382,Z4841,Z1382,Z1382⟩,⟨(R u43 Z2222 43),(R (R Z5460 u22 22) u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),(R Z5807 u112 112),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4076,Z7465,(R u16 (R u14 Z682 14) 16)⟩,⟨Z1603,(R Z4959 u22 22),Z1603,Z1603⟩,⟨(R u49 Z2490 49),Z5559,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3102 u92 92),Z6206,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,Z6863,(R u65 Z65 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4548 u93 93),(R Z7679 u88 88),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u45 Z1904 45),Z5043,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2673,(R Z5653 u93 93),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z232 65),Z3616,Z7071,(R u65 Z232 65)⟩,⟨Z1208,Z4747,Z1208,Z1208⟩,⟨Z2064,(R Z5371 u93 93),Z2064,Z2064⟩,⟨Z2818,(R (R Z5743 u93 93) u112 112),Z2818,Z2818⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3849,Z7272,(R (R Z403 u80 80) u88 88)⟩,⟨Z1418,Z4860,Z1418,Z1418⟩,⟨(R u43 Z2248 43),(R Z5498 u22 22),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2966,(R Z5829 u112 112),Z2966,Z2966⟩⟩,⟨⟨(R u16 Z797 16),(R Z4256 u22 22),(R Z7507 u88 88),(R u16 Z797 16)⟩,⟨(R u94 Z1655 94),Z4977,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u113 Z2516 113),(R Z5579 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3158,Z6430,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,Z6913,(R u65 Z118 65)⟩,⟨(R Z1091 u81 81),Z4620,(R Z7717 u64 64),(R Z1091 u81 81)⟩,⟨Z1962,(R (R Z5316 u22 22) u93 93),Z1962,Z1962⟩,⟨(R u113 Z2718 113),Z5674,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z289,Z3680,(R Z7157 u64 64),Z289⟩,⟨Z1266,(R Z4801 u22 22),Z1266,Z1266⟩,⟨(R Z2096 u112 112),(R Z5409 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2840,Z5762,Z2840,Z2840⟩⟩,⟨⟨(R u14 Z477 14),Z3879,Z7405,(R u14 Z477 14)⟩,⟨Z1434,Z4882,Z1434,Z1434⟩,⟨(R u45 Z2310 45),(R (R Z5516 u90 90) u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3005 43),Z5852,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z932 u81 81),(R Z4360 u22 22),(R (R Z7530 u64 64) u92 92),(R Z932 u81 81)⟩,⟨Z1772,Z4993,Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R (R Z5601 u90 90) u93 93),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3232 u64 64),(R Z6530 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z173,Z3546,Z6956,Z173⟩,⟨Z1151,Z4684,(R Z7757 u92 92),Z1151⟩,⟨Z1994,Z5332,Z1994,Z1994⟩,⟨Z2768,(R Z5698 u112 112),Z2768,Z2768⟩⟩,⟨⟨Z332,Z3735,Z7207,Z332⟩,⟨Z1321,Z4824,Z1321,Z1321⟩,⟨Z2197,(R (R Z5436 u22 22) u90 90),Z2197,Z2197⟩,⟨Z2871,(R Z5780 u112 112),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z576 16),Z4012,(R Z7434 u92 92),(R u16 Z576 16)⟩,⟨(R u94 (R (R Z1567 u90 90) u93 93) 94),Z4903,(R u94 (R (R Z1567 u90 90) u93 93) 94),(R u94 (R (R Z1567 u90 90) u93 93) 94)⟩,⟨(R u45 Z2332 45),(R Z5536 u93 93),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3067,(R Z5868 u112 112),Z3067,Z3067⟩⟩,⟨⟨Z979,(R Z4444 u90 90),Z7586,Z979⟩,⟨(R u107 Z1819 107),(R Z5009 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R Z5618 u90 90),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3292,Z6762,Z3292,Z3292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3301,(R Z6783 u92 92),(R u1 Z9 1)⟩,⟨(R Z988 u81 81),(R (R Z4451 u90 90) u112 112),(R (R Z7596 u64 64) u92 92),(R Z988 u81 81)⟩,⟨Z1850,Z5014,Z1850,Z1850⟩,⟨Z2628,(R Z5623 u90 90),Z2628,Z2628⟩⟩,⟨⟨Z178,Z3555,(R Z6974 u88 88),Z178⟩,⟨Z1156,(R Z4693 u112 112),(R (R Z7765 u64 64) u92 92),Z1156⟩,⟨Z2020,Z5339,Z2020,Z2020⟩,⟨Z2773,Z5703,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z340 79),Z3759,Z7216,(R u79 Z340 79)⟩,⟨(R Z1330 u30 30),(R Z4829 u90 90),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2204,(R (R Z5441 u22 22) u90 90),Z2204,Z2204⟩,⟨Z2880,Z5790,Z2880,Z2880⟩⟩,⟨⟨Z606,(R Z4029 u112 112),Z7440,Z606⟩,⟨Z1574,Z4944,Z1574,Z1574⟩,⟨(R u45 Z2337 45),Z5545,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3075 u64 64),Z6006,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,(R (R Z6828 u64 64) u88 88),(R u1 Z38 1)⟩,⟨Z1004,Z4512,(R (R Z7647 u88 88) u92 92),Z1004⟩,⟨Z1880,Z5032,Z1880,Z1880⟩,⟨Z2662,(R Z5641 u90 90),Z2662,Z2662⟩⟩,⟨⟨Z194,Z3585,(R Z7021 u64 64),Z194⟩,⟨Z1190,(R Z4736 u22 22),Z7843,Z1190⟩,⟨Z2053,(R Z5358 u112 112),Z2053,Z2053⟩,⟨Z2793,(R Z5726 u93 93),Z2793,Z2793⟩⟩,⟨⟨Z369,Z3813,(R Z7250 u92 92),Z369⟩,⟨Z1401,Z4847,Z1401,Z1401⟩,⟨(R u107 Z2229 107),(R (R Z5476 u22 22) u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2947,Z5815,Z2947,Z2947⟩⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z4088,(R Z7482 u64 64),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨(R u79 Z1608 79),(R Z4964 u22 22),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u49 Z2497 49),Z5568,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u45 Z3115 45),(R Z6310 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,Z6872,(R u65 Z70 65)⟩,⟨Z1056,Z4568,(R (R Z7687 u64 64) u88 88),Z1056⟩,⟨(R u109 Z1930 109),(R Z5048 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2678,(R Z5660 u93 93),Z2678,Z2678⟩⟩,⟨⟨Z247,Z3635,(R Z7094 u64 64),Z247⟩,⟨Z1220,(R Z4786 u90 90),Z1220,Z1220⟩,⟨Z2069,(R Z5377 u112 112),Z2069,Z2069⟩,⟨Z2827,(R Z5750 u93 93),Z2827,Z2827⟩⟩,⟨⟨Z429,Z3861,Z7285,Z429⟩,⟨Z1423,Z4865,Z1423,Z1423⟩,⟨(R u107 Z2271 107),(R Z5505 u22 22),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2983,(R Z5838 u112 112),Z2983,Z2983⟩⟩,⟨⟨Z883,(R Z4296 u112 112),Z7514,Z883⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4982 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5588 u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3188 94),(R Z6446 u64 64),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨Z141,Z3501,(R Z6934 u88 88),Z141⟩,⟨(R u94 Z1129 94),Z4644,Z7728,(R u94 Z1129 94)⟩,⟨Z1973,(R Z5321 u22 22),Z1973,Z1973⟩,⟨Z2731,(R Z5682 u112 112),Z2731,Z2731⟩⟩,⟨⟨(R Z298 u78 78),Z3688,(R Z7190 u88 88),(R Z298 u78 78)⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R Z4809 u22 22),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5417,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z5767,Z2847,Z2847⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3884,(R Z7413 u92 92),(R (R Z506 u78 78) u90 90)⟩,⟨Z1477,Z4890,Z1477,Z1477⟩,⟨(R u109 Z2316 109),Z5525,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3031 107),Z5857,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z953,(R Z4380 u93 93),Z7552,Z953⟩,⟨Z1780,Z4998,Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R (R Z5606 u90 90) u93 93),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3242,Z6646,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3311 u112 112),(R Z6792 u64 64),(R u65 Z20 65)⟩,⟨Z992,(R Z4464 u90 90),(R Z7626 u64 64),Z992⟩,⟨Z1859,Z5018,Z1859,Z1859⟩,⟨Z2645,(R (R Z5627 u90 90) u112 112),Z2645,Z2645⟩⟩,⟨⟨Z182,Z3566,(R (R Z6981 u64 64) u88 88),Z182⟩,⟨Z1161,(R Z4699 u112 112),(R Z7816 u64 64),Z1161⟩,⟨Z2032,(R Z5343 u90 90),Z2032,Z2032⟩,⟨Z2777,(R Z5709 u93 93),Z2777,Z2777⟩⟩,⟨⟨(R u79 Z346 79),Z3763,(R Z7227 u88 88),(R u79 Z346 79)⟩,⟨Z1362,(R (R Z4833 u90 90) u112 112),Z1362,Z1362⟩,⟨(R u43 Z2212 43),(R Z5452 u22 22),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2890 u88 88),(R Z5797 u112 112),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4040,(R Z7446 u92 92),(R (R Z615 u75 75) u92 92)⟩,⟨Z1581,Z4951,Z1581,Z1581⟩,⟨(R u109 Z2361 109),Z5551,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3083,Z6058,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3340,(R Z6838 u64 64),(R u1 Z42 1)⟩,⟨Z1008,(R Z4528 u93 93),(R (R (R Z7651 u64 64) u88 88) u92 92),Z1008⟩,⟨Z1886,Z5036,Z1886,Z1886⟩,⟨Z2666,(R (R Z5645 u90 90) u112 112),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z206 1),Z3593,Z7031,(R u1 Z206 1)⟩,⟨Z1194,(R Z4740 u93 93),(R Z7850 u64 64),Z1194⟩,⟨Z2057,Z5362,Z2057,Z2057⟩,⟨Z2804,(R Z5734 u93 93),Z2804,Z2804⟩⟩,⟨⟨Z380,Z3823,(R Z7254 u92 92),Z380⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z4853 u93 93),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),(R Z5485 u22 22),(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,⟨Z2957,Z5819,Z2957,Z2957⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4101 u112 112),(R Z7488 u64 64),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u79 Z1618 79),(R Z4968 u93 93),(R u79 Z1618 79),(R u79 Z1618 79)⟩,⟨(R u113 Z2507 113),(R Z5572 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 Z3125 45),(R Z6398 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,(R Z6889 u88 88),(R u1 Z89 1)⟩,⟨(R Z1064 u22 22),Z4580,(R Z7692 u92 92),(R Z1064 u22 22)⟩,⟨Z1947,Z5052,Z1947,Z1947⟩,⟨(R u49 Z2682 49),Z5664,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3653,(R Z7118 u92 92),(R u14 Z265 14)⟩,⟨(R Z1224 u22 22),Z4790,(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2081,Z5391,Z2081,Z2081⟩,⟨Z2833,Z5755,Z2833,Z2833⟩⟩,⟨⟨(R Z455 u75 75),Z3868,(R Z7289 u64 64),(R Z455 u75 75)⟩,⟨Z1427,Z4870,Z1427,Z1427⟩,⟨(R u107 Z2278 107),(R Z5509 u90 90),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z2994 u90 90),Z5842,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z907,Z4312,(R Z7521 u64 64),Z907⟩,⟨Z1745,(R (R Z4986 u90 90) u112 112),Z1745,Z1745⟩,⟨(R u49 Z2528 49),(R Z5594 u90 90),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u94 Z3199 94),(R Z6487 u88 88),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨Z161,Z3517,Z6942,Z161⟩,⟨(R u94 Z1139 94),Z4664,(R Z7732 u64 64),(R u94 Z1139 94)⟩,⟨Z1982,(R Z5325 u22 22),Z1982,Z1982⟩,⟨Z2748,(R Z5688 u112 112),Z2748,Z2748⟩⟩,⟨⟨Z310,Z3712,Z7198,Z310⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z4813 u90 90),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5426 u22 22) u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,Z5771,Z2856,Z2856⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3976,(R (R Z7424 u88 88) u92 92),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1488 u30 30),(R Z4894 u112 112),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2324 109),Z5529,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3041 107),Z5861,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z958,(R Z4404 u112 112),(R Z7563 u64 64),Z958⟩,⟨(R u43 Z1789 43),(R Z5002 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R Z5610 u90 90),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3255,Z6725,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3316 u112 112),Z6800,(R u65 Z25 65)⟩,⟨Z996,Z4480,(R Z7638 u88 88),Z996⟩,⟨Z1866,(R Z5024 u112 112),Z1866,Z1866⟩,⟨Z2650,(R Z5631 u90 90),Z2650,Z2650⟩⟩,⟨⟨Z186,Z3574,Z6990,Z186⟩,⟨Z1167,(R Z4707 u112 112),(R Z7831 u64 64),Z1167⟩,⟨(R Z2044 u111 111),(R (R Z5347 u90 90) u112 112),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2781,(R Z5713 u93 93),Z2781,Z2781⟩⟩,⟨⟨Z356,Z3789,(R Z7235 u88 88),Z356⟩,⟨Z1369,(R Z4837 u90 90),Z1369,Z1369⟩,⟨(R u43 Z2217 43),(R (R Z5457 u22 22) u93 93),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u49 Z2902 49),Z5804,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z638 45),Z4068,(R Z7450 u92 92),(R u45 Z638 45)⟩,⟨Z1590,(R (R Z4955 u22 22) u93 93),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5555,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3099,Z6118,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R Z6846 u92 92),(R u65 Z62 65)⟩,⟨Z1019,(R (R Z4536 u93 93) u112 112),(R Z7675 u88 88),Z1019⟩,⟨Z1890,Z5040,Z1890,Z1890⟩,⟨Z2670,(R Z5650 u90 90),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z226 65),Z3613,Z7039,(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),Z4744,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2061,(R (R Z5368 u93 93) u112 112),Z2061,Z2061⟩,⟨Z2815,(R Z5740 u93 93),Z2815,Z2815⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3831,Z7269,(R (R Z400 u80 80) u88 88)⟩,⟨Z1415,(R Z4857 u93 93),Z1415,Z1415⟩,⟨(R u43 Z2245 43),(R (R Z5494 u22 22) u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2962,Z5826,Z2962,Z2962⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4112,(R Z7501 u88 88),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u16 Z1631 16),Z4973,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2512 113),Z5576,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3143 109),Z6418,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z113,Z3488,Z6906,Z113⟩,⟨Z1072,(R Z4604 u112 112),Z7709,Z1072⟩,⟨Z1956,Z5056,Z1956,Z1956⟩,⟨(R u113 Z2712 113),Z5668,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z283,Z3672,(R Z7134 u92 92),Z283⟩,⟨Z1255,Z4797,Z1255,Z1255⟩,⟨Z2088,Z5406,Z2088,Z2088⟩,⟨Z2837,Z5759,Z2837,Z2837⟩⟩,⟨⟨(R u14 Z472 14),Z3876,Z7400,(R u14 Z472 14)⟩,⟨Z1431,Z4876,Z1431,Z1431⟩,⟨(R u45 Z2301 45),(R Z5513 u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2998 u90 90),(R Z5846 u112 112),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z928,(R (R Z4349 u22 22) u112 112),(R Z7527 u92 92),Z928⟩,⟨Z1768,(R Z4990 u90 90),Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R (R Z5598 u90 90) u93 93),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u94 Z3204 94),Z6511,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨Z166,Z3525,(R Z6949 u92 92),Z166⟩,⟨Z1148,(R Z4675 u112 112),(R (R Z7753 u64 64) u92 92),Z1148⟩,⟨Z1991,(R Z5329 u93 93),Z1991,Z1991⟩,⟨Z2762,Z5695,Z2762,Z2762⟩⟩,⟨⟨Z329,Z3719,(R Z7203 u88 88),Z329⟩,⟨Z1315,Z4820,Z1315,Z1315⟩,⟨Z2176,(R (R Z5433 u22 22) u90 90),Z2176,Z2176⟩,⟨(R Z2866 u64 64),Z5777,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4008 u93 93),(R Z7431 u88 88),(R u43 Z532 43)⟩,⟨Z1492,Z4898,Z1492,Z1492⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z5533 u93 93),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3047,(R Z5865 u112 112),Z3047,Z3047⟩⟩,⟨⟨Z968,(R (R Z4428 u90 90) u93 93),(R (R Z7577 u64 64) u88 88),Z968⟩,⟨(R u43 Z1804 43),(R Z5006 u93 93),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2602 113),(R Z5614 u90 90),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3262 u111 111),(R Z6754 u92 92),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3320,Z6812,(R u65 Z32 65)⟩,⟨Z1000,(R Z4493 u112 112),(R (R Z7642 u64 64) u88 88),Z1000⟩,⟨Z1875,Z5028,Z1875,Z1875⟩,⟨Z2654,(R Z5636 u90 90),Z2654,Z2654⟩⟩,⟨⟨Z190,Z3579,(R Z6999 u92 92),Z190⟩,⟨Z1186,Z4720,Z7837,Z1186⟩,⟨Z2049,(R Z5351 u90 90),Z2049,Z2049⟩,⟨Z2785,(R Z5718 u93 93),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z364 16),Z3797,Z7241,(R u16 Z364 16)⟩,⟨Z1383,Z4843,Z1383,Z1383⟩,⟨(R u43 Z2224 43),(R (R Z5461 u22 22) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R Z5808 u112 112),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R Z4080 u93 93),Z7472,(R (R u14 Z696 14) u30 30)⟩,⟨(R u79 Z1604 79),(R Z4960 u22 22),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2491 49),Z5560,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3103 u92 92),Z6218,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,(R Z6868 u64 64),(R u65 Z66 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4552 u93 93),(R (R Z7681 u64 64) u88 88),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u45 Z1905 45),Z5044,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2674,(R Z5656 u93 93),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z233 65),Z3617,(R Z7072 u92 92),(R u65 Z233 65)⟩,⟨Z1209,Z4748,Z1209,Z1209⟩,⟨Z2065,(R Z5372 u93 93),Z2065,Z2065⟩,⟨Z2820,(R (R Z5744 u93 93) u112 112),Z2820,Z2820⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3854,Z7276,(R (R Z404 u80 80) u88 88)⟩,⟨Z1419,Z4861,Z1419,Z1419⟩,⟨(R u43 Z2249 43),(R (R Z5499 u22 22) u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2970,(R Z5830 u112 112),Z2970,Z2970⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4264 u90 90),(R Z7508 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z4978,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2518 113),(R Z5580 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3179 u64 64),Z6434,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z6914,(R u65 Z126 65)⟩,⟨(R (R Z1093 u81 81) u93 93),Z4628,Z7721,(R (R Z1093 u81 81) u93 93)⟩,⟨Z1964,(R Z5317 u22 22),Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R Z5675 u112 112),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z3682,(R Z7162 u64 64),Z292⟩,⟨Z1267,(R (R Z4802 u22 22) u93 93),Z1267,Z1267⟩,⟨(R Z2097 u112 112),(R Z5410 u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2841,(R Z5763 u112 112),Z2841,Z2841⟩⟩,⟨⟨(R u14 Z478 14),Z3880,Z7406,(R u14 Z478 14)⟩,⟨Z1435,(R Z4884 u112 112),Z1435,Z1435⟩,⟨(R u45 Z2311 45),(R Z5518 u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3009 43),(R Z5853 u112 112),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z4364 u22 22),Z7543,(R (R Z933 u81 81) u90 90)⟩,⟨Z1774,Z4994,Z1774,Z1774⟩,⟨(R u113 Z2552 113),(R (R Z5602 u90 90) u93 93),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3234 u64 64),(R Z6542 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z174,Z3547,(R Z6958 u64 64),Z174⟩,⟨Z1152,Z4688,(R (R Z7758 u64 64) u92 92),Z1152⟩,⟨Z1995,Z5333,Z1995,Z1995⟩,⟨Z2769,(R Z5699 u112 112),Z2769,Z2769⟩⟩,⟨⟨Z333,Z3737,Z7210,Z333⟩,⟨Z1322,Z4825,Z1322,Z1322⟩,⟨Z2200,(R (R Z5437 u22 22) u90 90),Z2200,Z2200⟩,⟨Z2872,(R Z5782 u112 112),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z577 16),Z4016,Z7436,(R u16 Z577 16)⟩,⟨(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R Z4937 u22 22),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5537 u93 93) u112 112),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3068,Z5869,Z3068,Z3068⟩⟩,⟨⟨(R Z983 u81 81),(R Z4445 u90 90),(R Z7587 u64 64),(R Z983 u81 81)⟩,⟨(R u107 Z1828 107),(R Z5010 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R Z5619 u90 90),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3294,(R Z6763 u64 64),Z3294,Z3294⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34507 ok34507)
