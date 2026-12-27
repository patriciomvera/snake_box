import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31969 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227955) (lf 96768432144426) (lf 155655)) (node (lf 57728186064937) (lf 92369177608216) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893197963) (lf 9298023804341949300790) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052578913616040) (lf 792721504743063564) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 110512261243017) (lf 3211625) (lf 129754989428792) (lf 110512261243017)) (node (lf 532529) (lf 1134990677303197720) (lf 532529) (lf 532529)) (node (lf 1745107) (lf 1116998268757835840) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 81373390077966) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944596496389) (lf 1597468) (lf 15944596496389) (lf 15944596496389)) (node (lf 34638307680279) (lf 1135039055815114780) (lf 34638307680279) (lf 34638307680279)) (node (lf 1007643) (lf 116008006647822) (lf 1007643) (lf 1007643)) (node (lf 9298276040563618513076) (lf 1098981673104474132) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12819112087) (lf 16107462768) (lf 12819112087) (lf 12819112087)) (node (lf 106115624206496) (lf 136347495530540) (lf 106115624206496) (lf 106115624206496)) (node (lf 8929278100447367282850) (lf 1099008065611399276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9335178535360133824700) (lf 15839002732) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 104465013653546) (lf 7158066364012550996100)) (node (lf 1044931881915957384) (lf 1116976278525018136) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100949364644899552838074382) (lf 136352327729216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792478797) (lf 846766899294666764) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476885643) (lf 3277173) (lf 15570796648) (lf 11476885643)) (node (lf 131954281685160) (lf 98959536521244) (lf 131954281685160) (lf 131954281685160)) (node (lf 974937) (lf 9372081002112122585152) (lf 974937) (lf 974937)) (node (lf 132507057856721) (lf 1071960074937548814) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 954862087049461892) (lf 98959536521251) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136309) (lf 131952670539816) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321693) (lf 116012436684880) (lf 6510321693) (lf 6510321693)) (node (lf 16712130791) (lf 1098968479770247204) (lf 16712130791) (lf 16712130791))) (node (node (lf 417827) (lf 105558217089088) (lf 417827) (lf 417827)) (node (lf 1026937276696404162) (lf 9297978767246163886132) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676933) (lf 792721504474628104) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 846773497975144484) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3440973) (lf 1062952877964492848) (lf 11074117765)) (node (lf 26941055082509) (lf 7379517368183718068248) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 17046683724) (lf 53331750412365) (lf 53331750412365)) (node (lf 138554371817700) (lf 792710503989641228) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1171471) (lf 3473789) (lf 8781713156148537688168) (lf 1171471)) (node (lf 31339638579237) (lf 864791188308672540) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023575) (lf 1080977167783411788) (lf 2023575) (lf 2023575)) (node (lf 68727597867123) (lf 6493992585651732906004) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 31337759285257) (lf 13087703092) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 9150539916047970631720) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401457348696) (lf 14161330214) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905641238745) (lf 1044928582776586282) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1026913085091496068) (lf 1117002671837872200) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1646665) (lf 9150449850652492824628) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 8560036922513145774088) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 11006312484) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 129754184122416) (lf 13356032135)) (node (lf 7449485327) (lf 139648178307096) (lf 7449485327) (lf 7449485327)) (node (lf 6510223433) (lf 136355548954736) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735759) (lf 9395699724) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1225023080049508360) (lf 13087473688) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 134702322573461) (lf 900825483422728220) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564368537) (lf 950340894362599432) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028083) (lf 8707655917696434176020) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 972861642219094152) (lf 12885426211) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325175) (lf 13422362668) (lf 17114325175) (lf 17114325175)) (node (lf 942147) (lf 1728700) (lf 942147) (lf 942147)) (node (lf 2072701) (lf 12617777208) (lf 2072701) (lf 2072701))) (node (node (lf 31338833174565) (lf 1144052852273938467) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 105565330604086) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 5460875833932270125068) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391773) (lf 7010555472807673069606) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 9002812842170206535722) (lf 1204357)) (node (lf 92919941079177) (lf 7822176175558769311768) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 1144014369366573110) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960523) (lf 855771899526365196) (lf 7449960523) (lf 7449960523))) (node (node (lf 7379454317793297612932) (lf 3195245) (lf 12751192120) (lf 7379454317793297612932)) (node (lf 3288703017) (lf 9371873814539030609944) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 8855365002464456196160) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 792721504877281294) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46731190509573) (lf 13086851100) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841255) (lf 8264952085320225423400) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056413) (lf 14161133582) (lf 2056413) (lf 2056413)) (node (lf 9298276040562678857908) (lf 114359142055956) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 104464343318678) (lf 16644595832) (lf 104464343318678) (lf 104464343318678)) (node (lf 581699) (lf 1080977167783411756) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 720652915320127496) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902398014) (lf 747687701855387684) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 801737494453698608) (lf 4630585349)) (node (lf 10994736873683535806474) (lf 98966247473176) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405666967695) (lf 116561655005256) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 90169349013516) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1946263557) (lf 3408249) (lf 16376103028) (lf 1946263557)) (node (lf 11289650596080848748562) (lf 5100634140) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 581655) (lf 1117002666804346952) (lf 581655) (lf 581655)) (node (lf 1085498367919587536) (lf 747685509006147604) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1677910023) (lf 1597484) (lf 1677910023) (lf 1677910023)) (node (lf 31339772715033) (lf 7379562412976084877352) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369933) (lf 950363985986175012) (lf 8389369933) (lf 8389369933)) (node (lf 17114783975) (lf 801732003874881574) (lf 17114783975) (lf 17114783975))) (node (node (lf 1466531) (lf 1008913531800387648) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 12080218164) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 1062937482117349384) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 9002803831672416895012) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 8707718983484380266544) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 9150404799263056248856) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 62127843434569) (lf 136353267253326) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574823) (lf 8707655913298387664908) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13892706439) (lf 3383707) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412517) (lf 1116992771199516700) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 1080987063388209228) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867109) (lf 9002749779680795328532) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 84628054252196339615170568) (lf 1080971125033140276) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138551351550132) (lf 954862082686615596) (lf 138551351550132) (lf 138551351550132)) (node (lf 123709823844560) (lf 14161412144) (lf 123709823844560) (lf 123709823844560)) (node (lf 1121531563521933528) (lf 11409817642) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3691307015) (lf 138551552344140) (lf 3691307015) (lf 3691307015)) (node (lf 57729259970569) (lf 8265042163909842763828) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 792708304966385672) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522833) (lf 1098981674178215972) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852209159) (lf 3408225) (lf 1062947375842525234) (lf 40133852209159)) (node (lf 4228210703) (lf 7822284261949826400280) (lf 4228210703) (lf 4228210703)) (node (lf 132505178595529) (lf 139654620758136) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788374758) (lf 12617613324) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3422724115) (lf 900827138058944536) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 1116998268757737500) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711885001) (lf 1044951121154342920) (lf 16711885001) (lf 16711885001)) (node (lf 139104664576181) (lf 8707664924895688933396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946378259) (lf 13423108168) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047669808) (lf 15033172012) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 1044951125180874820) (lf 1990885) (lf 1990885)) (node (lf 1711436586065690716) (lf 1310776) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 26940786663433) (lf 10200776728) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769540) (lf 116560447045686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803301) (lf 720657313635139596) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522845) (lf 846774597621006374) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1098971775351849002) (lf 1204359)) (node (lf 128104447402121) (lf 9371702677753190219800) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827885064449117683724) (lf 9371954895824997842998) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 1062937482385784844) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885804043) (lf 3375473) (lf 15838576696) (lf 2885804043)) (node (lf 4362477609) (lf 8855446045267516456984) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726248130400632852) (lf 9150539929242110165056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488242360368) (lf 765690005736996878) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117108257235091) (lf 131954482479132) (lf 117108257235091) (lf 117108257235091)) (node (lf 855784546461073558) (lf 819747496258879528) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056395) (lf 116011094409236) (lf 2056395) (lf 2056395)) (node (lf 8121147447) (lf 134150351650836) (lf 8121147447) (lf 8121147447))) (node (node (lf 12953329817) (lf 16913031292) (lf 12953329817) (lf 12953329817)) (node (lf 1613893) (lf 1117009263874179116) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 720657313366704136) (lf 7315693605) (lf 7315693605)) (node (lf 140204578889967) (lf 6567806592340562624548) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 97868346441776) (lf 2483200005)) (node (lf 128654337392778) (lf 7600869289869380583448) (lf 128654337392778) (lf 128654337392778)) (node (lf 131405532684431) (lf 138551887888456) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016382146554406048989228) (lf 6494019602851450667020) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42333143932933) (lf 3506553) (lf 114362363281476) (lf 42333143932933)) (node (lf 100617462112403) (lf 136347495268380) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777863) (lf 9371873840927309676616) (lf 1777863) (lf 1777863)) (node (lf 1085497268139327664) (lf 87970862792724) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12282175639) (lf 131954482479148) (lf 12282175639) (lf 12282175639)) (node (lf 35737953542169) (lf 8855301938875533361192) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980386013) (lf 14161313828) (lf 16980386013) (lf 16980386013)) (node (lf 2039929) (lf 1071947981517602854) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414894044227608610) (lf 1080971125838446656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4899528711) (lf 131953475846196) (lf 4899528711) (lf 4899528711)) (node (lf 6912794663) (lf 6493992579054663139336) (lf 6912794663) (lf 6912794663)) (node (lf 3482023) (lf 8707664933691781955620) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 8560226095687728234544) (lf 4764803079)) (node (lf 4228259883) (lf 109961363914776) (lf 4228259883) (lf 4228259883)) (node (lf 7583965263) (lf 131955623329876) (lf 7583965263) (lf 7583965263)) (node (lf 69826438324303) (lf 7674647252368028483596) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288457225) (lf 3539327) (lf 3288457225) (lf 3288457225)) (node (lf 64325255864341) (lf 622620) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967257) (lf 8855446074954330406990) (lf 8120967257) (lf 8120967257)) (node (lf 66528305913909) (lf 6567806583544469602324) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84122774184073) (lf 1144021519816441908) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 1144013269854748716) (lf 1564735) (lf 1564735)) (node (lf 123709555343520) (lf 14161510456) (lf 123709555343520) (lf 123709555343520)) (node (lf 8523849851) (lf 1062946279820984368) (lf 8523849851) (lf 8523849851))) (node (node (lf 127005875314855) (lf 1117009268907638868) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527523827993837576) (lf 1135006070465986612) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500509225) (lf 801715504221143048) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293461) (lf 114360215797796) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4899282953) (lf 3514795) (lf 936852088532107314) (lf 4899282953)) (node (lf 11142328850567661928462) (lf 9371810764144247308312) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 123159329751240) (lf 7822320312737077985344) (lf 123159329751240) (lf 123159329751240)) (node (lf 1144045712696983758) (lf 107761535320076) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403094675) (lf 1116999920173121560) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319459988) (lf 116553870311452) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761931) (lf 14161084424) (lf 761931) (lf 761931)) (node (lf 136905641205973) (lf 855765297222058004) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1279038238836817932) (lf 14227767331) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047669808) (lf 17046683692) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 14161576004) (lf 1990887) (lf 1990887)) (node (lf 139105067180221) (lf 1540256) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 57727112241161) (lf 927825091356753944) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 138550679928886) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 6567707499954620760076) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162407) (lf 855787294433984550) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1062952877561839658) (lf 1335435)) (node (lf 128104984289417) (lf 83567984345112) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929465414) (lf 113262583201856) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 6272631652368769122316) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3506545) (lf 1071961177536184382) (lf 13624254603)) (node (lf 132504104607913) (lf 9372026936926361485336) (lf 132504104607913) (lf 132504104607913)) (node (lf 9003002018649834406036) (lf 9298239982621621616704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 8781451897892126474254) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136283269) (lf 11275624488) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220062870) (lf 105564391079976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 1071972719723921428) (lf 1810525) (lf 1810525)) (node (lf 8523800631) (lf 90170691354660) (lf 8523800631) (lf 8523800631))) (node (node (lf 123158188531864) (lf 17047249022) (lf 123158188531864) (lf 123158188531864)) (node (lf 97926681115941660810297348) (lf 100067638165556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 81372987424776) (lf 16443580645) (lf 16443580645)) (node (lf 140204511772862) (lf 8707628904894762926116) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 1062946276330897456) (lf 10000343173)) (node (lf 59926672416811) (lf 9297969744653746339864) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071971074416623758) (lf 15033172044) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1135039063399416036) (lf 7010528436916257636364) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9463480452) (lf 3375485) (lf 8707908152260916215888) (lf 9463480452)) (node (lf 8929043885775664726162) (lf 12080021532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023635) (lf 9372026963314640552008) (lf 2023635) (lf 2023635)) (node (lf 16577880243) (lf 1062937482922655764) (lf 16577880243) (lf 16577880243))) (node (node (lf 1499287) (lf 138551552344108) (lf 1499287) (lf 1499287)) (node (lf 66524279119897) (lf 8265042157312772997160) (lf 66524279119897) (lf 66524279119897)) (node (lf 1040479) (lf 950367284655325222) (lf 1040479) (lf 1040479)) (node (lf 13872496543863466033208) (lf 801734202898137130) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 99517145063557) (lf 1144021520621748288) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512007) (lf 864790089602433076) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 6272640657369000624136) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 855774093315080228) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 8707908134668730171440) (lf 13355786375)) (node (lf 3288653839) (lf 123155503644696) (lf 3288653839) (lf 3288653839)) (node (lf 62128917192781) (lf 131956428636256) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735119) (lf 855760899175546892) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435924489) (lf 878294296514854936) (lf 5435924489) (lf 5435924489)) (node (lf 103915996995733) (lf 16107044892) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901657) (lf 9372026976508780085344) (lf 8120901657) (lf 8120901657)) (node (lf 112434676557187077582389300) (lf 93468420816916) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 119307817394313) (lf 878307492667850806) (lf 119307817394313) (lf 119307817394313)) (node (lf 8523341879) (lf 954863182198259756) (lf 8523341879) (lf 8523341879)) (node (lf 876647) (lf 130856044576824) (lf 876647) (lf 876647)) (node (lf 16980599027) (lf 97867272749106) (lf 16980599027) (lf 16980599027))) (node (node (lf 8486322021408760414342) (lf 1135030264486920288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035271) (lf 9371873829932193398836) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 7674728314962298044424) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473689) (lf 765703199876530214) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187370119) (lf 3260771) (lf 129754318340146) (lf 110511187370119)) (node (lf 401453) (lf 9298059816646293913624) (lf 401453) (lf 401453)) (node (lf 131956429430984) (lf 9371846814931498893376) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946225) (lf 9003074034455920082956) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 107214463729692) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 954876376337989660) (lf 34638441930791) (lf 34638441930791)) (node (lf 1007699) (lf 950373879980359692) (lf 1007699) (lf 1007699)) (node (lf 139104664461493) (lf 9932570644) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164980977407000588) (lf 15033720928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557105825) (lf 1144024264971190316) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925315) (lf 1071984268823871592) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 1044949473497514064) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31338833158153) (lf 1134990677302804504) (lf 31338833158153) (lf 31338833158153)) (node (lf 7181279307) (lf 7600923349557583544374) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063176) (lf 81373255860236) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391789) (lf 792726996664057898) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 801734195918815274) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 7084306412609045069848) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053955576127045770) (lf 9371810780636921724982) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 801728703997820940) (lf 1925227) (lf 1925227))) (node (node (lf 756688309476966532) (lf 3309929) (lf 134153036005432) (lf 756688309476966532)) (node (lf 7583834161) (lf 1143997876692156440) (lf 7583834161) (lf 7583834161)) (node (lf 1728707) (lf 1135012667535753280) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 738678309348737038) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 29139004497941) (lf 105557613084700) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 1144052852273938460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 1044951121556996110) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618382004) (lf 12617678868) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12819112079) (lf 16107044931) (lf 12819112079) (lf 12819112079)) (node (lf 106115489988768) (lf 138546787221548) (lf 106115489988768) (lf 106115489988768)) (node (lf 1876069) (lf 15839420524) (lf 1876069) (lf 1876069)) (node (lf 1139544861982818492) (lf 15973220462) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1089541) (lf 3547567) (lf 107763548586026) (lf 1089541)) (node (lf 1044931881915941000) (lf 1134990677302935576) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131405666967755) (lf 138551351017536) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930661) (lf 7010501415318493364236) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624500363) (lf 3309941) (lf 1099008064067895404) (lf 13624500363)) (node (lf 131954281685160) (lf 100059182366748) (lf 131954281685160) (lf 131954281685160)) (node (lf 729111) (lf 927851479636213832) (lf 729111) (lf 729111)) (node (lf 132507057856689) (lf 12617629710) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954862087250813060) (lf 360483) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558569) (lf 136350717116456) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 130856044986478) (lf 6241820749) (lf 6241820749)) (node (lf 16712130743) (lf 11007164452) (lf 16712130743) (lf 16712130743))) (node (node (lf 1351843) (lf 107215269232704) (lf 1351843) (lf 1351843)) (node (lf 954873085387358340) (lf 9371765743541136310324) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676901) (lf 87970057486344) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 7010555471708161441828) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 1098981674983522352) (lf 13221601413)) (node (lf 59926672416805) (lf 819738700165857304) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434573) (lf 116562057658446) (lf 62127843434573) (lf 62127843434573)) (node (lf 138554573168868) (lf 846773496364531724) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 122891) (lf 3506557) (lf 134156257230956) (lf 122891)) (node (lf 31339638579221) (lf 900819985864507420) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108004269683425430) (lf 1117005965339246668) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 66528306159701) (lf 6567779561946705330196) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10330428896601853558792) (lf 878307492533633076) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94300641405253634983526424) (lf 9372080988917983051816) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1585320401457348688) (lf 14161362986) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1121531563521933528) (lf 1062942981286101034) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8412526037914533249156) (lf 123158389325900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 91268592222216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440913) (lf 855787294299766820) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 130853695766576) (lf 7305658333200028598407)) (node (lf 4228210727) (lf 7379562404179991855128) (lf 4228210727) (lf 4228210727)) (node (lf 7583965257) (lf 138554572243056) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 855787292689154060) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1225023082331226124) (lf 864780748853870616) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 103915996881045) (lf 927847081589604380) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272265) (lf 950356287525617672) (lf 15101272265) (lf 15101272265)) (node (lf 136905641320661) (lf 9002803822876323872788) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 972865490711134344) (lf 12886237248) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 139650863194294) (lf 622636) (lf 139650863194294) (lf 139650863194294)) (node (lf 106994141370981130044981282) (lf 1071972722542493758) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675347548) (lf 114359947362360) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 22542605918217) (lf 756688302966538264) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 109963377180726) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 720654015100207116) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440925) (lf 8560081975002093977638) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 97867943788586) (lf 1335429)) (node (lf 128104447402149) (lf 8264898033328603856920) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 9298086854736732602422) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 882793497290637324) (lf 7449960491) (lf 7449960491))) (node (node (lf 900812294652502150) (lf 3244397) (lf 13153894456) (lf 900812294652502150)) (node (lf 4362477613) (lf 8265096191712208519192) (lf 4362477613) (lf 4362477613)) (node (lf 64327135043605) (lf 9150512907644345892928) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992432) (lf 936836692953399310) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46732801187861) (lf 116559171977244) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 9371756729744811786280) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 950349691261059092) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 9003074038853966594068) (lf 2023543) (lf 2023543))) (node (node (lf 104464343318670) (lf 16912449571) (lf 104464343318670) (lf 104464343318670)) (node (lf 1614019) (lf 1135020364117164076) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 7674476113383164837896) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544365527102) (lf 8560036937906308562980) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 7010564485504485965872) (lf 1409392645)) (node (lf 11476942986) (lf 7084360455804573614104) (lf 11476942986) (lf 11476942986)) (node (lf 131405532717255) (lf 123158724870216) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792429645) (lf 6494001588452941152268) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3020136461) (lf 3424633) (lf 127556100358206) (lf 3020136461)) (node (lf 11289920813158069854242) (lf 113254932512796) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 974871) (lf 1144024264971223112) (lf 974871) (lf 974871)) (node (lf 1085498367919587504) (lf 765699907515662356) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3691192343) (lf 109955994976291) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 864783492532666408) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241755165) (lf 1044951123033391140) (lf 6241755165) (lf 6241755165)) (node (lf 17114783927) (lf 91270202982438) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 1080969471201902627) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 113261777895476) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1098966279136378888) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 96768029491236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3457359) (lf 8781505959779352690736) (lf 1105927)) (node (lf 11068532859376786292748) (lf 9297978751853001097240) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465225) (lf 138552290541646) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 9002803818478277361676) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113259295359110) (lf 3408255) (lf 113259295359110) (lf 113259295359110)) (node (lf 64324987412501) (lf 1144014369366392860) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901717) (lf 1117024657037197388) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867093) (lf 90169885884436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028832560988168) (lf 1116991671687995444) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16913006781) (lf 1080962874132037676) (lf 16913006781) (lf 16913006781)) (node (lf 1013430876934635680) (lf 950367285460631602) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 136905708339416) (lf 801737501433020464) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6912663591) (lf 954876381639639118) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874249) (lf 9371846808334429126708) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 7010555456314998652936) (lf 66528037642313) (lf 66528037642313)) (node (lf 3358995) (lf 12617809956) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1677795333) (lf 3440993) (lf 1098976173398360114) (lf 1677795333)) (node (lf 7449600043) (lf 8855301930079440338968) (lf 7449600043) (lf 7449600043)) (node (lf 132506252353743) (lf 139654889193596) (lf 132506252353743) (lf 132506252353743)) (node (lf 1080995317913796814) (lf 8707718963693170966540) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3422773267) (lf 89620398833688) (lf 3422773267) (lf 3422773267)) (node (lf 846776247694688404) (lf 1144019866924613660) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564270233) (lf 1062965519663857672) (lf 14564270233) (lf 14564270233)) (node (lf 139104933028069) (lf 9002812830075578630164) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946378251) (lf 13423370312) (lf 1946378251) (lf 1946378251)) (node (lf 1441187619047669808) (lf 16107044908) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 1062965523690389572) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675347548) (lf 127555966599272) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727649128487) (lf 864774695634042904) (lf 57727649128487) (lf 57727649128487)) (node (lf 7969930299079227113608) (lf 123157516910646) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 6051198665889813790732) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178789) (lf 855775192826708006) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3211577) (lf 11408965674) (lf 1335431)) (node (lf 97318121808009) (lf 810731499300421656) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947084) (lf 9372080996614564446262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 1071944681640542220) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3408241) (lf 16375513144) (lf 9597722763)) (node (lf 62126769446953) (lf 9150593950447406153752) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704470204565) (lf 9298113881832055013440) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312604388730732592) (lf 792711603501269006) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 99516071190661) (lf 136352529055772) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161190) (lf 8264961092519480180776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1663131) (lf 950367283447365652) (lf 1663131) (lf 1663131)) (node (lf 8523800691) (lf 747687708834709540) (lf 8523800691) (lf 8523800691))) (node (node (lf 15100813465) (lf 17046683683) (lf 15100813465) (lf 15100813465)) (node (lf 46734412161093) (lf 1117015860944044076) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 666607515399782408) (lf 7852564549) (lf 7852564549)) (node (lf 140204578889919) (lf 765702100364902436) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 103365904629808) (lf 4630683653)) (node (lf 128654337392778) (lf 8264952076524132401176) (lf 128654337392778) (lf 128654337392778)) (node (lf 1071971074416656582) (lf 139651399532616) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 110016824868412175078228012) (lf 6567806579146423091212) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217805837) (lf 3539321) (lf 129755526299716) (lf 42334217805837)) (node (lf 133602945179827) (lf 138546786959388) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023641) (lf 9298113886230101524552) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 103364831641620) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237139) (lf 136350381572140) (lf 1237139) (lf 1237139)) (node (lf 66524816023605) (lf 9298023796645367906344) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353237) (lf 950357389050527782) (lf 16980353237) (lf 16980353237)) (node (lf 66528306077753) (lf 1098969579281874982) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274378863047984037892) (lf 1135012670153392192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 136351522422836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 738665109437841416) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 9002812838871671652388) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3473749) (lf 8707800048277673082928) (lf 4765048839)) (node (lf 3288686607) (lf 10201169944) (lf 3288686607) (lf 3288686607)) (node (lf 53331750395977) (lf 136353669906516) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735147) (lf 8707664920497642422284) (lf 8523735147) (lf 8523735147))) (node (node (lf 5435940873) (lf 107214463729699) (lf 5435940873) (lf 5435940873)) (node (lf 64324987297813) (lf 13825064988) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288921) (lf 9298276019115222040654) (lf 6510288921) (lf 6510288921)) (node (lf 68727329300565) (lf 765693304271880212) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88520954929289) (lf 12214255651) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592311) (lf 12214255660) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 116011630624824) (lf 843877) (lf 843877)) (node (lf 8523833459) (lf 1071953479075741744) (lf 8523833459) (lf 8523833459))) (node (node (lf 819747502366670982) (lf 1135023667417153620) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527527676485877768) (lf 1144013269854945332) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820872) (lf 1044909887320424456) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375385) (lf 9003074047650059616292) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 12617924658) (lf 40134926082057)) (node (lf 1450033) (lf 7822320290746845429784) (lf 1450033) (lf 1450033)) (node (lf 131955422773448) (lf 8855337980866691924032) (lf 131955422773448) (lf 131955422773448)) (node (lf 1974385) (lf 8707800028486463782924) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 1135014318682636312) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 123151745384476) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 116009215295500) (lf 1007709) (lf 1007709)) (node (lf 136905641205941) (lf 1044916484390191124) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164980977407000588) (lf 14228414548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926222979120) (lf 109956263641132) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892547) (lf 1062965524495695952) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 12751994942) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31339370061861) (lf 1008889885857382424) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443753096) (lf 139650191573046) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 666609714423037964) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 12617826342) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1098981674580869162) (lf 1597579)) (node (lf 792726454291169416) (lf 954846689523761176) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100948774286038799349235726) (lf 116561118134336) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250155) (lf 6493992581253686394892) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403045515) (lf 3539313) (lf 1098982775300456510) (lf 10403045515)) (node (lf 12886352040) (lf 9372080980121890029592) (lf 12886352040) (lf 12886352040)) (node (lf 9002984002601856041108) (lf 9372026958916594040896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 1071934784022183950) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 810731505810817156) (lf 13087604776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 11274911784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1098994317488193556) (lf 6510321749) (lf 6510321749)) (node (lf 7986798647) (lf 103365100175396) (lf 7986798647) (lf 7986798647))) (node (node (lf 303139) (lf 900825489529700416) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 7084369478396991160372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 738678308946083848) (lf 15638241477) (lf 15638241477)) (node (lf 140204511707326) (lf 93469494558756) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 1098975073886732336) (lf 11074084997)) (node (lf 24741897609229) (lf 9371756720948718764056) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071970524325265550) (lf 16107044940) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1135039063399416036) (lf 8707628891700623392780) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155210) (lf 3391869) (lf 8781695128555888640080) (lf 1155210)) (node (lf 1089970077883973778) (lf 1008905279020367900) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728663) (lf 9298276015816687157320) (lf 1728663) (lf 1728663)) (node (lf 16846315699) (lf 1071944682177413140) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 12080021539) (lf 12282159239) (lf 12282159239)) (node (lf 35737953443865) (lf 9371846801737359360040) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843297) (lf 1062965521677123622) (lf 1843297) (lf 1843297)) (node (lf 13872496543862660726840) (lf 93469226237994) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 125906229469349) (lf 954873085252239432) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503843527) (lf 7600923348458071916596) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 6494001586253917896712) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 1044925280483213348) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 8781695110963702595632) (lf 11208351879)) (node (lf 7449485351) (lf 131951596797976) (lf 7449485351) (lf 7449485351)) (node (lf 6510223437) (lf 136354475212896) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735787) (lf 882782497342423052) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436219405) (lf 810737553325326360) (lf 5436219405) (lf 5436219405)) (node (lf 134702859460787) (lf 16643981340) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101272277) (lf 9372081028500401651824) (lf 15101272277) (lf 15101272277)) (node (lf 112434528969722038816768052) (lf 6567833605142233874452) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 720660063086346376) (lf 954870335600754742) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953575607) (lf 1008906378532012076) (lf 12953575607) (lf 12953575607)) (node (lf 942183) (lf 134154579509304) (lf 942183) (lf 942183)) (node (lf 16980599019) (lf 103366039699506) (lf 16980599019) (lf 16980599019))) (node (node (lf 1035927981061849222) (lf 1117024662070427760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 9298167918430513791028) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487591464) (lf 107761266884616) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490073) (lf 93469628776486) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261111943) (lf 3309923) (lf 134152364916786) (lf 110512261111943)) (node (lf 7583703085) (lf 9371846792941266337816) (lf 7583703085) (lf 7583703085)) (node (lf 696403) (lf 927847081589702720) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 129751768203276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944596496403) (lf 100066497314844) (lf 15944596496403) (lf 15944596496403)) (node (lf 34638441930775) (lf 1080980466318344220) (lf 34638441930775) (lf 34638441930775)) (node (lf 679963) (lf 1062965519932293132) (lf 679963) (lf 679963)) (node (lf 139104664330421) (lf 855787293226024980) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1279072873654419468) (lf 15033172035) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 869299194305052832) (lf 113254932774956) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990851) (lf 1099005866588143720) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703804) (lf 1062977066146562152) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 57728185999397) (lf 1143997876691763224) (lf 57728185999397) (lf 57728185999397)) (node (lf 5167996939) (lf 7822284278442500816950) (lf 5167996939) (lf 5167996939)) (node (lf 9150666052579048063144) (lf 738678309214519308) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522861) (lf 846773498377797674) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 1106053) (lf 3309875) (lf 846774597889441834) (lf 1106053)) (node (lf 57728185999369) (lf 7379454317788934766616) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710789) (lf 9371846809433940754486) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 87970325921804) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803497552822404) (lf 3342697) (lf 1540152) (lf 900803497552822404)) (node (lf 925745) (lf 9150512885654113337368) (lf 925745) (lf 925745)) (node (lf 1990867) (lf 1144019866924712000) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 747685508603494414) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46731190542357) (lf 107215269134364) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104703966975552176150) (lf 11274649640) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810643) (lf 1062965520066510862) (lf 1810643) (lf 1810643)) (node (lf 9150688575524852891828) (lf 104463537258516) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12819062927) (lf 16107724912) (lf 12819062927) (lf 12819062927)) (node (lf 1597507) (lf 139646433067052) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 1099009165123027054) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 16375873652) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3178821) (lf 129753781469226) (lf 872488965)) (node (lf 1400875) (lf 1143997876691894296) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 139650862661696) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930637) (lf 8707601870102859120652) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 3342709) (lf 15839232108) (lf 1155085)) (node (lf 1466419) (lf 360476) (lf 1466419) (lf 1466419)) (node (lf 680007) (lf 1008916274136842312) (lf 680007) (lf 680007)) (node (lf 132507057660081) (lf 8781587005880947834894) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 1335340) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 138549740404776) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369941) (lf 950350791846445092) (lf 8389369941) (lf 8389369941)) (node (lf 17114783987) (lf 765703206855852070) (lf 17114783987) (lf 17114783987))) (node (node (lf 1368227) (lf 954868685058244672) (lf 1368227) (lf 1368227)) (node (lf 1026930679425286276) (lf 105565196386356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 882793497022201864) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 8560081973902582349860) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 12617908272) (lf 11074183301)) (node (lf 59926672416781) (lf 7600878297068635340824) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465229) (lf 123159127523406) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 7010555458514021908492) (lf 1957999) (lf 1957999))) (node (node (lf 647183) (lf 3539325) (lf 134156391448686) (lf 647183)) (node (lf 64325255864371) (lf 927841584031383580) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777753) (lf 1135020364117164108) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 738671706507608084) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10330573011789929414664) (lf 954870335466537012) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139101174472885) (lf 12080021548) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457315920) (lf 116011094638640) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905708437736) (lf 1071950180540858410) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1026919682161262724) (lf 131954482479180) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874309) (lf 9371810779537410097204) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 6494019600652427411464) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 936852087592583204) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3318163) (lf 134152230699056) (lf 1122313)) (node (lf 2886000655) (lf 864774696439644184) (lf 2886000655) (lf 2886000655)) (node (lf 7584096337) (lf 139654083887216) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452495) (lf 936852085981970444) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225023082331226120) (lf 878307490654584856) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 134702859460773) (lf 954868679756480540) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711950553) (lf 116007603994632) (lf 16711950553) (lf 16711950553)) (node (lf 136905641320629) (lf 96766955749396) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 972865490711117960) (lf 12885450816) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1581121) (lf 13825065004) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 14161526846) (lf 1892581) (lf 1892581)) (node (lf 1711436586065756268) (lf 129753110380600) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 57727112241189) (lf 83565836730392) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 12214435894) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 639588116658765836) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473693) (lf 96768163708966) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 855777391849963562) (lf 1597573)) (node (lf 97318121824393) (lf 9150341748868272947224) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551661581) (lf 9150593966940080570422) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 936836692819181580) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812294652502148) (lf 3342701) (lf 15570108472) (lf 900812294652502148)) (node (lf 62126769446957) (lf 9150539907251877609496) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632900) (lf 9371873836529263165504) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225344864161882050265136) (lf 1071944681774759950) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 83418980840614172431630340) (lf 116561319460892) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642742935) (lf 100066832859176) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 950350790772703252) (lf 2056403) (lf 2056403)) (node (lf 8121147507) (lf 129752305074196) (lf 8121147507) (lf 8121147507))) (node (node (lf 104464343285902) (lf 16912769148) (lf 104464343285902) (lf 104464343285902)) (node (lf 1630403) (lf 1008922871206674476) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 76974940848136) (lf 7852630117) (lf 7852630117)) (node (lf 14093884494345342271550) (lf 91270471270436) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 8707664940288851722288) (lf 2483134469)) (node (lf 15704875170) (lf 7379508360984463310872) (lf 15704875170) (lf 15704875170)) (node (lf 113813078204559) (lf 131954818023496) (lf 113813078204559) (lf 113813078204559)) (node (lf 59930162339885) (lf 747674507715854348) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 5167620109) (lf 3449251) (lf 129755123646526) (lf 5167620109)) (node (lf 92487031301390908245950482) (lf 116553870049308) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038938879508502) (lf 8855365006862502707272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919390896) (lf 792721505279934484) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1253527) (lf 10939367468) (lf 1253527) (lf 1253527)) (node (lf 66524279136281) (lf 7600923341861002149928) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369885) (lf 1062965521542905892) (lf 8389369885) (lf 8389369885)) (node (lf 16577781943) (lf 936839992696242214) (lf 16577781943) (lf 16577781943))) (node (node (lf 29140078370853) (lf 1080969474624847936) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302198343) (lf 116560312827956) (lf 5302198343) (lf 5302198343)) (node (lf 7047274567) (lf 10738532360) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 801730897383931940) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 104465416306736) (lf 1006706695)) (node (lf 11068532859376786243596) (lf 9371765728147973521432) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62128917192783) (lf 139651802185806) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 96766418878476) (lf 8523751535) (lf 8523751535))) (node (node (lf 1006739465) (lf 3473791) (lf 1006739465) (lf 1006739465)) (node (lf 31339638464533) (lf 12885426204) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 1135043453861691468) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867061) (lf 747678905762365460) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028832560971784) (lf 1116999922052169780) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16912982196) (lf 1116991671687872556) (lf 16912982196) (lf 16912982196)) (node (lf 123709823844512) (lf 1062965522482430002) (lf 123709823844512) (lf 123709823844512)) (node (lf 136905574121688) (lf 96767761121328) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 88859811120682653817520134) (lf 1008922877850550356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877828) (lf 1008905279020564532) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642281) (lf 8560081958509419560968) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178773) (lf 8707718976887310499876) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2751668233) (lf 3473761) (lf 11945836594) (lf 2751668233)) (node (lf 7449403407) (lf 9150449835259330035736) (lf 7449403407) (lf 7449403407)) (node (lf 132506252353737) (lf 900825483691229248) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374734) (lf 104463000387596) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 82814444134824463330082835) (lf 107212584878104) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1098981675319574692) (lf 927851479636181020) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711884953) (lf 1071972718918615048) (lf 16711884953) (lf 16711884953)) (node (lf 139104933028053) (lf 97866467393556) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269907) (lf 1597516) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 16643981356) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 1071972722945146948) (lf 1876131) (lf 1876131)) (node (lf 1711436585663037532) (lf 129754989854828) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 31338833174537) (lf 900803493189877784) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560226109437932765320) (lf 131953610063926) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 6272559594774731063308) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227941) (lf 1044926379994841126) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 855787294702420010) (lf 1597575)) (node (lf 128104984289445) (lf 819738698689380376) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114897932) (lf 109964048269376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 1098966279404814348) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403029131) (lf 3457393) (lf 1044939579771912254) (lf 10403029131)) (node (lf 7583703081) (lf 9298167903037351002136) (lf 7583703081) (lf 7583703081)) (node (lf 9003002018649834406084) (lf 9371900858127027437632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 96766553096206) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108257235077) (lf 138551552344092) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161174) (lf 9150404808059149271080) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056347) (lf 1044951121959649300) (lf 2056347) (lf 2056347)) (node (lf 7986896951) (lf 765702107344224292) (lf 7986896951) (lf 7986896951))) (node (node (lf 15101075617) (lf 17046986878) (lf 15101075617) (lf 15101075617)) (node (lf 46734412128261) (lf 1144046255204073516) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 7231790284410349322248) (lf 6778560549) (lf 6778560549)) (node (lf 140204578824383) (lf 846770199440212004) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 855780690384846896) (lf 4630814725)) (node (lf 26941055131685) (lf 8855247886883911794712) (lf 26941055131685) (lf 26941055131685)) (node (lf 936862535504150670) (lf 13825065036) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104396091627) (lf 765688906225369100) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9463480452) (lf 3187075) (lf 130855037943876) (lf 9463480452)) (node (lf 819754100241744018) (lf 139646432804892) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1777815) (lf 8855446071655795523656) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 882793497827508244) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 136347495456812) (lf 12282159251) (lf 12282159251)) (node (lf 31339638497305) (lf 9371810772940340330536) (lf 31339638497305) (lf 31339638497305)) (node (lf 794719) (lf 116009617260582) (lf 794719) (lf 794719)) (node (lf 13872496543863466164312) (lf 11141382182) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274414891845003001860) (lf 1135014321366990912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893181639) (lf 138550545711156) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 8560027915313891016712) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 97867541135396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3490133) (lf 8781587024572645507120) (lf 9597689991)) (node (lf 7449485355) (lf 113259898847256) (lf 7449485355) (lf 7449485355)) (node (lf 62127843418185) (lf 138552693194836) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291535) (lf 97865930522636) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219407) (lf 107212584484888) (lf 5436219407) (lf 5436219407)) (node (lf 11363716797751741415444) (lf 14227767324) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8120901705) (lf 9150593983432754987092) (lf 8120901705) (lf 8120901705)) (node (lf 68727329169461) (lf 8707628896098669903892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88520954912905) (lf 12215148598) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956087) (lf 900819985864507436) (lf 69823350956087) (lf 69823350956087)) (node (lf 876645) (lf 127557509644344) (lf 876645) (lf 876645)) (node (lf 8523833451) (lf 1098975076840013872) (lf 8523833451) (lf 8523833451))) (node (node (lf 1035927981128999074) (lf 1080987068958376032) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485861384) (lf 8265069185507607035956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820840) (lf 9127264264) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408153) (lf 129753378816036) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605869319544422404) (lf 3162467) (lf 104465550524466) (lf 79791760605869319544422404)) (node (lf 3288703017) (lf 8265042148516679974936) (lf 3288703017) (lf 3288703017)) (node (lf 131956429430990) (lf 9150485886046581620800) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856946281) (lf 114358605185036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 107213658325020) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930803) (lf 131948912148508) (lf 34638441930803) (lf 34638441930803)) (node (lf 761883) (lf 950363984375562252) (lf 761883) (lf 761883)) (node (lf 136905641074869) (lf 1062930883168108564) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1279072873654468628) (lf 14227767363) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115691421873) (lf 1080973869248479276) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892515) (lf 14161674320) (lf 1892515) (lf 1892515)) (node (lf 139104664395965) (lf 1062957274937262148) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 26940786647049) (lf 1080947480969052184) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 7379562420672666271798) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 8707529812508821061644) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244331) (lf 104464745218086) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 12617859114) (lf 1335443)) (node (lf 1044931881915957412) (lf 1008889885857513496) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100949364644900102929465358) (lf 123158187999296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 6567779557548658819084) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3178869) (lf 12752224318) (lf 11476787339)) (node (lf 16107577512) (lf 11274616860) (lf 16107577512) (lf 16107577512)) (node (lf 9003002017000365523092) (lf 9298276011418640646208) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 9529917454) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954846693886673028) (lf 878307491728326696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558581) (lf 116559507521576) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 14161182740) (lf 6510321741) (lf 6510321741)) (node (lf 16712130803) (lf 936838893184614436) (lf 16712130803) (lf 16712130803))) (node (node (lf 319523) (lf 900827140743299136) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 8264961099116549947444) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 747685508200841224) (lf 15638241445) (lf 15638241445)) (node (lf 140204243271870) (lf 6567833613938326896676) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 11811618864) (lf 13221568645)) (node (lf 59926403964965) (lf 100065759117336) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 16643981388) (lf 1712209) (lf 1712209)) (node (lf 131957302051044) (lf 93467883945996) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9463480452) (lf 3416479) (lf 8781713142954398154832) (lf 9463480452)) (node (lf 1089971177395601554) (lf 1144013269854748700) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023623) (lf 9372081006510169096264) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 1098966279941685268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 12080930868) (lf 1253401) (lf 1253401)) (node (lf 66524816023593) (lf 1134999473396219944) (lf 66524816023593) (lf 66524816023593)) (node (lf 12986944728738600517712) (lf 1071972720931880998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 13872496542763149099064) (lf 103365502828586) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 810740302977712260) (lf 1080973872671359048) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13893165191) (lf 7822284277342989189172) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 747672308692598792) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 1062939679261130788) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 8781713125362212110384) (lf 13355835527)) (node (lf 4228259855) (lf 136349643374616) (lf 4228259855) (lf 4228259855)) (node (lf 7583965261) (lf 138553498501216) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090831) (lf 1062926485121597452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219401) (lf 878301993096364056) (lf 5436219401) (lf 5436219401)) (node (lf 99517816152213) (lf 16912449564) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368585) (lf 950336496316022792) (lf 14564368585) (lf 14564368585)) (node (lf 112434676543674628493180980) (lf 792714902036152340) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7969714099905612644488) (lf 1008906383028650038) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200686117047) (lf 1144014369366392876) (lf 140200686117047) (lf 140200686117047)) (node (lf 942187) (lf 1728568) (lf 942187) (lf 942187)) (node (lf 17114816755) (lf 1062947379332612146) (lf 17114816755) (lf 17114816755))) (node (node (lf 1384489) (lf 1135039060579942512) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 9150666023434607001652) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 114358336749576) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522841) (lf 792724797640802342) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001325701) (lf 3342691) (lf 104466221613112) (lf 92919001325701)) (node (lf 4362477609) (lf 1080947480969445400) (lf 4362477609) (lf 4362477609)) (node (lf 942163) (lf 1008911876090331200) (lf 942163) (lf 942163)) (node (lf 62129856913457) (lf 134149814779916) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46730922074131) (lf 107214597963804) (lf 46730922074131) (lf 46730922074131)) (node (lf 65425170178103) (lf 1135023662652096540) (lf 65425170178103) (lf 65425170178103)) (node (lf 1007691) (lf 950340894765252622) (lf 1007691) (lf 1007691)) (node (lf 134705544077493) (lf 882808890990297108) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10805797007) (lf 15033983072) (lf 10805797007) (lf 10805797007)) (node (lf 106115624304816) (lf 116553870311468) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990819) (lf 15570985064) (lf 1990819) (lf 1990819)) (node (lf 1139548161054572732) (lf 15570567272) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 57727112224777) (lf 6641584554839210524696) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181295691) (lf 8855301946572114755638) (lf 7181295691) (lf 7181295691)) (node (lf 8855486620552901755048) (lf 747685508469276684) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359023) (lf 7010555475006696325162) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 1138821) (lf 3326259) (lf 8707664936990316838954) (lf 1138821)) (node (lf 97318121824421) (lf 756688305382555672) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162629) (lf 1135007169977614390) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 103364831576076) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812293645844612) (lf 3178861) (lf 1062953972912341048) (lf 900812293645844612)) (node (lf 35737416605737) (lf 9298086838244058185752) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 7822347334334842257472) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 765699907113009166) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801155093) (lf 109964249595932) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 98967321215016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810635) (lf 1071972719321268238) (lf 1810635) (lf 1810635)) (node (lf 9298262528114529304756) (lf 107762072190996) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 87971266216078) (lf 16644333688) (lf 87971266216078) (lf 87971266216078)) (node (lf 565315) (lf 954876376337989676) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 15973638254) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 6494001601647080685604) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 134151828045866) (lf 1409359877)) (node (lf 3020251147) (lf 6715425574329711493144) (lf 3020251147) (lf 3020251147)) (node (lf 114912858267791) (lf 13422395464) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930605) (lf 9002749775282748817420) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1946263563) (lf 3252619) (lf 15973449838) (lf 1946263563)) (node (lf 63225610002451) (lf 109955994976284) (lf 63225610002451) (lf 63225610002451)) (node (lf 974919) (lf 1080973869248512072) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 738678309751390228) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910035) (lf 548908) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023607) (lf 139649252048936) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241820701) (lf 116009483042852) (lf 6241820701) (lf 6241820701)) (node (lf 16577880247) (lf 792724804620124198) (lf 16577880247) (lf 16577880247))) (node (node (lf 1400995) (lf 954870336271843392) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 109963242962996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1044923083607834632) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 8707655926492527198244) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3539277) (lf 7674701315354766327856) (lf 13221666949)) (node (lf 59926403915789) (lf 8264961083723387158552) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 131955220676686) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574827) (lf 7231916387398939181068) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 29140480991253) (lf 954863182198259740) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 1144027563506122828) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415221) (lf 846766899831537684) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10330573028832560988180) (lf 1008913530995081268) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12886450356) (lf 98961147199532) (lf 12886450356) (lf 12886450356)) (node (lf 123709622460577) (lf 950363986791481392) (lf 123709622460577) (lf 123709622460577)) (node (lf 136905708437720) (lf 1098971778305130538) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3691323431) (lf 136352529055820) (lf 3691323431) (lf 3691323431)) (node (lf 44535120437257) (lf 900818886621462580) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642343) (lf 7010528434717234380808) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 1062952877159186468) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1677795335) (lf 3375457) (lf 855781789896474674) (lf 1677795335)) (node (lf 7449436199) (lf 7600923333064909127704) (lf 7449436199) (lf 7449436199)) (node (lf 123709085573321) (lf 138555109113976) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 1062952875548573708) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225023082331209736) (lf 900809545872900120) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702859460757) (lf 1080969471201902620) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272217) (lf 950367282642059272) (lf 15101272217) (lf 15101272217)) (node (lf 139104664576213) (lf 801722101290909716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (node (lf 35738356228145) (lf 14227767340) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 950373883738456132) (lf 1925349) (lf 1925349)) (node (lf 1711436586065756252) (lf 134151156957240) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 31339370061863) (lf 819738698689249304) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035209) (lf 113261912113206) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 78074720927756) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490077) (lf 801731996895559718) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1062942977796014122) (lf 1138823)) (node (lf 128104984289447) (lf 9297915701458217795608) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344237589254090412032012) (lf 9298167919530025418806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 1044923083876270092) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3285391) (lf 1099008059235991608) (lf 2885787659)) (node (lf 7583703085) (lf 9371900836136794882072) (lf 7583703085) (lf 7583703085)) (node (lf 102762089264516544363790356) (lf 8855392024062220468288) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 8781397854696597929998) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516071190675) (lf 123158389325852) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322663) (lf 7379517376979811090472) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 116008409301012) (lf 1728667) (lf 1728667)) (node (lf 8523817079) (lf 130851816718356) (lf 8523817079) (lf 8523817079))) (node (node (lf 104463940632718) (lf 16912449603) (lf 104463940632718) (lf 104463940632718)) (node (lf 1663171) (lf 1080980466318344236) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 720654014831771656) (lf 7315693637) (lf 7315693637)) (node (lf 115457101795695841518534718) (lf 6494019616045590200356) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 9002812845468741419056) (lf 4630618117)) (node (lf 128654337392778) (lf 810731500911099928) (lf 128654337392778) (lf 128654337392778)) (node (lf 131405532717199) (lf 136352864600136) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792233005) (lf 846767998806310924) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167751181) (lf 3473785) (lf 130854635290686) (lf 5167751181)) (node (lf 11289920812058490978322) (lf 131948911886364) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777875) (lf 9150512912042392404040) (lf 1777875) (lf 1777875)) (node (lf 1085498367650955440) (lf 801728704534691860) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10268893319) (lf 13086851116) (lf 10268893319) (lf 10268893319)) (node (lf 35737953542185) (lf 7822284270745919422504) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305045) (lf 1071972720797663268) (lf 15101305045) (lf 15101305045)) (node (lf 9372063017957968363702) (lf 1062940782262845478) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88253503491431971867082756) (lf 1080969471201927232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912811079) (lf 123157382692916) (lf 6912811079) (lf 6912811079)) (node (lf 7047274535) (lf 6125057697579801018376) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 846774597486788644) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 107763951239216) (lf 2617319431)) (node (lf 3288686631) (lf 105563317338136) (lf 3288686631) (lf 3288686631)) (node (lf 6510223439) (lf 123159530176596) (lf 6510223439) (lf 6510223439)) (node (lf 7584211023) (lf 846774595876175884) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288457229) (lf 3506559) (lf 3288457229) (lf 3288457229)) (node (lf 64325255864357) (lf 13422362652) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 9298113889528636407886) (lf 6510288969) (lf 6510288969)) (node (lf 66528306045013) (lf 6494019607249497178132) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 88520954929301) (lf 1135014320561684532) (lf 88520954929301) (lf 88520954929301)) (node (lf 138551351550132) (lf 1135006070465789996) (lf 138551351550132) (lf 138551351550132)) (node (lf 123709823778976) (lf 14161428530) (lf 123709823778976) (lf 123709823778976)) (node (lf 2056315) (lf 936845490254381104) (lf 2056315) (lf 2056315))) (node (node (lf 100616656707719) (lf 1080980471888609364) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135164195684672269221896) (lf 1116991671688069172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 96766150443016) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 104464611000356) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4899151881) (lf 3490145) (lf 855787295239290930) (lf 4899151881)) (node (lf 7449600015) (lf 9298023787849274884120) (lf 7449600015) (lf 7449600015)) (node (lf 1080987069898670280) (lf 7600959383852160712768) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144046262788341966) (lf 8707745985290935238668) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10134659219) (lf 927831143637172248) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 1135017065582231580) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761939) (lf 1098994316682887176) (lf 761939) (lf 761939)) (node (lf 139104933028021) (lf 103364025581588) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269899) (lf 13826023502) (lf 1269899) (lf 1269899)) (node (lf 175926223028272) (lf 16912449580) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 1098994320709419076) (lf 1925351) (lf 1925351)) (node (lf 139105067245757) (lf 134153036365940) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57728185999399) (lf 83567984214040) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262138234951729288) (lf 136351656640566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899561) (lf 6493920523659648335884) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326245) (lf 11140530214) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 936852087995236394) (lf 1204363)) (node (lf 128104447385737) (lf 10200907800) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197523471) (lf 12885524544) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 10738565132) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3482023) (lf 1062953978281427006) (lf 11476770955)) (node (lf 7583834161) (lf 9150666008041444212760) (lf 7583834161) (lf 7583834161)) (node (lf 8117540287063797563540) (lf 9150666030031676768320) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 801718802756026382) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136316053) (lf 139651063988252) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107986125593821334) (lf 9297978760649094119464) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126020867216195738) (lf 1062965520469164052) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 8523800679) (lf 792723705108496420) (lf 8523800679) (lf 8523800679))) (node (node (lf 123708011454617) (lf 17046683715) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681079912863791333380) (lf 1144052852273938476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 8559955857719852957704) (lf 15906709733) (lf 15906709733)) (node (lf 140204511772910) (lf 7010528450110397169700) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 9463472261) (lf 3408201) (lf 1044931877552980016) (lf 9463472261)) (node (lf 26941055131661) (lf 9150395792063801491480) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071971074416656526) (lf 14227767372) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104396091621) (lf 846770197829599244) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9463480452) (lf 3219847) (lf 134153572876356) (lf 9463480452)) (node (lf 1089971177462849698) (lf 819754091852234780) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1728711) (lf 9150666034429723279432) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 936836693356052500) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237127) (lf 136352529055788) (lf 1237127) (lf 1237127)) (node (lf 66524279119913) (lf 7822320299542938452008) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 116011094556710) (lf 778319) (lf 778319)) (node (lf 13872496543863466164280) (lf 792727003643379754) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88255274414894044026257412) (lf 1144019869408149568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 139650057355316) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 90169080578056) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 103365099323428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 114361021104176) (lf 11208302727)) (node (lf 4228259879) (lf 116558433779736) (lf 4228259879) (lf 4228259879)) (node (lf 5436448841) (lf 139652204838996) (lf 5436448841) (lf 5436448841)) (node (lf 8523735143) (lf 103363488710668) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288440841) (lf 756694357796782104) (lf 3288440841) (lf 3288440841)) (node (lf 103915996995749) (lf 15033171996) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973286937) (lf 9372081013107238862932) (lf 5973286937) (lf 5973286937)) (node (lf 64328208916533) (lf 9002776801278559600660) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 119307280490633) (lf 13087719478) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523358271) (lf 100060658843692) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 129756532932664) (lf 942181) (lf 942181)) (node (lf 17114833147) (lf 11812470832) (lf 17114833147) (lf 17114833147))) (node (node (lf 1035920284480454790) (lf 1117015865977405536) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147973) (lf 9150512901047276126260) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 12617580552) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424537) (lf 134151425392676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001325703) (lf 3195235) (lf 9003074055346641010738) (lf 92919001325703)) (node (lf 4362477613) (lf 8855337958876459368472) (lf 4362477613) (lf 4362477613)) (node (lf 1080987069898670280) (lf 9298059838636526469184) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946257) (lf 127552744914956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 10939105308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 138546787221532) (lf 31339772796967) (lf 31339772796967)) (node (lf 778267) (lf 950367282910494732) (lf 778267) (lf 778267)) (node (lf 139104664461525) (lf 1098959680723943444) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1279072873654468620) (lf 14228676692) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691421857) (lf 1117002666804314156) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990891) (lf 1062977069569114216) (lf 1990891) (lf 1990891)) (node (lf 139104127525053) (lf 13154648132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57727649128485) (lf 1116976278524887064) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 864791189114060854) (lf 5302231115) (lf 5302231115)) (node (lf 136904835670185) (lf 9002677717688710758412) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260715) (lf 6567833617236861780010) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 8707718980185845383210) (lf 1597587)) (node (lf 1044928033423917192) (lf 1080947480969183256) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 131954281152576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 738667308461096972) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3195253) (lf 13960183888) (lf 13624270987)) (node (lf 16107700401) (lf 954855485616750620) (lf 16107700401) (lf 16107700401)) (node (lf 729159) (lf 9372062987713613070400) (lf 729159) (lf 729159)) (node (lf 132507191877809) (lf 855787292823371790) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087250813074) (lf 900827139132686376) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772813337) (lf 123156577386536) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389402717) (lf 116009483894820) (lf 8389402717) (lf 8389402717)) (node (lf 17114800375) (lf 1062939682751217700) (lf 17114800375) (lf 17114800375))) (node (node (lf 352291) (lf 105558217064483) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 9150404814656219037748) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 765699906710355976) (lf 16443613413) (lf 16443613413)) (node (lf 1148555360443678910) (lf 792723698129174564) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 855787295105073200) (lf 10000375941)) (node (lf 59926403964941) (lf 7084369463003828371480) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523156041) (lf 16912449612) (lf 44535523156041) (lf 44535523156041)) (node (lf 138554573168874) (lf 6567833600744187363340) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1155204) (lf 3441021) (lf 129756331606096) (lf 1155204)) (node (lf 1482805) (lf 12214255644) (lf 1482805) (lf 1482805)) (node (lf 1630359) (lf 1008919572671742028) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 10738630676) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 12080144436) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524816023577) (lf 1144006672785178664) (lf 66524816023577) (lf 66524816023577)) (node (lf 12986944728738600517712) (lf 1098994318696153126) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775554793) (lf 882798996190953514) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026919682362613922) (lf 1080973874818842696) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486430125394151096454) (lf 8855301945472603127860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 7010510420318724866056) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 1098968476816965668) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 9003074054247129382960) (lf 11208417415)) (node (lf 7449600049) (lf 138548666662936) (lf 7449600049) (lf 7449600049)) (node (lf 62128917192777) (lf 139653010145376) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 1098955282677432332) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225005487863463944) (lf 10939990040) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 134702322573477) (lf 17046683676) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711885013) (lf 950337595827666952) (lf 16711885013) (lf 16711885013)) (node (lf 112434676557187076642734132) (lf 846773496901402644) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 972865490711134356) (lf 1135007172595253302) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17114341567) (lf 12885426220) (lf 17114341567) (lf 17114341567)) (node (lf 876611) (lf 130856045215854) (lf 876611) (lf 876611)) (node (lf 17114816747) (lf 11946688562) (lf 17114816747) (lf 17114816747))) (node (node (lf 26940786663461) (lf 1135043458626453624) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 9372080995515052818484) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 134149546344456) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 846773498109362214) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187370117) (lf 3178857) (lf 107764756545592) (lf 110511187370117)) (node (lf 401449) (lf 1116976278525280280) (lf 401449) (lf 401449)) (node (lf 679955) (lf 1080969471202000960) (lf 679955) (lf 679955)) (node (lf 62129856716849) (lf 666610813934665742) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190509587) (lf 1335324) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307680295) (lf 1117024657037197340) (lf 34638307680295) (lf 34638307680295)) (node (lf 614427) (lf 950349690858405902) (lf 614427) (lf 614427)) (node (lf 9298276040563618513108) (lf 1044938477575929876) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12819112091) (lf 16107044899) (lf 12819112091) (lf 12819112091)) (node (lf 106115624304800) (lf 131948912148524) (lf 106115624304800) (lf 106115624304800)) (node (lf 1597603) (lf 1071986467847127148) (lf 1597603) (lf 1597603)) (node (lf 1139548160517701820) (lf 1099008062188847212) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 31339370061833) (lf 6715371531134182948888) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772278987) (lf 9150449851752004452406) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579047833768) (lf 765699906978791436) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162419) (lf 8707655929791062081578) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p31969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63290ac35b2392453c0b68020a427133c230853ea42314cc24c48c79192231c8dc51b78a4246da907c64d0d2144ce2409132a41b3d847b782cf1e35482e1ac8788a41314543be480f915a203a903c52109a646dc0a3920590d6480e45687d6a4031c8438e8580a3ff1d448fec355235e46e28b0d161118d47ee40b836aa3cb14e429091e4a3f3198421951f786be062428a8798a3eb1d7c3ae8580a3e712143ae86bc8fa312043e851f1890212628f7cf531e6e099c79351ed8a3e14d440b886711720dbc2a186850ed147ae1418372892b120424a51e990e221ba8a0c60d0d2a45028f3c0f30569479626991c10a81478e0ba91e18fc21f52046c34b1ee1022e04580050119477e140836ea3bb0c941b651798bd245e28edd0731f960b0484251d980de0f3a8ebc6e50de616028eac28306e1474e38f86e10dd61d5c8e751d1820a460623d9180a39f1e5c8e6c65b0cbe16028e5c4ed02bd47261ad91c7827206228e2c4ed22ed46ae29c91aaa30f133423d9186a387434c8e0c36d237f21bc438881ea31313a42f8874a909f462442751bd90ce46ee46488c6a31b11ec35f918ca37314e438c83550f1146de2698540a36b137c8d9c52f0a9946c63c491af918e232440b836ca35b19343c551ab8a3e45648c588bb094222f44348540a3531c641aa918aa34f0a0c1b751a5876a0fc28d1d0f10ecd468645e88baa33f22fc4288490a33b215443888c30ecd466e056806f1b1146661ea9197909e465645e8836a3271d9c87890d2a2ff13b48bf4851915a21428c8c527231f11ec263918d89221774869518b8a721d448ac87891176462645e88caa30f12440a39185909e22f43ea518389ca45a28c0c49110a222b43f18174a2ff0644096815ea2fb16cc3cb517b8ece1504878d0f1117545e638f85df0b021d7c32d8796a2ef04c40af517589021bc430a8580a2e714043b351718d7e1d9a8b7c6e10dd616028b6c7230e8d45ae87981748fc322f43f051698a6215328b3c4c10e8d459639c916390de21c445851619192205a8afc13122bb1cac18a515b8e3e1e628acc7510ecd455e1418f56a2ab1c7c8a9c6f522a3137c3a3514f82de06220d9c0350365453619f84d90295452e04b866ea29317042df84c2a28f1cac3cc514591621f6e43887daa2871f743f545fb8b2e17ea8a0c5970c79448e2dc9122a27f1dcc2cf8640817f028428b40bb8176001c05f513d8c2608b289ac1a9226944ee2d28700a27316e410791128a8f12c42598546a26f16cc334513581e60b846e551338a5e1262898c723225f13a42fb8748a25b0274117512b870e10341cd5129813202f2416c8651059449e1c3848b073144960d4856f0aee076c00882bc914b137426147af8b3217f230bc0470c2d1d363d788a48e8b1d14259874ca247016c0ed51218aee19a23d0c7a10005447e02d822f0ade076a88ec19d05ee0aaa88dc67d0ba9222e453888a91471ddc3b88098913f227c45b8880910f0e1c2c9848b07351ffe0d1804505c607123eec8b50ffd1ed63da87dc8f571eac45147838ac6221c45a88748ef71dec284878287530e2c1d4511980c2130a88bc5b30bf9228641587a7911e22823d1c0e90d660684412882b0f461e9c3ff87cf11420ab436d832d021944560d180410379444e02d81d69b8f068c6e346438346190a446c7af11191fc645a87f0a223068c02485a9038521f644386308c23158c3d7887c88630e3402e84310b760efa307c60f0c22145a887c13b06310ae60d185a70d6e071400482b8a21b001400381d70ade08ba154c0e90551200e3d3880290231ffc45a8810a217068c16b86428fe70e2c02485a907491f4626f849a8f571eac3e843f3916a1fca000c1a103de0bdc1f9800105591fb60d180490b520702118c8a70fd900c62c88031036d028e30e80a30461372e35b82ba9b8f169c35b82bb00120712321c2b5056e00242b481c48c7f18fc2b386429b8b16843bc4dbf9b7e371465384451959371622e8451194536fe2318457089633026dccdbf1b72371412b8dc69b7f372c6df82511b75372e131824f1b954426110821b0b3a17e26efcdd50e66377a41dc09d0467184c11947b386e222ac456881a8a8f151c3cb851108651ec645788b10f621ecc41d87db07a612a40a44601912e20ea2ffc6010aca17fa883c48109b6130a6dac1eb03be36d2882c4e50a990f861f083d70985440e86f818f220305bc01043f38b5e07321f6c3f309620fb230bc38b092616941d446158c2e185428b50ff87fe145c30a843aa1fb13ac0b050fb89d6058a2eec8690bb722f442745538bba154c2ed50f982e643de42888ad0fc543d629081730a7e43ce3f090f1917a21a2877c3f7081d43b60d181a5043d43ae26187930a2d21363d9884ca1d3045c0b04439876a10e2873c6bb057543966dd8dc903de3732337c619046519b6337856f0cd9438e276816282cb1cb42c0415b82ca12d40ad50e1814208c286fc13302da063a86ec6630195436e2cc85f8a1b30a5c22e80ad01c5435e25e84b301020fba86ac4d9065a1ce2869c535098e146c2a04b9f831229260b6811a946f28dc5cf8bff063e2f0251bca6d14920c7451b4b9f86620c945cf50d18a3a116c20750cf8a6a11942698544a19b147429a845b2197134c29e4099812a026428b50c981e60ae2863c03f016d) (ReplayFast.packedGroup 6 0x25486343a587160e921dfc38d077d4d160d3822c845f069c11742bb83520aea15ec1a905790ad60d482b4856f06a415b50c9835243229a1c13121c5456e3ab915aa4b70d7492d51f38e4a47ca89cc1a52271028e0d380a2a68317143a252218e8e1d14942871d24414cfe3af875d0cbe45e48eb8744a67b0edc261533b8c4a3e0299cc12b2197134c29a814b240a432a99bc4e9266b17c43a1533386c2471a8bec72922f94cc63ab92e2a65f18d4921532d876a130a995c6bf0e914ca61ac922a9f6f0b441698fb6a64f0f6c261532582720c528cfc6d5233d4c8e274928188da1542445c53506524a02414c88b1051460636a9180a643230c422c8711089467e23d852d233d4c7e42a88c2a63b1afc3a25195875a43bc1e79195107d4c6e0988160a33f1d9c085919ea6331c7c3a3874b0dca45e28dbc535236d4c5e1ce8580a4a713642969252a30314b48c045418a6a150298ac32b0e221ce2989d1e302854c460c9815ea61f1c3c3a8852d0d9a22ec3b3530d91521cd2985c7430ef2171430f868ca613117c34852178346485a953c60d0c7921be5af886f160a2dac14982a3254e2d8a982c0f923e14bf68b0836aa517205c1b7475b8eb61d642c0486f960a2d7c437928b09da137c27484e525fa2da241cc8ad10714aee95d8744a5fb4bf419d8a16a5fb14d450b8b6116ce01cc08291b725eb48140a1486f90de4a2c3ab871f0f2e197c32d8925125245bc3a3486f90de4a2c5af8b050be24bac1a38b45065e42123ebc7d7115a206c1b6486f90de2c1450b8b6100e64bd2437d28b16be2c1497e85210a6a2dc45b084cf0a8221bc438881f24fa0c8c1978b5325e62d12981d2cf06d11fa641187e8a5f7434c43588ad0fae4b660368142a5172d7c58292fb260a4c1c5b492d916da1d5c971928aa5b34c1c5b4853525b24c0c5b65305960a2d7c97d92d9160a285c5b0807304fa022c14d8dc8a5eb022c05d92f516c54bee9518b6916be4bec982875725c62c145b6928b8a6a0cf4916886f10e2207c9458b52a60b2c1498293078a6248fa982cb6d16d20cf429a9303a45a21bc438881f24fa2dc2980c2e702bd4bee5828b5f25f64bf69518b68a5f74bec3ab92fd16c14bfe191928aa5fb133c29a8b6d245a1744437887111624ba49718b52a5f74bec5b04801914e200297dc4cf0a6a2db45b8833d245a174438792f9a2c61cea97bc7e32406050a97ac0ad1b194bce39192f18dde1d1a977c4ed0e8d46b629c91aca5db1c8c3a552eb8dde1d12706c0ad1c194ba619592e78e221cea972c27f038e3c9a914c4e124514b8e1b09146906b212441a448f88f6123a970c0ad02ed4b7e056845b1ce94b7608192dba5320dca96cc33d0676288296bc52725ab04148c352d380e2039a968c4ab0e754b3e3f08818a59b183492152cb875a0f4a964c8490f7d49962959264a58f03e4908c4df24214b1640f8372a303042c8c052c38e3e1d1a960c10b02e94afe16581748f53000c43287a8a4531bec914466f834e19ba95ec5970b011266240853309314aee34a877aa57301b40a552b7815a2e1295ac0ad16ad4ace07c8174a56311ec07c8490a55f0ed48fc52ad8a5602b4073817b25571f843e052a98c021f62943c52b250d21564388854a54f02ec0568e4c8f93208c3e452a580ba032a424c8c910914a7e01b80b4846714e4387929e829b069c1194143829a128c0a1527586b249d2951c5312543064c928529f8c9a1a443c68891a376224294ec80d102d4a6e28084f302e94a660a39297a406206a908c48124214a5622785210a6a0fdc94887bf0f8a232444b884910da106c24f853ea52711ec265810b0da2149c2485291815a1114071528f90e64a364108372a51709f4944c35306d1498e29a922d237e498a44ac89711294a1e056817aa2cf12d48b352858e42177c3a1528389861d0c2f883bea50304ac903527f8b9a1cea920c535248149f613e835706e149ee377877b24f61d1a908c6ed242148d62669234a45312042999228a1cb3f8c10290e4a4f718dc31a9200a4f3192c3485277867a49ca93ac1c7060d10e62348438a4834904916527384fa0dc2938c10502e949be2409228a4db1c3c3a88357236122ee39c8313862622ea90fc52d0206487c8f08146a4c31364930524da49a1ce28d8c539236149ae3a89268a4a711ec0829252a4d31b348bd5267897e12f418a5265815a05ca8b2c4d121a61b448b2526386660db2915c5350a3e1d449155261828e451439c525f8216149c3689180862722f4454431186221304189525d8fce21c4461525b8e5648ea92cc13124af13840af525588f6494e3658490a4a3139c2a6524fa2c20dba8e3c50b238d49362ed88a8a497058c0af803924294926387918aa2f714d4268851f22f5491e23d839309192036464880ca48b22a439c48599192216425652438e4a1ca42c05241a37e0dc224cc4e1093148fe23684e30a9120864118820a47b2334425c897109548ee3ab8798a47301bc0a5523786a60db291ac105028d48ce0568e16a46302b4708522f868a0e0a916c4d10a421502915c789237a1502914c1170931489e26a92258b961cea29ec4cf08be14f2911c5b90bf948862f492190b01487e0818174a43b12a40a2521b80de0512905c5390e32482a90cc6350eb61de290bc59d037d48561ad921500aa)) (q (ReplayFast.packedGroup 6 0x10caa1ad3f710d150ce43493838fc246849c1543189fa104aa17c077025e3de2997c637265d50b625984c102b950ae02183a2a85313b4a1194278982057aa12c5f325d54d4e1d69352a84713b4a10c5f30e95226628d84c708a60e4c44c538fa71e1242a0fc05b03b550763998f6487f7031420d43f987f60fe49b4541b815a398243ec85f10f9506638f874a8f071e0c31954178eae505638f8796a82712c425f8160a8231c649c2540f8bde16027bcc4ed02c13cb62d483a89e3b3de479681e51e3950362608162a81704b40b1540987224d3aa03c3b508e950161c8848ea367136c8d9540380ae0872940c4e3250150061c886bf09294ffe9fb87d4a7fb19b470953fba40a4d429fcc4bd08754fde05693c6a7eb04ac1969234a7e70d840c451998726148c8cc848ea7e34934248535f80de4d7a9f7c04307494ee69dc88cca7db106491e8786a7d713040c453e98be61d129b1d363092148761ea83d3091648729f3c525020e1b5424853e582721cac1b08314a7c70e4407c8496a753135c35f849d07220f549d483cea7c31cac1b0879ea7bf104c9eec8430fc94f2e3a8870f27954f6e04293d98022046a9ebc6bf0e8d4f560628e94a5631afc95853d389a6041c9c452078922051435f84a9240d4f463a88786a79f0ce40a393cd89561ce29e5c64b0f0d4f262988548a78f14ac3f0881502e64f1627f840ea78746140a153bf909246ec9df53c1a5261b4492646bd8e4e0acc35e53bf88324ef627e8786a77716041ff865d08654c3e26c8339261d218e30285850bae18c44318880a773212c20e53b78ea24ed63878786a28b4e8c8a292e6a76700e404253b186b21e229d7c01702354eb61ea9197a32e123207bc13501ed4eae04e866ea75312a4399814aa74f490c3cb535f8b964d7a9d2c0370172003c042535f87aa0f4c1c884a9094e051439a80f926bd4c163878788885f1afc98244038c2a10bc20152e7865a4b9a752c64f018a3a929d1c12b065a052a9d0c70f24554e7e1d6841a90b7175442d8880a73b00f41d1539b850a03929ccc59f0c754e5e04980bca72b13942a453938bba12329c8c7710a2d4e3e2ed88690a814e3691e8418a717210c42953898a361b449b94899891e176c434853e909b213444c53878e1e4e163a88788a7074a6c3b34eb587263ad29a7c4e90bee4d3c1f75381917e1d9a9bfc70b26fb17143a440f7856203da9bdc5a507491c26298854e8e071c242b48702a48b133436585250922461c2ed84ab24894de62728550a6ef0fdc20d53758a361b2c9b9c53f0bba12429b8c5bd03b54dbe1a8818ea6db187c3bd536b8eae1e6a909c52b020a48d41c99212a6d31ea442e53678c9a1e329b2c59b07494b46901883f09b24b4491a5363a30a0512887c1cf221d4d669ac8734a6c314bc26d8548a6bf1afc24e535d8d9643529adc0490b5207129acc4a707994d5e33093558eae1e5a9a9c3f708314d46290934ca69f12f43a45339892a47c408c83a4a5bb17dc3a252af897a1d2a93ac047074948b63268786a42b19341ac878ca42746142475207a6820f4a8e8c59b0741464e3918748a31f0ed41f4517586524ce289ec86b269944ae01c803d092d447e09d805980b2130a886c6bf01f2126a87ac849107943a637191749b6b0cc496e48c989da4c6245ec139242922de28f9192916b14d490348ad8a4e47423d1c2c50f451ec626b87b0915714d487a48a78e3249d244bc51b231d223e23492ae911314d490941b38b2a06ca442c52d22b121ee29a922c90f3069c88f4877834e44f243ac58f225521c60f48db4855306841544865834e4432116c1a5045900c60cd80309047138487445458a6a1512156c1a105590aae0d082aa855f06841574229833e08a21cbc387072d0e661c3839887370e1c1cd41b1833606c20dbc19b036d106e29b841a892311ec248448d88f612322a1c5350a851e2629c87888f1714e43c547878a721e1a3c7c5390f1d108629b8420883f14dc20f44198a6e106220ec537083906d60cd81b4835f066c0d747fb90461fea405c82310151f1e43887c68fcf21c43f347a5914e1e9242dc8b710b5209e45b882690c722dc4444843912e210a3e2c8970f891f2e45687ca907f22b44554809915a2022419c8bd1065205645e883e8ff322f43fc40ed919203b23fec8c90ff91eb640a87ac90c32054442482f902a20ba1d9c86507651eee43287ba8f9f223c3e7485f916a217a3d0c8b50f41158e43c856290bf21d42b1485d90f6158a42dc8770ac5140e43185029067218428144ad90ba12b2418c85f09591f2e42d84ac876720c41d947ad90660eca076c7cb01d9000e3d680028f4b1e9400141cd833a073229ec5350a794d36269853f8a6a14fa9a5d3450aee08ac00b82baa69304b40c4478d8a721e3286ac71121a94bb627692eca3cf06a48f348878066221a891c1a5224544b60d3912ca2270694889514b834e452a41dc1a71075372e0d48dca9b8f0b7c6e342b985be0ae2873c1a921cd07160d181c48387068c0e143a187160e821d3c38b074d1af624286bca1c3069c87040f7890e03da0dfc1a3037d07060d181c0837b068c0de41d9834a07620edc1a503b508ae0d3822a83af06940eb41d5834a07520e9c1a503a51276240849c892f120424b449b8902126a201c38f08050e8e1c583a2a68f) (ReplayFast.packedGroup 6 0x62c09b9100a9cb0104a5054e38126032a9fdd3fb2469432e23090caa9c311a433086aea9bf1d8c0579430a0af415c06b8e74a9bb175c43087eea9b712d425f83eea9b343548b191b6a9af090c7cb54d58aee1c12a69c719245504ce0b681330311534636a8896a71f146c9c743138e720c4c3b6536d802e08ba054c4c70a4e116c056853f115621a427f88150bb6104c9b68490814f02a405354cf8482091c77054cd825622d2a65c3f708394f0626593c0a99314443cd54c78a62518691d87570e4a1df4a30877ea98b132c26a8a72a9874fac2a694c1896612d48fb53eb8a1614241af93eb297f0d7c3cc524d8d964932a5ec1051d7d4b56293812b25a952ee26c806f27454936926848ca30f041c8c354b98aee18f29c5c52307264e2aa5bc5250d9646768ce8490a96b08aca5554b38c5e1da2a58c4b50a9952aea5594b329623feaa59c235048238daa58c23b1c8552ae7d094ab1f2952be11a8243203152b611e9040a95708dc71054a9808a529e2d381c48467172c11943e589a20f92865c06f219546f627985408b6f46f429f43e58996136454543d987ca0f6426145b58b6e16d426154a58a36124253ac4c7099a132453a4a8d951a134c66a54058b325012a51d0a920e60b247e554a18b460712a4fc12b028d52761c9848ea9374c7c8ac54998e72458c29f549789b220fc901873b0956051aa4ac007045d461e2929186a9270e4ca24549188d6153aa41c4cb0d9614949f8546d89c6153297dc3b508d20fc296fc4650a85048e0918b66a43f022c6c65207a8fa0fa28c6c31f243d2d56081948294370e4c738412396be0654091492ba40648d2091c123142d184639191888bbb177494941239256286c5528b5f0c222d545b481051436149c9038123231a4b7a091c345023e51b40828ef8823f048c004811ea5bf0d6c903810528f64b7c97d8b04a8db2db419c8b44a5bf0df4a3d877b0d4a2c141a080bb25be2e02903c72323120414293920716c12d565b48b5f16aa51b2a47c45b015a22aaa44c10511692d56a4481050a4e481c5aa86bf09224d8c2ed806500da21a4582853f053217cc21e845b21da1abc35882210b7a1834497916e96ab1d142f985f1160a2d54036917508b62dca308c61116d524ae5528611142e2dac4958b6ea40f01bc4448461240d48b627485f107d124ae4958b691436523c3919189020a149c869886910d6176c41c920309221afc3a285c52459523ea478b68a30f04ac36a9186a91f041429390d310d221ac2ed88392406124435f87450b8a17cc2f88b0511162d54230806d24394cfe38f8799267e1e72495c92b16d152362dc81da9257434c4958868a9171ccc73b461196be0654308536d8d7e4db28f1d1e327e951be8d087668c2318445b3464982060ce445a464782060c7c45a4611942e2da45af8aa5143651bc308925b0c92149c08290d310d2176c248848f0b261b0c323873316e2434c436889508ca483a323d0d310d221ac90187e110ce041445a814325a212ac09381290052171c1c391bb0a4e2dc449181750a0205ac3c387a90c8d029e05680a7072e20bc00146498c922db2a37c64928de2a92907c285241d21e604e8878a91304ac5a9546f96d2285ca36d0d310d6480c5b693f516a550162cb877a8c932d7c3088aa514361924a0290d316d1501650b886b240620e443485db0e46149c08284910d7e1d143a385c509d248b6a378b61245a4872324cb69142e21745a990d310d2149c08287e10c9205d242ec35f22b51846552885d280a2d9a033c61100ce000aa02cb6921a621a45b78a171257176ca44485d96ce285c50d8aa510ba24ac5b44b798ea2467a495cb6f16be46dc43481390a4e04142ed84910d7e21cc3e4886b240620e48d0886723761c8c2328b7916e21d44916892b028948b6036806f160a44c45b04b79a58651b42748b6090bb286c5528b690a4e04148db88690bb6124435f886b24062d4c095888b116a0514582806f280a2d82323c64710b924ae255922c8c9305ac0b48501020a149c8db88690bb6123c1c384910d7e21ac9018867237614d423d812b111622d40a28b0500525014037806716f224ac00187190f0e2164324864b0f5952269298b6ca30f0c7c8c3548786724592a42c3450dde0df4a3fd47f0ef5481e434886b0bb620e49019206a9070c7c0a352b986824ae2a40c80d0fa551fe3518744a8fb00f41d4547b85320df29aed35d22c6434aa3cc07101c951de3e480e4a8eb184c3205473818a107aa38c51b0a7d51be5b0846116d14ca638c9328a8db01bc1af87990e9e14540c780c101ca1d9c3b48683243951ae2d991f4a4171d4490554698982063a8a2c06f0b964512a33c7990f3a4b0c3a5875f0eba51962d985990b01518e02081c4a8c3167c382545f8b3e18342c0545d90ba20b41cb545b8bee1d2aa2cc4ff082550160328141280a4d3a5c6c625155128760fa903c9437287450d84d31719287626684c71439515e41787eea09f413c2458ee4a8ab19943318580a8a747c424a8779022a16841d254518042031e0b780c7030d513e05686251ccd51361df84c2a8970e4c859538b891a4e2c20a54498a4643bc9c5848ca88f211446754458726382aa21c5710e0151062d283a0a87f47a42a046b58d6a1c02a1ec12f010d50ee1908738a87304c40b15437876a))) (q (q (ReplayFast.packedGroup 6 0x83c10383f11f2236fc84b8e508e5348ec921875724761e6c92d84f511561ca439281d517a2004471782bd201938be91d84c11d26142c0c74b57800a004408e4aa3854a22ac3ab879b259a1d5c4558aa324761c943cd877f0ef614c437c80bb16ae425c492892916c62da4a2a91cd08b611d473a4b579fb222ac3ab877f24b648ec3cd8b570176142c2608e2f09ea063a5adc72903a92d5e3ab88ab154648ec3cd925b1cc62d5c3bd86f916b60bfc05d8b531fb2098c71e506b92aa255c9214b5791561d5c3cd860d16ae501434a863c96af1d5c3cd860d11562a8c15290a116ae41aa850d23b1cc622ac8ad925b21420bfc586895512ae2fbc99785cd17d94dce00d800d01792d6e0d3861916b608ba731c8ab0eae1e6ca0f951d0176398c05d8e6d212f2a940568b629cc7425c80a823f1cc54b36966860d0d324dcaa0fc7570f364b3434c860d11560a949b9caa3053a41ae31e900d83761be41764fb382aa020a5adc01b24852d66263937296af22aca3d4aa391563ecc2988533201a48ec385915b24b62d14a0f906b15462d5c5ac80a916b541ae190906aa56b4ad4551552d8f9221caa30c1910311507e62d8adb187a02a462953d3815a039a97cc32b25f14b36455837c9f6722ac91d87570f361dfc306915b28c24b347d9819106fd4b368068924a10f39a411d901ca06b065c8b450318b4e06fa7ecc0ab1fb1403605d88ab24b6421484e8e6905ea02ac55f4fd38da23f4a7ecc0af15a13ee61448b069dd7091c7ca40a9821602a2749c8ab247612cc3ab879b22b651843bf8dc5259922ae8ad8fd916da09e481888aa9d2302ac56d48ab9fb24f4c775837924b60d14a77923b09821d5c3cd915b16da3a44814903515b60bfc7ee84f506f23a4c0ca8191031e316c0b38521176629742698103262602ac06988aa9d2348ec3ab879b068a3ee492d94ef1d224f4a7dcd531201a452c7dc4fd99dd60644a0f4fb99cb209041228fb91fb2421aa0fd3d3068a54bca9693d324b60d14a7787570f364224748c2511d213f6630685a3283e0712748d51d20060bfc7ec84f504ba3a42a98c235047208dc7dc908729ca39627d9c4b30eae14cc6e28fb2aa5b4f4c775837924b60d14a965031a4b60d14775837927a653bc82682f5206154b6a96952f86420cb4514552da9de1d5c3cd9029206a0bfc7ee84f51d2609a4a8e8ff8aa4f026486353d3868a496ca778eeb06f24f4ca93952ba06240f416282c30582419477294a91f55371629986f71b8a1252a94c7d52a2b1f840b84fb3aa2a006c7d95527a4b609e45a95525a1e605daa8dc1a3034e3e6aa89d16b0a8154460828ee4a7a7496c1a28b989fa74a4c085885710160b52713ce271fa609147d44f1d9f5638a41228fd49dd74f4c77595111e3a0d143ab879b24b654745cc9513222a543c70b8f81047e3d22a89cb0d035a0cdc7e053d39dd60d1492d8b991dd63c74a89923b096645a41a284c124b6540c1c095250426058ca8d8bed17d628f45f4846527a554967b4952385823c8aa90c0a30c3243868708516aa3714cc25981a329ee07142b3856b2a2942b6810904d046a08e411b8fcf215a5394736550385320e02775cf1d2a2648ec25983450982496ca8d83812a42422417b8eeb2a063fd2a90c2f51ed1546ea89923b0e52496c0ea951f1fea0bdca8d551f85fe0bd47f7551d8c324d12a8dd08905fe3fbaa8cc07d00ee0082a8bc27b1ead5456299875724861bdca8a8778aa233c741a2925b168a2d4c1908f68aa1707c47c352f989a2173497c8540aa0708340b14f1da2b62db48ad923b096613048b48c5b15b60634060818902ce14841c082731e3a3184055846502ee4aac0714f1da2b626244c387570f36496c91d84c1031a13d49f586612a064cbc14c869d0d3e31243bc8b23089e169c78e5165842606f2835cb6922ca2d9a7c8cf9120d608f411d8e52a0d73ec411f8e1c9f23401c7c882471c653f9e7f3906b205a08d47d8506b847208f47ce5067802e04827f3d0071fee090c7c84e979d2e419a7d9c4b3283e544492180152a153a5e13182691fce13d474b4eeb9dd60ce41968b989dd728a41908a3c9d8741ac7758fb305a23b0a775c2cf059a3baa835d06b1dce0b4c7d65515896653b424a85a12a21497e265925eaa27496c1a294ef1ebd544600e801f2485543e2d181beaa1b00fc090541f8016003492144f58b7a507a0bdc0ab16d105c60b884f502f5542e08d80210716125aa84c4d10a81541e29986370dee1de2a82c41d09e214faa81d5030f361e7439491f4aa07196c32f924323ea52faa80c5f525f553fe28e853ea9fb147422c853ea9f702ec70b520589a611840378545240a4e8aa7cc8830bad53de0228049092d53d62b985790cd52f460ed87290b7a1e7a217c83f240610ba182c19d03420c125a7c8950d1d2d1e5a786270c4a2d1a5a7cbd10c522d3a954c4dd25f50f5626c85cb00de052c95483d4a9e713640a3514589b24512217c4d9085e4352a78c4fd083110be2178146a88f0fdc3258413288e1e1aa76c49529da47c2a77c2b70d761ae43cc54ed808e046a35ac75b0d6953ae00280b6880345240ed40e1815a115c07043bda1be10040c791030a260ef421a4401897e04dc21a84010041096612c8f30a9d300fc0218496a71b19641d683f7271a1e3aa73c133031a) (ReplayFast.packedGroup 6 0x56163668766ab070a0c387864d06ae4582a65c64f299556062718467234955fe148828b16094a761b8929d060555f63b4943189e650c2abdc4d9067e1cea5e1cbc30d9a1b2c5de4bc397861b446495579845e159c0e25577871a120c26155758c521a3aab9c4810a661d5c04c54278966509a031c12f00c537ae6fa8deb048637baab8c1a9034a0c5aab7c4b9090a0aec18b43b98772018aa58c90b121a008247dc8fd11f600828cbd1970799158e40185628e6f1cdc250873ca47b1e3491e94caa95b062c0c6850b2961527627184670a9513e629c91bb10b213e498253a38a4652720d8c1f7036141ae395906aa5f31c4497c50979fb2425a970c52b25c12d560958b54a573136495c5225899e48929c4c4d1271146662649198995b1b5445b4ca3994632b27d9c0391f652e4e1628b92a42b1c6490a4b598a362d627e4c2d11f914b9e11a94ac951b0f9454647ad89b24b9a23fc4d9274503b623f80ec87130e243d643b387120eca4a7c345129d124e2d28492aadb1d448dc5461825a51828b2c03b22c9531626c94c4aad7027411553f389ca4b0a9f3c13927e506ce26693e68337066c0d94875805e21d2a9cc4db2a7140d62739034a9870654a6154a985d252a2ab4c5312729559e8839361084e10c42dd846d0cd53f160988fc4a9e3192ca78878aa96f14f422f886d112a1a4a9cdc1972365229624088a4a33f111c1d684188857441c2dd842b0cd5100e28b809f080546068c08501233d4676037939aa0ff120c1c684ed0e3e130a4e4d0811cae103483f494f8dde1dea49cc92f1272272431489dc928b46744a286cb129d467636886cd13a5271636a919c9263131ca5b492f925e18943178930925f2714313892e8ec7232c8d08762a88f110ca23556589b614bc24a55638e3e401285dc38b0af615ac2708497092a045c380415182a2130a85cd0b920a219e485d55619d863bdc1608ec8aaa319a421d54db801a15ac438c213038107f60fe955110e23e2c0fa8dc0a02f536c87d4e519ca2405aaafd4f52829557614c85f30441556eaac900f04863fe2aacc235047a40e2aabc483071a551e3959546aaab210c43655539c82397411c8e34a3f30e3c1c691f8aaa307f46e68fa503c63f8a916c38b071a48b2a92c51b2a4a41c2aa7c4ed25e5553610a952eaa97137c24b554989da120c1c687232a8f04c4261554582720c62aa1c6ef2a8313b4961553f93460e4c4d3553d867e53caa43c70f290d54ee3f091a125361daa8c7c469231d54e629784968927124c1d3540f8bce503a456c4cd11591db6272871f28cd1d963b284f30ed94dd62689374aa6f001400780b88753010c2d083a8aa6b076c10f5143a2860aba8b0c37122c21e32a99c1a7045e15e40105531812e08aaa97c59d2a1701040e054efa51e434aa6ec6b3055d531e1738746a8e3167410b803b0381076610885b900ae0762a0fc02d036d50162de81d481ef043c07b53bf80b6074a9c5c039010d4b3602b81d6a24b015c0e9511d80ae43762dc81d6a143083402b85bd03ad073602781cc8363162c33e85ab29ba06c2843c05700412d6e37a8b5aa0e3131ca38500d8b7a444a802c4ed0e953f261668fc89fd319643c5444d8c9e113420e4fc589ce065c0af4cb789a2133c65b4faf806e4e5a656ccad194e111c6604f91859a0b0c7ce4eeb9dd60b341618fb09dd73ef4163906899471164226845f194532b6220845319593a5e23c84329d27137c29986ed09290f8e1f1859b007a0e9a5adc4ed022e2d6c24d4e6589924e2a731c5970b3e1d0a727c4cf088e14fa04dc0f101360082717c4cf0a8936ee26783ad088e19642a293bf10cd36c602d8bd0893f2334467884b23d2106424f853e9b5f390c7d08247208130362f7874897271acc88e4b5b8e4604c4551c74902c20e9601e859b07c60e92455c6130b4618f2392c9110b96241a37cc31f181902a691d872511561be4054801f1546496c15e9072969f071c7f1492d820a222a3bfc4d10efe151247bc89510d91dfe5a7886c8df3069c0d1800b003206a455188ab0172393c49688f7015a395230cc00b003202d20fec1fd03ee07ac1018dae83fb18640fe81e51b751866a858db0815322ac054837c817b002405b40a9817a18643bf80bb1cc648ec455872524b62d6c71786f911561d5c91d84b31b8a2a8c3cd915b24b6531c5a280a91caa4ad41908e97200502a65588b81172602a45c84e2f817a1864731923b0e4a496c15b923b11561c9492d86f98df21dec2d18e2f0539398e3ab88ab15461e6c92d86990ef61be4a8e94ef200a41bc1318fe88eff186405d877e9c9f3ebc802823b1c9d1dfe455877f0b462d6c8438fca9ca33f1411d8e649c5f40346dfc2f101e60af25adc7572a3a1e6a3bfcaa311561d5c3cd925b0ef61be42d380bb2a3a53bc7c84619a4761c943ab879b239a186414e47298e521dfc71b823d1c411dfe11f8eea8e53399c7e3823b2031186691d872511561d5c3cd92430c1a1dfc299877b0a62142c8e69455154612f426084b324b611d430c82b9042608541f88dbf20e118661bf80bb0c3218345ad8729057a005c86e818e8e530d943944b5b86ca004415e87299f22198e0c88122817b2a8c455923b097a12cc3ab879b24b61ca432d86630c1a18645ad877f17a244942988005001e015c05e837d08ea)) (q (ReplayFast.packedGroup 6 0xda22f2c5ed0bca47d2a3cc29128f15a2628f8542ad0f17bc3a554cb8886532aa52c4c729491236263848ca74713249d15283a50a4a0a217c32d085d487626b921ca79f13649e754538a66514aa9dc52d2a7554ae15f952aa71b10fc9c6518d825646329d6c4c92759484e2669212a6c713349b15195887e46529fcd3f90f395a0626f9680ad0b17dc1f756838d6e1c1ab40c6ed22d94abe25892aeacff1b54629567d841e0a82b3dc10716b159e626e83eea3db46ec8f656778ea20c748fe4e21848a3882b3ac7210e9559ce4338542966f01bc59b56718ea21da2b37c5f3044559b635f9158acd70c8c1b85613ac261b62a78c78d094e53c2b34d1e92bf5599e30a8668914f0ca44534bfd97fa0ca459851d780da475ab32c6270ed145d60399174a3af0ca40a54c0da3ae3032aeac5e90e8928feaea8a2b064228fa2a2d1bf0a89598e199833f145d17ae199833f147517862f585e10b01598614580e2ab7330ccaf38b26a14756e4433501ba146406c11c9042acbf147c8ac511fa23e021a03cc07921f9597619f8a3cacb743c43b447cf8f9e20aa246c51b091959661458372acaf01940b045f58bea0fa2b2ac8271101594e0da82488d270a3c3495651851e55d2b27c6cb0e69593603780e4ac971cac1ae879ca96f172ca5b56498776130a2eec5dd21a5110628e8440ac8f1384a1c51f3a3e64732a06c4b328194ba62e692e8ac8b041424856438016007408d564186723da2b1fd1f1093a13743f954078a36041c3689406ac7b0024b1dc569057558e611e8f3ca2fb46c486dd62d06d917e68be85f921b61de2249c047092558de146836eac6b091c7a85633954a0a3456c53098b964c229bdc49726f647c2a1fd43f103d58c602281bcab6b56d452951bd89a246f2b17d2b323e146f640b881f237647a48de431b8352069418d562d90321f8494d562ba1a62b52b14c6fb22650ee635f9132839f073c1dc42938b9a0a4c3485627875a10fc1e756258d9a50eab11c03f0239497692e8768ac430cb47b4561f8d7e126ab0ec8b123d25802b0dc61f2aa608fc1228ff8938b14944e2468b912a1a2a9acc6cb26b158661b792cf02ed585e57e8aef07262bda8ded1bd26092c5e19e8327162d585603e811302b51d36403874d0db9584e42f889cac2314ac0598176ac1f03e4a4b4f7d9f0a3df43998f68ac1b1164529559f8c4a567a2abc2af0aae06da426c64f1099582e0558176ac1353a405b56078a8e198423585070a1210cc25e8796ac0b189429680ad08ba05dcabec7e50fd2210c462957ca6a710fc9a9560387ee4f74207560189a257ea92ac52524a957fe3658bacabfb46fcafdc51f0a8152662689498909b1a44426841eabb74a3445953cd89464f3239ec73d052e576aafcc3652bef0d247b8513b892e44ec8f855f5a4ba05daac0c3912b0157ce96783728e7b172c26a883f0e7a129c91355f18d9a3dba9acc45526b14f7e05693df25c157be1938333067e289aaf5c3932bd557b63e48856a6b3148c1c985cb26b157ae2658523091954060409500abd31cb499e535989aa4d62189c7110625579e09895e5810243f2af1c5292965578626a85230726123439983ccabbf11ac9b055d788ba02bcaeb8832abbb138c233854886d709dc1b55359891a214c2ed860111524d623d9c7b30e7143be22290eeabb7206c1b9513389b644caaecc4e3076a119c1f555d781c61f2442355d586720cb45cd558181f254e2a00c4db29d252e2903c467076a138c903958087ab11741c983d48e7b20fc41c873d28020f32ae9c81b06e1574631093689067117405786290825151e330846b2922151c2a444a5894a20ca4e2c1071389573e3a88c24ab9b1c4419387388bf3165c2fc55cb850e0dcaae4c6cb0ecd09d613a903c8843212421055c78e22136440b881b101a20fc901830321aa0b2c0a355c58b96115434854438aca510aae1c56b0af61c02ad0c5652b4157062b9857b0e5e55daaa8c573071a15e41c79550ab7f4b340b145758ada15d40d281a30bf208729f8c4cb27e156f6109950a8e4f0c641888727057556ee0388a08ab7346ec3c64f2d80923cb201ec3a307421fcc01e859b044556de34b8796ab6b0e4c52b55b380de36b2ad8c04503851a4e3148692ab5f0f9c2ff55ad808a52826dfcdbf05d956ae07982baab5352a43f99564ab4f074c0ea805f229152e626d913326f654e2278d1bb242910562b494b8882310442788414ab4b46ec982536587ba4d9292ac4cb24a9568e31f8f80ab4315bc31c559f8c5e2e52acec4b3096a0c522d0c7510b415666547839314f5451e1ae91469ecb56647b2559b8ace15dc37f550b8b4e542aaccceb9028236a2184c309057904d61888319026a0aeaacbc21d2b12088aacac75118c9564e1608ee88ec71cac3ce45a18ec64e1a24fc59f0b421272220c3f70882196424f878ca9ff1b34a0354f9888253faa70c5a70385158e1818307055e16c42b1488f8cc2223a2e8c5d1163d4e9e1da88a487670ecca7c488f911e538428883ff0bd64e9aa01d403044556460378be2a807500c042558f8c5e02bc209540789a21504435883f24064f3a1f6c3ef280e0fb2a1dc711287556361c990b0a727114c1c993930a7d562e21b843b076a11e2ac4c05703b5537e8d088150a5218bca6f54d58ace5352ac3d12b02b9) (q (ReplayFast.packedGroup 6 0x50aa64c10325ef4bdc0b853f9a9924fe2bb0c39127ed5d7e293810502e55d762fb83f0aeb713940ca8550a25f1c7c8975759832a45a2babc44b273d4ea629580ad21dd04fe9d480f902860514399813eaeab14cc28b5435ad66116ca1a5753a6ca1d129dcc3f7277159fe3a292ef0b8a59faa49c4d50d96524a969c28925a55d4603e8160ae9f03e4932528f90f60cf4947574da2e2150aba5d65701c95d2606080cf031e5d1e1a8836eae8b122c3b357438156039aba0c0d706e5574e90195d28f8f1f1c40f573f8b361d0ab9ec4e926590fc627483f0ae7710a43365333825a4ccaa34c5a728d15ce60d481a506215a5e2c49696ad5f0fdcb57841a90230b1440857378a4a1b2c92456838e4613b497687470b325a0ab9ac08121f55b0613f96c0acff509ca0680f900ca4662a57c33b020a01cc9e152f5a5ea15029bec6d106724fc2870c0a30c2643829b1d1c1236d4d0e1609076a64759fc63352e78026006406552cb890a0aea10cc21902b52136062884c93a355fc5af8289051e2cc24a2c94513a1027e04f80caa23f54fc4ce4059825e01625e1cbc31e2d3e3e11f8f8e97873cdc11d8e0093bf2f0c64e8c910daa2f024e8c9d1129a1b544ef4fc7875a14dc26b847b020a149c9b181450d7e1f4c3ec88590c021c2c9be92ca89df04ac5aa81030fa61f5442c87e109f613bc0ba4fa1a68604c48e580390e46139c88294232646141488f4f959f2a52bc9738ffa9f2b3e847e382391f295cce34e97029f6f3bbc7db9082ae63085490b53ad88ae0e4c9d6465d8cba50da960c52725815cbe276871f025a064c92885050a12142c26194150862061a36fc1930dbd5cb6276945aae571a6cb814811868620441565729804e161c1e4848b07325956b2a85d8a773196406293b90f0d5c162989704ae4f1c8c18a572589a648aab91c131062959962969664acd359a4461572186a24c12b8fc35f032204b4a30818d23ee5c7625996d0ada75b4c0c6571ba65e1a649aa5719a1120dd481e51ad8ea246b293dc4ed24f55c5e18e836cae2b46dc2788866ae271c3cb5353a189a24e82b88d43f06dd5c3e35f8884ae0b5c14ab4570d864e48dab80c7512df95a7619396a284670a0c11953338326139cb80969ca54b064c27381390e560d849f393332d3a453c287854b0986109c952570b867e560ab84c71906aa45f2b83c06103ad5c163ab871f2b6e474c3bc5703a2f21d74a0a5701ada20622b7fc12b065a051ab7ec32523f95bee387833f2361151619884d30a8a0db2895d12b26f55be6297912b29715bde37995bb8b2e1d12a2ec38728b9450e38f879c836f15542ae9143036d127e24f849d23e213749f74f538b72444a59bceb31ede0b447b046db8b261b6a539c5e50f3d2286450806d166d2286add8a72878f101c1e3839690030f741d046df89ce154236dc48b224e228436f45578916449c45086da84631fd411888010aad3a3630382288bf71a8c2fd4259adee3d4c12c8e8cadef5bdc130826d1e4d5bde744825b1d095bd66f486dd1c05025605a8095030d5bce0078007010d5bc6007800701050436074810c855b1acc15641b58b1606d239ac2f70e693dce7b88f7306ea3d5ab77c1392d425bb628a818ea93f0c94a4f523989ae48e2b75c35f01515ba602a938a9eb33ac48f38f58adcf0d6c09c9461032205b4b6887270966444c18a857105755b960cb9250a7874f0c9d15603820e4f0c0d9543d8a5644ccab280f90722580c0b847ab82be50f40ad46dd81d2122c359810d0f561b723e7c10d0f9e0e6a776ceed059a0b1c8364eed9df20b0477656e39d7e0b1c7af56e1adc20fb423c4fcb9f963c0c1639072adc313a42728478adbf0ffc21d56dd8022005c06556db89ea16f4a7a866d0cd64b8c2b391f495e3146c28e852115e14f7620993dd02f15b6622d80af2daf5acc8b8d52d01c5458e8b891328e6b1fc43ee81cd0ab60ab229ec4d10b9614f48b18734adab0644096871f23ed5b4e27696d182c6057c02a803901355b3e01d96cd8b3a070ab65c487090204829c8c77727215b262bd800d05760484a138314ab0f138408a9586ab631adc15b546985d256c21e5c5850b5e0f2c34085d69c43113cb444db1a526042c6d7c8570fd205c25e8c0070195128e6d78e208807100ca3443d3894612a41e9413797a236c409b818e827f135c254813f07a549be270926ead8f065c091569f909246ecb4f56c589b20cfc39c43b981f20ee2b61c35b06fd519e1ae872b09be519ab60c1c704e15756390871d0b0245bcaea56bf8cc2505ab5ec00f03ad1c06383954b0e015aee16b969b0576005cabc4fbb9f3e3eec0f58f88ad733b141658fbe9b5f5ae46d782411ccd5ae612382431c8538867e38e211b5d51368a4944cad6f0d94af78a36ad6b1c64183461b8c364d12b59c51d08b6150ab58c3f7088a031420e96afa5924a42b56c5330eae1de2accd59915055aae7889093059a3f5ab54c481090a1c1ab53c35726cd5a961b1969ca33b118c8ce564d88c25932b51c35323a95a86395879ead3f107c20e84a72779458632c835705024582b4ec12d03260632b4dc009000e08bc2bb82baad3300942c2840d2d2f0f241cb569586aa493cab656938e3e508ab48c297251e4b7ab47c4a123155a36365917aad1702ec918557182621c8cab845ed863a) (ReplayFast.packedGroup 6 0x3d5439997290bb23ab444082e31ed9013e1cc804f004a08fc1d982071bfa01d474243b38f723c8a1ccc025047e1ee413288750732081c05d8dfa873302ec6fe42a7844e36741038d9a844f08341098f12839b3c5c7008e8900764e5a027c1dd004a08fc3038239033e1ee4113826504ce098c02780ed1eae084c79140ed9b3636246c7807580824e5a027c58f070e013c1e5887f1102220c3f8885f0f42209c3dd81cd08fa0f1cb4b839900ea04ac15387150c52101426680fd01c61efc3e2884901da107427b83b309590f2e027858f070e17642eb83cb0c525a5ca2e8825105e1c343f887a10f7a073403a812b054e0cb40718303101e1f0a2a9c8610bad0ae6019858f10e21b6c2ab882d0c4e156c44185d2804f1ccc2c78029040a009c1cb862f0c521b6444f8552804f20ac41687a711061b643138552804b3cec0138f3f0b1e00941e087b91e2a187c44382b91e8e28143db81bd037e011401d859d1d56367c80b8f4105a208140a089fc940b187c05d8e0685730ae42d387b70382010470348879e7a07740138f3f0b1e00941e087b91e2a187c3db887505725cc48b282071e8e3d046cf8f250e6616bcb2a85d92e5237fc4408eab00823db243ac61f2ef921c601991268f6f3cbc17180331d55009e01283c10f723c542d480490fda07140ee82bf1e76009c6cf94710b0608247a08f371e4a161434185af0bae3cf443f977b05ae1fc43ee8f471e721acc00040279e761ee478a8049004e3d1cbbd8f3c804f1ee478a80490b521fb40ee80250782187c3db8f25040e082cbbc8f371e825ddc34187331e7a154c3ff88831d561eec013814110e11ede3dc8f15009216a40e282bf0fda077401283c1009e21d47558027028201d43db87351e720b5c79e473581d21cd243ac7b91e2a16a43ff8f3c804b1ee478a8f5d140a1ee478a8887042a3d041038f250b5e21d42c281dd0c3e3cf46cf83c900520e4479d8f2f05723d1c7bd8733008a00942ec8dff11023db64138f6c9e5f0b8c1728eab1e8e3cbc8934887940a21d46cf87b91e2a187c3f68f3f0b1e00a47ba8f410b3a5cc4a9781c11c0e37fc02282e5081a3aac7a38f2f110d3dd63dc8f151eea01140de82e31e793dd643a8d9f0f723c543f68f3f079200a42c7861f1d563dd47038dff2d323cbc8188f471ef73aac6cf8f3b02b605041688a2c9e5f0b947a3848b1e5d3dd63f68f3f0b1e0104a8581bd1e8e122c8938f3d1e5f0b5c79c87a31e75281643a8d9f0f723c5430f97791e6e5ddc0208f3d1e5e54bc3f681bd1e823cfc17183c904063aac79d815b02822812797c7b91e2a187cbbc977700823cdc79e977b1e8e163443a8d9f03ba3cbc3ff82e30b3a16a47a08f3f07921a0c7b6882d110650742a94f6d80520f241cc84890242005c8634f2f8f723c5443a8d9f1d563cbc7aec7f31e7d3cbe01381dd0f723c5430f97792eee010479e977b1e8e16342458f2f105e1ef479d81410f4621c479c83c905ae3d042ce94629e5f009c3dc8f150c3e5de4bbb80411e7a5dec7a3858d224e221c1e4862f1e8216740e28f3b057e0b5c0a086dd1e7121d630f977d0f723c54a388f410b0a00ec30f91650b06084c2d385a91e8e3cfc75c8e071bfe0b5c17188749d735bcc05a4e87841e488a705c0e929b921c603a804d272e3a1a3dcc23d1e910ae681894a90b4e529ca3181dd0046012401d87b92ef221c4b9882071c163d0c75c8f751efe3dec7b28f2f033e023c1c385af009e01d43db87f10f42073407482f305723d72705c23f1d563cfc7a08f3b1e4a0f24b4c8141009e20bc3de80748f7307746f497771c22382c6c49731040e163c7078dfd1c0a0f242d7804f028201d43dc87bd104e21841cb86290bad381ebc28e069ed7122c7bb4da9ac723db243aceab1e723cec245802f0f4621d2438cda9047e367a2c1c03b10e10096a5487ff05c6160c2d1802493df02bc05589ee804b5cc401280451ed606f40ee82072caa08fc7bd8f751efe3cbc2d785d91102209c0578396acab3d0c7a08f3f1e4a5a641e485af2ca93dfe7bd83c91ee93dae02297831efe5e142d181c1042a3d847b587331edd3dfe3ff859d0b463dfabc1c23f2f063d1c3ff859d1e8250763998f3a9eff3dfca0e8f7aaf0b3db4bc1c23f1e795e06bc08dff046a37eabc0c241046e3c52bbfc0bb1c2e3d5c11b8f48aefb5de405d9776aef70b94a535779aef2091411f8f36aef33d0c11b8f50aeef380470882391bfd5dd6148966aaee702ac73055f3abe605c2663ccc7019e4e7a1e9c3d32471571e09595c6ac2b04b4b0a973502c6057c239977180ee043ca285245820a491259fc291167d5dbe3f6849aaedb137c8f85457832646ca217c12b085d1656274872328b5066e2ca839928ae066a89cd1390e89019e0358066aed74f9c28a93e08f5f1c8c27692ed0f5e1d1aba1c3ad0896107aa59c70f1c9d1d663ac86bca77b14b4a59519f84f25d0a727ce4f0cb2219c42491bb277a467abb4c52101560a2cba65767864e0d4c920c28124815d96082848ea147428c8db5321a6421da2af1d6110a02578aa7fc52d020653fab22c5272c894e0642885012701036e081833101b605c43f187e1240620640a180dd06e5036e06d80d92e830dcc94bd297028522ce45488b111661f843ed88212e815d8e2808176ae83040c19881712e82))))) (q (q (q (ReplayFast.packedGroup 6 0x5f45b58365154a21bc5b28d9f16d92d96140930716c201bc1ab870f067e45841b88b651036577c9018b67020a050a6cfc4e51a8f1c8ca104b778176425c70b417d82fa351c5bb8b5e9a8f06541ad94ac96ef193433982832e160d9409c8785053e2db4ab484e50e46418c6a484c30cdb1094336417d8c9a19cc09c87850a62368c21e95691b3e2d7c1ab82832e16118c1518b77030605f4271829f1a8e412caf4966684670d5c1194da38c9a19cc3c28d9f16be0d5c1418da303060a7c857973b208d368e14f8f569b3f14c40ca854f2e763e0a6cec0070389366e1ae872b0bb21e625cfc19523652e5e1c893a890232044b594b8b815a5acc87981709707045c24d4ab389ca5082554c68f0ea61d543c14a238dea44ca252d1bb1092192c22894f085470a8c5b084a5206a4a0431f8a2315522e7c5594a23817648cc5b144a58546139c8b4808c88871d44387844307ee4f2c32593ed094a232a151cb6109c62e2c1519169143219cc31f8a230c4a2e0a189c4cb0d960c4a5c1c9e52d16286227bd24f0f150a8ea368b8b09ee14c45cb82a3162a2e0a151cb5f172e19cc298863f0a5e3e047b88625069e2df40828d89052e3afc5c08f5705ce4b741514d89867e49125cbc6730a6218fc559933b15512e2e5c59281155d2e2e9408b1516fd13de5b084f716d6362427b8b631b36530c2719169172e02ec056845d1c1a119c5c5864b27f9366e5b1862509c645a4ad184f786ca13da6c4caa909c645a41b28ab309ee18fc5cfd33b155d2c5605d92329543047c75f4a0588d6154215cc71906b24e32026c2b9009920b641687448a8f0cc42a343f189ca48fc23685f1231214bc3a284bd07e127f626b921a914f0d843b1489f87464e740ad4887a9ee529a1f8c3e907e21694a3e4883897a1c749dd4881a232513243ac4c9072610fc1d6919690e30c9496a485f820a01bc9d195ed27a520be0059643297120b69b091332aca011c9b2482b8e46130a412d6dd030d204687992e0901f084488e47cf826244d418b47c3826256fa3dec7210bbe1d2a3ddc2e520611ac6390871d0d611ee626090d70102185c87e46b18d62517c35747b7a3c205123d5c12b114d00ce29984811d261bb4908874522a20e2c2cd80472c861c8438e8a490b021d6c01946dd8dde1b723d3c5710e5a0aec18a47a380724f6a386c53309be1bb491046dda8fe0e0a36dc6fb2d59181e26f874a8bcb574c91c45d98e3e13a42f2874a8baf3fb40fb8fdc8ba71c7c8a1946b0f3116be38f9703200916a61c991948ab75014ad3850d28290e8e02383a28aaf4f4c3e383688a8f041c9e144f7a50248fc2978122809b013455044ad89a62d5223ec4d3080b04ac8eb43cb831a062c2608515297d0f1e2349436876701cc0829198873f01c429193ac8737543c818877a8733137424a91f1073e2e7a15cc103057105268c281488617134c036827f089e031407287bf0f8a21244369504857304145a442a780de3f1a131c369237e41c2113c46d26c1073614080c5075a5aba076c0c52d5d02462a3866100eb1424a0a404d820e040c55640498502010e32c96b08083135c1d684ee8067183c3bc40298b2e1a5431d4025808644a2011c7b91e46008c7bb8a05004a08e47ab80490b52071416b87ed03ba5dec3ff823f0b06085410380bb1b1238147078e151bd2380c6fe82f70e660504074881080471ee40118f22804f067c048804d0f41008e0118025047e009c0198029140a163c012823f0472187c2ce87ff00825ddc7028de92e62050415f82e505ae3854701848b2dea03a403a40418b3a1ffc014858f008254bca31977b042a0afc16b8f4d1d5a3d547a58141091603a436e80758c5e1f3a019c023004a08fc11c83b3006636846c4954d1b4d00cea3880278176383a011ca05004a08fc11c87b900460f041e4802700663c5c6fd8d9b007e02d49cb96f31d0609941534033806602ec700403385c600ca013c02307920f045028025047e08e43dc80271d4e36447588de91d5a084c01d91652b7a022c04387ab05ae3af4a138057025e13b475787331d520c5c0f782f71629009e3dc80271e45013ea139004804f008c1e48025047e187c013977d0067459405d8d88804f008c1e483c1140a009411f823905ca009c7aa8dab00663852013c02307920f04012823f0472009c6d18f4d1c0a00ce109803b1d71009e2458a0505ae0afc019802307920f042c78025047e21d405d8d891c06084c3d1808b073604f431796f480472814012823f04721ee401180271e2e380402091152ef60afc1718f551d5a013c7a640278046281401283b3034608fc0138041038215ac14d8375272e539a027c7330571009e0138e0906ea0a6a013c26304d609a46fe8e13201a378a011c025047e1ee401380230052013c15380751bf64e5c1328e8280eb013c153823f04260994076404f847e08e478b8da1041207341328f26804f2814012823f04721ee4027855b0b5e01d478b8e011e4e0104104977b1e9a36847aa8027057e0b4416294631d5a3d2c2b480f321920c2c090811b09c2058a03ac04f0b5e156c5028025047e1ee411382a70766081c7958dfd00825dec7998027057e0b4416294631d523ca42b480f321920484b23811a809f0774502858f004a08fc11c87b90732013c78b8e01039a0104076977b1e9a) (ReplayFast.packedGroup 6 0x25bc4c88957120255b429688cb0fc220548d087d112d9380e1928e029d1f3a3c4b3800d0036065405b896d24662402747c3eb12f924ae495881a919b134c46691bf29f9246eb4f967290bb133c9a988491d1d1b768f48e2087d70fac4c445898b12216a1f5d19912de25b44c883eb10ba505c4b38645120219c614096b087d746644c883eb07163a4c4bb896d0a3a25bc227867111c24d3443487e11236259c36e8941020e4a1c480491b92da14744b7844f0ce223849a6886b240646644c8838b1d2625dc263853b1236255c78984e912d611c4ac6491ba3c2527a338c9990af6007caa482bd12ae552433843eb92de113c29d838b001a0e3400a8475130a3a948eb896b10da13a41f583e9112a17142fb808312363efc14a9279133146664b7851f12da466443487e1102a468448087d1871602b49d492e102e2140407c87670d7e122c3e88976a44704140b8521b81f2595a8fdc5f3263947860828900a3af0e2c83889771d265a244c84ea58a7625bc22783c108ee26144b7801b002a032ca7a8ea4a333113c1c58e2120e226447498976a32f21a40829514a2e30c94a445165820a527a5c4c35917114586192835326c544a605b89baa24f1914ba151098a4249c286bc35b0272032c0c649cd8d962732825c4dd1bd314cc1c5800d003e442424b49dd93ba36961af946093bb472486b49bb801a0054042838b003e006c8d9811d1376241ca58839300de36924ddc9dd233626ea4eec105015a37a24e7c9cf0d96277280bc6cb202d17d61c5800d071a005427185f508da412a884d109092944761c5800d003e54e4ab291098df6046a879c2e72109435e09695c0923f0e2c9b090b10726243246cc91f11b10fee21f83f7075a0fea857c483071a1384aa3504b81060faa823d53929525592818c3612ddd405e3b391a1261917d61c5838d09c611b42fa4f9786c24b8c09c96ec9e5f01bc79784e913393cbe1c5838d00ca01bcb42899c923f01bc036891e9ca313a4a2d4e39898e4e4a36ec38b001a15e400d856b1d26253c377834501724fa43a286dd045e07043508e51024519c64b78579003615cc00a80c50cb219c406581db1c713b0e032934e9d37003400f8e9b22aa046a74dc71f0716137c24b8509297d3a667978ec3058a0b24b5c4e8f90ce53e271cce991d360bdc74747cf9c723e8c7cb82371c451f0e2768723238a1f0c3e7916c9f8f3f1c487852d0a4e3dda7e3c51f1f8d3f9636a91a89f8f148428d8f749f7f04b483f4f5d8e3e3d747954f7f801a007c00d801511f652c4484890702560c94266923900de0e4c3ec86012c4d3dee236922c9eef0e2c4ec8e9313993dd61c5800d003e006c00a94b11d2624527b6c6bf27e53d768ad818123053d1e1c5800d003e54e4ab286f502353d063918f2a9e7f13344e24f3d89be1c8cabb4f3b89be1bd424d4f398dea2e0a799c52f21752e0e2708b829e5f3b0cab082c3058e3efa795c4e52aed3ca610b96ce9b5336a478d4f1580e6364a789c7231d7304e4abb4eaf8a1a130a71cce39048208ec7fe4e399c8a08d471c4e359c3e38d411e8e5c9d5745c429f4ea9aa5a5932742c53309293a0e057852920e2549443484ff102a563a70ac04505c606f2707d1b7020650ca0b2c6b72b62372c09a801f02c9383616b95789c0f13242e5964e829313240a493a28127024ca7594e297a304840028bd09bcf0154b7980ca906b390470f82351c69106e1d6839307ee589c41a841a9b47045c92b4b97abf612849c24b959c5639040f08e1a971f0d44a694b8989a6534a5c3ceeb1de92dee83982f7210928860f98fe48437086ca468222943f076c88446478256191a466c3252d4522be14184f6909723344259352809b01345b78aa51442287c457903516da588450b48af943e2d7c95188ae9443287c0ca819316be22be5108a1716da04ac3888b7b16ce22bc35f86fb24c2040c5a248af96f62d9c26d812b0a624d8421e88af092a54f41c887d527ee2d8a5bdc10527ea1f543f0909702e12dce40d96a2829704ac0a54a21864a0c9c5104a1fa30655a40ca819316be2dcc9838467143e0c945bd8aaf15560a5c7018ab522b6060c7034b7baad22dcc2339183032a4c1c0c98a1f16be02ec5c38b89052e37fc6f380ad22b6060c14f8e95018a2dea5c4cb9517122dfc8ad80ad0306368a5c3c32506aa2e1c1b8829716d52e1e0958325102e206440d91bb0fc2205490191b9246a14045c38e03171e2dfc5cb8e92970f2e1c5bd974f2421287e05d8b5f13ca287c50c8297015a37fa5b9d1830326285c8c1819516be0c945b9903d230606541408b5e96e704ac8c1819516be09cc5b98aa702960d441aa915b15692dce8c1819504e604ac5af832501762dcc0a5835106aa456c5b84b73a8362dca026c04d16a538266ea87a31df1052e03784d7064a574c0a54e07853e4f52701c29706aa12948fd4dff853e39326fec89f2889379e95b8ab4809b2dbc026933116e117e63ab85f89bc7040cba04dab89ca4bca458c6bf0ef122be07c810522662d9a1e9c06f0b96118c91388af116218043ed83d28a8f01bc2a34da783c240da3acc6e90eb101365b792a30099368e0628de6809b013450b417dac8a5d942c99612809b2dbc0be8b5f2eb206548d984e516ca01345528b6716da2d14293870f26f92d961a296c282fb)) (q (ReplayFast.packedGroup 6 0x14b4b3843cb8a4621d20cdc35f079500d601a819a9eff1334bb24f4589b65be271cc51d1c71073e24381ce9c1b3d147064e0b8596382a014c60d00513dee26696448cbb0ffc32e4f4585ae5a6a09dc531292101ee09d807a9e63554412e4f2ba3f20972792c28104f22d7a2b1c4a90ac53c4612e9282814f0e1c0534f07851e575a75cc3212b8d13e638784f89d4b1384a294e8f88ba5942349c45d0d25073e25d956e80f701ec0e74e4f8a5e500202fc1db00be4462709c7210b7240124b7c22b2a3a4d14007896f1bf715bc0ed4dd388b65b5a6e6c52b1b9a13fc27e925d25c1373629580ad08264f7c421850111821da26e4c0ad1b8314a43f091a125c205c428080f922c536f640f8da7a3d24b7a55eca3b020a2af22ebc7bb2edd07ee12182451bf507c6827906483d73ef41228e1e83d307a40f590e5040207fc6e041eb83d236f47ee82031fd907a60fd81f103d207ac6e941f183f637240f8903683f7079c0f781ed1b9907960fd81e51f76079c0f78fa483f7369c2eb81f303f63f8a6d3cf891f0e08047c541e583be07946d341e39baa078c7e04e0f837e06f42b394949c0755ac7014df19be637dc1628df09c07062c0b7822a9bc339d485f82471fa1277609c872692df25bc7ab49cd939a3cc412a8f24939b096c1278f4492df3cd412d8f8291bb0d5c8d648a585160dba3e8c4ed0322502a397c287251d199e4e689d88c971484707444787161afc36686cb11f22e0c486441d89664d521f5c0ab01c5097612e844712fa22941f58967032a14c4a36800d11c2006c894896c87d7111c470890104ba25f4452911d12ee0414006801f023a0e2c78383eb260e1f421f5c3eb12de111c12e897d0e5e266438788e11202229488e8977020a149c19f93f10d7e003400f811d071615e42b989850cce192c20e48a587d6111c48088e10e6200342bd801f0ad6264445289770dfe047445dc6cb020a3c42452c3eb088e09744be872f1332240447084d90716559435f88bb04ba25f422388e107d6006c00a833f065a259c4ab819521ad1cbe48088e10e620e2ca618967067e1cbc4c8924512ee136ca9c956521e62372397c90111c20e3c2418531223a1d5c97189770a2e255c293810502ce478a2a5c00d002a021400d80b711ca268c482919b13391076862841d2169111e096825d07d61cc42bc857b0ad625f427381932aee1c2c22389670a9645a4835890113223ccc193852d12ee1bfca41831309961b2c07c924d285a4a84285818712da3ebc2068e7c8a970fac09684e72aee064c398896f0af615cc4cc872f114a45a44c88f3312da25dc4ee854b087a11b44b58ea5292527768e383512e6d22964b78999130a192c2bc85730cce0fac398812d09ce55dc2bd872f03262774452917693bb04b40c9801b002a032c0c348a5a68e3a94709444789ce064c39889dd0a165b9212ec3eb0e62134412e8447025a06446f088a512d613ac4ee81671202057c07c948f12d937860c8812d07d61c2c387957729822662452c447032204b44b7801b002a032c480818d0a420d7c7278998888f0fac45288e112d6111c9028956888f25bc452896b088e23841f5890126a2219c4248e030e1e3782701c8e112de22944b5844712024d4443388490a42393c6f0cde1133126ee388812b10b10ba624a82e9092d23761c5800d003e046cae1849a914b0fac268896f11c2229470188dd137625da717c105271d23764c885790ad6137448091b729b2219c4ab91bb1d7241ac46e89989c072384701904b12ed380e26889bba3c24e3a452c8e1114a25dc8f0897721a621ac90183eb0d9626443688941068a238426896ff12ae1afc701920906b604e400d80151375380e1ad81390036005428589bb8196063a452c6bf0716137424d890112da0fbe07c8b8a84bb0fac268896f07160e344b389bb11c20cfc12e8e0300ca38bc2a0886b114a1afc747897709ba0fbc24d85c52c1d3a3e4b388e112de0fac12e88a509a20cfc717854110d6480c43391bb0d962644480923527ea12ac4ab933112ce256c4cc48a587d6134419f8e2f0a8221ac41f838d2b9a5b149e689570e1604e4452897725ae2402717c5211201380e480833f09a20e2c290887b25ea21ac07c8105107e480c4bb914d09ba587c9e6425d92d6259c48088e1088e38bc19f896d07ee09724ddc12d12ce0fac4b785790ad6240443d8873104226ec4cc89291c0625ac275957720d60c9cb2c4e039202259c4b783eb1376266443d88731042219c42483eb2e1a255c6f0c96f0036005406580c5224e40c24ddc9010e1e21ec43391bb12b719641ab878c883b122c787425d90e62084433884926c60dcc12f825d083924ae86a910d2dfd237632c93b691771c3c45d88848fa325ac1c9896c894b14947f243eb87d625f47478989001a007c3e881931e8e047425288e1130a1394789896f001a006c00a8f7b016e3dfc4bb8ea5019604140628de0894b26243e881931e8e13947898e8f12de15e42b986731256199c4cc864b001a064c00f811d052e3c3c4ad88dd06aa1294945495b9c0623f4082895a92573d1c2728f130e3e3cac4ab890111c225dc0928297064a24ac1b947d19d1e26243e889bb0ce6266488285092abd26ee3e8800d003602dc4cc898512da3efc7bd89bb11c13a9648080ad12d91f468c184e51e26) (ReplayFast.packedGroup 6 0x52ac2d189df1c8504360d7836102721cac0cf810d0eae0d941a4875d18ba064c52f833102060c54ad58eee837304e48ae41b18eae31720d7c19f021a1d5c0d78351036206e462e819314be040c14085ed10321f840fbc171037702b461f41b9821a14ec0cf81af06a21e540d883650332498c290831d0eae5a444c8898d18ce16bc63141b18eae2fc20d7c75706ca0d245f883532139067e3ab95f8821b1d5c56e40e98eba1d7c286813109da4bb42ec85af281e16d43d740cf84da099c04ece9f225a4052025c22f013a3a8a01ec487259500c6280946e805b06ec6b38d728057003c6fd40018096350c43b819f04620afc0188001005a00ac07481af0fde22346c1810d0b2209cc15f84811afa361c0d880cf078200f46b8419f806200ac582410d8902361c6c185910cf2181406786311ae2102c2cd88011ae903a60008d3080570904000804b1a863fb41188d2f1076094a000cd610056012c6a182e5021a000443b81b91aed000608684af00560b9425c87490096350c0188231090212dc00087ed168203a42d183f3038221942e140e99a2e36042458d6a8003043417284850096350cb5d802b04620afc0fb8d771a2e35fc6a68d811aae03a43598587033e21fc3f887dd055a00041798d3b10f2082468280cd19d507de02588771a8506e66c087331aad04362408f2d048a187c257802b05ca12e43a484850096350cb5d8031046204340dc840d040635b46b48d4b1ade354c30285ab0b0a06843598733126a216a0dccb05095e12e43a481ab09022df45c081b903ee36146bd8d6f0cf216ac43183c919de082412d8d2483ef1ccc184410d895e12e43a48d150452346c6878733170100ae018804b1a860afc24284bb095e07dc2aa8d612d760b94a38816100560914582820b021a035c670410d897212ec18b810d19ce352c6a982011a710436240840d16fa286424581b9028233ba015c4af097605842aa84811a2e33ac6b58d4d1b02355c015848b0282043450487cd04161cd469d4203881a19e46b641f78b3a012c6a183f303ee178c0e08007029908060a082f7142907de02588ab1a8500c601881e70462096c6ac403180623502067c6790c0a1034318403183ba08c40258d430552080c0fb8f530b7208047f682a503e607d41558d570062033c683403189020f8c15f8591006219e430287ef111a18c42068d528557156467642a583ba3d4c697825384c233fa100c1a7090a120c15241f7840607dc69582011a4d07de0f981f71aa9080e0258d43055607741188203034e5af41298ced222615661308cde84a7120c243803b210d080e0ee81ff040635547a982528aab120479643f3834e121424186130b461602155c5b9055607fc1018d548613122c6b442ab8b720aac674820119c90aae0258d430076120c24381a700ae008404e85b90556340c1008d00855716e411882ab04c235e2155c231040209846ac42a98462012c6a181a70906121c68c82a9061216e468a820319c200ec02b8021013a0aaa184c2a9046234640ee808f19c2080c68a8f530557098467e42a983ba342c0fb8d151ea6033c67e42a58c264af2129c0cf1a0108c60258d432756033c68442299a2e103468941b7890a120ca32404b8096093c1288d65036e3502016c02d0056342a0ddc4091fc5012e0258d4e8373356c2458d52836f12142438308833f16ac10087332235023e10492cc8097094c69a8253046e023c15f804b1a1e349c01580e9036e08c4114404b84a6343c0d58253054a08dc047802b01d2012c12a81bb1ab1012e074802b046e023c0cf82bf1c160abc15485610aba08a43fa87a5009606e46a8977b1ab5012e179804b03a5094e1528237011e067c15f855507e61fac69b8253005603a40dd8e0b055e0aa42b0855d05e60bdc11487f50f4a012c9b88d248377067c40288030fee3a3411486030abe093c3d4804b1a82121424181a50b7a075c2c081bb05de167c6964253857e08dc047855507e61fac69b84850906344468581a305ca094c40187f71d1a08a468b8603049e168c68685bd0b01094e68d86b3057e2e4c1558d0d05e613d41298cfc87e70fcc3ee822904a6157412782ab055e0bcc0748cfd09ea34322aac255046e023c15f8d191abe03a42aa8d2f1a6e1fac1f987dd045215741574555846e023c242848303460b946c28e0b100e200c43087f71d1a08a46918d7f0c0615542ac824f04a2168c2c08d3d1ac616e41bb8d7916be080439982830ba934de01681f3035d349669b8d3f05ca349269ac24f1a692e4636a86cd17212d265a686cb16913fee353874a9bdb08e471b87ff1bd9390e8208e43047e3fea7ccd61b2aa608dc8074e3bac3640e2712ce250482091411b8f989c4b386471282351c75386611c82431c31277e381901b0516277a7f6c241048a34b210fd5a9043d3f9616793429acf10346b34fe3881635aa653c46108ca329a7e4c4c9248d329622e8465194939d673a8e712162102c859442d896e10b428b4e759cea42fc2048e7a9ceb101c2068e749f6f115c6ec4f019f6e3f2476382cf1e013f7622b8c72906b20d47ee8f9f046e3e4a7eec24104763fe25e1d78117850e861d094412e7d3eeea2a94168b6f147c26885b7276d3e9636595ea87d70a3c1f54f8b85020a144d84f89834a5b6a717c4c71c5d3e1e26c96fe90eb))) (q (q (ReplayFast.packedGroup 6 0x530c62d42a58a5a1d3c1b3825314ba46dc43491a10ed2189461e4267854a099c1b389e887c71b3428f871106421194a4c43b7a2f2558a1b3c5151b490aa626886cd2c3a50ea133c2a50552046c28f826715720d9c55f918715aa137c48088ff0e3e1d743af85d90e962b3ca079179153a2b6422f917486cf240447f82671572046c6cd9467159e2b5436a84612cf50aae38f915081d309740748f0884cf099c15282a9a9862b5a152c04b159909b60838ae484cf099c55c41b986ba06e2133c11b15b6094e366874f22f50806b25866103630d74395851502724c940c796dd21cd067e19c81070da23bda0a7c3351e29046e3ab8add0a2a046c6d2814e828f166c2cc84948237012c3ab8c23033e530c025811b028e06c43ab8c23236e21ac90184ad2c962fc20cfc75714bd051e3ab8147033e297a0ddc5150a12137c8a8874b0b6643a20cfc795029e1454a30414f80961d5c61141478eae051c62e804b2986308a0a3c04b0236067c0a38757189603140a741478f2a14540a38125031d051e3c887950eba1d5c28a851113222634a2a818f09a6040c25a84bf086a10f49a8886b2406051c19c833518ce5a1c592419f81821d5c0a78661033e4d444398c630f920a140dd80e2833f1194631414f8c8a1d5c0a7844f08b633120a7c25d09a6040c3ab935110ce21ac4c68c23189621249019743083e12b461884a917e2366c0a3833918cd046e3ab8bb4822b3aa4047410d8012021a047c5211111012e3ab808f00962ed2074c5d908ed033e290809d9b7a477a025c11b01d2023c3ab83650692067c0a7852d046204343ae82b70ebe14543a7850d025a04548379099013a063c0d080cf207e44b47f8804b202a448c9df805b1032182c84a81dd040e076c8d085ab210a3f0c8a487670ed21ccc2c584ed0d6619d44a5885a822b08c41008f710f2604342888183022a3a8c25880c508762f52100c7931ee2045402584c52bf9067e08d81930401046e047819f01d208c4129808f01d208c40cf875706ca0d245ce8ab7144e046c8db4253957228a45d7832526c5067e074875706ca0d240cf95ef210908c61a98b98833f023c5d980e9011e1d5c1b283490a121394882871f17320d4c08ac50d213a04340c0818300be0452074c19f01d2023c5d9419f8a2a4f9c1b080e90e56023c3ab875d0e9e14240cf819304ce094c5d795ff22f5067e28a93e706ca06641b080e9011e1d5c1b283490eba142415683090e0657fc854414f811e2ae208dd1bf00970db4025836e81d303a41a89143029e1cac3af85150a1a14249f38139031e0a9427285490986109c08d414f8a2a143427695712a9204c4aa3818f2286176421840e98eae0d941a480e8823716ec218923f0cd504568538ea304da3fca02fd14900bd023e3ab8365069204543ae808f056e03a61b0909c811f1d5c1b28349022a067c04780e90236053a0b2c71f09ca4fcc2cc874a829f41cc84282c31e05046e38f875d0ebe1434284811f2c86137c08d91510de216043a585b50302174a074c71f0eba143427681650f2a03a415b8231029e4bbc802907f0b6a16648fa81a323b508c63ae879501d20adc38f875f0eae1424aa090050b321c041c58fcb034608c20b2c2a91df6059484d82d120f905963ae875f0a1a13b483e82cd05863f0c83781a30b4e0adc0b29549026245242c042a98eba56ac837907d058a0b0484d94a91f8509860c98cd4811f023c3ab83650692098424486d5055109863ab836506924214155826106622972155c2610eae0d941a49085063a42143ab82ab05521d743ab850d0a12138412995ab17de551c1b0926685571d743ab8509058a314c12995ab20e509863ab836506920ccc84240e9aae25524074411586ca04543ab95f6826b041c4f94115826a0454395835106ca04e418d8261062a439c00f876d033109861a881150e5604e43ae8261026a0d943ae87570a120aac89d84db03310aae047875706ca0d24155430989b644ea156c763027214540c7872b0ebe559c08f42ab8e0642a43669322854b0d940cc4135822a1cac1a8808f0eae0d941a4875d0a12099c152813504a60aa638190a8826b1d741a881150e56099c098831b0eae0d941a4875f0a1a13b4aa4813522be05848a4858105521bc4b4142a985521d22152c75d06a21cac13381310d7e0a94276874902c20aa67948f00854b1b343ae83510e56099c3ab850904a64c8a133c13104c356ac18a425389c244ea118d40f2221046e00f800d0716046caa54229825a064c0c4411586a60d443ab83650692023c55f8115147a0cc484241158a5a25544ab875d056e1d7c28a874f0a1204b40c4819317d632b49348be917de138438f8eaf045247c408a87492946503cb66422992aa255c35f86f10ece160446183b723d222245f14203808a5b32100c50924a1012e3af8367021a429c12a82610096407204ed09904aa098404e410d8f2a4272047c365033e043429d808f033106bea558b6e811f1d7c0d783610a2a04e40c7912d0e560c6c3ab836506921d74284823106320c540e890e72b56005c004801f2bce160410182011ef2023c106822884030804270937a84031c0c780820704022dba118c72b0eba1d5c2868319062a016c0eb90e72b5615948a48009038613b4a218f0084533e545b742038b46167c7804201816a) (ReplayFast.packedGroup 6 0xb447d58dc720c91dae73582431c451d8e1398f1d0486090473d47359f020de4830441d883a45a237ec72b02720c64bb5900d031905be02a80cb02de5184b7840bd802e02f206ac73501aa483489a86fc81ab035439acf611eb60b0416282c31ede3c6ca348eb28e0315c489046fd9ec23c6c1668eb281ab1bf459b8dcb0012035237ec0452b5615a40e146b9826604e40c689dd0f4e444a344c04b228d19e6a30850b254104be38f804b0f3101e609780788b1b163443e4647832204b4b6993488c670d649d04631856e56c435c92ee8c275b745e8460b88ba1894184460381564b4a2f1d1d309511766a8c815a8bab1484b0588a52ed2059c060936e8ba704b47bc45c388b641c408588690fc24a1a2ddc12d02c116e6ba290d08b6b4f4444886888b5f38947d38fff047639222d2c0ad0fce21149e292e08b330dbc40b881f237647a45cb459185020d4c94e458f85020d5c92793868b1714b422e80ad0c4a0c24970456191020c5a017c58f005e20a4319455fa606582a2aecc5b21a6314a2acc2c1058a3f5a054c37701511556bbc97768a9b38d411f82471f25100e25c8402897712ec2a6902f05823ea22a6c2cf058a3e7225fce3f058a392a25dd03b1f3e0b2481444a989d21c7c99a4477865e49ca20fc4b90c2a4802209c52d2705102eab2927522650fce235937887cb064c09691ca878b0c94a4f920316e50b7e87b93a281bb13b497840d585be5382017c58f005e0e5a069c2f905ee40aa068c0d31bba3a2c0688f4e81a7034c06a80dd1b1d034e6d080d31d110ede5068a0b2ad2283a1b3c0231c223d0c11d8f1e8617168c3ff430989fe14049908412855b1bf48f842a5951a0f9426384cd1525099e7ab83772089094eb8c8fcf058241d2100c5a72b2d06ee00293d8837355c44ae411b9f820b0c7da40e99ee609547c140e18216040c5344089800e4eba025c11b00961d3c2848089174a03846109269183a4a84044804b01d2307c3a78267174a0384610811b24d23074b038c190a6e142491f8c15075a1354296875d0eae293c081833900de580c9898143183613ec3e9830913762f841b082ac836301bc97b40e1809602244b3875d12c603a460f91790e3e099c5d2875706921764802874b0e8a305452784df09ca1afc38381031836047c60e85a51dfe3bf41e2967a811303a4133811b0a2a06e404489851302530c62c835f1b4a296c08194ff18c21c7c8a185d9037630b462886d508c22d62044d4c301c21c7c04481b902361d74284897912fa45e48028a5904022fac1af9143239a461c627814f89be12ea070c08904ce06e40a783f30206530c1af8511036219841e393f9114e30ac0608beb00de3e1c3ec8c390f8a03820d8c14f02060fcca6181b117d63e1c0d9c7d50fc205ec0b8414f86ce107a044c11b037202240a782530549053e0dc811b04ce53fc044814f04022fba0a7c1b90c8e099a044c1b304ce06e43ae871f09be0c2c09e81031d360edc09e84df2c861d2c0058013027a17cc2f889190112053c4b4430b8a121c7c26f84bb06150ede8bc874a86171d741af96d511c2450c46f91cc854b14546d28a5c836706e4133811b0e9e49a4152830b0366314a185c2670372046c15281b30372046c133852d06be08048a18be90cc212b46219203089e44f20d9c1030a5a1d3c36a81b3230e59ec42b88510fd222fc0b8876b081608045f242a58e9e49a429682a50daa042c263849116b2215c42887e9117e05c43b5840b187a5b5452942a58eba314c4bb8973076e295a0dcc5150372369451441b9854a03a45d882670a2a0c2c5d694c3175e46dc433886b10920d7c0dc84b3096a13743ce818f174e191433080c12e862eaa185c13d054a099c08d8757091211da152d4c3175e03a45d8871f127a1d744a09179200a28a413382a5175a04141af91430c8a19845d5830b089e2c1c8fd8b58854b1c7c49e875d128245e430340e980960a9438f80e9174a24f44a0835f228606ec074804b174a530c5d78267054a5b5451491b710da22541af91430c8a2eb471786bf08ca0a149a0869081d303a4254854d097e530c4bc454da98625f225fc4a901d212fc15296d514b20d7c8a1811b0e3e1d3c2ec81bb1856313c26b89c4897f530c254c0e902360a9438f804b0eba1d7c3ab85150a221434284834912c6259c60e910509ca4a8452784a90f2a0d840c0818321d62f848c38c1b097616041dd8c190c9e031475044bb828e1bc43a144a980960a944b389630ed903a608d82670a5a012c3a780e908ca150c43491a10ed20aae3128c1681d30a94b6a826702361d3c28484a90d7e1b5407496432eda25ca074c11b0e9e099c15296d509521b5435f835f228614ec33985150556047c52b810308ca03a4784842922ce063a254c52d0ece369c46142a58236099c296804b0e9e0a946108ba50d9a1d9c46188bf0fb6215441f9293183612a49348c1c89532e94610875d0eae142426d830901f212a40c993cf149d12a6284854c854b14546d282a51766046ca618baf09a2099c2848a29236e21a443585db107e20e49019253175a06e426e8ba708be4d7a0dccbb30eba1d5c284913b085e56ac0dc8b9888ef28a45d9811f0e0622ec5d642a58236099c28a8da5054a14b43a783f30d9a1d9c46188bf0fb620fc20f8103279d107ea618a5887e7)) (q (ReplayFast.packedGroup 6 0x3be202bc3450282047c06b82f30f4e015c32181ab01520ddc5db826914c2315c18f92d51fa63bc477386bf18d20bfc3a2820b1d99050606b82f30f4e0d1402b935b0152411c0a084e109ba067c5db8a6118be30cc18f812b0a42432a0cfc34500ae050426e84e1098a4d6c8238e9301ae0bcc3d38377033e082452c810303662d52104c52104122974617831f0256432a104c5210e320bcc321935b06425424836908b211221ac18082ff107e19247f787390e76294410486bf0792377a0cfc14109ba13849ad90471d2628a45d38baf176604ac29083a921950506299935b110e3a1206bc34500ae4d6c1bb819f01ae52a42b481411d0a56745a94141868a015c06b85690fe252a441487450282067c3b0804d0f9d035e0cf8aa5033e2d4c3b0819f009a05041a2805726b60ddc06b84bf0f9f2d9c5b6810b0da236c444b817a897f14cc24e84971b8e567224ec533093909a60858103151d082601d8209037909261228ff6844b089476990110596400a112c2251dae0b0c804422585a20b14768419f828209a40cf834500ae0de42b382792001067e02b8379044a092425f80a5015608dc11f87f11b8e067c3b582d120bd067e02b84bf01561fc46e3824901f20d141bb80d726b61ddc24e8adb15aa067c0c889e8897f09241a28057097e1dcca728e7d05a2398225fc22500ae0de41a287ef1b8e1ffc3b582d11c9608e473c4249844a015c1bc88650fe202ac12494a9061602ec3b584bf0472394c1628e788493015c1bc8345049208e44518ef51dd237d416287f50f9d228e3b994e51be121961a2805706f215a43ff8df9046e3b9241dc83b046e08fc770483b9bde08e46fa47ffa8c602f4b1d47cf9dc637dc11c94e51e1515a63ff85692b55159e9a2822b0ace36723b5cf991c7509a61348191147909a63d380ab0282015c1bc8345027a09a4a548829008a0c2c0448745016a55e45f783392aa509a60a087a7020602ac1a280570c860de413c82499dba3b6c6f782c50fea3b8a0fac0bb1bf105061a28b451732015c0d5837906ee0d1406b8bb3157205040ca8bae82831484a84886910e61f843fc87c9032228a413c80ab209a40f40b88249028209a406f40d783ea082c1888dc701ad07d639187450e96371c25a972681af1c8c8b3831880af0d1406b8b4500ae07d43e7883b04821daa3e7c37906ee0d14a9890ac8ed707d41bc83770f9e33d4431876a87530cb40c88a2883eb015c0fa83a9093e54c481282431f35127e11a82391fa90ea60fa805701ae094443b87730eee0d146a1902710ca127c76c83a92046122c5d641f580ae1d8c0fa8877100708d41208e3c80af015c1a2837706f222ac856405780ae0de449a822306f2200c4558d49114622ea49ac379100622ac054860d200209ac83148a391464a7a45dc8bb1f5518363068695226d22ae40187710eee0de4455480386f241841bc8935111a200a2d7c5af12ba091c7c7495d9c3608f47184935aa6224d24a5c359173124d61bc8fab200208f439a487f90fe3e8a41ad55b106923860828a28906b3e4c11c8fbc9003090c7759593170d046e776811b1d951e461218e530582397206bc0d7154a06444f48791106a2b6a3c8c0d713d22a941a2803315aa047c08387908cc702ac0b840d781ae198c1a28191032a00cc4008c5b106a2962400c3450cc6064401980d711c224d407c8801108a0b341618e291f6a02f46e549358a4205c43f08869236e542452e48e18156035a41ac3391001035e3318379068a1d840268b690a42064450b8033020646dc2698b6d10d20ce43f0903d25ea035c0b8466386ca198c41a88e10216064452b48e1868a1e440c8811e906b0de41a2813d020620d23c8c3790f21015e1bc834500ae2a745828b07032228040818801063e0ce45868b232d0220d608f87919dca2114765877304863c3202bc19100ae1e441a28a2915722d141bc880106520d045cc8bb32d02047ca888bac8f230d1402b8fb91689015e1bc83450322015c3c881ad1f3e0cd419b89e914ba00cc08f88e114ad07d61bc88790ec634c44314057832220d40f981df03ea06b45528a1702063fbc6ea8ef900ae3eca41ac289106a285a430c861126a3b741639028926b0b341608eda90c33e7c7c88ec08f232c147d5952b207a1e4489a886091c3042c760483b86ee34a41bc8e230f9e218c41d48bba00208ec72648ab9a924382448d061111b091c726476b8ed6391243fd049047a3ff243ec00720cd025e04b90c690f338a47d582371f3521963b8952690030de46ae8fc1207a08d4400901310c71ddc3b890e090c30b3c0f9906490b709147de4845ad56211416782d11d95211677c82d31f8120d619a8fc08f4f1fc41bc83452b62190c15a8795002e002442287a7157e2ae441a831f13d121161a287f1056a002400b87950c860de455f8ab9106a0c8456d4835954a02d441a483b848209147e648298b3a1ffa402c0bb1cc1200e1bc8faa900342441218fc08fef1fdc7e68235203d1fde11c94d68feb169ca3147f1868a2ae455287ef86f209e4a9547dbaa56404c11a8239046e3f0484894e51cc1082e10592168f9b459cb9347af807606f23d4d0571bb91e9e31887a589da45b23cac2b7056a15dc9b64793aab23fe20cfc379020e0ce40cf8edd0ee6371c77a82431d891e46772952b059a) (q (ReplayFast.packedGroup 6 0x14460d4b15a37623724c2cc3718a21df462a49758b9a4ae4255957a80a32b5461b805103222c524b8c19106b62d941c082990d7125beaa4864683ff07fc61445b5aafa05e2028c05115a91546450921e8887119c2a8405180a2110c298819528da16d2221c44300a2065494085b594ae30a461b80ad00de385c9d28dac8887295c028844318aa5d6c21e8c3718a218946e6444380a2110c62a8195186e14ac4b78751015a314c6288be90e1e189422e9447065a45146218c2908ce3d8a221cc5500a206548e4816706b6471c61b852b12de14e46298c510e1e110c3128c43293a30a422e864d0b9616d24b7d4c318ad25760818bac926b02ec73448b5815a374a23ad58b08e91eae8dd920a8efb189422e8dcc8d934e8412f93b687eb46843f095e280a32b5452b8c4f00a230dc8db886b24060fd4364811f175a12b44c28be88d935bac62b91b710d2205443391bb129e16b430f8be9015a116c38c943127610fd6627805118aa0fd462b8c370ea2295c8db886923424ef45b343f598aa295c8db8869234225dc4b9895d06be0fd44b78c508b5b0d6c49a44fb8a0e14443be43f586be4cfa080c40529021eaa028cad514ae314c028811f175a0bfc19c8ef880a3295c629805117d20cb484b880480a3014462a834515aa313c52b91b710e61f2461b810116fa116c139829927a601b458e410180a231546298c4f15aa295cb758c570e1e46dc436889510e61f244348815186e1474628845916ce30dc0568c510c5220cc74783eb2862511c1fa86450182562c621405195aa313c1528535186e14a45c98b9109f614040b4816b12e225d452b8c5317d246dc095832d29b21c44433886910d622d442c86c90d82468441f920302021eb423f87690b5a0144ae84b93986e0d945c981670a02295c8e491b7024621a48d093bc972730dc5c8ca57236e21a43f0961116cd2e1e01b8b818156385a1bdc35b06f52df61ad837c96e7380c0114b4985ce1e925a0c1712556039a216c35b2e7210b259bd51d0c365052426c5cb075a0a14426480f89da1d240b0880f063127ce4f993e69647148496f4ab781560a2cb0c4561ad061582549c0f90bb12a3e13c8f728f874bb42f984ed0f7a1f0a32ac6550c0a163203dc07b22052a362309174944f012ca0a4a2186c21cac887812d031e440c287807d0226504caa3478386c2457c276872b025a012cb5086450d2217143a48dcb226a437c060974a8b0b0a0c1ab864d26ce2374b1b878b0d221a3c38987170eaa16143c14a1d86660dca50cc59d0b4e1d2221dc43b04b928561408372941b0d5c62b49f38a2a4b8a301c4610c05277e19a92d8938b015c0ba81672391261608188bd00ae3c0a49ac3450dde459c49a496f8e3e1e645b3874f2cc925a6b0585012cc913c627888b8906b0d5441a48a386aa134c1b688a32df925761af812e926b1c8c97994850dde253c3a2837d063213a4b7b8e86917b04e41ad872306325c9c8e4816d031a2d941c08dcb227122ae05582791c99228e279943e910f4cfc097487f831213047fd838090cb02ec0558e68885b064c2739439117a00e47e2430fa3720c9497e430da76e0cfc94688d085d30c34187888082bb1fcc174409f89ce064c096815c80bb017425b8517085a027a41ad1b710e62084433880d064a04ac38c96b506e2096c851426d97222d22070c0e104da27aa414c4d325e915362a6900f1c6a08ec7de47ff817a54322acc55904ae090c7f2455985820b1471341f383e641b47da82cf20f5095e70e8f9d048a3ec20efc1df160907fe42e8c4283e715647e082c92125079e0f38ff504a23f6a0f3c24f04ae40820efc1e703e607640ff903d03be3fba0ffc1e11441079e7e08fab03fe079c6db81d91f191fde58287f183e63f047d581ff1b6d07ce3f88dd503e6373a3f8c1f9143910ce1c6838f086609723f7d0331cae091484047cf94a6295c7e48a508f4f10cc9d580a308691e4eada8a508e4f390c3938793046e399a3c9d0190e4f091411c8e368c930b44790464389025d522d7c00b003a0482134c83504d1055e27687bd22de5754977415182ae5b2c0a845698022001409044bf89da45b409891c5226a5c9a1d4c10b0a4e43e49494301a0523eb4121906885ff042c0818a5684d31e4c7cf42678e4e0c64079942684ab1fdc43f41fb804609540fd8f5084ab008c7a141fb846a3c7a04ac09503f63c7c1208e10812b3c5cb1a8e00806f00dc7d78094841738942d7419f845655ac0a0c0a1030d035e02b8380814b0d1402b80d7175e5bac5db8941127a2ae40a08a29033e2ecc323917f0fa20d6c1ba80f9041225bc5cc8bc30e3202940b887df23760d441338f4904aa1e320cfc5212a12219c43491bb0fc2582c0b385012e4251820a0c34517520d1402b80d7175e04f4b758bb7157205045d9819f175a06ce08f94bc833f0d1401941418a425424433886923761f84b0881670a0247244a5930481af2ae481a975909b6047c51494bd1759015e0c8814101ae0bcc3d3834506ca048c02b85390e32067c0d9812b175a11ec08284cd032a2ebc05581710fbe1f8c3f08859240621a41d58f87028a27f42029071176601945d38b07087a5d72104c03b28e2529c3a241b3833e0d14514419f81ae0bcc3d38141068a0d94091811f033e295c08580ab03e9067e18f80a98206) (ReplayFast.packedGroup 6 0x6644f981af01190bf624481b285f7012ca0a866104ba04bc1a882fb11be474a17dc36506920bec17e8a29078a0c7452542fd94660c7452342fb8912047c777810b238628ca17cc66104ba47cc0d18e9911b50bbe3a285df0bd245e48fa86bc84631c7c09c83610636229c443866104b906be02f86ef0952505ca8e86452d7e09743b0836509124aec3a293e9003a17a4b99972b0d2a21bc8f9910b04d206bc11880cf148a290442e8a4284630edc1918a46835f0c940d741efa34657ea0f2c0130016021487641af86762c32067c3250646280200ec1a9001600740d1811d05dd017e06780f300bd04de73185310dd61de2079c4ed0e3e04b4b9786df2542141426183d9255d017e067805f01e604dc40f91e920e2116c61d4137826e06bc140915b06c22fb41a885ed176106be5d883c518c504de263852709da1c7c1b2854110e62084140836f06a20d4c5f68c0d00c103ce02f84c70a4e15044368895019e13b4079829708ca04dca0b86450d221714a0c413788ca0a5c26385270a8221b444a88730f921e0c11840f3819e017c26385270a8221a48d08873026e1194aa18fbf025a21b444a87c909da1c7c1b29691013a0d4407982a1035e01860968060835f0a5c38f8bf112aa2c340d7879f0e9e14543b3818f0d7e0304539947917c506be32294050d2217140f7874903ca0b947ef40f3819e017c293809d06a25a4409b82972a860afc7df84ed027a0d940ee8c0d0686204c4138465098e149c2a0886923421f8438f8bf112aa162c0d7879f0e9e1d7c3ae80f30ecd06be4aa84c70a4e1504436889510d246842ed886710921c7c322868f0d22188c2e287490d7e1bcc3728897091a1d9ca2a8109072e0f0c27e841917cd04de09684c70a4e150443584ed0e3e11ec17985352d22027417a82fd05f60be41a887cb07563abc2618487090a143c15e81371a650186030831880bf017c62c40f3a81e4caa02fc0cf198a0a041b2804b09da1c7c096805f06c25a848af831922b603ccb3e90a10e9244d42e940f386ca0d2402596a109122ebc0858edf10fa44d407981212a1a19bc82180450daa06ba02fcbeb0e3e04b402f8365068d017e2768d6100be3fcc3188b7a99bf0bdc7a54cd586460c745844cc5819e331409684ed0e3e0d941b0831905023034030c06127c240c42869149222501861b0812d0b7a40340eb818f00c2143caa34c0d8e3e04b41b083192ae23efc27681d119aa4f843af8c0d23e93356ab884ed1f7e28841b0915f05661c7c096831919aa1bcc16d913528aa3de4af38881041a351266ac71f0632457c2768749101e44c4b3e82d908623514aa34cc597d6550c62e880710321f842c58c38995b1afc3d24231898e149c2a0887310420a0c1b7880704620f145f84b938a1e061a44dc50b030d0f1608594d0819f033c1e28a5b078a0a0444d915b23063d740c19569087a505c322915b06a214c43ab84e50e3e0dbc40e889526161b8437586ef0912047c46f8a2928aa042c52a80c51d01226e1e282810eda226c1a8836f10321f8452f858b14a5226e14084e50e3e1e743cc86450a12152421e8bd50b8a1a445c9889a97ab1394a0c4b97864a527c901881b25110f163b68105099a0f145f68b65864a527c901881b246d1db6272871f02720d84789831b0ed90f161e28351234e20642ed8f6d1ef50f1608284cd078a255c4aa876c94e71c7c2748a730e91033e0678365033227cc5cb8a58819f0d940cc89f3019d062e1928f68819f0414266852717aa2d948db8e2f10d221ac43986bf0fc2480c3e49109293e059c14180cf2d220d4419d818b161a0304b26912f17c51136062844c97ab2fb40958325291231625e8cc5d0fae2fc2224cca318b2328c6158ca3089231125cbca5b098e149c2a08873172720844038a3c96cb2fac4c2c4cd020a0f12403c28306a60dba3ebc12b22e11efe37793f28f67042c514459188b21a3a2c3c3250fae527a2b1c527147a2f8c1c98f7e8aa74a8428582288193031c0648020860f229440b881923761f84982850109e605da0e5c28109b20cfc1a9812b0e22052c1b885910f66205c40d880d107e480c183957b293e10140e585870aa6382a2abc3570ea25bea27ccc5314ae0a4c5b284f9067e0a041b9881f23d221ec62744f989f2581c19f828118860dcc062881d0f8a4a4461b444b80de112c07244f994ae0cfc50684f92482313a27cca0d067e13e49838281185201bc61b84570aad13e65068c55067e0db440b91bb270e315a256d1b710d6480c41f88672376203438784d906b204ac19694d9095a1eb47c39305060613e4359858701f61d542b145538aa6201a3a6c3311bc50a4e6288c5316ca1d3414987bf09ce064c8b48be9064e30dc5c88c548f7f1d3414984e716ca4a940c98c3708ba02b414b940b00ca039c3df91bb2e26315a149cb650526313c43d887310425a745f4429396ca1d346278c37052e21ec4398821143a02b46e980c110da225443391bb08b22eb4b898c57206226143228293163926164bb89732062288432284eb172630a23a6cc5114ae314c5cb8b65130a1d8438884d9064a04acb51828306a6205c40d8eb90f66203441f9203060655eca9e8e0b0d6617243a64b97972e295a5d5c3332b052e5e6298b65130a2fa4998970b18ad2e4e14195c4972347ac967858a96cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x467419d8c3322622c9a2e9c00f0ba6261453045d385e6003c2e982830ed903ae1aa87190a7211ec52d897f130613342ae832510e204ac3e987d52406070c40691bb10b2176c2c983032d6a16c4075485d8216041451a48278bee1ee4b9648258cde29842ae87d50fc2204e0b880ad1881201e26397108dcb0a5c29386e514c236ac51e879d8ec21e72372c105052e26143728dab0dde55a421e8761161a1d142fb9591009a3f645a047f786763d322e9ca59147a434c439882114c20d54b1b8a16885304ac192842929120d5462f43c3864a228a114c22918c608a41e1800f0ba63194140835706de20643f083e501f2194e9438c3a8ba75654632897f1306296c14081050a060d5c27b836f0d8a195c32988190fc246840b88875015602b42c6458b8522174a114c3c3001e08a43fb8c6b0b1616ba3fbc00f14be31ac3ebc1050b5d1f2e08588e0845310e4114458b81f20f92114c3c3001e0a5c29383650f9608a4ab8954926660d441b788190fc2162c6204229832604b41b196a50452030428581670a9e10f487191cb00ca03e407292ab02e91f2e3eb87cb052e298428186bf226230cc231885f18811f5e530898517e51f2e5308b27020a1b921e8c83907a11b6655b804c85d74ac4175469d85025a52304c4c322925c1a2dcc3570b71140e293869c81d71acc26685390a4e11ec0be86d90eaa22743c787dd0c120abc07585028f3b0d54026836f156e205c28088c68edb0d542ae83252ba51b9619d806d252e47aa35ec66300991a7645693811ef51a6e03780a68ba70cec03697408787003c1e1869b0d3a318c34e8c5d21a6219c43691bb112a31ac23285d28d3b1e9435f85270d3a56543b388c323d2434c62c869d89da4bb43d286bf0b8a04c4293869d21a6225c439886d01f21f2444a829708ca0274348826f2e951a763d286bf18be221458a88b88d37003c34d8c63001e31746358bf10a4e0d5404e469b8d362fb462c90d310ce46ecab68c648d371a6c86988672376237486988731042201c5f9469b8872317a2e9d6a7241e1c2c2e2900488bf0d4c8ef43c3801e0f0c22f8c6a87870f0c1b28199001e57e439185d308723164869886910d6468441c9203110a1afc3a287470b8a13a452d8c2d00de1a3e230921c8ba7298409c836518ca06647b88723020a174c75f86bf05b21d1418b967d22ad19be0858abc87870f64007866f08720f0c5f6466f97e60d940cc818b14c1188e19191fc8b0b106452d445f94be318c1ec8723020a31748698e2f10ce21cc43686bf2376208444a898b131e1d1c2748c3108be22642c243d997a2297a1e1c75107860d541ec45ed9866226462045d39c5e317a2dcc5270daa5a3c5bc45af85060d5c20c962d06dd161ea4d84908ac3042c243455d899a459229ac12b064a484a288c41917d9128e1ab864d26ce1e2c38b87130eaa05f2243c31d2e11112e70992cc886f131c21b44398c9a0d5c3a888ae886f0a0c1ab9710885304142668586883319341ab88ae87b3131ca6991c3064a2a621e1ccd92dfa2a421cbc3ad087e21249bb434f971630f203ac3530139003e03a834f254a003c998834e801f003c293848918b6157461e8c67072e21a45c580ad09fe140440a91a10b710efea8e82d704150ede3308438869f0d3c03a92a3069e01d40dac3650696064c7b84027804e1fac0da4287850e59aa1cbc45b015a54921a7c00f05fa1224140836f103e47a42ae42fd86a62fba152c1132ea101d60078a5d054a01d406cc04b25c501d615280d900ea581c007836102724b8c45385090a2a191491f818f018230bc624828105f75d0c964844a81b30a9403a813906c2041400780d925c6229c2848515031e06bc7c495dd0852318461784631e110366152807502720d84395848916ae06bc97188a70a1214543af85bd031e19acaee8429062a4ecc15882d92c46427c73480d91bad0a960078a5d001e2fbc08284cd16c901d60078a5d001e122415283650a4e041403a8c5b0a8221a43f0817502ce06649f34075801e01d45f742f98d7e38ba107c19913e5070e2939235230a3dfa0dbc20f035f1cac1b0954480eb1f5c62d405f82e2041452e400f80be01d400741418cde4eac0a04165818a5b0203ac0750096505432d86610e3e12240489189200a4bbc12e84ed026255c40ab81b70ac1024638f918906ca012ca0a865b0cc25a4c276812d0122004c00585af010e0582048d0050d3a1a542f4825d02ae0d3c0df809103be452c251407580ea0062048cf9503bd01d6ab895491191006627687bd0e3e462480296931f7e232400980190016068c0d38075077e1984a0a879d010e1444a058183086e02dc35086a70416077a03acfbf1192069c0d1800b0032004c096871f23124014b4984ed1d5e505434a869d016e021c10587f6801f017c0d7836505f2012ca0a865f0cb604bc04884e50e3e0fc455993f302ca506403a869d0d3655a49bc96a903020d2404584c3077e001400781c3016e08bc39387f685f30be4048825d09ca0fc49f9941926321afc2e288ef11d60f2c47342f98eda0be203ac6a10d2a01d49ca42f981220974272871f15664fcc98c86bf1ef6215c410891925fe25520d7c05f035e0d940cc89f306ca012ca0a86610912047c0cc82fd05f6459c3a285e905f20ad40b68824868706647b441af86ca) (ReplayFast.packedGroup 6 0xa1e263800f050d0a9e1a98bf2850f57ec439882108be2fca0f2c12d031e440c0b392b3285d070e0078c5e83571a742dc8b9c822b493c4ad400381d6003c08a81c3260e000c0d58dab14a602b40f241aba60e294c05681ab03cb28a408582df14a106ae529956908d6097421e84e50a624c1c3b086ef284a01340d58a510a4e0e4c2d2881f147a0d5414388d7244106ae1cd8a4c800703ac08a81c32ad211ac27285310912041400187231b5604e46cf811f03ca1afc7bd88570fd24a1c08281aa83cb097494287430bd21a843bc850d0eb6004c78841ab86ca2ea41ca8b1a8007003c07581ab020a4c1c0f280ad000636bc2b141e5aad211ac21e84e5260e2f940958c27054e30d20d5d307035636ac6cf8c410712151c61941ab820a4c1c0d541c381d6045400781c314c20fc40f28d9f09ca1c8c3a3874b0d7e17142048a8114f20e7c50744098a4e12244428291918621543e741e587e207942048a5f0522033c51e41e583ca10a20e1c0eb09ca003c0e18d9f0aba0fc439193d71ef6214445f8885187e30c4a578b248abb13943918c4127ae02b40828daf1ef5070e07583f1001e03ac2ae858b0d7e070a2c5c8711ef6214445f888517e115761f88105035706ac620453589922de2252c5f1231d10a61f884a5085229e451c80ad02160b7e16f8170885347ec21444a5950228bc2528a428523149c8ff8a4113fe0e4c22b82910b4a4b12204ca811486281c1ecc7510c45079627285270be64fa435f86f30e961ef40f28409085223cc53c80ad09920e4c22b944907b22a1a214c5272352221452088c310aa3f22204ca812352290a1ecc46b11050e6e5088a830a4e122453d959908ae169440f92fe87132f2ca578b0a84534a1c60441c381d64fa408281c3045202b40b887e3240621449d18b0f06764b62114c58b1621070eb80855d064a0d540019203167a206c93941ab815a05c43f1920310a215749d18c04822b03ac00781150356070c114839b07121c8c8698869102a1f8499b85270912294c3c98a5108a6285cb0880b327890e2686988690fc2219c8dd838887371afc37787b3112d0e2651e8a5323721404b088a16845306ac52c41c394c206ae1b281050356070c8c886bf27d221bc08290d310d21f84439882102e202cc58d833b24f9070e0d581c3099a04141c482290d7e3dec42b85db0f6a21a45db8c410bda53e419885f109d231340a1806525f508a6391810504510e561a3886f073606b476343898e4604143778229a66e17b2039c0730286480c4358888838704145f98229188106ae0828c5f071206ac0e18723266e4fa461c8c2b295e2c7a0d5c6bf1ef6215c410880b0f6a2ebc1ab833105aa050c1b492d903560194139966f163d0e260e18723020a0d9437793e9266e21bc1c487e310a230e49d18c2a871305c4182c0b31871070e0e18bea860717c4274918e8387000c61c4053816605c43f0881906d5000e26681050a72149c23d887102561574192871906aa14d40e187d30faa1ed441883870b260e5440691bb0fc20c0cb5a830502ea4a6c35980530b6205ac0b4878f00064da43288388845304ac2ae832503864fec3ea84092a29045600780eb022a1f5c00780eb022a08a462e8a5917d61c8c1ab85030d7e4cdc61583d91032477a1ecc1050bb64e8c61c411598d608a45308105099a317cafd8e2f17e621a443986bf0e4604e43f08821266e44240b88c3302ce5d24140811484530bcc11483d92e0255b446791e921a62962114c42914c105f6140859881d7174c114817d001e4a8c63280eb10ba0d5c336828114b6149c19883691032206c3f085db24064b040b88f7b1efe48d40a1897f0d3519b62e98bb101d7003c114817d0ba631949518761057e36ac0758bec8ba708a40be91832ad21394007848906ca4a8c2e9811f050619bc1ab864d0f9634747828f0f06c60604336882a8cdf4a8c2728825176e2fcc53085270cde122408f83310dca0da440c881b0fc2176c901817125823dec7bf92350286264c34dc1690dae04a434d46e582721c8c1b283511dba1d2cb3e83188ba705f411492a3001e1b920bec5d3001e05f463287d7a1a61db6439871790421a461ab91de8ba731640bec17d001e149c14185d306ae201c2d7810b175d174e62f90d310d21f845db810b102505f62e990d310ce46ec0be82290d225a9c38580dc8d23174c141817d098e08a4276800f0a4e5c44869887308ca0a0c43688950f921bbc1a98bf30e461d242e28691188209bc86c47138e465c8a2e9c00f0a4e317c1ab8b69156e140420c44a38a02499221bc45d27a509c6304831682fb05f4007852704e2128c21b8a588947003c0be87d704e3298462f90d310e60a0c410837306622eda0bec2bf04521d8400785270ba61db443a8105099a128c3fb90d310ce21a443587fd23761f842ed92031efe0e1c1ab82830c9a5a9c3c584ab0e2e1c4c2808755028a05f4baf819d019a09c23fbc365033221d4114828110be0a041b282a10fee2c7a42fc6ef226230ac231885f1871128e00782290ba61db443a82bf0ec22fac869886710d246ec2ed84a290eb29648698873104221661ab91a68947149c7bf8387099a254c251476d86ca066453084cd020a1bbc2938bf318be4b7c43988210f921db40b3948f18811db614181390312061c1a880c106e2)) (q (ReplayFast.packedGroup 6 0x297c5da80db0a890a1e0ff8287039e05945f8428789be01d4143417d82fa0d545da831d0b5630fa0bec17d2cee2ea2143c3c314be0f0c0be8a528463000c00c81ff071208c462e828717d508c61188357057a2a541ce8bda857b0d5c3a882bc873b0cc40818428857b29642468bae84630e2415e8389039e08c21c4c69d18b90af65ad8bea8463143452341ff989e062e61b876d2d6505f6b5982eb171621a41c880f923425c3c24d416586ae05f203ac12d057900c638b88c48033000c00c803100ea0a9c1c48e9280eb0a9c62f403198ae00c4aa1915b06c22fa41a88c4f186e5acc43988212e2e2eb2018d15b06c22fa40188c37073a25dc0ff403186ca06640c58a8a8033006403a8165046214846358bf30a1e1afc62096b3102200c44344231803201d40b2823106ca0e941a483bc884b5acc5c5881105d621a407c850107224684b0f8766877b2edc1a9831d05e60d941b1907c874b3ce41c4c39118820bae05696b3102221a427f881521a10af637a81171e723de41d287448463006403a81650b1631020b2c01918be01d638f816505d604b41cf804b00ea0af41189693282a04bc330835117e22e645868be70b2611da15ec2eb0e3e04b41cf804b09be12042618fbf0a420a0415e836106365a840308389187602b422d859117165d3462380f9018210941de807d26350e2623292df10e621b43e488950f050af62908bed17e2158c5f240758e3e0bac096839f09be0bcc03a96930ab60bcc1b283491fe60af418e908480eb0e7c290828100ea0d4c5d88c632e2e5c4440f84cf23d230b471093a7188d0bae1b2819922aa57e20b2c165071208c45f541658e3e0e24175812d2d260e7c66a8281009604bca0a83510c8a19841b488170ffa2c7c0b28c4485d725f452c832502560a041a9836905d6206c37a9203095248e4615439f89be1bd408b8aa31e710e2662e8c59012314b42b18c388033000c62b80030712166400c823117d100662cc82f3073e006404845aba3825aca2cccc37015a1484b5988690fc205dc62a860b18a1164e36e881e8b23031494a458b815a14ac26f96b3171621a407c87e1102a468497084ff0a0243441c8849b0d7e1bd43b38bdf02062a6a2c4c2811169158e056860b2c0910e621c8c508ac348a452c43cda36e21a43f0921101f24a6c749839109be1bb409e8de90a660d5c1e18955236e21ac41c88672376134c29091e52e221e2c3c4833b0e16129c9108749161a2fb42e285f70cfe0f345f1455d8a16059cb17454789be4bca287c72322a1143662e970117d510a686d842886db21cc410850d06da0cc45d6450d8f0a2832246c103066210a68d8836d0956128494c441b8cb2212c7f444098676572a0ffd6bf282e19144b985e303fd0e7e8b08a56873b295c4668c5085d7137c96186f105d50e6e21a825c872b0e7424d42ff85fe2eb21c4c003189d0cbe312859085d7012ca0a84df25861b8c4bc91cc85c30c94a6642bd9732071c58342a789be1bb496141cf8e46454a0dac881035d0686264843f0835017e90d80de8007017c0d0800309ce064c8b481ce80bf000c3b081b50341003e8dd93848007000c52e805f0ec2003c0d0810506ae098e02686bd259e229202fc00314ba073c007835705020dbc02f8818839f000c633405f8006149c3f085db2342017c7bf9671081a30f20d5c2eb05d9068600787d70006316a007c00f000631a2075c4eb2a01037635f8e3881a72acc9f4870b0d7e462a001c00f01d6000c0d592a3025a13b43de80d301ba1c8c3d292ed2312508c35f86e10b8a068444b80f902c24b340e7831700b2043415d41a18a4e06840858c2b1872070e05682de83432c245e48bcd00e24eb206ec00f01d6000c0d5826301a64a8c1b2863106c6068406e90d310e620841ab81c3211241d408582c5232103761b2835701ba0af20d0c00f01d6000c0d5836506c6034c31882630ce607742f9942327d21c2c35f8357054e434c83a90ab10ce21a40d091bb0bb61e243c6848d0eaa1d4c2d583870b110a9e9518357054e0d945f5831d057b0d1c83e42a7a5462eba131c0d32546098c391918918be2edc08585ec84c7034c27687bd2546317c13181d5176e0a9c1b28363164e2fcc197838884c713b43de942327d21afc3758bb702162d6421e844f133226544418c4c8387070c58397751731070e1aa8b9881bb3354589832f1739034e27687bd25460d9406e92eb25e65094abf886f0e3a17c4055836303aa0a6c069835701763912069c36505360d8cabf8c5f17e60d4c0e18fe11c8a034c05e82bc8387098c2308c328357000c07584890356070c0f2c12d03264a8428581870dbe11ac9408613013e50a46f341c3825a064c950850b030e4a0427683e5281601549c593e905ce3dc20d5c003001e070c0d581e518d62ed40858561232232b45f841e5898e0f14afd887310421a445db41ab98ba317c14381aa8387070c3eb81c3000631740f2828786ae0a041b78819234232b444241e58d3a2faa0e1c00f038631ac00180eb001e149c62f84c72bf621a443987e110421f24391812d09da0a048ef8351062a0c640f286090a1e063c889900d0ade177c89687491a860b6c1358d5e83cb04b439183152a9255c427681dd0be60a940f2874901820b84ba584612b71070e00781c3050e31aa1c4c1c71fd5) (ReplayFast.packedGroup 6 0x98407c953922660e4435f852b06ae006414080ad00921a44b0c88171032207c28091bb234216943c4876708ae1c2c66993a71975098613080d90a5e136c2a4923f087a11ac15e4261a8ae0362077c0d90a76006400180ef09f2139c130916881df0064077933118d103be06c82d52c5203bc1438281003203cc17088590832205c40c91bb0fc21404b5392e10956128453f8db5179d0b8654b810317b90b56077828701f203ca143c0d900324c1caef82d501f258a41438a8502062f5a16ac0d909b614c42a4843d2bbe4c1c15ec01905020a1c5428caf198601bc9564287850200640248659018a29fc17d8ca881e700642d78c6081df4a8c06cc01918b600640018c53003203645f7845f103e47a4b598c3c81b300641438c6701b2059463440d9803203bc15e83611312261c09684e109020364079915f035e4f8415991490a121d7c156c2ad0b010af6077811701b10a1e07784e1003214cc143849707220bac61e4287803208c607c834e84531cb4b2441ff889e196448d404787ee011a0dcd71b0d4a3caa0c5c38d071e10ea0c0d1ed2ad903ce395813106c20c6c24084e12a8e555c08b816100c202042188a2081df03cc0778181236e21cc41080190d2231a20c0c01914b903ce00c8a5d01de0d9400c8199050246dc4398821030227cc079418185e60c9417e837081e700645f740ef8032316a067c71f019e1bd4371871f0096473a076c52b186d036e37796bf04ba0bba067c4df0de217a43a14047887e4e7a020c6f509be4fbc24d4035850636d2018d60d0a8500660018019006200d4ab492111d26011c3769752806b4a8c01a93311b562eb462b8a0d073a295a01ad2a32ad201042358035186e0974a0b97050c8a19c44e54041a546033c8ad83510f7e2eb41408a5702060cc41b488190fc205c40568c36806b55a42358531247e315c01a853914ae2eb45f48c290082310a01acc37015a14c491f94250069033e62b8be914ae3144b7e829709e61e7201ac0bb0aa100c600c80030062064c8da8365019e00d462a40cf81e6064c7d083f306c65a9412e92e7266500d621c80f318ad00c600c80cf0a5e00c40c08035272a11ac63580d3987e0124625403581a6297c63185af01f2040c01a913281a70604635405d81b64ce201ac6f5176900c600c80cf0a5e000c296818101a648fc02e87230272073c0a7910708160eac35f80350062456201ac52f272a11ac21e8281006a2a0c0768a8880bb034c297923f030203bc297939508d6017453040d38302034c0c587510b0a1d440dc835708320e745d841b98e4604e488383ab09ca1bd48999565232603e41c885c507ae16bc616869100de135c1e8881a831706042968c650ac63102069c18b0ea20a04069418b831629820c0c1810a5e48fc7a384e50e3e45540a7804b258620bc37191ce830314bc240871f220a4554025812f0f2e05fc0c086150856145a0d8c6bf287901762979395087a48fc4c98bf3132e31046198c4d015a14dca1e83ad00ba1bd45db418b97e631941928b911881033e0018c55000600641b2818b019e04e40d88349023e0bfc78141b19b3e1c8c27283f10e8e22840458dd719e20b6c13840cf86ca295c0678349023e257478140cf89ca033cb03825d12e64c62067cc5717d25c04067418b800630dc296856318a1010638c804082fb135c0804147980e012460540ef8a5e139401888850d7e102c06dc1470e89034eb4a8510819f30dc295835507b2034c50440698fc246848b992e0806b14bc9ca846b247e14b401a80f9020654e45e58bd317b20e4403440358a5e4e54235843d247e00d406d80cf06760cc45d18d9f1615033e067814281b701b40378b3b1b3e3012067c7d524061f8440d817104520dcc0568d9f167d00d619280cf19562f2c65880ad1b9a50f40b8862f0d7e1f8c3f287e11012210c40c82d527524bfc01a40cf82560c94296806f09ae48e49898b970fa61f5427f88490fc205c40568cc6816332e405681b080d302b403784d72329017626b9361087a040c297918d293e13bc0b581690faa1f64385871b0e2a1f84300814f02e2102c05886bf2a7618ac310840d26d201a41e740198006006406d817d00ba033c90880f91d260e2c3768481025a13b407787232ae21d2438683e10b5e062c61640efa42203e45c5922901de2f920c5c76d011d03be90880f906aa121c49e8e930716148404e870d1761033e0c5817c80bb05f41b281990372120426f85330dda48447498de9008e033ca7680892c86292400880ef030e017490880f903fe121c1708a28819f484407c8547019e07fe1e68a3c819f0b841aa87190a4202748be8a5b284a033a0dcc17d186e5acc52b836d186e5acc52b88730f92116c377883517d20a049e9806d00de2c748988c2882fb1d847bb81ff02fa313c90880f9037216bc3868c5882fb05f43b08f770f0a0d940cc8c4f0902137c29986ed242253b40449643002205b40778133030e0d8c02ec0cb0e46130c1dd805d029e1d6a0ffc17d189e484407c8487175d05f60be8c4f0a8e2faa0bec7611eee313c2b08325242203e41aa817d052e0c3c1b8850110321f849328c3882fb14cc26f86ef12f2488462c40db8032000c0ff84df04621484143817d01b604b40b2835717e20a0439197110942133c08a8c31274e312a06dc16506ae))) (q (q (ReplayFast.packedGroup 6 0x206c9f887e10bb6480c96886cf02e20dc40a183c9014d03be1c48a6081b300d400c8c37015a13e4066c4e7025a064c9508e170a16061c058cfaf281501ee44d92a08093000c19980350032012438793c109f24a8c01a80030666012438793c1003213e415f83650e06064c1a495f118a9012602492a300060ccc15f803500320d94381834900f61b44841407b86ca0afc1a48035186e00d400c8293057e1c0c00181931ede1b3466b96070dbe4a04667843d039a32ca024c003006a006427c84cb0a4e4a4c92f8db110ae214428080ad0f6a22fc6209585187e294c5aa933117c900d6a2b800301620334b8580d9009200d40a58c41019a02c429784db0df612541c89629023203e488e80ef00060cfc056845d278e265440c88a90faa1f048ea94f31f0e25d486c8351024a2fcc59380c100f503be06c8049006a052c62080b10a5e136c37d8495072258a407c8003067e03bc61940cd81620334001870f01b21d8417740ef80de115c9ff8142819b00d406c804902963192058c15d0a5e136c06c80350df612541c8962901f21d8402689ef02e2294c3f2862908ba210c2084035806a136c2978003019a0cfc05880ef2e160af2077c0d9006a0334001833f0a5e136c5d480ad1cc255ccb0440b1806a02c2066ca29006b087c081800301de14bc01a833309b6577477c80890376582473080cb1d3a0a5c066874c843f000c077852f0666136c1438a5281df01240ae8233043e057201ac00304c600d4077833f05d21c3c1e98ba685d30124077803504c6000c19f80d909b614bc00c83cf057a17e4730908d0b9602b45e342bd850e2f4a131c035016301245d84035800603bc19f80b1006a560c1314035800603bc19f804901b2136c3ab93311b8a102c35f803484c7000c19f826284670e7463240b181de012410f839d0161087e081800309b2012406c933117da2d543ea87e10ca502c60818003067e02c4620415d8092296a077c003009203bc51a8a2d0b9628bc22a80d90a5e00641e780ad02ba08cc51d415d8bf239da077c82f0092036488e84db0a5e1204077875722d215246e2847308161b9ca2a87970f3612f4921817f030643fa077c0ef00062eac0ae40ef82ba012426d852f14fa29dc22b800306660a041ab80ee82bb000c199804914f62a6423182bc806b000c26c88b321aa4f3401a8bec809303643b084db0a5e000c1b2923f2bbe152421e83d707b20cfc02486fb02ba58a424a921926724d1431b859b1b8a02ec0268e25041614544f7829b01f205c43f287c50272136c2408b4101c60194060821f05d2063a024c00307b20cfc19980d907ae4cc4aef85eb2cc6012451843d981b20f841ec439d86ae0e721f0c4db0a5e48fc3b086fb02ba486499c93450c6e02ec2a6804c87b314bc91f83cf07b2506c5d48c27020601bc70443d9a836294a1ebc4db0a5e03642a4843d2bbe000c1eb8327067e57bc5228a430df602b4a1e43d781b21d8405d977300990f463d18f44879f136c29794e9016e022472743cd86c21bf21dec2451c310eee70a85d687735d9c00143ada51e000a1d2c35d22bd0e266c4800286e3149c7bf436d80a22b92198c4690cb90c4e43d800280331cc400c430f8cbe196c330825d0b0104fe26a813e861b007cb6442ff89b224aa17ec45b1d050bee292831285e71c84441426189b226ea06cd1b30326036204cc0992c11036606c800304c2297c38782ef85020bba06cc26101b231aa177c003067e0dcc40c881b0fc220fc35e83b92d89098606c82ef04c2000c19f8a151032372462042ef81b2000c2c78a6084c3155c00142278fc2582a0e5c58f000503660c980d926c210f4113867304c20bbc00183270a5e136c1408353039603bc52942efa6c210f429784db05de03e48958e4f17ca28f405695911b190bbe5f28a3d015a56441408b4081b3064c06c42bd800614bc26d873c81b3036452d80d9057a318c001833f24da319206cc0d905c2297a06cc2bd01b2000cb858c6a81b3000c19f82971722036462042bd857a296c15e8c63057a000c19f8c3b015a0a041b98dc110310af615e8a5f057a0b8629682d58ac6294a15ec4db0a5e000c19f82bd050e30fa15ec003067e0a5c29784db09022e441b988171036212421782bd0b962f94613872b0272441c99683ab186a193c2289472857b20fca4b83b90e6d098e29784db050e310206cc0030e1e14b419f8373061a206440d91a1107e59c433a957a80070364001801918a5052e8d981158a5e136c24087570db6371431e92a70c1e05fc3cd40ef815a14ac08a836881b303640a5801901de0bf413184db22d2064c077801906ca0af2131c7612c5203e413142bd946e06d61a390848297006463380d90a5e4a8400c80d901de2fbc17e81b5044e0a0452e814b185d06d62968019036a006461e40f3818a03ca143c0ad08ba14ac8f581159032207c3f085a527c605c2077c01901de000c62940f38cb20d5c1408691022a13dc40b84a709fa1082077c019187a00640778c670a5603cc00c81b58ac63182079c0f30369098609c872b06c24b8c45385150ebe559c0c741b581b2006409c84db090231a43959607044e06d2079c0d90a5e136c077801906ae09842a4843d05020dbc40b881f237603cc66688dd199503ce29580d901e656042d24261803230f407780d90272) (ReplayFast.packedGroup 6 0x8ca131c62f1cf508ce05594fa840f0644096924a83cb5b440c641dd8672316a04cc481013103360e18c768033033400c41d186721be2054c11f01510736037806d1651072e0368b348393398400181b3815a305a0a7c6ed023d03b633d87ac80330064076814f16d106c608281c2829f065409e8b9f03660142076c01901da034c094814f000606c464984cd020607246008c83015a070c0b88c770fc61f9442887c51ef61afc89883f11666326414a806d086d0726081800316aa1f543f08171015a320a0d8c0d90ea23cfc0018c1a833b480c5aa414f8006308c06c819d02721c8c88387510a5a040c001814f03760eac296800318fe3724056883702e21f943f48843118a1d9c35f9565072243bc64483b518e63f7426b91d8829f1c8c296852f0206000c6cf923f029e102c35f84130ece1f5446187e702e202b44ef8b2a833b03642968003033a06c40ddc563182d06c60018bed18fe3724465920a833b1d44296852f020604f40018673272a48fc21e846b07a20f3c0ce80ad02e236343f4806f118a31bc0d88766833b1d44081800318da2fdc4cf89a118f6135c38c819d16a906d6266918081db006409480ed036a4c3c0b541b580062f146508c9f0d9a040c20988a90faa4f3a0cec52d0fa61f548dd91a1082637243c387690d8e195200cc019019b03345b441278cb21114062923c819b1d84026401996d22dbc0018b5f024e06740cb939b0546006402880cd0c7e13241a690a516f22d1c5a5419d80062d7c5128a13032a46d4151853500a1049e50b834d16de0674381826d215103360018b5f024e03345ae419d80064e6c5af416b8006308a0a5c35b2e7225ba0a3c4e121765b42094c0031749049e0cb813106b610b47a08f33061903b60018c2081b3000c61240d380063072066cbb7019a31ac0cb80d300a2042c2968c6918ca5d6c21e8c410c4a02b418485b481a746d463440cd8e2200ac9cd8050816f0d8c2a9407f8006307a034c003149d0186296924880570c849e04019832646cc0f2400380320d94015813d00060cfc1a1405f8d7e1b2c9378292805700ac02f876d0625017e0158127000600641ab817b060d014e806807f220500ae03480610056017c18988730f92208443491a10fc2000c3978521025a02ac2ea828b114a582c0b8845b08c20d440b3850101f2063cadc80c12662014c27084eb186e5724618405f862621cc41088690fc2000c397812d01561754145817108c20dcc07c8327161a57945f140538156017c0b8402b81a60184034827701b2051c0158053266202da029c003003209dc1b2829f0156014c06640b786ca04a2015c01902f60d940159331069624d2015c0b7005603b205bc0190006014e1938bea8057052c13b81b5245202ec0da81dd00a638b40d2820703721534115802b2689014e0ce8e05036a0afc00c897b12f22fac62781b906a607242938e5d18720dac72c80b70c5a014c40c818302d205ac08487f91bca1e8413287eb2ca506d61b2834b2109051e1b2829b0032000c0a380ec829700640bd40ed84ee02ac06640d981a6012c9718003003203b41b281b480c3049c0dd8069039a4cc40e581cd06c2457c159812d0e560c6418d831310d24684001852100c207445b792e30e9e052cae48b6680c30d84395831310d24684001852100c2138406c8b25163a572410fc74f25c507361dc8b528397012c971831310e620840018281077228745cc41bb824e01a40dd80c10b1231020ddc28100061484268812d2e220d440c78167102231020aec0c11169052e3af8509215e138408b82ac828f0cf458f4129853e0d2c822412780322da2076c333064e2e72069c01918bd029e3a8966480d301a4053831310e6208450b8357114901a60348a610032034a06cc27d0759034e1b2820e814f006452c40698032000c52c887b10e62084b868a3c8093149c076401980d201249518018806b2e9cb9a8b06803300d400c84f90a4e0d5c0248761009a000c36c88a50a02569440b409fa73a0e8c04f4069809201a495180a6816f0a2c2af40a7814e01249988003016e0a041b2829f2079029e02493312c0e012498387570ec2000c026828b0156029c05b836906a248ec3cd84b327921a7c066c0bb1c8102de193965c814f01243b0804d006a006427c8527102e206442487e10d7a582c08284ff14a22954062975680d30124951828100921d840268035003213e4055800314c2041419f95f28093029c06680b7014e033403480190f0a0d942738049025a064cb5295c101b23da205bc1930262139c0348049000602dc19e816302be00e40698b25131a2644bb88bb4816f04c45da8c3f01a645dc05680c7022602dc70240d9825a000c1938b1702be257c5d082a5021e03240a340a7819a00d400c84f90502029a066c1cb00d303640348281014e30fc05680cc814f297c4c580a681df1144426406980d2036407780030d9600d400c812881df0e2429380ef05aa296a077c38900061b2c293803501de4b8c284874f247e0a443b340ef8712000c36584cb050228f43888327024d01a663580ef00d20362094c4e7025a064c7c28f7126021c0a034c0030d96149c0344127abb61ce2034cc4100d220644ca899926660a04ba340ef81b203bc4f08a9b0502029e001833f020a149c26592db06e612ac09381291032)) (q (ReplayFast.packedGroup 6 0x1b2c0cb9035027602b409382a3078237f209dc0bb032e04ec5c08b8482771b2c03083510cf1046602380192dca146402880f715a202ec3658197206a049c2158287054503de02380190232065c07b4119808e006481a8af7017601340578197206a104c940961705490066023811900321d841a2853100ae45a4384811f01760134028946d098a10f405280af0a461b4411a813b25260ea442984ff10861e4c207413b93da0e4c73294490c5227c409d89f4846b029419c81071be5006608c831b015a13e402380bb08320064365812716e1006629d8019153608d402644198636011c05d8119015a13e402483650832011c29d8019009a297c11ac0bb020a37e470b82e705c60de473e8e291cc2393439982350ec639dc71e859728e90c6e023805106360464215cb0301762ad436581268637011c0288119008e148c1b280bb063610663a886cb0ece230c42a8fa5024e048c1514127815e049a18dc0bb13f201340ca80af06364a04209c63f05d239ea18dc52915dd0466023853b15a214245688c37187e104c52940f781762e040264047823203dc18d92a328ae32046488c9d15d214ac36f807b0182011c2b18410808f11b42358c7519160e4c02390f527510c6e07b84708343321436f807b085211b423580c100ca31e40d08c8c81ef0464951811928ae046407b84f11845049e3178e7d1cf6566c89f40f78232515c22a80f72546046207bc1190692000c27392a10aa604b40c984290a160d4418d8afd08322b1c07b91770226049a18dc0032e6e2b7208cc42b184210ac52780bb08562d7c1a3831b087602bc21893612c521bec08c95651cfa39849b2948a886310c4210452980de0e4c6c6939d1ce110c65af80af01760d1c56681051bf205c40e182e70fca305473e8e61112a4c1c3998693183d0c6e2158c25087610ac61195cf063610c49b044f38a522b842b18c72886310f43878acd0376307c23584308877305c215c471000627a4215833f08761d8402680af100910ae279800308562b7a205cdc508150c6e2108413063514d664c8003160114461428f728a1b14ec054449b8e46126c3a34509868a02a227ec5cf1b2d0c6e18d8ae889ef04ac26b44f380062b72093c0030e1e4e1cb9b88d1121a242c61b882124ee2a7c093807728a22be220cc327235e4e1a18dcaeb0ea20db420c88b923760c6c9c344f1ab9e306c20c88c310aa495407c81dc89df17148c944d7899a04143db817089ab03e40828a231929132e5fb8329165512f60c989b3136a1cc427386732c2a56bc59985cd052a4a9460082a1224a2d3a17dc495182e02043128b19254a2f8419582fa8377000c29681ba89530b6c40744a7947e28da24dc6bf0a05017e398805e88c7118c2e5806f0f62489a24acc1726b23052246c12b090f0414a94923488ef172c345447180062b6a22fc2d9062911560018ade88871b2c61b42ef8c4a0bba21fc003062510ee0018ad088730a7cbbf443780062b62214c19308510a1e143915888634ee460c442b8aae10aa216c4cb0d9614942c3442b800627a2214c4e72815108627c836c88331494ae444138d96140a16ac4cb05a9104664b800315fd03d607a82b487c302b4a64439b871a0e3c1cd43d98be617c404343d7a65e4d521e9c59f2b750f460828b58879f00eca7040598e7e1d0499380588793038451543b988e21aa21d6c59d222d0eae2318ca482b3186c3cd415382b2054c2614389850a0e221d1c27f05022cc210ec21d0b7a565a03dc19300f50e76291806f0b510166043808b09da01621c4c28115cd0dae47b94fc86a7116c65343438b46160a182c06d06090cce5668adf06aa2afa186c30d15990c6e566831386ae2b7a186c353157d0c26271844280f704b403d43078176425c734430580de2ce2177c5292ce10ba61748aaf15ea18bc58042e985d201343148af685d3189c5c642d58e1e1d4480b42bd800614ac2968c8282f3149c92a885710a21fa445f81790a02572214bc75109922db45b5870f0b96405a0eec4e703b907d660d8c210d96308a0eec12d262100660548865003107463a881d081530064054834d014a0d1a0e8c4f12cc902a60fa813d02060d1c1a6805715420d1c1a68057015246ccb4081f503ba3da2054c34703ea040c09e81d1023e0a5c0fa834703a2014426682bd01520c7c6088b79181d02a60fa813d015207460fa8347057a04f41a6803303a2015c7b442bd820604f40ca8b9f15410ab6120885a852302941a6426d8f5e06f4022815a8467042c02842078c4e1d4415e876883eb09b411981f5029608cc0fa826d00320b5409681910fa218c401b82090156395473082c11c5107d6148826d046607d400c82ef12e22ebc18280bb03220d6c8e481672e720ab410384e105d20142156c56b0af227544e1863d05590bbe0fa8baf03ea006418280bb03ea316c5f583211cc10ba629380ab021605e43f188512526316a16ac1f5175d0af63d588b8852307d400c830501760a42136c1f514b1071e0e38e2a8467034c0fac01904da08cc81a81f5014a28bc0598934852f015c75f423384660a5a156c6291cf507d681a82ad00a2047c08581f4855b40d48d989ef0176015c73441f593de07d2152c89f1ce10a5e05d89ef05230d347344287a63e3e9213ec2c11c7d09b600c80bb01560d1c7344233832e) (q (ReplayFast.packedGroup 6 0x27dc4f389f1064e03141b487c707cd03ce18d828b015e03cc09583250bca0da4576881d018a1f141f340f395922b1c5628ac3298a0e72066c00129860d2a058c0b10002530c56640b7a98627acb03923f15c62b8491c87d310920fea058c3650695027e172820a80bb14ac059805c80330e5c41e40018386033407980b70002065400c91050a1647248d980512eb610f4272975902fa03dc502809f016205a43e8855300f645fc01c805527160dd421381510e421c740938c3282d329ec51d8a99015a1b543128e648163027c00080f7032a00642728a0502fa070c06680f3016e46cc028975b087a5d641d480bb0c7e567c058917f05ce59fc61940b1ab3202b4737409f800203dc0ca801909ca28140be81c3019a03cc05b91b300a25d6454d8cdb197a154c058809f015a0e4c14283751c8d03de0be81c3019a03cc05b8001003206548d980512eb610f4239819702d203dc53d9599151228ec05684c90daa51220b4c17d019a03cc05b801900020654882850b23665d6c27281dd10fe0ea405d8a252b320dd40b44197803205f4000975b08e606840e1417d81e602dc5308001003245fc03d819523665d6c23381970c2503ce00c8001016e03340be819509ca5d640e180f3017618fcacf923081e700040ca81c3019a0064882850b23660144bad84e510fe02ec1ba80f2838702dc56f417d832a441428591c90a3246cc02884e52eb22c0c609812b020a133405681c302e2121c65e87e3065221445a184910bee4c72066cc41016f02dc29d80a9016e00040ca80bb2466000400c8195019a02dc882850b239202ec70b80ab256a2dfc1ac8510819b006400080bb032a46cc0be83a9016e441428580512eb613940ee887f06ea033405680f314362942079c0ad020a0b7c07982a2819b2d8c05580cc8343000402680ab003202ec0ca91050a161394bad887f06ea03320bec001032a0f0405b80bb17020a8a093d67f0e7e080438340b7800200640ca91b300a21394bac80bb016e2b441d481270c7e0ba4a258aef04c62a9a093c0190002065405b8ad109ca5d6411a91050a165d6c502887f06a20dd40934169815e09e472341278176049c079841b1555049e55380f3815e033613c8e00816f006400084e52eb20654940841280bb18a49ee400180320004079853b00ba02a400182a516be4a8c6d580ab016e000c60d800300d2041409340b78006299461b8c6d17ee01bc27b405d81e60064000805d0a1901c62668b5480bb14c4aee93072546000c6d586ef054a2d7c02480ab008e306c0018069020a13340b887e30fca480c428884306e20e4402e8bf90256101426b8ec31659017600183f71066307a000c34901e6000c0008019054a32544db89b909ca017403886df00f6064c21483e5032e5854b74407181e6000c000801914e2135464284e5015a0f2c0e181710366300c63c87e30d7e04ac42884d706e20194a0481ca80bb03cc0018001190a00641528c95034229c408281c3050e31e2000c0f30a760004054404380062fec5de8a6918e20c7c03783e08003000405b804301e6000c52780f3057a000c00c817d02d201c40e684e50a5e0172038c01901e605f40b4810500e202b400180cd05be13ca0bec2bd00061afc37a81b3039905a607982bd000600640b4817d039b30dc6498563191d05f69b0956507ba1d120b4c00101e6006403880ad020a000c0b481710fd21d1446285f702fa0bbc5fe417d96660ca46004169820a000c0b884870fd204ac4628c0105de2fb2038c04701e5010e00080f3057a000c00c84e5054a0a1c0218a6311c623945348a6507261324056845700e217cc9f486bf0de61d2ca248a6708d60bca038ca6314ca115c53484c90726022c5018071232a299c2358d8b28563762021c2a5000613940b48c3719262fec638875102fa2cbc2f993e90de61d2c021846b0572321a021c5f3000626944d382f30d62321c139804282d305a435f81b39ef6215c3f48105000606cc0b84169820a0a9415f800327d2022c0e6874523a2084416c82e30006073408281690386000c5fa80ad09ed033600180cc82d3041415e800319062fdc26592d51ba236cc36286d302d108466c98d9509960e4c5fa8329165105a6989814302d21f5415787e10fba05c43f580ab283d000600c84e50e461d2c3a382db05ce0004098931b062e0844225400180321c8c272874705ce0b6c07980030002293c13881cf00060f2c649877d191d0f2e39187470d7e140c0b54271839e000c641849b186d00063918139062e13943a386bf0e9617140e786111b3e022c13890dd0a0a54dc2a4846b0d4e00040e688a114c629941e58a66800333740008ce2882718fc1748f8081e703cc56640e181f2484407040f3869603cc3b08ad1017601341f8c0af051637fa079c0f315bd0f9e057966081e72b3400c834b2ad211ac0798ad287931c8c1b141978dbe10a40cb83e4875351048e887448637115c2228aec854b1bd44164263815e098a143c3f1003108d63a88adc83bb01ec0ee842900aa0b9c9f4938a832f0b9c1f387448277122400181050791049e16f8c14808f000c60b4019808e2e7c00c40b1832e139c058807a81ef065c273807b025a184c0af401981ee006405d8c3d015a385c0ca804682333afc7b58f8481ef2b6c00cc019008e02ec08c805101ee) (ReplayFast.packedGroup 6 0x6641e6417d82fa06ba0bfc48109be18220bec8a7201a3e5a0b7c001183a293c09f801d22aa2b34013cbe1163224b460d401d803a05bc023802706ba1cac3a2874b05b65672013c01d0e5605bc1ae80470f321d7c3ae9739039e450c014940f001a06dc4f98f97272e009c091416f803a04fc0b793e505b61d120b7c01d0e560d8409c93e5036e117cb9c82db05664b8c3af813f27d2073ca07838b134e3e2c0f8413f827e308200ec00102de05f40238c5d003a1afc8aa80510a4a1c7c728800114ea52fc3a78767118621542488ad7020a29620bec001183a05be1a5804702de1afc8aa80510e3e52fc0be8add1c5e297a0bec74f116d05be1a58047003b4554961874522ce00742f385ef00a21c7ca5f94c106be14548fa8379031e007c006838b2ad6448c08e81e703e105a60008ad682b30c9c8e14137a36e21ac901883f2976305426e813705fd04fe398805e827b04b46d1413b970604de1c882eb182d049e5c183912752305a07ec2892db102beb008869102a147c31780af08b650c403d405f869600ae023802b16de2a9402f893712665c7a02fc0e100022da4296805f10f621a4494892516d62d4c3f0835f1b4a0644096914f02664be40b38b05152605d202fc35d074a1cac098973908be0ac449480fc8057017c0158adc81fb04c41ae8191229e176407e402b808e0384015805f008e36940c8812d02ce368c0288c6301561194a9240fd83220f32015c02b00bf017c023898713125c7a021c52d0085017e023805f01f9045610e86ae81fb23fc480971e81ef03e408b893100a1017e023805f01c30d7c6d28191025a06348fb83810a2a503414c879b0cc205ba02fc04700be36940b380cd8a5a033202fc00112fa25e462c835f1b4a0644096818d0c4e0a3c28585152da2017c25984eb0eca1e7c61588c10c8a11da066c87b044e21a2023c047154a011c56e804713d2011c56d8047019a580443580e100a203dc1bc93eb13e653042178abe81ef09e404f40f3ac9a2b3a070d60110d2468428f935d2b92087c55f40b780de02da066c001008e2b5a05bc461027d02c614c82791ead0266313807bacb65802038c0231f01011e02380bb015a385c1bc83771c9a39b403582511c7901760008b68808f011c5b1404989ba0e52023c0bb170202ec1bc88aa80872c8c43487e1234225a2015c00118b9009eb2583bf27c90066388802a80030004a61802700f6000402e8019009202c48c184e500961c7c09b9569282a04bc298800325c63d740bf82a7023e011c038846708460e840218517027612146898fbb0726266a038c2a7008e012ca0a8645013202dc056800301c20a9c0b887df0fc6212490180cd0006293c0388c1a819b2fe408a94ca816f000c5358bed191e02b418f848c8133000c5df8bbb050a5ac2024c05d0162009c02e807b0a620004025800325c6129c02484db01320722024c05d004e000402592e30006129c03d853100320a4c08f813b019a01242fc8ef301e603dc09380b681ef2fb45fa85cb17fd03ce00180f714550126013805d00320a4c09d811f0092000402592e30006129c03d85312bba51b407981831cfe03f408a8127018a322a093c0030da24b545274115818a2fe207ec0c5177503ce09d804b25c6000c298923b26d6100c0b381750fc6480c42880f325263082079cb9b17823e1c51540cd8006129c5dc8a6519022fdc36892d480bb009c001805d00f630843df8000816f000c53681b118e901763988019004e017414991b30032000408a807b8032009c00182bd016e05ac2b18c1e80bb0064013800100ba4a8c0c984290dbe01ec4f98047015a3ebc0c984e70006033407e89b1135a58549df80f281fb000c17d40f385422fb459883a3038d033625e853480bb033429880f3004e000c02e95dd01ee293a02ec0cd00024cc407980270006293c0138761009a02ac00087570a62149c00c810501ee06cc0b884e30d7e1f949e48779108610f430f94592c221f8c9018003020a4fd45f68bf907ee0172066c0f3004e149c398801900060334535856314dd03ce0138003000229940d986cb19064cc40268bf7015603ca058d2a3069100660588027000600645af40cd8912009c00181f50365006600094c3068e02c40138001000600641a587bf18410066000802700061cc41a58757260e049c00c92a308410066013834b000203f406680b30a56000c95193072c0e299c531839321de031400c40fd8e6203340138003000204f41a58757260e049c21080f7800606c460a40f382560cb424340cd816203343b0834a819b02dc1a28c3e816f011c013c0012986009a058d4c30001009e013834680d754740ac4027804e03348b484af00021d5c298841d2a4212cc2a78345017601ac3b084390099027e05d90971c9901ae3b0804d00021d5c29895b70d3e027c3bc4027800202c42988757004e2f54a0b86ef22821de2013c0b10ec201341a2853115a20afc0008193266203cc574890313d62b04196812b016e2b9c08a836d004e2b8caee83d515c1009e291847b0c520a3c22e812b015e0cb426c853707ee3c1c419883d1082211c40a826124061fec449841708fe53cc202824b049a1a3403580fd004d03ce0c980bb00022b441a28761009a0fc499887572c0e4c1c1868127063603cc07b412789b61bec20540f78516))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc5684041807e003c020851f00d6134c8db886710d246ec8d0967100ea4e849db80cb06b22d4a065c64506a2187c5b983790d5a10f4055827904de5d3203ad32917dd01ae52e86331479010601f87510a3e003c339804109a646dc0cb886710d246ec8d0967100d62db4493892327421b049db86c90c0a09bc32b88b50b1901ae28f91b710d24684b388867237604e41fa802b06f230f49d093b70d9209bc1358e952ad64002020c03f14ba285c0578a52807f015437a800f007e2b3409d8a4f09a606040e78054807f1bd428f8075039e4fa43a285e90be2010401f89e9157e2a745468ace8083285c5a98b05151a2d8201fc0750dea454438584df0776459c28f806b09a646dc915886906a21f848d0855d2ce206240c7861f06f205bc9cb803f008101ae52881af2a5a222202ac0550ea201ac04381b680d71d4428f8051098e01ac096819121a6065c43486cb2342032c5b6406b898e1d44869819710d21b2c3f08a5d15b62db4748922280ab003c03580550ea2306c26381970d7e1e940c0d32917c1015609681910fa2053402a8181006e06341ba811480d7003c03581b7949e306c566810503372e2c60b406b8ea20144263806b13d2434c0cb886b0d7e20e490193e90e8a2a742e285f100da1a3c567406b80a2131c3a8800121a6065c43488730d7e1f843e493e90e8a17c4045819b00d606bc0d9c1050cc506be500860314a1066e018835b06f2048c3e683f505ae1fc458d4181825a052c0b58055029a17cc0c6837503bd053617282e30e8a459ca388f78827f04fc0b585f30be251c4b79929f029a1a8c0bec22b06cd05365e1814d012901563e8917f02d6015408983d882df3c743b1888d0e6905ae802874505ce509a09fc4ed281a531c0ad411581ee21dc3b188911e3903de45d880310f1032e015967081270974065805b012502462f982e50229003e000800f01223172076c00101a605a2049d7392e3a0c62048c00f0002024462c403182720d6c0184091801e00040488ad680631c8c18c972705b600c2007c093001e05ac0078adc8127003c0058c6b01da024c0078c63025a06445b78c6701e7067c326827b08ca008c3bf40ed8126003c053c7d1025a06445b78b8715b9024e0078c630016024c0078c6b18ce2b7443d88690fc2219c8dd8b6f0c9a4ed42809611187d024e007800b18d6003c0498add17e25c5452f4093801e2dbc391813906b6117c18a831905b62b7452f81cf006201441bc8105051e3b92018c18d22720e02015c19f0045003e00780930056029c076803108224e841ab8c1e81db029c00780930ea200ac28f80ed16d6318403d862f187503b602380f280ff01fc56c40a7801e2b6452d8b6b236e21a41fa8c3a80631e9435f82db23560d44389400f81261d4401580ed00621e9435f82db2cbe003c0cb404786ee1e9416d87128063024c28f803113d22a94269804680631d4401891b710d2468417780a716c500c628f8a172cca230c8f48030801f1c4c45c84a106a2003a079cb49238903b604987510a3e03b456d804380862db2076c07b0c4e03ca04cc64d2769024e049800b18c9024e00580ec805700ac049843700062afc1aa87510301024e00584550057002c0158099012603dc5f68b6b15b22e2452d812d03222e1c3e840f78a3e03dc55f8207154903de07b804316a503de07b807500a2131c0e88929124a2e3c32340f783a22e2450b4099801600ac612809917c201d460d809d898e4ca204ccbe11712293a049cadf013a3192015c00b0056024c630959517da026452d812d0322368cb46805081332b644c1800b12fe12b463240938a3e024c0768751027e02643a8851f142e04b40c880f71b46057c02884eb052e2d8209fcadb16da07445f740ed95be02760218b708127147c0498751013a03b404c8b5281db1d44269851f0e3204fc31396711172230c45f91bb23d220fc3c380ed0a7d04fe28f807b01e718945b1409d95b62db48db90f1014d024e56f8b71236e21a41fa8c408057002c0158c250ea2293c043cacd00bf308426881970d7e04ec0fa402b97c2002c0158411193626bc4d584ad15cd00ae0158c24808f189cb34967080571d4428f8c21055601ea00ec34124fd004e1ac832d2e31002e009800302d2017c00e80470026000c005802b15b9011e096871f06c2457c22f84a88057147c38f812d073e000c1b2830d07125c44263809d15f5007602f801300060d94000819911fe2b7448089e90a3e134c2a088730f9200741b0813927ca0f34443818d05b644bc060838901e50076269854110e620840018365061a477455f4013803a004cb6a802a8027011c00e813f00171c7c97782e70e3e4624b4984ed025a3efc0b088c90026002c0434047959a00a661181bb183d00760b78047003a2cdc8aa871f297e0d7c28a91430cc2097499f81a325ce18640cd818f06f2048c25a820b0d2a506200ec01d02fa00a2035ca1716d22a945a9892d160900a60b7804722aa1c7c00e94bf06be1d7c8a181af00d60de409180930cca00a437982db05ca4e647f38255041609a430c82f512ae47d2014c37906be450c961874509d200a41d680bb041506be1af81a1853a0e02049c35f22861c7ca5f861b0ebe145433585b32b421d143a582e5096a53040c783790126082a0cbc51f03dd05be0b7801d0002) (ReplayFast.packedGroup 6 0x297443d8321026e0d4484b8036826f28f409b908881a705dc530817b0026034c0198a5e82f704fc0bd8a5d10f621a43f0926b14be06240b391c9033b015c18341898a42582c50b4181a41e193414285c90b8e2aa49da417b82720d6c26f96810e46297c18c82e114b6351c0bf4177827e01442e18a5282e353345f04101a36e21ac0ce8be080e7040c29080030e4604049f493371632305419a80728203000c35f86ed020105ae35f850e82cb004c09441598a6610ba0a8c1752536059c9b7878a829b46dc435920309a62d545f794ff17e104f68db8867237604f45cc413f802628a209ed215176d04de1ac8a60822b22d460b41019c5e306a013c501004d03fe29088990726114c71c83af076203fc20786c30d9e0fe207bc899182d03b6866952d01a9039e00180510366048a06dc0c5089e148405582792e9901d603a8c6881ab116c9e940d394c228f438c8359270a233c8f496b314a5033614e837c8063091401840cb801636fa05bc00b24f502beb5b84a68153002c14840a7801602a204fc00b06f50246005837c8117002c178408780160bb203dc00b069901ae005834680c3002c1a4405d84e6156202ac00b035500fe01c8150806337b41de402f881a00ba015c2bf01a9009e296960a804b0be4028401380160c1a007d6c3001700040078ad70002003c005834501a5003e007800300160d1401280132452550c56a8adb26620c340ac8abe8027003c001800b154a0d144f484d300260c3413b805c8027003c001800b11fe2a9400980250eae1d649f080db061e2b6c13b9507007d00960078003154a09dc0078003004a00ac56d40258026003c001800b068a5094012833315be2a7455f83c3064627a48e1922915a90096009800b284a003c00181cf25e6553c2628af10a8221cc41089e9154a102454e40138016004c914800f000600945528ad915b62b5414684d10a36434cb88887310da0d44410889506e60cf41938a9d157e04c401387570e565a8422f86452bca4c2456740278056003a012c013001648a400780310006009c012836e8063004c007800b2a8610fa009c00b068a003c0018013061a00c4013836f103e47a402a915508e2134402ed7110a3a2b4202ad0d300062b52009c013006100fe00189e915aa0cfca7740318016003c013800306260dbc012802b15b6484407c81cf000600c44f483c3157d00c600189fb1596134c5cb402b80060c4c1b791bd15bd009e0019632804b207c8f4962a801f002c1a2800f1599004e998800a801f002c1a28b5f0156003c9148c1b098e04b4869886910d621cc3f0883f0f9205c407c8c1708b60bac1c9848b182a13acaf28b190512039c0328f792636308498a8be0801f002c1a28b5f001e258c52791b710d6480c0098c21004e30943ab933117c23e1ca6c93f501f21afc60d849d090214cc36d963f004a21dc0dc80f6804f002c1a2800f149e004c61091b710d21f842908b5f00021c3c0cc80ab02ee05c401b816701f204141a88c1b03121bec29984b523e1004e0058345284a2c640098be1004e4b1c445401380160d14a128b190dde073c3088745182e306c60a85c508a60eca007c00b068a00040cc8b5f053e545c60f400b8026000462e800f0026002c635400f805600c4009803f1846003c096801303222dbc6d180510a362b745f88c670e320d6405580372a1100fe0098c23001e04b4009819106b62dbc0c680c1187e09e4b6c403790ce21a48dd87e12ec61e22018c00f0026029c611400f801e00ae001801315b9003e009802b1846004c52f800f15ba263c4c58c67095a2fc2007c00f0026297c2698add17e20404592829927d200c435f86f5087a0f44028403181224fa2015c013005600c4611801316de1c3c09c835b15ba297c61f91b710ce21a48dd87e12c22059c2808189260a1e1c1bc825f013d00c60098c668057004c5b78723001e04e41a5835b2e4e0c6416d82d700624fa43a2837921ba54dc08a4013802600fc005800118bd004e02a8037007e004c0c8813d00a214940968191000225e44be8c5b15ae10b436582d501f201840af835109d604cc8a78c2b0bb21742009c00116d2000452c8c5b00022b5c0bd82790056004c5f5402b80560de405d8e4c805704e4296802b239259c40b395f4806f00dc02ac03f01d9011e09681e5269101064878003135100de000803f001e011c5b4827900022b5c0bd897d12f2053402081910fa204b4323816b03b200dc1ba85f3172a2c7a023c047007e05a2023c03f00ba00fc007834b0002011c52c8beb00aa0de40358b1f27d21afc37a8503189d01ae194827480ab0d645474047800204e41ad80310e46073c308972708be0de402882db05ae4fa404587f1141604141828d988083011c3e1403f807e002c22a803f00160104530800f184a2dc40c88adf027a315c09f8c69019a1b2c280917a8083002c01f8455001e002c6128b71008231a40578c4080832b7c055851f00822fcc095805500a21bd49f48745164e17c419490cb1865015617e8c40808318440e78c3318ae465c444403f82ca00fc3a88041010e00fc0208c210e1e01543a8851f149e5c941a8960122f621a443587e11072480c56686bf149e000409b819917c2471c09c81890aba137405b8c148083015402081910279010601f87510a3e010456d8aa500f6)) (q (ReplayFast.packedGroup 6 0x21b429080690a822c8c65b408d81be0394055846508c22dd2034c01322fe03e4034406380260644a30816700c5021e043801280d3004c0c8946102ce04b40c681330a4205d404687e110d2150c0478ca3137e26f40644063802604b4290816302b6131407c951280ab0a7402a8069001e004c0c8812d00c6026204fc00f01262fb204cc16302b643ec27091e70bfe15a40e9809e80ab0a740078521002601a40c8812d1b46014402a8063a24a019404c4055853a04b40c890fb0bfe056c07c84c70a76434c44b88690d7e176c02a82dd00c6027e0f48b21050a2c347a68cdf1e4d018e9df847901a101560ad810f022604b40b184b100aa032c0d485710aee15ec38081d500c644b404dc9cd23dd01a6009812d0322003c27680690fa2019414e809981262fb49728b208127004c0c8812d16461194142887328ee0304793825904ca050479b408d8a4245ac591408783220e02031c12d00c501ce33a905480d34efc5c995a680cf363473082051ced018e0c380632201016e0d4856d034615f437f8086806f48bc978894f0dde1c741a180ca804b1c8499e400f802606448e48515228e004c00782bf006e0094028403783220d6c09989dd09c250e435c820d0701009600981912392059c0a584c70216225ca4786d11879003e009819106b6009400786b903220d6ca81402580260644096835b031a03048e381332e72052c8e480250ec200dc4ee805b00ce4964ac3809b070a25344698949026e2542033c521002600dc1ad8191025a052c0128761031a03048e4816700a2131c86988690fc2176c03380f902e6123c1c38bb1015624845a881371699019e0c8812d06b60634099914f2e72057cace82bb0af61764b7340378a76004c0968191004a0d6c0c680c12392453c09997392452027c01b805104e6434c049887301921f242b985790cd210cc21e80e500ca43ec23c400f8322003a01bc191025a0d6c8a7818d2392027c089851302be509c0ad84b109d60c648508e97012500961ad807b06fd004e03384d30026026401b4013802614ec012820e8027004c039802500d202bc01b80670206000c0b840698026009429d8199000600dc0398067011a04e408184d300d214848db80d910d6308441f92030672501c9e7870f10521cec27c86bf00ca01bc2e28533182a0e649548351182e110460c407380e6030a06bc461089e3054b9e8c1880e7009403480370006019c0398c230c9606d435f850f183501a6033853b004a01a40018199006e5904610406980d2030e01b806709a602660018025020101a6391802500ce000c8db80d910da307c44a8465241e1714303853b004a06640018067006e307c00980d90c9a11948db88690fc2219c8dd81390206148408f8eb71d765cec0a84067804a01a201bc165004b004c012835f025e5bac025803700ce451c0a64067806e46dc4359203002600941af804b00ce451c04c947b01cd026601296eb00f5019e00980252dd62ec45da877d17510096033803709a646dc434886b0fc2480c012810316aa198c5a94025806e46dc435920300ce026400980c301ae03b49f48033004903b68db886b2406039e583847d1731030e009803700ce030a06bcbb3173248149fa8ba700a213740ac40c3827a2ec2033c0990186019c01b810306b614848db886910d61f8490189c528f6040c33189df1609030e01b80670132039c8db88690fc2040c331886b0a4214ec5b68b6b16e2521c19c870f292e118c2328051105217145b0806509ba0fb4bb08b6280cf02641ad80670186034ea3d829901ad030e0098037168a3ee4583806d01da2ea2033c0370132039c0098bb7236e21b444a88690fc2219c8dd87611762119409f80670c9a2ecc49f893b01a5019e09f8465236e21b444a886723761d8407d864d050a483c5d9893f1276171c2e493b5026e06043aa87530186019c076413f88ca46dc4368895051e1934aba8ba881cf04e41ad87232d0222f418c805100ae38bc5be86bf28fe1dec3a2916d07a613a47434005a7d217cc14c95970b4e0714104800503b65572069d3b50946060204cc099002600dc8db88690fc22ed408181f6813300dc009809901a62edca7f8c6881a7034c08194ff069d034e8db886723762ecc9d086c9276e09bc45a8ba88133026401b91b710d6480c269801301a62edc5aa81b5027e2fca069c037236e21ac90184d301ce040c5aa81b5171601440698be481cf00dc8db88672376004c07380d3129650445cc40e7a36e21a43f08051023e04140738ebe827f034c0284099806e0264081813f171630ea09fc13f18d61df4620413f813200dc8db88690fc2040c3318b6f006e46dc04c8869234253fc1778c3d013200dc0da805109be192c35f91b708ca21b444a886723761934907937f27a102660098bb1006e004c09f8bb7176a46dc43391bb0ea202645d9413f80262edc0098037027e01445da8013006e04f48db88692342148439191590d7e454209fcbb7027a1c8c5da8e2f0d7e041423291b710da2254435920310ce46ec326920f27a21714255874913fa13a45d3413790f621b444a88730f92219c8dd8465050a0fac45a8180806f004c01b835f025e5bac09f813714be29741548a3c826f00dc009868881a704e41ad84df0e46351c0bf8318806f29840bb817b147a1c6409f852101a6) (ReplayFast.packedGroup 6 0xbc0148c21164621b444a886b107e14849848645114e2f8438892250a7a0c8435f813b174901560078003183e30640078003050a164460b402b822e00aa017c00f0006307c0148c2100922c8c435883f09a2004c0178c15005603e40cd402f801e000c0248c1f005e0a1402a87570052308459188690bb6306c9498ba5001621b444a85210a764c24a5b86450c3e4f845f087110a7a1afc3c08507182e0574ac5402f80aa1d8400780030052308460f8049164621a42ed8c1b10d620fc26880130a42306402d83c1005603e42478b2310e61f24433884908ca0a14226864f018a036c1fe877f005e038a02dc00f000630640148c21183e03bc60a4055801e000c0148c21183e01245918c1b10d620fc23284d10026308c9ba80f9092a00ae60f8c2112ce258c096802b2bca2f849748b18809300940244029802613b4012812d001e000c4b18967184a1c7c02a8c1b0902035c15380610052033c84f972b0e85015600780250006309400980552a862e942e18c1680ab003c0128003184a259c4b18013184600a446483c51749014e7928590806b15cc2bc8669086500963c2800f002614840018963004a018c610870f2a1221a402a8053183648a45d28035182e116c05680750d7e526419b8b1901d6016a029c01300aa13ac007800300c63084290950910e61f2443485db12c61e14012896725262e940058053183200d42348331182e116c0758b1904fe4f4c03480650dd217848d2406988d20ed445a80c109f610d201ac00f0006018c61085212a1221a4009805509d621cc3e487e1183e305c94380f90069014e290805280ab003c001806318421484a84886b107e21a426889630f0a00944b38013025a30542308069090248a42708ba500aa305c05680750d7e1bdc373943b17c208a435a858107fe190c0b3881080eb138424c8e8501f20e449e34069801e000c60a846100c63084290950910d620e443485db102a25944b08c1b25262e9460b80ad1c7222641c986bf01f2042407f808b017657847968e5a80ab003c00180630a420152031c00f0006258c3c2802500c6306c7499211072203e4a1a8c1680c7018c00984ed001e148400184c721a6219c434886d2376176c44a807700ea2e9408594a5091e1afc1c884a5183e13b4232806880eb434c009800f0006258c3c2802512ce02dc60f846500e900d6009812d001e000c0b095e500ca00d458c4077801e000c60a846121a6258c3c28025002601d45d2810b01ed01d6436889510ce46ec276896712c602dc3778c1f00d3485490784ef17c1018e00780030a42016e0298c18804b003c012800318463084b00886723764edc007800327421b24137811480ab308460a94b3183100960078003004a309201fc5210849009601f8029002613b4007812d0a42000c4b38c23174a1d441e2805318363064240805517c24ca42678c150be24e9c8c78331004a1c7498b40558902003c0018c23002613b40968723265a3054267816b032d00fe014803f0093003c06c403f802604b402a8117073e1bd479c803f1ef201241c583df05e6003c0098003182e3064b599555024d015600780031846306c86988692342131c009800f0a42000c9948be12cda1e92029c0c503fd00a600780030051010e1db888f018209cc755403f822e1bd479c87f3011500d614a80d4805713ac09683610e56229c18c8079025a579c02981608043007c1c58e930241003e010800f01c2004a007c0212dd6003c009802b006a00fc0288043130225541f1898c808706440968da50a165b54b75835f028e063201fc10b00324e242328bec806b004c01096d52dd606440968035127a368c02d40358056004c0c8812d00420d7c0c68da50a165b54b75800f0a4201d45cc8bb51762580438892f910d620fc0a380351c0e0142015c01300425b54b758c6700863182010c0750042003c009819100563da401f805506420cdc5a980b1161901565cc8b45065609e458382991ead00fe0c8803f00aa2fbc5b682791ee60d64634405583223da43e886310412548c7af403f832204b40cf8941176624f45a281570fa2082405486351b5100ae03a800f0056018c43d886b107e21a43f08867237613440078013032204b42908055007e0064190943b00a20d64270930502be140407c92bf1eb100ae009800f004201d40158191025a01a4262823102bd00ae0c8812d09da1f4431887bd2b123cd40468077053201ec0158b9880ef3d5c12d824f1f0605047a44075802606440058f7080d301d46334063976e2fcc1548c6a80ab2ed44a593a0807f2fc49358b988043004c0c88063004209cc1a88f728043004c02a808700fa01dc032812d03225cd4007808f0aea01a401f8093013e2ec404c805109c257040af8111004231846328c2d018e1c3c6dd8c4681330064630403f80d2004c096805503225cd4047808700fa003cac485650ae216fc2e0803f02be138402883a70e0a0462047c01300aa021c03e807700ca04b40c8800f09da45fc03491e72d9610040498bed011b3da47af82f71e69021e0098055032204b40b184e102b6438c0319735001e01a42b4887d0436287c022856f024208bc0b68187010e08842d9809a810f13d41a880e91e9101a6009819100160e0a031c013025a01540c89735031a0304043827300c6019403e808d0f8a))) (q (q (ReplayFast.packedGroup 6 0xc48e806d00690096002802104ba0034241838d002a0094032808509d217dc014843d08ce01047e384d30a7e21ac9018145024a04ac261872311fa000c4ac4025800a00940018f2f006b0264002802104ba0e2c006801f1e8e576408e899d2a7e3652012c005004209741c5800d003e006c00a8905004a06647a384e52bb23c4ca58890711fa01bc192812b02922422012c02104ba0e2c006801f003600540128f472bb20474a5889091d6a241a012c005120a2444010838b00823f1c26992df10d6480ca4f88fd004a241c2748074804b003400f806f13fa36440928f3d02390016010838b001a15e400d856b016a016c002822f006a00947a38e930c7211e401b829d0bee5b84a6d8086804b016c0028f310042003400f856b023a02440e281c10016026c01292eb030608541be409b8ad6003404881c10042007c08e805100b6001401a843d0af2006c11780b5009a097431d8037042a160c049819506121d1449c86bf1eca23b447489ef1cc9024e480801312f902460028579003608bc2b5863d010f003400d80b5009a024401b40058af2006c117800d016a01342b58087000a00dc14c81c1012301e4047c37906cd001600286a50d3210ca002c579003608bc02d8021001a15cc2b58091038a023c2f980050b2a500a047c02104ba00342b980150106075c6dc809308d21a840474093802a15cc0eb800d0042020c219922d0c1a023e0fe88d8810f15e400d822f001a02d402680210ae615ac00a835b03b6021c047839b245a060c042955d0382024c34c8bc2812700dc1ba8078811f1a5c34f8036810f003400d80b5009a008412e838f090615ac00a843303160f1c0c280852aba0704043808d06ea4e44105408d803652d43528078810f15e42b5807b0c8201e202dc57b0afe15ac02d830f06be450a02dd6eb003608ac00680b50af215ac31d803700f601e42c1871f053a08543a584e51ca20e2cb70805a806f0134006856b0116082c00581c48043021c047808d09da5524006940b22fe00dc010408d811e01ec7b84087aa9200342bd801f0afe006c2b58015011a021c15f8093000623ec48a831d01363f1c02096912cee244448b830f144d026e0438093011a000c006801b002a0974aa4801f11f60c740479373071615e42b5800107e6242431c89c881270234047937304ba15e42b58905136a024c00083f3134626c431c944e812702644824087811a023c9b9838b010e24144a18f39012602660098040812726d412e838b0af215ac1f989a3136218e4056845d0c4a39cc7378467223d021e046808f04ba15e42b58003122a021c1f98909122218e499d4087810e0102046c08f23060232047c1930322023602080131201021e006801b002a552400f801311f63efc48b83550716534cb3b84c7010e3ce4a5840798af2006c117807881171c9c0264087928e004c47c40798e52013203ac5f707d901365528075154a000c5af804d00f206548da4079954a000c043404d80f22a940018b6d009a1224043cb772d8e2d7a03ccaa500eb004c5b4404d80ea515c02694c300f22d7a026c04d173e021a026c08b009a2e7c2ab8b5e8117022c5cf8b5e8117000c4f2408796be000c55a407980062a9203ac05116be000c556401d84e60074017407398fa000c57940558006004c60e405380a6414482c867720b5014e02986810cf64172029c07320a500be85c867f0d0a430200ec67d0d0e42f200cc0191d61003e007819d005d003e029802f003a0d6c0698139001e22f456c8adb01e62a92029c055005d0076017925b003a003c56f401d803a0d6c007802f00a601d402b80cc80eb22f456d4053803a003c017897100a62b6c45e802f00ae2df41ad8139001e16b4b93947f1b9601d486f405386ca2ac4b40812311790076017801d12e2003c4f48a9d06823da402b9084803b003c56c8079001e014c867870f10d620fc00e8a9c80f30d6c0c881a080ef3c8c0d68a9c805f00bc3b0807b060d01d60608a9d01fa2b42034c095012e07ea031cf231f02091c70b40619fae430c1238e7c80bf04c4133831080b7012c84f4055801e496c56f4053801e27a200ec4d90039012e1a983ab196a115c664404980de3eda021cfef1b8607e47c6403f880e1682017c01315b900ae2f3967480530e341c583e8804f07846db4011a26a372c0b080110219009637792eb011648bc10a829c80330b3c7534013804e00640158029004a003c290800312c6259c6108c25174a012c0098c190cc24f845f0802f05521c441908c23293214cc1eb88b08027003c00180291842004c00c84e110f621a440a8c1727520e4401f8c230a660fbc24b40278006003c00c8013245200a40968c211846580443987c9005e208c032919f16bd0066014800f004e010c02493310006308460d8be100322e92024c043005200940078003193e32542ee8bc4808700ac00580270092000c007896300523084268852112ce306c60b845b015a014c60c935700864cbc60a80dd0ef5014e0078052804f00a400780130006308460d8c232c020f144348ba50fc22d7c013805e805f116c60b402b809200a400780130006308460f84d108ca2c8c434886b107e00bc24084e100aa016c60a83b50056551c5d28be12c4a50ec61186bf09323a1407c839127ee305a02dc00f0006012460f8013050a) (ReplayFast.packedGroup 6 0xfc028823f1be2042c083806713c500d602680351d950016002804680c7001420f4061800a1d6a02ec00522dd016e0008f70801b1dcc006404386ce013200cc01900860b3432440439ece0b4c78c401980323af2013d0c903e5008e1bc80150099007e02181e303da009a004c01f0016159c024804d00460022018c05b00ba0b0c0188ece80bb0924719405b907608e411f82c31c7d01063b5805b0586010201fc03f00ba41a4165908e80bb00fc16882c320ed016e8168e53046e401a004c04900123e02024c05700f5010641d8ed4807f3c2c77482c51de900de12b902d0482394a00fc01f004b02a4026401f804a007c004800b00f602f415d8dcb0d761de429987ff108900d6a678dea804b0024006401f8012013400f80bb011e082a00fc61b014600dc0268009006a55aca8e8379004a00041159345014201ec3ba8517096e5b7c23a801f1a4100de05180012ad65474ac58475003e3f42014c25700523b2a01ac035012e00dc01f824704fa390201fd02d058240e201bc2410f2100d6400886080530b0c0f54025801201ec01285330c361de2012ce99001621f411540218976017418082ad1cbe0b2470f40098c7e01340528773082a002c01082bb2b560024a508844804300a4010804d0c7e02943b9877702d202cc0f9800b29ca0c2c01282331be100a631f800b0052014401a830b26b6015c3b98118806b002c20a800f056e013431f80a50ee607ca014c63f0eee1dcc012800b082a003c15b804d03e60292012c30b2c7d00865688001002630e200fc021003e11142278cc88043114422e8465197d007e668845b1981006e38f83c8802b3d24791823b1c2d000e00a800311fd00564b180150036013405281a7034606a400f800f03e61dcc010827306ea094c0128fb5201608f483c4025834a547c4aa40218036005402680a5034606a40f98773034e1f6ca958fe70582127ca8d401f802a00044bc401b80f6005649e81a30352476a002c90100260014012802912f900160428967002a01342bc856b0c824dcc00289d9121e270c31780b31cf50016002838b0002411c03c4015802a004c48a4015801e021c268804d000a0e2c2bc838d0ad6004c47e93730c82242400a891108b253f4434886b107e589497488f911ea002c03c801b11aa0cb43d687ef0b8a1c94109967880370134043844729bd005628f808709a2013412e806d087a11a429f890710d24814a6f844711a90036026802106f2018a002c05b006a000c484803f04ba00dc23584330c8a581c024803500060014006801f0036005448989071212245c02094b0809301bc01ac035009226d4026803700020974006838f0af20e342b5805b08d61e9c320937301161ca414c81c080b700d42bc856b0c7624e403040498092016c02680750c4e15e42b580350c76018202dc049006e020c12e846b000a1b7c2fa806508421b2c4e081b111e1012601b80010af600142b58035009101069db884f1f4900fe12e803708d610cc1cd838b0ad657649038faf0d2a39d201bc037008200fc02d4083800a110c4e3403f800600d448a896d011a000c12e838f007e0f1c032804112d638e44bb403f811a09743308035000a191404380030082020c2bd856b0dfe0e2c0328917216e16dc1ab803e811b010404384d100060234322806f12122444141836b065d01be001806e811b000c01a8915000a00d401b80410106021c2b585790c72000c2bd86ff001a007c00d80151f1652c41c586cb216e430c4b6818b018210cc21e840d2e99021e0028988810b000c4804083806a146c28f89d280cb00d4002800d003e006c00a891512261b2ca584041808200de0328037121d01d601a8005139e276a01bc0370af215ac01a863b00ea24bc030c57b000a15ac01a86ff2186251400590a4806f01d4032804d0af600142b580350dfe00342bc801f003600540428f2b01721904a99803705320704046808300c102160078051122e027447e40838016251203ac06500df00d448a406d871639d2032c04d006a004c4ec800513ae199c028857b0ad61bfc006801f00ca002c0908947038a4a4c08588511d9205e445f82470ec9019601a8013000a275c333857b0ad6012637f90a8806b024c0128029809a09740068579003e006c2b580150a620654a4895330c7a01c2012c9010006259a010c16f009900160028035008200840068015004a01b40428029000a09741c5846b26c201944ce89a32a7e0122032c003120e242422b891e806b001402d803500ca0094036802909a657ec43391bb10e61f243a8828106ae1e2c322818b018259344b54035800a00d44dc8003122d00d6010800d002a00940368085005200142bd857f0ad60c3c0c591430306152c001803480cb0194001806f09123dd2037c065000624240328003001a005400f801b296200a4010800d002a00940368085071601d403783931bb501d60328003004a241c036c25d07160c0a032c00500b7004c4824029800a00840144025800a0084012802991ca000c46a4025800a00940148900806b56cc483402981f20e2c00181050206269c79d8942804b0014010825d0716003400f85730ad6005401280830052241448888f5067601b40a1920310d600d47a395d9023a241c2fe84fc806b01047e384d308ca14fa014c015001a00840128083000a)) (q (ReplayFast.packedGroup 5 0x13a011c04d002613b400e800b000e01ec3b9805700a602ec00c40138026008c03d40138026007400587a525de1d1438e8215004d008e00586ed0ad2008c0788121008a00e40149423008500a601587230e7e54d2011c0130eea1bb43b7802900161dcc015800300ba1afc07c80010c2e209c01182150be6002401883ff0a2e11e40168073186e012c5ac4031904e000423784491bc20132011c8270eea1bb4276876f0dd61dcc015800b00060174976874b2832130425c80630a2e0ffc011800906c6184c0c7402380020ee2009c02b004601ec018805b0e7e088c02287b90025016e00587450bee000c015807b0bde0184752887d27d200c400090c700b500c603d80230e3a002c39190c900560074040807d00261d1410b81f2802712e4005800300021cfc376877500ba1dcc09080f10c2a1aac23c8012804701ecb9684ed0e8e124c0058e9310fa431c27687470ede1dcc015800b000601743ba972d09263a4c02f807d00465b2c090803101e2187428b405fae5a508c000805b88f2012c3d4403b89da04b401d400d801a01ea029c15f026203d201bd0fd02be0f6c0a9401980322182014c00b0ffd0066014824104863974160803680270064009402b89da00aa023cfd91cd100b60168cf719f6101c67c40418146186c05f822a8063082c026400780f600c4bbd800700161fd400e94a90ee6371c11580408063014c30f804700161fd400e94a90b4e371c0184053aef6001c706804700161fd4a54801d00b60914029405baa560072029ce55058637e2023c0470ee601ea023d77b000e08ac00587f50ed5010e004806a807f1de429987fe807751a41e78160805f046c00e4025801656c2011c03b1432071200ec025001604a455c401980a60074341802e80272b6403f801318b2065402d4017826a2aea006c00b00ae003400b8019001a015c005804d007e008c68f80bb012a218c5e1403f809a1e5415a80bd1785008e0068057009a029401f8f4b05920b1c7aa8ead0ee6008a01fc04d014a003402b82412dc6015c02680230ee21ddc05d8bc319e64382011c069009900660068057009a029400580170d12003c02680a700ed005e026950f222a383c2aa400d802e00fc05d804d014a00340f94017807e015c02680a50016005c35b802323ce0062011c0170d6e15dc2b8803f01760dd402b800b0002003c011805f097e08b402185fb1efa316a011c0170d6e15dc01f80bb00ae0134052800b003202241178022802f00fc05d8057009a029400582bb2b56005c00c877302f900fe05d800b037e06f4b1e8057009a029400587ed0f76159ca8792170f5e58c4136849d044a) (q (ReplayFast.packedGroup 3 0x1ec00593452696186c2b394d50021004e03d84810a660102008c01d1d32002c01f8020800b000c005814f00f5000e00580130046000c09684ed004a1c8c97686b72b5600f401b80108007000c27680290f7a008c009800b00f6003437685bb007615a40eb8027003e2a72001c013001a008c001800b079e00ba001c12d0046002c00984ed0006055401c96cb000a016400d874a8053004c00e802905362744a95402980260032013c00100a9008e00987a509da002c00e92ef0e8a459c38e80230406009a011c01d0016058479482b71d31004e276801d0026008c3a2916702c2085c422402380d6004c01183790432) (ReplayFast.packedGroup 2 0x13405d8047000201240354001800202ec00e800b00f6013403880150ee656b47b48f8505a23afa000c04d000201ac0048299001900060358877002654c4008800700060074005800100f600140198019006a0144ad8810b001e005a009c011001a4fa400440118026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31969 : (runProg 6 (evenMask 217) (s31969,get4 s31969 0) p31969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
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
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h64 h72 h78 h79 h86 h87 h92 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31969 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3557,(R (R Z7577 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z1007,(R (R Z4941 u29 29) u93 93),Z1007,Z1007⟩,⟨(R u109 Z1931 109),Z5670,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2680,(R Z6920 u16 16),Z2680,Z2680⟩⟩,⟨⟨Z187,Z3794,(R (R Z7737 u30 30) u92 92),Z187⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z5034 u102 102),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5765 u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,(R (R Z7052 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z470,(R (R (R Z4148 u29 29) u78 78) u93 93),Z470,Z470⟩,⟨Z1372,(R Z5188 u78 78),Z1372,Z1372⟩,⟨(R u45 Z2311 45),(R Z6130 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2994,(R Z7263 u30 30),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4538 u29 29) u93 93),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5485 u86 86) u102 102),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),Z6694,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3209,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R (R Z7611 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z1040 u92 92),(R Z4963 u86 86),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2022,(R (R Z5714 u29 29) u93 93),Z2022,Z2022⟩,⟨Z2742,(R Z6937 u30 30),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5089 u78 78) u86 86),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2213 43),Z5788,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2878,(R Z7142 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R Z510 u78 78),(R Z4317 u86 86),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1417,(R (R Z5369 u29 29) u93 93),Z1417,Z1417⟩,⟨(R u45 Z2333 45),(R Z6270 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3033 107),(R Z7305 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4559 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1778 u102 102),Z5596,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2554 113),(R Z6767 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3317,(R Z7425 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,(R Z7656 u30 30),(R u65 Z67 65)⟩,⟨Z1107,Z4993,Z1107,Z1107⟩,⟨Z2051,(R (R (R Z5731 u29 29) u93 93) u102 102),Z2051,Z2051⟩,⟨(R (R Z2785 u86 86) u102 102),(R Z6972 u92 92),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨Z300,Z3877,Z7843,Z300⟩,⟨Z1309,(R Z5128 u78 78),Z1309,Z1309⟩,⟨(R u107 Z2240 107),(R Z5819 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2947,Z7190,Z2947,Z2947⟩⟩,⟨⟨Z579,(R (R Z4428 u29 29) u93 93),Z579,Z579⟩,⟨Z1433,Z5405,Z1433,Z1433⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6398 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3092,(R Z7327 u16 16),Z3092,Z3092⟩⟩,⟨⟨(R Z932 u86 86),Z4612,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1837,Z5614,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6801,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3393,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R (R Z7684 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u23 Z1158 23),(R (R Z5011 u29 29) u93 93),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u8 Z2067 8),(R (R Z5747 u29 29) u93 93),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2821,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4080 u29 29) u93 93),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1343,(R Z5148 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2272 107),Z5962,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2973,Z7234,Z2973,Z2973⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4513 u29 29) u93 93),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u79 Z1617 79),(R (R (R Z5455 u29 29) u86 86) u93 93),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u49 Z2502 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3158,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z991,Z4729,Z991,Z991⟩,⟨Z1877,(R (R Z5653 u29 29) u93 93),Z1877,Z1877⟩,⟨Z2660,Z6884,Z2660,Z2660⟩,⟨Z3452,Z7504,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7586,(R u65 Z21 65)⟩,⟨Z1018,Z4946,Z1018,Z1018⟩,⟨Z1956,(R Z5686 u102 102),Z1956,Z1956⟩,⟨(R u49 Z2693 49),(R Z6924 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z191,Z3811,(R (R (R Z7747 u64 64) u92 92) u128 128),Z191⟩,⟨(R u8 Z1213 8),Z5041,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2155,Z5770,Z2155,Z2155⟩,⟨(R Z2861 u64 64),(R Z7056 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z477,(R (R Z4160 u78 78) u102 102),Z477,Z477⟩,⟨Z1397,Z5347,Z1397,Z1397⟩,⟨(R u109 Z2316 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2998,(R (R Z7282 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R (R u79 Z773 79) u111 111),(R (R Z4544 u29 29) u93 93),(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5490 u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6715 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3234 u64 64),(R Z7401 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7633 u92 92),(R u1 Z39 1)⟩,⟨(R Z1067 u29 29),(R (R Z4980 u29 29) u93 93),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2032,(R (R Z5719 u29 29) u93 93),Z2032,Z2032⟩,⟨Z2750,(R (R Z6945 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z258 8),Z3859,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u8 Z258 8)⟩,⟨(R Z1275 u29 29),(R (R (R Z5094 u78 78) u86 86) u102 102),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2223 43),(R Z5793 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2887 u128 128),(R Z7174 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4328 u29 29) u86 86) u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1421,Z5373,Z1421,Z1421⟩,⟨(R u45 Z2337 45),Z6318,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3042 107),(R Z7309 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1782 u102 102),(R (R (R Z5600 u29 29) u93 93) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2558 113),(R Z6775 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,Z7432,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,Z7663,(R u65 Z71 65)⟩,⟨(R Z1116 u30 30),Z4999,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2055,(R (R Z5735 u29 29) u93 93),Z2055,Z2055⟩,⟨Z2792,Z6978,Z2792,Z2792⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1316,(R Z5135 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2244 43),(R Z5828 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2957,Z7200,Z2957,Z2957⟩⟩,⟨⟨Z589,Z4456,Z589,Z589⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5437 u86 86),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z6490 u64 64) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨(R Z3102 u92 92),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u23 Z953 23),(R Z4644 u102 102),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1853,Z5620,Z1853,Z1853⟩,⟨Z2639,(R Z6819 u92 92),Z2639,Z2639⟩,⟨Z3399,(R Z7459 u30 30),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z150,Z3759,(R Z7693 u92 92),Z150⟩,⟨(R u23 Z1162 23),Z5015,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2081,(R (R Z5751 u29 29) u93 93),Z2081,Z2081⟩,⟨(R Z2835 u87 87),(R (R (R Z7008 u30 30) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4088,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1353,(R Z5154 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2276 107),Z6010,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2979,Z7244,Z2979,Z2979⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4518 u29 29) u93 93),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R Z5459 u29 29) u86 86) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2508 113),Z6634,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z995,(R (R (R Z4910 u29 29) u78 78) u93 93),Z995,Z995⟩,⟨Z1884,(R (R Z5657 u29 29) u93 93),Z1884,Z1884⟩,⟨Z2665,(R Z6901 u16 16),Z2665,Z2665⟩,⟨Z3458,(R Z7513 u30 30),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R Z7595 u92 92),(R u65 Z25 65)⟩,⟨Z1025,Z4951,Z1025,Z1025⟩,⟨Z1966,Z5701,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z6928 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3826,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u1 Z206 1)⟩,⟨(R u8 Z1218 8),Z5047,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2178,Z5776,Z2178,Z2178⟩,⟨(R Z2865 u64 64),(R Z7097 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z489,(R Z4176 u78 78),Z489,Z489⟩,⟨(R Z1407 u92 92),(R Z5355 u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2325 109),(R Z6198 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3009 43),(R (R Z7292 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u79 Z809 79),(R (R Z4548 u29 29) u93 93),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1731,(R Z5496 u86 86),Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R Z6748 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3248,Z7412,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R (R Z7642 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R (R Z1093 u86 86) u93 93),Z4984,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2041,(R (R Z5723 u29 29) u93 93),Z2041,Z2041⟩,⟨Z2757,Z6959,Z2757,Z2757⟩⟩,⟨⟨Z265,Z3863,(R (R Z7822 u64 64) u128 128),Z265⟩,⟨Z1283,(R (R Z5099 u78 78) u86 86),Z1283,Z1283⟩,⟨(R u107 Z2228 107),Z5801,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2892 u128 128),(R (R Z7178 u16 16) u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4356 u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1425,Z5378,Z1425,Z1425⟩,⟨(R u109 Z2358 109),(R (R Z6346 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3052,(R Z7317 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z905,Z4576,Z905,Z905⟩,⟨(R u43 Z1793 43),(R (R Z5604 u29 29) u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2591 49),Z6781,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3335,Z7440,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,Z7673,(R u1 Z92 1)⟩,⟨(R u23 Z1150 23),(R (R Z5003 u29 29) u93 93),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u8 Z2059 8),(R (R Z5739 u29 29) u93 93),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2801,Z6986,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z359 8),Z3886,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1323,(R (R (R (R Z5140 u29 29) u78 78) u93 93) u102 102),Z1323,Z1323⟩,⟨(R u43 Z2248 43),Z5843,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2962,Z7216,Z2962,Z2962⟩⟩,⟨⟨Z593,Z4468,Z593,Z593⟩,⟨Z1572,(R Z5442 u86 86),Z1572,Z1572⟩,⟨(R (R Z2486 u111 111) u128 128),(R (R Z6534 u30 30) u92 92),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨(R u45 Z3108 45),(R Z7339 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z971,Z4684,Z971,Z971⟩,⟨Z1861,(R Z5630 u102 102),Z1861,Z1861⟩,⟨Z2648,(R Z6829 u92 92),Z2648,Z2648⟩,⟨Z3418,(R (R Z7478 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3763,(R Z7699 u30 30),(R u8 Z160 8)⟩,⟨(R u23 Z1173 23),Z5020,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R (R Z2097 u72 72) u102 102),Z5755,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R Z2839 u87 87),(R (R Z7021 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1359 u92 92),(R (R Z5166 u78 78) u102 102),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2299 45),(R (R Z6026 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2986,(R Z7249 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4529 u29 29) u93 93),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5463 u29 29) u86 86) u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3193,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z999,(R Z4914 u78 78),Z999,Z999⟩,⟨Z1888,(R (R Z5661 u29 29) u93 93),Z1888,Z1888⟩,⟨Z2671,Z6906,Z2671,Z2671⟩,⟨Z3498,(R Z7531 u30 30),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7601 u30 30),(R u65 Z29 65)⟩,⟨Z1034,(R (R Z4958 u86 86) u102 102),Z1034,Z1034⟩,⟨Z2017,(R (R Z5710 u29 29) u93 93),Z2017,Z2017⟩,⟨(R u113 Z2720 113),Z6933,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R Z7773 u30 30),(R u65 Z227 65)⟩,⟨Z1245,Z5053,Z1245,Z1245⟩,⟨Z2204,Z5784,Z2204,Z2204⟩,⟨Z2870,Z7125,Z2870,Z2870⟩⟩,⟨⟨Z505,(R (R Z4270 u29 29) u93 93),Z505,Z505⟩,⟨(R Z1411 u92 92),(R (R Z5363 u29 29) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2329,Z6222,Z2329,Z2329⟩,⟨(R u43 Z3018 43),(R (R Z7297 u16 16) u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4552 u29 29) u93 93),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1755,(R (R Z5587 u29 29) u93 93),Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7419,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R Z7648 u92 92),(R u65 Z63 65)⟩,⟨Z1099,Z4989,Z1099,Z1099⟩,⟨(R Z2047 u111 111),(R (R (R Z5727 u29 29) u93 93) u102 102),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2781 u102 102),Z6963,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3873,Z7833,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1304,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1304,Z1304⟩,⟨(R u107 Z2233 107),Z5813,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2934 113),(R Z7184 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z4364 u86 86),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1429,Z5385,Z1429,Z1429⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6374,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3075 u64 64),(R Z7321 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z923,Z4588,Z923,Z923⟩,⟨(R u107 Z1819 107),(R Z5609 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z6793,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3352,(R Z7445 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,Z7678,(R u65 Z118 65)⟩,⟨(R u23 Z1154 23),(R (R Z5007 u29 29) u93 93),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2063,(R (R Z5743 u29 29) u93 93),Z2063,Z2063⟩,⟨(R u23 Z2807 23),(R Z6993 u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u8 Z366 8),Z4060,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1339,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1339,Z1339⟩,⟨(R u43 Z2252 43),Z5865,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2968,(R (R Z7226 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z609,Z4476,Z609,Z609⟩,⟨(R u23 Z1590 23),(R Z5448 u86 86),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2495 49),(R Z6558 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3137 109),(R (R Z7343 u16 16) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z986,Z4704,Z986,Z986⟩,⟨Z1869,Z5637,Z1869,Z1869⟩,⟨Z2652,Z6863,Z2652,Z2652⟩,⟨Z3436,(R Z7491 u92 92),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z176,Z3771,(R (R Z7729 u64 64) u128 128),Z176⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5027,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R (R Z2101 u72 72) u102 102),Z5760,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2844,Z7032,Z2844,Z2844⟩⟩,⟨⟨Z459,(R Z4140 u78 78),Z459,Z459⟩,⟨Z1365,(R Z5172 u78 78),Z1365,Z1365⟩,⟨(R u45 Z2307 45),Z6078,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2990,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4534 u29 29) u93 93),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1665,(R Z5480 u86 86),Z1665,Z1665⟩,⟨(R u113 Z2516 113),Z6678,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3205 u128 128),(R Z7383 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1003,(R Z4919 u78 78),Z1003,Z1003⟩,⟨(R u45 Z1898 45),Z5665,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2675,(R (R Z6916 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3528,(R Z7568 u92 92),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R Z7578 u92 92),(R u1 Z18 1)⟩,⟨Z1008,Z4942,Z1008,Z1008⟩,⟨(R Z1939 u102 102),Z5671,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2681,(R Z6921 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z188 u72 72),Z3799,(R (R Z7739 u30 30) u92 92),(R Z188 u72 72)⟩,⟨(R u23 Z1210 23),(R Z5035 u102 102),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5766 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,(R Z7053 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z471,(R Z4151 u78 78),Z471,Z471⟩,⟨Z1383,(R Z5192 u78 78),Z1383,Z1383⟩,⟨(R u45 Z2312 45),Z6150,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2995,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z758 79),(R (R Z4539 u29 29) u93 93),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5486 u86 86) u102 102),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2522,(R (R Z6698 u64 64) u128 128),Z2522,Z2522⟩,⟨(R Z3210 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R (R Z7617 u64 64) u128 128),Z35⟩,⟨(R Z1041 u92 92),(R Z4964 u86 86),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2025,(R (R Z5715 u29 29) u93 93),Z2025,Z2025⟩,⟨Z2745,Z6938,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R Z7792 u30 30),(R u65 Z239 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z5090 u78 78) u86 86),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u43 Z2214 43),(R Z5789 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2879,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4325 u29 29) u86 86) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1418,(R (R Z5370 u29 29) u93 93),Z1418,Z1418⟩,⟨(R u45 Z2334 45),(R Z6282 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3035 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4560 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1779 u102 102),Z5597,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2555 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3318,Z7426,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z7658 u30 30),(R u65 Z68 65)⟩,⟨Z1108,(R Z4994 u102 102),Z1108,Z1108⟩,⟨Z2052,(R (R Z5732 u29 29) u93 93),Z2052,Z2052⟩,⟨(R (R Z2786 u86 86) u102 102),(R Z6973 u30 30),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3878,(R (R Z7851 u64 64) u128 128),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1310,(R Z5129 u78 78),Z1310,Z1310⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5820 u102 102),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2949,Z7191,Z2949,Z2949⟩⟩,⟨⟨(R Z586 u16 16),Z4432,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1437,Z5417,Z1437,Z1437⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6446 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3099 u128 128),(R Z7328 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z933,(R Z4632 u102 102),Z933,Z933⟩,⟨Z1840,Z5615,Z1840,Z1840⟩,⟨Z2626,(R (R Z6805 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3394,(R Z7453 u30 30),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z139,Z3737,(R (R Z7686 u64 64) u128 128),Z139⟩,⟨(R u23 Z1159 23),Z5012,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u8 Z2068 8),(R (R Z5748 u29 29) u93 93),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2827,(R Z7001 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4082,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1350,(R Z5150 u78 78),Z1350,Z1350⟩,⟨(R u107 Z2273 107),Z5982,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2975,Z7236,Z2975,Z2975⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4514 u29 29) u93 93),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R (R Z5456 u29 29) u86 86) u93 93) u102 102),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2505 49),Z6618,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3179 u64 64),(R (R Z7356 u16 16) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z992,(R Z4905 u78 78),Z992,Z992⟩,⟨Z1879,(R (R Z5654 u29 29) u93 93),Z1879,Z1879⟩,⟨Z2661,(R Z6885 u16 16),Z2661,Z2661⟩,⟨Z3454,Z7507,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R (R Z7587 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1019,Z4947,Z1019,Z1019⟩,⟨Z1959,Z5691,Z1959,Z1959⟩,⟨(R u49 Z2694 49),(R Z6925 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3813,(R (R (R Z7753 u64 64) u92 92) u128 128),(R Z192 u72 72)⟩,⟨(R u8 Z1215 8),Z5042,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2175,Z5771,Z2175,Z2175⟩,⟨(R Z2862 u64 64),(R Z7062 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z478,(R Z4166 u78 78),Z478,Z478⟩,⟨Z1400,Z5351,Z1400,Z1400⟩,⟨(R u109 Z2317 109),Z6174,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,Z7288,Z2999,Z2999⟩⟩,⟨⟨(R (R u79 Z774 79) u111 111),(R (R Z4545 u29 29) u93 93),(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5492 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),Z6725,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3235 u64 64),Z7406,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z7635,(R u1 Z40 1)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z4981,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2034,(R (R Z5720 u29 29) u93 93),Z2034,Z2034⟩,⟨Z2751,Z6947,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z261 8),Z3860,(R (R Z7811 u64 64) u128 128),(R u8 Z261 8)⟩,⟨(R Z1276 u29 29),(R (R Z5095 u78 78) u86 86),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2224 43),(R Z5795 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2888 u128 128),(R Z7175 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4333 u86 86),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1422,(R Z5374 u102 102),Z1422,Z1422⟩,⟨(R u45 Z2338 45),Z6330,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u107 Z3044 107),(R (R Z7310 u16 16) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z883,Z4573,Z883,Z883⟩,⟨Z1784,(R (R Z5601 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R Z6777 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3326,(R (R Z7433 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z7664,Z88⟩,⟨(R Z1119 u30 30),Z5000,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u8 Z2056 8),(R (R Z5736 u29 29) u93 93),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2795,Z6980,Z2795,Z2795⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3882,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1317,(R Z5137 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2245 43),(R Z5832 u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2958,(R (R Z7201 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z590 u16 16),Z4459,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R Z5439 u86 86),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R Z2483 u111 111),Z6506,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7332 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u23 Z954 23),Z4650,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1856,Z5624,Z1856,Z1856⟩,⟨Z2645,Z6821,Z2645,Z2645⟩,⟨Z3401,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3760,(R Z7695 u92 92),(R u8 Z152 8)⟩,⟨(R u23 Z1163 23),Z5017,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2083,(R (R Z5752 u29 29) u93 93),Z2083,Z2083⟩,⟨(R Z2836 u87 87),Z7012,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4090 u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1354 u92 92),(R Z5156 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2277 107),Z6014,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2983,Z7246,Z2983,Z2983⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4520 u29 29) u93 93),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z5460 u29 29) u86 86) u93 93),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2509 113),Z6638,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3183 u30 30),(R (R Z7365 u16 16) u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z996,(R Z4911 u78 78),Z996,Z996⟩,⟨Z1885,(R (R Z5658 u29 29) u93 93),Z1885,Z1885⟩,⟨Z2666,Z6902,Z2666,Z2666⟩,⟨Z3488,(R Z7523 u92 92),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3582,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u65 Z26 65)⟩,⟨Z1027,(R Z4953 u86 86),Z1027,Z1027⟩,⟨Z1967,Z5707,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z6929 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z221 65)⟩,⟨Z1219,Z5048,Z1219,Z1219⟩,⟨Z2201,Z5777,Z2201,Z2201⟩,⟨(R Z2866 u64 64),(R Z7108 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z499,(R Z4180 u78 78),Z499,Z499⟩,⟨(R Z1408 u92 92),Z5358,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2326 109),Z6206,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3011 43),(R Z7293 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u79 Z810 79),(R (R Z4549 u29 29) u93 93),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1742,(R Z5500 u86 86),Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R Z6754 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3250,(R Z7413 u92 92),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R (R Z7643 u30 30) u92 92),(R u1 Z44 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4986,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z2043 u111 111),(R (R Z5724 u29 29) u93 93),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2759,Z6960,Z2759,Z2759⟩⟩,⟨⟨Z267,Z3864,(R (R Z7829 u64 64) u128 128),Z267⟩,⟨Z1284,(R (R Z5100 u78 78) u86 86),Z1284,Z1284⟩,⟨(R u107 Z2229 107),Z5805,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z4358 u86 86),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1426,Z5380,Z1426,Z1426⟩,⟨(R u109 Z2361 109),Z6358,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3067,(R Z7318 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z906,Z4582,Z906,Z906⟩,⟨Z1807,(R (R Z5605 u29 29) u93 93),Z1807,Z1807⟩,⟨(R u113 Z2602 113),(R Z6783 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3337,Z7442,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,Z7674,(R u1 Z104 1)⟩,⟨(R u23 Z1151 23),(R (R (R Z5004 u29 29) u93 93) u102 102),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2060,(R (R Z5740 u29 29) u93 93),Z2060,Z2060⟩,⟨(R u23 Z2802 23),Z6988,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u8 Z360 8),Z3922,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1327,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1327,Z1327⟩,⟨(R u43 Z2249 43),Z5850,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2963,(R Z7217 u92 92),Z2963,Z2963⟩⟩,⟨⟨Z596,(R (R Z4469 u29 29) u93 93),Z596,Z596⟩,⟨(R u23 Z1577 23),(R (R (R Z5443 u29 29) u86 86) u93 93),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2490 49),(R Z6542 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3117 45),(R Z7340 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z983 u87 87),Z4688,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1862,(R Z5631 u102 102),Z1862,Z1862⟩,⟨Z2649,(R Z6843 u92 92),Z2649,Z2649⟩,⟨Z3432,Z7484,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,Z3764,(R (R (R Z7704 u30 30) u64 64) u128 128),Z161⟩,⟨Z1201,Z5023,Z1201,Z1201⟩,⟨(R (R Z2098 u72 72) u102 102),Z5757,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2840,Z7023,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),Z4116,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z5167 u78 78) u102 102),Z1360,Z1360⟩,⟨(R u45 Z2300 45),(R Z6038 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2987,(R Z7252 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4530 u29 29) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5473 u86 86) u102 102),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),Z6658,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3202,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z1000,(R Z4916 u78 78),Z1000,Z1000⟩,⟨Z1889,(R (R Z5662 u29 29) u93 93),Z1889,Z1889⟩,⟨Z2672,(R Z6907 u92 92),Z2672,Z2672⟩,⟨Z3517,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R Z7603 u30 30),(R u65 Z30 65)⟩,⟨(R Z1036 u92 92),(R Z4960 u86 86),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2018,(R (R Z5711 u29 29) u93 93),Z2018,Z2018⟩,⟨(R u113 Z2725 113),Z6934,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3832,(R Z7774 u30 30),(R u65 Z231 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5056,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2205,Z5785,Z2205,Z2205⟩,⟨Z2872,(R Z7134 u92 92),Z2872,Z2872⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4272 u29 29) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1412,(R (R (R Z5365 u29 29) u93 93) u102 102),Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z6226,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3019 43),(R (R Z7298 u16 16) u30 30),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4554,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z5588,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z6764 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R Z7650 u92 92),(R u65 Z64 65)⟩,⟨Z1101,Z4990,Z1101,Z1101⟩,⟨(R Z2048 u111 111),(R (R (R Z5728 u29 29) u93 93) u102 102),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2782 u86 86),Z6967,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),Z3874,Z7834,(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R Z1305 u93 93),(R Z5122 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2234 107),Z5814,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2937 113),(R Z7185 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4425 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1430,Z5389,Z1430,Z1430⟩,⟨Z2435,Z6386,Z2435,Z2435⟩,⟨(R Z3077 u64 64),(R (R Z7322 u16 16) u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z924,Z4600,Z924,Z924⟩,⟨(R u107 Z1827 107),Z5610,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),Z6794,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3357,(R Z7448 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z7679,(R u65 Z126 65)⟩,⟨(R u23 Z1155 23),(R (R Z5008 u29 29) u93 93),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u8 Z2064 8),(R (R Z5744 u29 29) u93 93),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2815,(R Z6994 u92 92),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z369 8),Z4070,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1340,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1340,Z1340⟩,⟨(R u107 Z2269 107),Z5871,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2970,Z7227,Z2970,Z2970⟩⟩,⟨⟨(R Z612 u92 92),Z4492,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u79 Z1604 79),(R Z5449 u86 86),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2496 49),(R Z6562 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3139 109),(R (R Z7344 u16 16) u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z988 u87 87),Z4712,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1873,Z5645,Z1873,Z1873⟩,⟨Z2653,(R (R Z6868 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3437,(R (R Z7500 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z177,Z3773,(R (R Z7732 u64 64) u128 128),Z177⟩,⟨(R u23 Z1205 23),Z5028,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5761 u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R (R Z7033 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z460,(R Z4142 u78 78),Z460,Z460⟩,⟨Z1366,(R Z5179 u78 78),Z1366,Z1366⟩,⟨(R u45 Z2308 45),Z6086,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2991,(R Z7257 u30 30),Z2991,Z2991⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4535 u29 29) u93 93),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1672 u92 92),(R (R Z5481 u86 86) u102 102),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2518 113),Z6682,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3206 u128 128),(R Z7388 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1004,(R Z4920 u78 78),Z1004,Z1004⟩,⟨(R u45 Z1899 45),Z5666,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2676,(R Z6917 u16 16),Z2676,Z2676⟩,⟨Z3534,(R Z7569 u30 30),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R Z7579 u30 30),(R u65 Z19 65)⟩,⟨Z1009,Z4943,Z1009,Z1009⟩,⟨Z1949,Z5679,Z1949,Z1949⟩,⟨(R u49 Z2682 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3800,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z189 u72 72)⟩,⟨(R u23 (R u8 Z1211 8) 23),Z5039,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5767 u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,(R Z7054 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z472,(R Z4152 u78 78),Z472,Z472⟩,⟨Z1384,(R (R (R Z5316 u29 29) u86 86) u93 93),Z1384,Z1384⟩,⟨(R u109 Z2314 109),Z6154,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2996,(R (R Z7271 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u79 Z764 79),(R (R Z4540 u29 29) u93 93),(R u79 Z764 79),(R u79 Z764 79)⟩,⟨Z1678,(R (R Z5487 u86 86) u102 102),Z1678,Z1678⟩,⟨(R u49 Z2523 49),Z6702,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R (R Z7629 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1042,(R Z4965 u86 86),Z1042,Z1042⟩,⟨Z2028,(R (R Z5716 u29 29) u93 93),Z2028,Z2028⟩,⟨Z2748,Z6942,Z2748,Z2748⟩⟩,⟨⟨Z247,Z3849,(R (R (R Z7793 u30 30) u64 64) u128 128),Z247⟩,⟨Z1254,(R (R (R (R Z5091 u29 29) u78 78) u86 86) u93 93),Z1254,Z1254⟩,⟨(R u43 Z2216 43),(R Z5791 u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2882,Z7160,Z2882,Z2882⟩⟩,⟨⟨Z512,(R (R (R Z4326 u29 29) u86 86) u93 93),Z512,Z512⟩,⟨Z1419,(R (R Z5371 u29 29) u93 93),Z1419,Z1419⟩,⟨(R u45 Z2335 45),Z6294,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3037 107),(R Z7307 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4566,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1780 u102 102),(R (R Z5598 u29 29) u93 93),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2556 113),(R Z6772 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3321,Z7429,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1111,Z4995,Z1111,Z1111⟩,⟨(R u8 Z2053 8),(R (R Z5733 u29 29) u93 93),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2787,Z6974,Z2787,Z2787⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3879,(R (R Z7852 u64 64) u128 128),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1311,(R Z5131 u78 78),Z1311,Z1311⟩,⟨Z2242,(R Z5821 u102 102),Z2242,Z2242⟩,⟨Z2952,(R Z7192 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R Z587 u16 16),Z4448,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1558,(R (R (R Z5432 u29 29) u86 86) u93 93),Z1558,Z1558⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6458 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7329 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z934 u86 86),(R Z4636 u102 102),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1849,Z5616,Z1849,Z1849⟩,⟨Z2628,Z6806,Z2628,Z2628⟩,⟨Z3395,(R Z7455 u30 30),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R (R Z7687 u64 64) u128 128),Z141⟩,⟨(R u23 Z1160 23),(R Z5013 u102 102),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u8 Z2069 8),(R (R Z5749 u29 29) u93 93),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2830,(R Z7003 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4084,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1351,(R Z5151 u78 78),Z1351,Z1351⟩,⟨(R u107 Z2274 107),(R Z5990 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2976,(R (R Z7237 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4515 u29 29) u93 93),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1625,(R (R (R Z5457 u29 29) u86 86) u93 93),Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7358 u16 16) u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z993,(R (R Z4906 u78 78) u86 86),Z993,Z993⟩,⟨Z1880,(R (R (R Z5655 u29 29) u93 93) u102 102),Z1880,Z1880⟩,⟨Z2662,(R Z6891 u92 92),Z2662,Z2662⟩,⟨Z3455,(R (R Z7511 u64 64) u128 128),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7589 u92 92),(R u65 Z23 65)⟩,⟨Z1021,Z4949,Z1021,Z1021⟩,⟨Z1962,Z5699,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z6926 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3817,(R (R (R Z7762 u64 64) u92 92) u128 128),(R Z193 u72 72)⟩,⟨Z1216,Z5044,Z1216,Z1216⟩,⟨Z2176,Z5773,Z2176,Z2176⟩,⟨Z2863,(R Z7065 u16 16),Z2863,Z2863⟩⟩,⟨⟨Z483,(R Z4168 u78 78),Z483,Z483⟩,⟨Z1403,(R (R Z5352 u29 29) u93 93),Z1403,Z1403⟩,⟨(R u109 Z2323 109),Z6178,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3002 43),(R (R Z7289 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R u79 Z775 79) u111 111),(R (R Z4546 u29 29) u93 93),(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5494 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3236 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z7639,(R u1 Z41 1)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z4982,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2035,(R (R Z5721 u29 29) u93 93),Z2035,Z2035⟩,⟨Z2753,(R Z6949 u92 92),Z2753,Z2753⟩⟩,⟨⟨(R u8 Z262 8),Z3861,(R (R Z7814 u64 64) u128 128),(R u8 Z262 8)⟩,⟨Z1278,(R (R Z5096 u78 78) u86 86),Z1278,Z1278⟩,⟨(R u43 Z2225 43),Z5798,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2890 u128 128),(R Z7176 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R (R Z4338 u86 86) u102 102),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1423,Z5375,Z1423,Z1423⟩,⟨(R u45 Z2339 45),Z6334,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u107 Z3045 107),(R Z7314 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z894,Z4574,Z894,Z894⟩,⟨(R u43 Z1789 43),(R (R Z5602 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2578 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3327,(R Z7434 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R (R Z7666 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R Z1121 u30 30),Z5001,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2057,(R (R Z5737 u29 29) u93 93),Z2057,Z2057⟩,⟨(R u23 Z2796 23),(R (R Z6981 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u8 Z354 8),Z3884,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1321,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1321,Z1321⟩,⟨(R u43 Z2246 43),(R Z5835 u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2959,(R Z7205 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R Z591 u16 16),Z4460,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z5440 u86 86),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R (R Z2484 u111 111) u128 128),Z6518,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7333 u16 16) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z960,Z4676,Z960,Z960⟩,⟨Z1858,(R Z5627 u102 102),Z1858,Z1858⟩,⟨Z2646,Z6824,Z2646,Z2646⟩,⟨Z3412,Z7464,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3761,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u8 Z158 8)⟩,⟨(R u23 Z1167 23),Z5018,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2092,(R Z5753 u102 102),Z2092,Z2092⟩,⟨(R Z2837 u87 87),(R (R Z7015 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z429,(R Z4092 u102 102),Z429,Z429⟩,⟨(R Z1355 u92 92),(R Z5158 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2278 107),Z6018,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2984,(R (R Z7247 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (R (R Z4524 u29 29) u93 93) u102 102),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5461 u29 29) u86 86) u93 93),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),Z6642,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7366 u16 16) u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z997,(R Z4912 u78 78),Z997,Z997⟩,⟨Z1886,(R (R Z5659 u29 29) u93 93),Z1886,Z1886⟩,⟨Z2668,Z6904,Z2668,Z2668⟩,⟨Z3491,(R Z7526 u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7597 u30 30),(R u65 Z27 65)⟩,⟨Z1028,(R Z4954 u86 86),Z1028,Z1028⟩,⟨Z1969,(R (R Z5708 u29 29) u93 93),Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R Z6930 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R Z7771 u30 30),(R u65 Z225 65)⟩,⟨(R u8 Z1220 8),Z5049,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2202,Z5778,Z2202,Z2202⟩,⟨Z2867,(R (R Z7117 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z500,(R Z4184 u78 78),Z500,Z500⟩,⟨(R Z1409 u92 92),Z5360,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2327 109),Z6214,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3015 43),(R Z7294 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u79 Z813 79),(R (R Z4550 u29 29) u93 93),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1749,(R Z5505 u86 86),Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z6757,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3252,(R Z7414 u30 30),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R Z7644 u92 92),(R u1 Z45 1)⟩,⟨Z1096,Z4987,Z1096,Z1096⟩,⟨(R Z2044 u111 111),(R (R (R Z5725 u29 29) u93 93) u102 102),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2762,(R Z6961 u92 92),Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3866,(R (R Z7831 u64 64) u128 128),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1301 u93 93),(R (R Z5101 u78 78) u86 86),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2230 107),Z5807,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),(R Z7181 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4359 u86 86),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1427,Z5381,Z1427,Z1427⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6362 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3073 u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z907,Z4584,Z907,Z907⟩,⟨(R u107 Z1815 107),(R (R Z5606 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),Z6788,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3339,(R (R Z7443 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,Z7675,(R u65 Z115 65)⟩,⟨(R u23 Z1152 23),(R (R Z5005 u29 29) u93 93),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2061,(R (R Z5741 u29 29) u93 93),Z2061,Z2061⟩,⟨Z2804,(R (R Z6991 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z363 8),(R Z4052 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1333 u30 30),(R (R (R Z5142 u29 29) u78 78) u93 93),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2250 43),Z5854,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2965,Z7223,Z2965,Z2965⟩⟩,⟨⟨Z602,(R (R Z4470 u29 29) u93 93),Z602,Z602⟩,⟨Z1579,(R Z5445 u86 86),Z1579,Z1579⟩,⟨(R u49 Z2491 49),(R Z6550 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3119 45),(R Z7341 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z984 u87 87),Z4696,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1863,Z5633,Z1863,Z1863⟩,⟨Z2650,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2650,Z2650⟩,⟨Z3433,(R (R Z7485 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z165,Z3765,(R (R Z7711 u64 64) u128 128),Z165⟩,⟨(R u23 Z1202 23),Z5024,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R (R Z2099 u72 72) u102 102),Z5758,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2841,(R (R Z7026 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),(R Z4128 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R (R Z5168 u78 78) u102 102),Z1361,Z1361⟩,⟨(R u45 Z2301 45),Z6070,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2988,(R Z7253 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4531 u29 29) u93 93),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1653,(R Z5477 u86 86),Z1653,Z1653⟩,⟨(R u113 Z2514 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3203,(R Z7379 u16 16),Z3203,Z3203⟩⟩,⟨⟨Z1001,(R Z4917 u78 78),Z1001,Z1001⟩,⟨Z1890,Z5663,Z1890,Z1890⟩,⟨Z2673,Z6913,Z2673,Z2673⟩,⟨Z3521,(R (R Z7545 u64 64) u128 128),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1037 u92 92),(R Z4961 u86 86),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2020,(R (R Z5712 u29 29) u93 93),Z2020,Z2020⟩,⟨(R u113 Z2726 113),Z6935,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z5077 u29 29) u78 78) u93 93),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2206,Z5786,Z2206,Z2206⟩,⟨Z2873,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R Z507 u78 78),Z4276,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1414,(R (R Z5367 u29 29) u93 93),Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R (R Z6230 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3028 107),(R Z7301 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4556,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,Z5593,Z1771,Z1771⟩,⟨(R u113 Z2552 113),(R Z6765 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R (R Z3262 u111 111) u128 128),Z7423,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u65 Z65 65)⟩,⟨Z1102,(R (R Z4991 u29 29) u93 93),Z1102,Z1102⟩,⟨Z2049,(R (R (R Z5729 u29 29) u93 93) u102 102),Z2049,Z2049⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R Z6970 u64 64) u128 128),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3875,Z7837,(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R Z1306 u93 93),(R Z5126 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2238 107),Z5816,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,(R Z7186 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z565,(R (R Z4426 u29 29) u93 93),Z565,Z565⟩,⟨Z1431,(R Z5395 u102 102),Z1431,Z1431⟩,⟨(R Z2456 u64 64),Z6390,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3078 u64 64),(R (R Z7323 u16 16) u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z930 u86 86),Z4606,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u107 Z1828 107),Z5611,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z6796 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3359,(R Z7449 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,Z7682,(R u65 Z127 65)⟩,⟨(R u23 Z1156 23),(R (R Z5009 u29 29) u93 93),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u8 Z2065 8),(R (R Z5745 u29 29) u93 93),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2816,(R Z6997 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z372 8),Z4076,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1341,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1341,Z1341⟩,⟨(R u107 Z2270 107),Z5954,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2971,(R Z7228 u92 92),Z2971,Z2971⟩⟩,⟨⟨Z613,Z4494,Z613,Z613⟩,⟨Z1605,(R Z5453 u86 86),Z1605,Z1605⟩,⟨(R u49 Z2499 49),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3143 109),(R Z7349 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z989,Z4716,Z989,Z989⟩,⟨Z1875,Z5647,Z1875,Z1875⟩,⟨Z2654,(R (R Z6873 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3439,(R Z7502 u92 92),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z181,Z3774,(R (R Z7733 u30 30) u92 92),Z181⟩,⟨(R u23 Z1206 23),(R Z5032 u102 102),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5763 u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2847,(R (R Z7036 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z463,(R Z4144 u78 78),Z463,Z463⟩,⟨Z1367,(R Z5181 u78 78),Z1367,Z1367⟩,⟨(R u45 Z2309 45),Z6102,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2992,(R Z7258 u30 30),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4536 u29 29) u93 93),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5482 u86 86) u102 102),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2519 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3207 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1005,Z4939,Z1005,Z1005⟩,⟨(R u45 Z1904 45),Z5668,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2677,(R Z6918 u16 16),Z2677,Z2677⟩,⟨Z3536,Z7570,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3561,Z7584,(R u65 Z20 65)⟩,⟨Z1016,(R Z4944 u102 102),Z1016,Z1016⟩,⟨Z1955,(R Z5685 u102 102),Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R (R Z6923 u16 16) u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3810,(R Z7744 u92 92),(R Z190 u72 72)⟩,⟨Z1212,Z5040,Z1212,Z1212⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5768,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,(R Z7055 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z475,(R Z4156 u78 78),Z475,Z475⟩,⟨Z1385,(R (R Z5341 u29 29) u93 93),Z1385,Z1385⟩,⟨(R u109 Z2315 109),Z6158,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2997,(R (R Z7277 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R (R u79 Z772 79) u111 111),(R (R Z4542 u29 29) u93 93),(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5488 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6706 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),Z7399,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R (R Z7632 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u23 Z1045 23),Z4979,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z2029,(R (R (R Z5717 u29 29) u93 93) u102 102),Z2029,Z2029⟩,⟨Z2749,Z6944,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z249 8),Z3854,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u8 Z249 8)⟩,⟨Z1270,(R (R Z5093 u78 78) u86 86),Z1270,Z1270⟩,⟨(R u43 Z2222 43),(R Z5792 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,(R Z7173 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4327 u29 29) u86 86) u93 93),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1420,(R (R Z5372 u29 29) u93 93),Z1420,Z1420⟩,⟨(R u45 Z2336 45),(R Z6310 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u107 Z3041 107),(R Z7308 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4568,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,(R (R Z5599 u29 29) u93 93),Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R Z6774 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3324,Z7430,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,Z7661,(R u65 Z70 65)⟩,⟨Z1114,Z4997,Z1114,Z1114⟩,⟨Z2054,(R (R Z5734 u29 29) u93 93),Z2054,Z2054⟩,⟨Z2789,Z6975,Z2789,Z2789⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1315,(R Z5132 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2243 43),(R Z5822 u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2953,(R Z7193 u30 30),Z2953,Z2953⟩⟩,⟨⟨(R Z588 u16 16),Z4452,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z5435 u86 86) u102 102),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨Z2479,Z6462,Z2479,Z2479⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7330 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u23 Z941 23),(R Z4640 u102 102),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1850,(R Z5617 u102 102),Z1850,Z1850⟩,⟨Z2633,Z6810,Z2633,Z2633⟩,⟨Z3397,(R Z7457 u30 30),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3758,(R Z7689 u92 92),(R u8 Z146 8)⟩,⟨(R u23 Z1161 23),Z5014,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2080,(R (R Z5750 u29 29) u93 93),Z2080,Z2080⟩,⟨Z2834,(R Z7005 u30 30),Z2834,Z2834⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4086,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1352,(R Z5153 u78 78),Z1352,Z1352⟩,⟨(R u107 Z2275 107),Z6002,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2978,(R Z7238 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z618,(R (R Z4516 u29 29) u93 93),Z618,Z618⟩,⟨Z1630,(R (R (R Z5458 u29 29) u86 86) u93 93),Z1630,Z1630⟩,⟨(R u113 Z2507 113),Z6630,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7360 u16 16) u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z994,(R Z4909 u78 78),Z994,Z994⟩,⟨Z1882,(R (R Z5656 u29 29) u93 93),Z1882,Z1882⟩,⟨Z2663,(R (R Z6900 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3456,(R Z7512 u92 92),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R Z7593 u92 92),(R u65 Z24 65)⟩,⟨Z1022,Z4950,Z1022,Z1022⟩,⟨Z1965,Z5700,Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R Z6927 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R Z7764 u92 92),(R u1 Z200 1)⟩,⟨(R u8 Z1217 8),Z5046,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2177,Z5775,Z2177,Z2177⟩,⟨(R Z2864 u64 64),Z7092,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z488,(R Z4172 u78 78),Z488,Z488⟩,⟨Z1404,Z5354,Z1404,Z1404⟩,⟨(R u109 Z2324 109),(R Z6194 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3005 43),(R (R Z7291 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R u79 Z776 79) u111 111),(R (R Z4547 u29 29) u93 93),(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5495 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6732 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3237,Z7411,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,Z7641,(R u1 Z42 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z4983 u102 102),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2038,(R (R Z5722 u29 29) u93 93),Z2038,Z2038⟩,⟨Z2754,(R Z6950 u30 30),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z263 8),Z3862,(R (R Z7816 u64 64) u128 128),(R u8 Z263 8)⟩,⟨(R Z1279 u29 29),(R (R Z5098 u78 78) u86 86),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2226 107),Z5799,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2891 u128 128),(R Z7177 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4340 u86 86) u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1424,Z5376,Z1424,Z1424⟩,⟨(R u109 Z2356 109),Z6338,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3047,(R Z7316 u16 16),Z3047,Z3047⟩⟩,⟨⟨Z904,Z4575,Z904,Z904⟩,⟨(R u43 Z1792 43),(R (R Z5603 u29 29) u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2579 49),Z6779,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3328,(R Z7435 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R (R Z7672 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u23 Z1149 23),(R (R Z5002 u29 29) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u8 Z2058 8),(R (R Z5738 u29 29) u93 93),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u23 Z2797 23),(R Z6983 u30 30),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u8 Z356 8),Z3885,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1322,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1322,Z1322⟩,⟨(R u43 Z2247 43),Z5841,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2960,Z7215,Z2960,Z2960⟩⟩,⟨⟨Z592,Z4464,Z592,Z592⟩,⟨(R (R Z1571 u78 78) u86 86),(R Z5441 u86 86),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R (R Z2485 u111 111) u128 128),(R (R Z6530 u64 64) u128 128),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,⟨Z3105,(R Z7337 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z970,Z4680,Z970,Z970⟩,⟨Z1859,(R Z5629 u102 102),Z1859,Z1859⟩,⟨Z2647,(R (R Z6828 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3417,(R (R Z7467 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3762,(R Z7697 u30 30),(R u8 Z159 8)⟩,⟨(R u23 Z1168 23),Z5019,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2096 u102 102),Z5754,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2838 u87 87),Z7018,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4094,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1357 u92 92),(R Z5163 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2298 45),Z6022,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2985,(R (R Z7248 u30 30) u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (R Z4528 u29 29) u93 93),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5462 u29 29) u86 86) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),Z6646,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3191,(R (R Z7368 u16 16) u30 30),Z3191,Z3191⟩⟩,⟨⟨Z998,(R (R Z4913 u78 78) u102 102),Z998,Z998⟩,⟨Z1887,(R (R Z5660 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2669,Z6905,Z2669,Z2669⟩,⟨Z3496,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7599 u30 30),(R u65 Z28 65)⟩,⟨Z1031,(R (R (R Z4955 u29 29) u86 86) u93 93),Z1031,Z1031⟩,⟨Z2015,(R (R (R Z5709 u29 29) u93 93) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2719 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z7772 u30 30),(R u65 Z226 65)⟩,⟨(R u8 Z1221 8),Z5051,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2203,Z5783,Z2203,Z2203⟩,⟨Z2869,(R Z7118 u92 92),Z2869,Z2869⟩⟩,⟨⟨Z501,(R Z4188 u78 78),Z501,Z501⟩,⟨(R Z1410 u92 92),Z5361,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6218,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u43 Z3016 43),(R Z7295 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z822,(R (R Z4551 u29 29) u93 93),Z822,Z822⟩,⟨Z1754,(R Z5508 u86 86),Z1754,Z1754⟩,⟨(R u113 Z2549 113),Z6759,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7415,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R Z7647 u92 92),(R u65 Z62 65)⟩,⟨Z1098,Z4988,Z1098,Z1098⟩,⟨(R Z2046 u111 111),(R (R (R Z5726 u29 29) u93 93) u102 102),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2771,(R Z6962 u30 30),Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3868,(R (R Z7832 u64 64) u128 128),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1302 u93 93),(R Z5115 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2232 107),Z5811,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),(R Z7182 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z4360 u86 86),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1428,Z5384,Z1428,Z1428⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6366 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3074 u64 64),(R Z7320 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z908,Z4586,Z908,Z908⟩,⟨(R u107 Z1818 107),(R (R Z5607 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3351,(R (R Z7444 u30 30) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R (R Z7677 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u23 Z1153 23),(R (R Z5006 u29 29) u93 93),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u8 Z2062 8),(R (R Z5742 u29 29) u93 93),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u23 Z2805 23),(R (R Z6992 u30 30) u92 92),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u8 Z365 8),Z4058,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1338,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1338,Z1338⟩,⟨(R u43 Z2251 43),Z5862,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2966,Z7225,Z2966,Z2966⟩⟩,⟨⟨Z606,(R (R Z4472 u29 29) u93 93),Z606,Z606⟩,⟨(R u23 Z1581 23),(R (R Z5446 u86 86) u102 102),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2492 49),(R Z6554 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 Z3134 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z985 u87 87),Z4700,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1866,Z5635,Z1866,Z1866⟩,⟨Z2651,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2651,Z2651⟩,⟨Z3434,(R (R Z7488 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z175,Z3767,Z7728,Z175⟩,⟨(R u23 Z1203 23),Z5025,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R Z2100 u72 72),Z5759,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2843,(R (R Z7030 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z455,(R (R Z4130 u78 78) u86 86),Z455,Z455⟩,⟨Z1362,(R (R Z5170 u78 78) u102 102),Z1362,Z1362⟩,⟨(R u45 Z2305 45),Z6074,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2989,(R Z7255 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4532 u29 29) u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1654,(R Z5478 u86 86),Z1654,Z1654⟩,⟨(R u113 Z2515 113),Z6674,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3204,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z1002,(R Z4918 u78 78),Z1002,Z1002⟩,⟨(R u45 Z1892 45),(R Z5664 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2674,Z6915,Z2674,Z2674⟩,⟨Z3522,Z7567,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,Z7608,(R u65 Z32 65)⟩,⟨(R Z1039 u92 92),(R Z4962 u86 86),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2021,(R (R Z5713 u29 29) u93 93),Z2021,Z2021⟩,⟨Z2734,(R Z6936 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5082 u78 78),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u43 Z2212 43),Z5787,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2876,(R Z7137 u30 30),Z2876,Z2876⟩⟩,⟨⟨(R Z508 u78 78),Z4280,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1416,(R (R Z5368 u29 29) u93 93),Z1416,Z1416⟩,⟨(R u45 Z2332 45),(R Z6234 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3031 107),(R Z7303 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4557 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,Z5595,Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R Z6766 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3263 u111 111),(R Z7424 u92 92),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R Z7652 u30 30),(R u65 Z66 65)⟩,⟨Z1105,Z4992,Z1105,Z1105⟩,⟨Z2050,(R (R (R Z5730 u29 29) u93 93) u102 102),Z2050,Z2050⟩,⟨(R (R Z2784 u86 86) u102 102),Z6971,(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),Z3876,(R (R Z7839 u64 64) u128 128),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1307,(R (R (R Z5127 u29 29) u78 78) u93 93),Z1307,Z1307⟩,⟨(R u107 Z2239 107),(R Z5818 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z573,(R (R Z4427 u29 29) u93 93),Z573,Z573⟩,⟨Z1432,(R Z5396 u102 102),Z1432,Z1432⟩,⟨(R Z2457 u16 16),Z6394,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3080,(R Z7325 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R Z931 u86 86),Z4608,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1833,Z5613,Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z6798,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3392,(R Z7451 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,Z7683,(R u65 Z128 65)⟩,⟨(R u23 Z1157 23),(R (R Z5010 u29 29) u93 93),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2066,(R (R Z5746 u29 29) u93 93),Z2066,Z2066⟩,⟨Z2818,(R Z6999 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4078 u29 29) u93 93),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1342,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1342,Z1342⟩,⟨(R u107 Z2271 107),Z5958,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2972,(R Z7229 u30 30),Z2972,Z2972⟩⟩,⟨⟨(R Z614 u92 92),Z4506,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u79 Z1608 79),(R (R (R Z5454 u29 29) u86 86) u93 93),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u49 Z2500 49),(R Z6590 u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u109 Z3145 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z990,Z4724,Z990,Z990⟩,⟨Z1876,Z5652,Z1876,Z1876⟩,⟨Z2659,(R (R Z6883 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3451,(R Z7503 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z182,Z3793,(R (R Z7734 u30 30) u92 92),Z182⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z5033 u102 102),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5764 u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2850,(R Z7043 u92 92),Z2850,Z2850⟩⟩,⟨⟨Z466,(R (R (R Z4146 u29 29) u78 78) u93 93),Z466,Z466⟩,⟨Z1371,(R Z5187 u78 78),Z1371,Z1371⟩,⟨(R u45 Z2310 45),Z6110,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2993,(R Z7260 u30 30),Z2993,Z2993⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4537 u29 29) u93 93),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5484 u86 86) u102 102),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2520 113),Z6690,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3208 u128 128),(R Z7393 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1006,Z4940,Z1006,Z1006⟩,⟨(R u109 Z1930 109),Z5669,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2679,(R Z6919 u16 16),Z2679,Z2679⟩,⟨Z3553,Z7574,Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31969 ok31969)
