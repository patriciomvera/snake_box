import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29847 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 203021) (lf 3589) (lf 3589)) (node (lf 15490603) (lf 28479367192) (lf 15490603) (lf 15490603)) (node (lf 10891856397) (lf 6907837511914504) (lf 10891856397) (lf 10891856397)) (node (lf 32407669417) (lf 17624996046952) (lf 32407669417) (lf 32407669417))) (node (node (lf 13766479907972) (lf 214357) (lf 13766479907972) (lf 13766479907972)) (node (lf 15717393957) (lf 32260022326) (lf 15717393957) (lf 15717393957)) (node (lf 15192072781) (lf 67181582) (lf 15192072781) (lf 15192072781)) (lf 32409245359)) (node (node (lf 28089589389) (lf 26210218000) (lf 28089589389) (lf 28089589389)) (node (lf 5660817893911712794) (lf 12390737405982) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 126615) (lf 22860551206) (lf 126615) (lf 126615)) (lf 34021435093)) (node (node (lf 8139281) (lf 11564209942544) (lf 8139281) (lf 8139281)) (node (lf 11428729413) (lf 55382024) (lf 11428729413) (lf 11428729413)) (node (lf 52771) (lf 27968708676) (lf 52771) (lf 52771)) (lf 17488635880682))) (node (node (node (lf 9703941) (lf 207141) (lf 9703941) (lf 9703941)) (node (lf 28604941) (lf 41467934) (lf 28604941) (lf 28604941)) (node (lf 31864494789) (lf 34395420680) (lf 31864494789) (lf 31864494789)) (lf 62773995)) (node (node (lf 27552717451) (lf 197987) (lf 27552717451) (lf 27552717451)) (node (lf 32930876053) (lf 27699223616) (lf 32930876053) (lf 32930876053)) (node (lf 28105347729) (lf 23929578516) (lf 28105347729) (lf 28105347729)) (lf 8953355324464302)) (node (node (lf 47003283) (lf 26894700568) (lf 47003283) (lf 47003283)) (node (lf 17062723131) (lf 12530313882670) (lf 17062723131) (lf 17062723131)) (node (lf 47699) (lf 17618536269862) (lf 47699) (lf 47699)) (lf 8742593090398388)) (node (node (lf 5263726380768838660) (lf 33323806736) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 101959) (lf 58545194) (lf 101959) (lf 101959)) (node (lf 28625477) (lf 67230830) (lf 28625477) (lf 28625477)) (lf 17626208790764))) (node (node (node (lf 10228231) (lf 198969) (lf 10228231) (lf 10228231)) (node (lf 25681548943) (lf 24204830766) (lf 25681548943) (lf 25681548943)) (node (lf 14919441991) (lf 26343409676) (lf 14919441991) (lf 14919441991)) (lf 32825965)) (node (node (lf 23526186635) (lf 209263) (lf 23526186635) (lf 23526186635)) (node (lf 13081309170838) (lf 28507678796) (lf 13081309170838) (lf 13081309170838)) (node (lf 15725791765) (lf 34398566420) (lf 15725791765) (lf 15725791765)) (lf 34557255401)) (node (node (lf 14429715) (lf 55674452) (lf 14429715) (lf 14429715)) (node (lf 25954184879) (lf 8950049110786102) (lf 25954184879) (lf 25954184879)) (node (lf 108235) (lf 13079533875242) (lf 108235) (lf 108235)) (lf 8953906156129462)) (node (node (lf 31050257063) (lf 44060696) (lf 31050257063) (lf 31050257063)) (node (lf 14114132549) (lf 64071284) (lf 14114132549) (lf 14114132549)) (node (lf 29150791) (lf 27938289720) (lf 29150791) (lf 29150791)) (lf 34560925375))) (node (node (node (lf 9808650761) (lf 202053) (lf 9808650761) (lf 9808650761)) (node (lf 32662973107) (lf 26890768436) (lf 32662973107) (lf 32662973107)) (node (lf 8389164252630158) (lf 17620140072972) (lf 8389164252630158) (lf 8389164252630158)) (lf 17349179197644)) (node (node (lf 7259957204161670) (lf 199555) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 16255314473) (lf 34146942036) (lf 16255314473) (lf 16255314473)) (node (lf 36375) (lf 31181557796) (lf 36375) (lf 36375)) (lf 64874163)) (node (node (lf 15480339) (lf 26216546344) (lf 15480339) (lf 15480339)) (node (lf 17071677) (lf 14183080959048) (lf 17071677) (lf 17071677)) (node (lf 66435789) (lf 51415096) (lf 66435789) (lf 66435789)) (lf 9024343486091480)) (node (node (lf 7661178377) (lf 12390725860376) (lf 7661178377) (lf 7661178377)) (node (lf 8177095005538440) (lf 9776435043336) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16270021193) (lf 14319978842172) (lf 16270021193) (lf 16270021193)) (lf 34559353537)))) (node (node (node (node (lf 75397) (lf 206095) (lf 75397) (lf 75397)) (node (lf 31452649098) (lf 34124382232) (lf 31452649098) (lf 31452649098)) (node (lf 5984586550283113540) (lf 26342361096) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 33483510473)) (node (node (lf 40704651) (lf 218455) (lf 40704651) (lf 40704651)) (node (lf 15719494197) (lf 50364474) (lf 15719494197) (lf 15719494197)) (node (lf 13040390673) (lf 8177087061991438) (lf 13040390673) (lf 13040390673)) (lf 34288819919)) (node (node (lf 14313150027912) (lf 14044983498768) (lf 14313150027912) (lf 14313150027912)) (node (lf 16021045) (lf 8949358694788126) (lf 16021045) (lf 16021045)) (node (lf 31765077) (lf 43546662) (lf 31765077) (lf 31765077)) (lf 34022484693)) (node (node (lf 25443857) (lf 22586347536) (lf 25443857) (lf 25443857)) (node (lf 28642218693) (lf 58530830) (lf 28642218693) (lf 28642218693)) (node (lf 124645) (lf 67209284) (lf 124645) (lf 124645)) (lf 13378667733375036))) (node (node (node (lf 18106885) (lf 208167) (lf 18106885) (lf 18106885)) (node (lf 14910510631) (lf 34132786206) (lf 14910510631) (lf 14910510631)) (node (lf 31864494733) (lf 19095624716) (lf 31864494733) (lf 31864494733)) (lf 65920747)) (node (node (lf 27418237578) (lf 216423) (lf 27418237578) (lf 27418237578)) (node (lf 16791892478100) (lf 33336389696) (lf 16791892478100) (lf 16791892478100)) (node (lf 16520780028048) (lf 31982672916) (lf 16520780028048) (lf 16520780028048)) (lf 15195757161)) (node (node (lf 11422413333) (lf 51199006) (lf 11422413333) (lf 11422413333)) (node (lf 8740691487) (lf 17478134035502) (lf 8740691487) (lf 8740691487)) (node (lf 42571) (lf 44595242) (lf 42571) (lf 42571)) (lf 33354359)) (node (node (lf 24203315844) (lf 6344063994313744) (lf 24203315844) (lf 24203315844)) (node (lf 20745735) (lf 108092) (lf 20745735) (lf 20745735)) (node (lf 64344805) (lf 16241715605554) (lf 64344805) (lf 64344805)) (lf 17626207213788))) (node (node (node (lf 37556871) (lf 212283) (lf 37556871) (lf 37556871)) (node (lf 32123997839) (lf 26889195566) (lf 32123997839) (lf 32123997839)) (node (lf 6020685853485732934) (lf 31980575756) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 6561611630829422668)) (node (node (lf 27821153927) (lf 216433) (lf 27821153927) (lf 27821153927)) (node (lf 16930540702870) (lf 33876408396) (lf 16930540702870) (lf 16930540702870)) (node (lf 29181184661) (lf 8319474624155668) (lf 29181184661) (lf 29181184661)) (lf 34557254353)) (node (node (lf 41758343) (lf 63014512) (lf 41758343) (lf 41758343)) (node (lf 34276212399) (lf 17069842143290) (lf 34276212399) (lf 34276212399)) (node (lf 104091) (lf 14316489177130) (lf 104091) (lf 104091)) (lf 16267915833)) (node (node (lf 24607805063) (lf 29720) (lf 24607805063) (lf 24607805063)) (node (lf 5912387943877872708) (lf 55343160) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64869095) (lf 67139640) (lf 64869095) (lf 64869095)) (lf 9024756338244798))) (node (node (node (lf 4758337233296296964) (lf 216393) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 16654588274322) (lf 47235124) (lf 16654588274322) (lf 16654588274322)) (node (lf 13040393805) (lf 22048950286) (lf 13040393805) (lf 13040393805)) (lf 17075330639)) (node (node (lf 74257) (lf 213919) (lf 74257) (lf 74257)) (node (lf 16257413657) (lf 66649184) (lf 16257413657) (lf 16257413657)) (node (lf 114393) (lf 67192868) (lf 114393) (lf 114393)) (lf 16808995443)) (node (node (lf 81439) (lf 26894700602) (lf 81439) (lf 81439)) (node (lf 99006) (lf 17069305282632) (lf 99006) (lf 99006)) (node (lf 65119) (lf 62446648) (lf 65119) (lf 65119)) (lf 17625670865112)) (node (node (lf 14107824677) (lf 14591904996376) (lf 14107824677) (lf 14107824677)) (node (lf 104011) (lf 22047377416) (lf 104011) (lf 104011)) (node (lf 6489413298765219880) (lf 16383181627452) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 17695061958848)))) (node (node (node (node (lf 99975) (lf 205077) (lf 99975) (lf 99975)) (node (lf 11291149) (lf 24200636446) (lf 11291149) (lf 11291149)) (node (lf 5984586550283110412) (lf 31979527176) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 8742248285587656)) (node (node (lf 44899979) (lf 207763) (lf 44899979) (lf 44899979)) (node (lf 8201194005) (lf 55617594) (lf 8201194005) (lf 8201194005)) (node (lf 6056785156821784592) (lf 11289874155540) (lf 6056785156821784592) (lf 6056785156821784592)) (lf 34288293551)) (node (node (lf 75283) (lf 17343518406672) (lf 75283) (lf 75283)) (node (lf 16794286645) (lf 8950045889560606) (lf 16794286645) (lf 16794286645)) (node (lf 25473561) (lf 22295900198) (lf 25473561) (lf 25473561)) (lf 33484548789)) (node (node (lf 25461273) (lf 37778448) (lf 25461273) (lf 25461273)) (node (lf 28641168005) (lf 43034148) (lf 28641168005) (lf 28641168005)) (node (lf 118467) (lf 67215440) (lf 118467) (lf 118467)) (lf 34560407285))) (node (node (node (lf 51712645) (lf 208179) (lf 51712645) (lf 51712645)) (node (lf 14910508559) (lf 44069928) (lf 14910508559) (lf 14910508559)) (node (lf 31867640461) (lf 17612086978572) (lf 31867640461) (lf 31867640461)) (lf 61707947)) (node (node (lf 6316368399) (lf 209257) (lf 6316368399) (lf 6316368399)) (node (lf 5586648824694721558) (lf 27701320776) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 58963) (lf 8315763772384276) (lf 58963) (lf 58963)) (lf 12955629021876304)) (node (node (lf 28635900549) (lf 51211318) (lf 28635900549) (lf 28635900549)) (node (lf 8471211551) (lf 16516057710638) (lf 8471211551) (lf 8471211551)) (node (lf 6237280849675981850) (lf 31183130666) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 66974455)) (node (node (lf 30648912516) (lf 12388858357776) (lf 30648912516) (lf 30648912516)) (node (lf 52792967) (lf 55418960) (lf 52792967) (lf 52792967)) (node (lf 62245573) (lf 16791473518642) (lf 62245573) (lf 62245573)) (lf 13449173914926142))) (node (node (node (lf 39657095) (lf 209815) (lf 39657095) (lf 39657095)) (node (lf 16378768215182) (lf 45662254) (lf 16378768215182) (lf 16378768215182)) (node (lf 6020685853350202382) (lf 16236615331852) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 34020383461)) (node (node (lf 23529856651) (lf 203659) (lf 23529856651) (lf 23529856651)) (node (lf 8739122729) (lf 32266313806) (lf 8739122729) (lf 8739122729)) (node (lf 8600134121530564) (lf 8174203796737060) (lf 8600134121530564) (lf 8600134121530564)) (lf 17624595028176)) (node (node (lf 6565397) (lf 13423693290526) (lf 6565397) (lf 6565397)) (node (lf 34275683999) (lf 17488066179130) (lf 34275683999) (lf 34275683999)) (node (lf 25475669) (lf 17623369175082) (lf 25475669) (lf 25475669)) (lf 13237654827085880)) (node (node (lf 15829952975015) (lf 54041624) (lf 15829952975015) (lf 15829952975015)) (node (lf 31327621831) (lf 25523158076) (lf 31327621831) (lf 31327621831)) (node (lf 62770887) (lf 16793084132408) (lf 62770887) (lf 62770887)) (lf 34560932593))) (node (node (node (lf 27015844487) (lf 210255) (lf 27015844487) (lf 27015844487)) (node (lf 8202250803) (lf 34138553396) (lf 8202250803) (lf 8202250803)) (node (lf 15187877449) (lf 22854259726) (lf 15187877449) (lf 15187877449)) (lf 17074802255)) (node (node (lf 4464137) (lf 221565) (lf 4464137) (lf 4464137)) (node (lf 8471737907) (lf 33887942776) (lf 8471737907) (lf 8471737907)) (node (lf 108231) (lf 17616119817252) (lf 108231) (lf 108231)) (lf 16808995381)) (node (node (lf 5155429569463331854) (lf 17069861826636) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 131265) (lf 17344721109068) (lf 131265) (lf 131265)) (node (lf 114335) (lf 51415100) (lf 114335) (lf 114335)) (lf 32831035)) (node (node (lf 31317118629) (lf 24452819992) (lf 31317118629) (lf 31317118629)) (node (lf 61709003) (lf 8174062599686152) (lf 61709003) (lf 61709003)) (node (lf 33483510503) (lf 17620153180222) (lf 33483510503) (lf 33483510503)) (lf 203659)))) (node (node (node (node (lf 13351210519684) (lf 217375) (lf 13351210519684) (lf 13351210519684)) (node (lf 28595725) (lf 26885001246) (lf 28595725) (lf 28595725)) (node (lf 31863445189) (lf 16236078460936) (lf 31863445189) (lf 31863445189)) (lf 8742248285573288)) (node (node (lf 7118946179815563) (lf 217441) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 5552520258781471764) (lf 66123834) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32401366729) (lf 6274520420209684) (lf 32401366729) (lf 32401366729)) (lf 34288279215)) (node (node (lf 40708755) (lf 26213891096) (lf 40708755) (lf 40708755)) (node (lf 97855) (lf 16513910226974) (lf 97855) (lf 97855)) (node (lf 56994505) (lf 14315952306214) (lf 56994505) (lf 56994505)) (lf 32943483573)) (node (node (lf 20003) (lf 27686640656) (lf 20003) (lf 20003)) (node (lf 8036632798268098) (lf 55397414) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 16661580728514) (lf 32005741676) (lf 16661580728514) (lf 16661580728514)) (lf 34560404189))) (node (node (node (lf 43330181) (lf 213303) (lf 43330181) (lf 43330181)) (node (lf 5444222897720151054) (lf 44089384) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 8318658068976780) (lf 22853735436) (lf 8318658068976780) (lf 8318658068976780)) (lf 32823915)) (node (node (lf 4865508142411944966) (lf 197999) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 5588619561984085014) (lf 33338486856) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 124627) (lf 16237689073684) (lf 124627) (lf 124627)) (lf 25303962406992)) (node (node (lf 14592727393412) (lf 51216448) (lf 14592727393412) (lf 14592727393412)) (node (lf 17062196767) (lf 13218583966774) (lf 17062196767) (lf 17062196767)) (node (lf 128733) (lf 67195946) (lf 128733) (lf 128733)) (lf 64874167)) (node (node (lf 5299825134215644166) (lf 7191375148781584) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8106588688450694) (lf 61921375) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 60132005) (lf 17623371272242) (lf 60132005) (lf 60132005)) (lf 34560931567))) (node (node (node (lf 52252295) (lf 219457) (lf 52252295) (lf 52252295)) (node (lf 7933291059) (lf 34136980526) (lf 7933291059) (lf 7933291059)) (node (lf 32132402831) (lf 16786373244940) (lf 32132402831) (lf 32132402831)) (lf 8882986311862476)) (node (node (lf 27829018247) (lf 215971) (lf 27829018247) (lf 27829018247)) (node (lf 16255315497) (lf 55623764) (lf 16255315497) (lf 16255315497)) (node (lf 8600133718083732) (lf 43022372) (lf 8600133718083732) (lf 8600133718083732)) (lf 64875251)) (node (node (lf 14955017) (lf 26213924894) (lf 14955017) (lf 14955017)) (node (lf 17480567057566) (lf 7262026287585352) (lf 17480567057566) (lf 17480567057566)) (node (lf 32815701) (lf 32795846706) (lf 32815701) (lf 32815701)) (lf 34559356649)) (node (node (lf 86569) (lf 65073176) (lf 86569) (lf 86569)) (node (lf 31325522569) (lf 18826139656) (lf 31325522569) (lf 31325522569)) (node (lf 8671741968485542) (lf 34421659704) (lf 8671741968485542) (lf 8671741968485542)) (lf 34560926401))) (node (node (node (lf 27022140041) (lf 203089) (lf 27022140041) (lf 27022140041)) (node (lf 8201201189) (lf 27428165686) (lf 8201201189) (lf 8201201189)) (node (lf 15187877393) (lf 26343933966) (lf 15187877393) (lf 15187877393)) (lf 6597218146260130862)) (node (node (lf 10876099081) (lf 215423) (lf 10876099081) (lf 10876099081)) (node (lf 5658706694147429402) (lf 11978410581022) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 126687) (lf 34402758692) (lf 126687) (lf 126687)) (lf 6705586425683814452)) (node (node (lf 15281266963606) (lf 17074693664880) (lf 15281266963606) (lf 15281266963606)) (node (lf 101059) (lf 17070915895380) (lf 101059) (lf 101059)) (node (lf 52837) (lf 62446652) (lf 52837) (lf 52837)) (lf 66451187)) (node (node (lf 15965644998792) (lf 33317483544) (lf 15965644998792) (lf 15965644998792)) (node (lf 8247326714725514) (lf 8174200038640648) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33481412265) (lf 17624986609732) (lf 33481412265) (lf 33481412265)) (lf 200969))))) (node (node (node (node (node (lf 4650039322884967428) (lf 206093) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31587128971) (lf 17070915889176) (lf 31587128971) (lf 31587128971)) (node (lf 14651005453) (lf 17615038731272) (lf 14651005453) (lf 14651005453)) (node (lf 33481411273) (lf 17624997095532) (lf 33481411273) (lf 33481411273))) (node (node (lf 3938827) (lf 218453) (lf 3938827) (lf 3938827)) (node (lf 15717393941) (lf 33333768246) (lf 15717393941) (lf 15717393941)) (node (lf 13040392721) (lf 8386131711779854) (lf 13040392721) (lf 13040392721)) (lf 34288819943)) (node (node (lf 28089588361) (lf 51191824) (lf 28089588361) (lf 28089588361)) (node (lf 8740173365) (lf 12528166399006) (lf 8740173365) (lf 8740173365)) (node (lf 8670640303869078) (lf 11704606938150) (lf 8670640303869078) (lf 8670640303869078)) (lf 34021435061)) (node (node (lf 17055257) (lf 12388846809104) (lf 17055257) (lf 17055257)) (node (lf 5840188786643076100) (lf 28355622920) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 6381115388755739682) (lf 31189946436) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 129661))) (node (node (node (lf 18092549) (lf 197927) (lf 18092549) (lf 18092549)) (node (lf 89647) (lf 32253730846) (lf 89647) (lf 89647)) (node (lf 28105345677) (lf 17617723096072) (lf 28105345677) (lf 28105345677)) (lf 65919723)) (node (node (lf 27552717445) (lf 200035) (lf 27552717445) (lf 27552717445)) (node (lf 24340154516) (lf 28504533056) (lf 24340154516) (lf 24340154516)) (node (lf 32401365649) (lf 38826004) (lf 32401365649) (lf 32401365649)) (lf 8953355323415726)) (node (node (lf 7400970914441363) (lf 28505319448) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8740695599) (lf 13217510224942) (lf 8740695599) (lf 8740695599)) (node (lf 47691) (lf 8177090283216934) (lf 47691) (lf 47691)) (lf 8883330578753716)) (node (node (lf 24337795717) (lf 33860679696) (lf 24337795717) (lf 24337795717)) (node (lf 20746823) (lf 55403570) (lf 20746823) (lf 20746823)) (node (lf 28625445) (lf 67233908) (lf 28625445) (lf 28625445)) (lf 17626208790748))) (node (node (node (lf 6036999) (lf 201017) (lf 6036999) (lf 6036999)) (node (lf 32128196267) (lf 24473267246) (lf 32128196267) (lf 32128196267)) (node (lf 14919441935) (lf 27954028556) (lf 14919441935) (lf 14919441935)) (lf 29678157)) (node (node (lf 27821153931) (lf 211313) (lf 27821153931) (lf 27821153931)) (node (lf 16930540709030) (lf 53526604) (lf 16930540709030) (lf 16930540709030)) (node (lf 6128983214411523140) (lf 8386957150813204) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 34557255377)) (node (node (lf 14433815) (lf 49187) (lf 14433815) (lf 14433815)) (node (lf 25954184863) (lf 17479207796790) (lf 25954184863) (lf 25954184863)) (node (lf 128723) (lf 16378081341482) (lf 128723) (lf 128723)) (lf 127609)) (node (node (lf 24606232199) (lf 45636632) (lf 24606232199) (lf 24606232199)) (node (lf 10890807817) (lf 64077428) (lf 10890807817) (lf 10890807817)) (node (lf 29150759) (lf 31165806648) (lf 29150759) (lf 29150759)) (lf 34291441343))) (node (node (node (lf 9808654857) (lf 206149) (lf 9808654857) (lf 9808654857)) (node (lf 32662447763) (lf 27427641396) (lf 32662447763) (lf 32662447763)) (node (lf 8389164117101710) (lf 17623361310732) (lf 8389164117101710) (lf 8389164117101710)) (lf 17349582637260)) (node (node (lf 7259959083474570) (lf 201607) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 16255314457) (lf 62972000) (lf 16255314457) (lf 16255314457)) (node (lf 60951) (lf 31718430756) (lf 60951) (lf 60951)) (lf 65922739)) (node (node (lf 41760403) (lf 14594747181102) (lf 41760403) (lf 41760403)) (node (lf 17071673) (lf 8458432386473032) (lf 17071673) (lf 17071673)) (node (lf 33880910028) (lf 54566968) (lf 33880910028) (lf 33880910028)) (lf 17625670871272)) (node (node (lf 14107824679) (lf 14589757504536) (lf 14107824679) (lf 14107824679)) (node (lf 8177644761352328) (lf 19899885576) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16270021161) (lf 15969252575292) (lf 16270021161) (lf 16270021161)) (lf 17695063011568)))) (node (node (node (node (lf 99973) (lf 208143) (lf 99973) (lf 99973)) (node (lf 61429386) (lf 17349552955416) (lf 61429386) (lf 61429386)) (node (lf 5984022775292528652) (lf 27952979976) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 33483510441)) (node (node (lf 44898955) (lf 210267) (lf 44898955) (lf 44898955)) (node (lf 7664323093) (lf 52465722) (lf 7664323093) (lf 7664323093)) (node (lf 15187874321) (lf 22050523156) (lf 15187874321) (lf 15187874321)) (lf 34288819887)) (node (node (lf 27955371148) (lf 26210254864) (lf 27955371148) (lf 27955371148)) (node (lf 16793237045) (lf 13215362741278) (lf 16793237045) (lf 16793237045)) (node (lf 23374361) (lf 31182082086) (lf 23374361) (lf 23374361)) (lf 34022484661)) (node (node (lf 25461279) (lf 23391656976) (lf 25461279) (lf 25461279)) (node (lf 30789702341) (lf 55388180) (lf 30789702341) (lf 30789702341)) (node (lf 117443) (lf 31193092176) (lf 117443) (lf 117443)) (lf 13378667733366844))) (node (node (node (lf 37032581) (lf 210223) (lf 37032581) (lf 37032581)) (node (lf 8468059663) (lf 23397948456) (lf 8468059663) (lf 8468059663)) (node (lf 31867640517) (lf 9776971914252) (lf 31867640517) (lf 31867640517)) (lf 62772939)) (node (node (lf 27417449604) (lf 199017) (lf 27417449604) (lf 27417449604)) (node (lf 32796657812) (lf 33873262656) (lf 32796657812) (lf 32796657812)) (node (lf 16520780026000) (lf 32787982356) (lf 16520780026000) (lf 16520780026000)) (lf 15195757137)) (node (node (lf 9714463336047620) (lf 51204136) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 17062723119) (lf 8950048037044270) (lf 17062723119) (lf 17062723119)) (node (lf 42523) (lf 25545964586) (lf 42523) (lf 42523)) (lf 31780407)) (node (node (lf 30648914085) (lf 8455126335372304) (lf 30648914085) (lf 30648914085)) (node (lf 5876288089845695494) (lf 114236) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61196997) (lf 16791473516594) (lf 61196997) (lf 61196997)) (lf 130687))) (node (node (node (lf 39654023) (lf 220475) (lf 39654023) (lf 39654023)) (node (lf 32128196239) (lf 27426068526) (lf 32128196239) (lf 32128196239)) (node (lf 6020121941324106766) (lf 32785885196) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 34020383467)) (node (node (lf 23529857679) (lf 218023) (lf 23529857679) (lf 23529857679)) (node (lf 8739122741) (lf 34144844876) (lf 8739122741) (lf 8739122741)) (node (lf 32940337813) (lf 8601224480872468) (lf 32940337813) (lf 32940337813)) (lf 34557252305)) (node (node (lf 48053911) (lf 65111672) (lf 48053911) (lf 48053911)) (node (lf 34276212383) (lf 17070110579770) (lf 34276212383) (lf 34276212383)) (node (lf 128667) (lf 8386960103603242) (lf 128667) (lf 128667)) (lf 13237654830239832)) (node (node (lf 31052357287) (lf 50364440) (lf 31052357287) (lf 31052357287)) (node (lf 5911824443228325896) (lf 26328467512) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 61198023) (lf 15968447265848) (lf 61198023) (lf 61198023)) (lf 9024755801373886))) (node (node (node (lf 4758337233298133510) (lf 200011) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 32527967890) (lf 32259498036) (lf 32527967890) (lf 32527967890)) (node (lf 15187877453) (lf 22317386766) (lf 15187877453) (lf 15187877453)) (lf 17075330607)) (node (node (lf 2285640201) (lf 215421) (lf 2285640201) (lf 2285640201)) (node (lf 16255308313) (lf 33348972656) (lf 16255308313) (lf 16255308313)) (node (lf 111303) (lf 12254093272100) (lf 111303) (lf 111303)) (lf 16271074901)) (node (node (lf 8140303) (lf 27431573562) (lf 8140303) (lf 8140303)) (node (lf 67207870) (lf 14183617829964) (lf 67207870) (lf 67207870)) (node (lf 48671) (lf 64022584) (lf 48671) (lf 48671)) (lf 17625670340824)) (node (node (lf 14103628297) (lf 12531118139416) (lf 14103628297) (lf 14103628297)) (node (lf 20748875) (lf 11288262494216) (lf 20748875) (lf 20748875)) (node (lf 6489131342348980264) (lf 34414305340) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 17694793523392)))) (node (node (node (node (lf 75403) (lf 214297) (lf 75403) (lf 75403)) (node (lf 28595749) (lf 24469072926) (lf 28595749) (lf 28595749)) (node (lf 28105348805) (lf 67178504) (lf 28105348805) (lf 28105348805)) (lf 8742248285587624)) (node (node (lf 53288587) (lf 211297) (lf 53288587) (lf 53288587)) (node (lf 15719492133) (lf 49210) (lf 15719492133) (lf 15719492133)) (node (lf 28105874121) (lf 8596276678510612) (lf 28105874121) (lf 28105874121)) (lf 32139746991)) (node (node (lf 13380115) (lf 17944) (lf 13380115) (lf 13380115)) (node (lf 32801341) (lf 13765126950942) (lf 32801341) (lf 32801341)) (node (lf 31765065) (lf 15965226037286) (lf 31765065) (lf 31765065)) (lf 34021427925)) (node (node (lf 25461265) (lf 25807585296) (lf 25461265) (lf 25461265)) (node (lf 30791801541) (lf 55396388) (lf 30791801541) (lf 30791801541)) (node (lf 124651) (lf 31736256616) (lf 124651) (lf 124651)) (lf 34560407277))) (node (node (node (lf 39131781) (lf 214325) (lf 39131781) (lf 39131781)) (node (lf 10629947297647630) (lf 25813876776) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 8318658068976836) (lf 22048425996) (lf 8318658068976836) (lf 8318658068976836)) (lf 8812479994762410)) (node (node (lf 10611335695) (lf 212331) (lf 10611335695) (lf 10611335695)) (node (lf 5588619561984091174) (lf 28506630216) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 42515) (lf 8597238751192084) (lf 42515) (lf 42515)) (lf 25303962933352)) (node (node (lf 24198325380) (lf 99898) (lf 24198325380) (lf 24198325380)) (node (lf 17062196791) (lf 17478134054958) (lf 17062196791) (lf 17062196791)) (node (lf 114397) (lf 31720003626) (lf 114397) (lf 114397)) (lf 65400551)) (node (node (lf 85543) (lf 7050087903559696) (lf 85543) (lf 85543)) (node (lf 60661447) (lf 58564688) (lf 60661447) (lf 60661447)) (node (lf 62245541) (lf 34406430770) (lf 62245541) (lf 62245541)) (lf 13449173378055230))) (node (node (node (lf 43851399) (lf 211265) (lf 43851399) (lf 43851399)) (node (lf 16380782793870) (lf 32257925166) (lf 16380782793870) (lf 16380782793870)) (node (lf 32132931271) (lf 34396467212) (lf 32132931271) (lf 32132931271)) (lf 32408718029)) (node (node (lf 27824823947) (lf 211321) (lf 27824823947) (lf 27824823947)) (node (lf 8739122713) (lf 33340059726) (lf 8739122713) (lf 8739122713)) (node (lf 7755433910044820) (lf 22860026916) (lf 7755433910044820) (lf 7755433910044820)) (lf 17624595026128)) (node (node (lf 6564361) (lf 13424767036446) (lf 6564361) (lf 6564361)) (node (lf 34275679903) (lf 13769690353728) (lf 34275679903) (lf 34275679903)) (node (lf 25475661) (lf 46690354) (lf 25475661) (lf 25475661)) (lf 13237654558650424)) (node (node (lf 15828877659782) (lf 55617560) (lf 15828877659782) (lf 15828877659782)) (node (lf 31325523593) (lf 28371355708) (lf 31325523593) (lf 31325523593)) (node (lf 62770855) (lf 34409577528) (lf 62770855) (lf 62770855)) (lf 34560932545))) (node (node (node (lf 27022135943) (lf 216399) (lf 27022135943) (lf 27022135943)) (node (lf 7664330277) (lf 47739958) (lf 7664330277) (lf 7664330277)) (node (lf 10892382737) (lf 11701385712654) (lf 10892382737) (lf 10892382737)) (lf 17074802223)) (node (node (lf 10876100105) (lf 210303) (lf 10876100105) (lf 10876100105)) (node (lf 8202774059) (lf 34156379256) (lf 8202774059) (lf 8202774059)) (node (lf 126675) (lf 22027464740) (lf 126675) (lf 126675)) (lf 16271059509)) (node (node (lf 21381328527) (lf 16521179750484) (lf 21381328527) (lf 21381328527)) (node (lf 35395) (lf 14596203128910) (lf 35395) (lf 35395)) (node (lf 25475665) (lf 54566972) (lf 25475665) (lf 25475665)) (lf 33355323)) (node (node (lf 31317117577) (lf 17066889341976) (lf 31317117577) (lf 31317117577)) (node (lf 53843595) (lf 8596275067897864) (lf 53843595) (lf 53843595)) (node (lf 32407670473) (lf 17623375990852) (lf 32407670473) (lf 32407670473)) (lf 209815)))) (node (node (node (node (lf 68101) (lf 218399) (lf 68101) (lf 68101)) (node (lf 16009741) (lf 27421874206) (lf 16009741) (lf 16009741)) (node (lf 27567950477) (lf 13487288907784) (lf 27567950477) (lf 27567950477)) (lf 8742248285049000)) (node (node (lf 72205) (lf 218465) (lf 72205) (lf 72205)) (node (lf 24340417173) (lf 66649146) (lf 24340417173) (lf 24340417173)) (node (lf 28105872017) (lf 11702189970452) (lf 28105872017) (lf 28105872017)) (lf 8953355324476622)) (node (node (lf 47000211) (lf 26216517656) (lf 47000211) (lf 47000211)) (node (lf 8740697655) (lf 17475986571294) (lf 8740697655) (lf 8740697655)) (node (lf 65385173) (lf 15965226039334) (lf 65385173) (lf 65385173)) (lf 8883537143515348)) (node (node (lf 22051) (lf 28491950096) (lf 22051) (lf 22051)) (node (lf 8036082504795268) (lf 16240105006630) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28627557) (lf 32811051116) (lf 28627557) (lf 28627557)) (lf 34560400093))) (node (node (node (lf 51718789) (lf 214327) (lf 51718789) (lf 51718789)) (node (lf 25681548967) (lf 32256352296) (lf 25681548967) (lf 25681548967)) (node (lf 8318657665534092) (lf 36728844) (lf 8318657665534092) (lf 8318657665534092)) (lf 15195228749)) (node (node (lf 4866635141830415366) (lf 201071) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 25683650215) (lf 33875359816) (lf 25683650215) (lf 25683650215)) (node (lf 108179) (lf 16787446984724) (lf 108179) (lf 108179)) (lf 32409246441)) (node (node (lf 28501420676) (lf 52528712) (lf 28501420676) (lf 28501420676)) (node (lf 17062194735) (lf 24452822070) (lf 17062194735) (lf 17062194735)) (node (lf 113307) (lf 12254898578474) (lf 113307) (lf 113307)) (lf 66973415)) (node (node (lf 5299825683971458054) (lf 7262018771392528) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 102985) (lf 61980268) (lf 102985) (lf 102985)) (node (lf 29151847) (lf 8601228507404338) (lf 29151847) (lf 29151847)) (lf 34560931519))) (node (node (node (lf 6977933276680327) (lf 220481) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 7933290003) (lf 24474840116) (lf 7933290003) (lf 7933290003)) (node (lf 8389164252632262) (lf 8386956077071372) (lf 8389164252632262) (lf 8389164252632262)) (lf 17349582640356)) (node (node (lf 27829026447) (lf 217465) (lf 27829026447) (lf 27829026447)) (node (lf 16255315481) (lf 32267886676) (lf 16255315481) (lf 16255315481)) (node (lf 45639) (lf 25544391716) (lf 45639) (lf 45639)) (lf 65923827)) (node (node (lf 5047131659050690568) (lf 16518888349726) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17480567053470) (lf 14045642004552) (lf 17480567053470) (lf 17480567053470)) (node (lf 32815693) (lf 67200050) (lf 32815693) (lf 32815693)) (lf 34559355625)) (node (node (lf 7661178405) (lf 66123800) (lf 7661178405) (lf 7661178405)) (node (lf 31329723081) (lf 9638996088840) (lf 31329723081) (lf 31329723081)) (node (lf 119401) (lf 34423760952) (lf 119401) (lf 119401)) (lf 34560406257))) (node (node (node (lf 11564235426948) (lf 209233) (lf 11564235426948) (lf 11564235426948)) (node (lf 8201201173) (lf 27696602166) (lf 8201201173) (lf 8201201173)) (node (lf 13040392777) (lf 27954552846) (lf 13040392777) (lf 13040392777)) (lf 6597710796860988462)) (node (node (lf 21242381) (lf 217471) (lf 21242381) (lf 21242381)) (node (lf 5660817894048293930) (lf 6767377853209630) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 114327) (lf 15964957603876) (lf 114327) (lf 114327)) (lf 34022484723)) (node (node (lf 15281266963598) (lf 17349571573872) (lf 15281266963598) (lf 15281266963598)) (node (lf 102083) (lf 8883532683341908) (lf 102083) (lf 102083)) (node (lf 54887) (lf 64022588) (lf 54887) (lf 54887)) (lf 66451179)) (node (node (lf 31182900360) (lf 14594320924696) (lf 31182900360) (lf 31182900360)) (node (lf 105037) (lf 8314937528044552) (lf 105037) (lf 105037)) (node (lf 31333388969) (lf 17623916009552) (lf 31333388969) (lf 31333388969)) (lf 204041))))) (node (node (node (node (node (lf 69253) (lf 200975) (lf 69253) (lf 69253)) (node (lf 45700746) (lf 32241664024) (lf 45700746) (lf 45700746)) (node (lf 12502469133) (lf 35680264) (lf 12502469133) (lf 12502469133)) (node (lf 33481411241) (lf 17624997619822) (lf 33481411241) (lf 33481411241))) (node (node (lf 11278859) (lf 210263) (lf 11278859) (lf 11278859)) (node (lf 8202250789) (lf 33870641206) (lf 8202250789) (lf 8202250789)) (node (lf 15187876369) (lf 16374323245070) (lf 15187876369) (lf 15187876369)) (lf 32409243343)) (node (node (lf 19498866824) (lf 13421542128656) (lf 19498866824) (lf 19498866824)) (node (lf 17070651) (lf 6767927609027614) (lf 17070651) (lf 17070651)) (node (lf 111193) (lf 8385585177187366) (lf 111193) (lf 111193)) (lf 32947153589)) (node (node (lf 25443865) (lf 16512031141904) (lf 25443865) (lf 25443865)) (node (lf 5840189336398889988) (lf 55384076) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 118501) (lf 31726819396) (lf 118501) (lf 118501)) (lf 16807942717))) (node (node (node (lf 18094597) (lf 200999) (lf 18094597) (lf 18094597)) (node (lf 8468059687) (lf 33327476766) (lf 8468059687) (lf 8468059687)) (node (lf 31867642573) (lf 8316999112361992) (lf 31867642573) (lf 31867642573)) (lf 62248651)) (node (node (lf 19364385924) (lf 202083) (lf 19364385924) (lf 19364385924)) (node (lf 32796664996) (lf 50380864) (lf 32796664996) (lf 32796664996)) (node (lf 32401363601) (lf 38828052) (lf 32401363601) (lf 32401363601)) (lf 8953285932850350)) (node (node (lf 76309) (lf 51167256) (lf 76309) (lf 76309)) (node (lf 8740695583) (lf 23379080238) (lf 8740695583) (lf 8740695583)) (node (lf 63069) (lf 23935345706) (lf 63069) (lf 63069)) (lf 8883537139837108)) (node (node (lf 30783394469) (lf 34129116176) (lf 30783394469) (lf 30783394469)) (node (lf 27038279) (lf 108088) (lf 27038279) (lf 27038279)) (node (lf 26511909) (lf 23906512946) (lf 26511909) (lf 26511909)) (lf 17626208786652))) (node (node (node (lf 10231303) (lf 205113) (lf 10231303) (lf 10231303)) (node (lf 32123999887) (lf 45642798) (lf 32123999887) (lf 32123999887)) (node (lf 14918915599) (lf 31175266316) (lf 14918915599) (lf 14918915599)) (lf 32823909)) (node (node (lf 21378702983) (lf 213361) (lf 21378702983) (lf 21378702983)) (node (lf 16930540709014) (lf 32265789516) (lf 16930540709014) (lf 16930540709014)) (node (lf 6128138514200037396) (lf 17617726241812) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34557254377)) (node (node (lf 41758355) (lf 49219) (lf 41758355) (lf 41758355)) (node (lf 34276212407) (lf 17480549957690) (lf 34276212407) (lf 34276212407)) (node (lf 108187) (lf 16790399774762) (lf 108187) (lf 108187)) (lf 16271594041)) (node (node (lf 31052354215) (lf 47212568) (lf 31052354215) (lf 31052354215)) (node (lf 14112033289) (lf 131283) (lf 14112033289) (lf 14112033289)) (node (lf 6453313995429153830) (lf 31703726136) (lf 6453313995429153830) (lf 6453313995429153830)) (lf 9024756340350174))) (node (node (node (lf 4757210232804084740) (lf 206151) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 24474904210) (lf 27696077876) (lf 24474904210) (lf 24474904210)) (node (lf 107089) (lf 17624971929612) (lf 107089) (lf 107089)) (lf 122479)) (node (node (lf 7259959083474566) (lf 211325) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8739115545) (lf 65073248) (lf 8739115545) (lf 8739115545)) (node (lf 6165082517612825622) (lf 31986867236) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 8813030826419378)) (node (node (lf 41760395) (lf 26218119214) (lf 41760395) (lf 41760395)) (node (lf 17070649) (lf 8458844703336520) (lf 17070649) (lf 17070649)) (node (lf 49759) (lf 60870712) (lf 49759) (lf 49759)) (lf 17625670871256)) (node (node (lf 14103629321) (lf 16513910193176) (lf 14103629321) (lf 14103629321)) (node (lf 8177645701663880) (lf 10188751906824) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 15194165801) (lf 34411153468) (lf 15194165801) (lf 15194165801)) (lf 17695063011520)))) (node (node (node (node (lf 71303) (lf 214291) (lf 71303) (lf 71303)) (node (lf 31452649098) (lf 22590017566) (lf 31452649098) (lf 31452649098)) (node (lf 5984585725245949964) (lf 31174217736) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 32407655081)) (node (node (lf 53287563) (lf 212315) (lf 53287563) (lf 53287563)) (node (lf 15718443557) (lf 53516346) (lf 15718443557) (lf 15718443557)) (node (lf 15192072721) (lf 6274108103346196) (lf 15192072721) (lf 15192072721)) (lf 32409231023)) (node (node (lf 27955371144) (lf 16518884679696) (lf 27955371144) (lf 27955371144)) (node (lf 32799291) (lf 21231596574) (lf 32799291) (lf 32799291)) (node (lf 25473609) (lf 31718955046) (lf 25473609) (lf 25473609)) (lf 33484557013)) (node (node (lf 17052177) (lf 24196966416) (lf 17052177) (lf 17052177)) (node (lf 27567426181) (lf 58533908) (lf 27567426181) (lf 27567426181)) (node (lf 120551) (lf 31729965136) (lf 120551) (lf 120551)) (lf 13378667731269692))) (node (node (node (lf 39129733) (lf 216367) (lf 39129733) (lf 39129733)) (node (lf 14910510607) (lf 24203257896) (lf 14910510607) (lf 14910510607)) (node (lf 29715958413) (lf 19900934156) (lf 29715958413) (lf 29715958413)) (lf 62772907)) (node (node (lf 27418237572) (lf 201065) (lf 27418237572) (lf 27418237572)) (node (lf 93751) (lf 34141699136) (lf 93751) (lf 93751)) (node (lf 16520779501712) (lf 67184660) (lf 16520779501712) (lf 16520779501712)) (lf 15195755089)) (node (node (lf 9716666118187524) (lf 51207214) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 17062723103) (lf 14179591298094) (lf 17062723103) (lf 17062723103)) (node (lf 63051) (lf 26351274026) (lf 63051) (lf 63051)) (lf 33353271)) (node (node (lf 30645766788) (lf 7189176125509648) (lf 30645766788) (lf 30645766788)) (node (lf 54366919) (lf 55412804) (lf 54366919) (lf 54366919)) (node (lf 61196965) (lf 34406428722) (lf 61196965) (lf 61196965)) (lf 13449173917031518))) (node (node (node (lf 43848327) (lf 199997) (lf 43848327) (lf 43848327)) (node (lf 13080233331854) (lf 27694505006) (lf 13080233331854) (lf 13080233331854)) (node (lf 6020685853485732878) (lf 67180556) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 32408721101)) (node (node (lf 27824824975) (lf 219505) (lf 27824824975) (lf 27824824975)) (node (lf 7664855577) (lf 28508203086) (lf 7664855577) (lf 7664855577)) (node (lf 32941386389) (lf 22323153956) (lf 32941386389) (lf 32941386389)) (lf 17624595028200)) (node (node (lf 48049799) (lf 66160252) (lf 48049799) (lf 48049799)) (node (lf 25683648159) (lf 34124382266) (lf 25683648159) (lf 25683648159)) (node (lf 8811378329097370) (lf 17617732009002) (lf 8811378329097370) (lf 8811378329097370)) (lf 13237654830239800)) (node (node (lf 31050256007) (lf 52465688) (lf 31050256007) (lf 31050256007)) (node (lf 5912387942937561096) (lf 67151416) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 61197991) (lf 16243326221368) (lf 61197991) (lf 61197991)) (lf 8989227831901374))) (node (node (node (lf 4758337233298133508) (lf 211277) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 32528492178) (lf 33333243956) (lf 32528492178) (lf 32528492178)) (node (lf 10892384785) (lf 11426507803662) (lf 10892384785) (lf 10892384785)) (lf 15195741743)) (node (node (lf 4464141) (lf 217469) (lf 4464141) (lf 4464141)) (node (lf 5622748059043647512) (lf 33885845616) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 126681) (lf 12254094320676) (lf 126681) (lf 126681)) (lf 16808995429)) (node (node (lf 8138255) (lf 28505319482) (lf 8138255) (lf 8138255)) (node (lf 67207870) (lf 8458432923343948) (lf 67207870) (lf 67207870)) (node (lf 114383) (lf 131128) (lf 114383) (lf 114383)) (lf 128635)) (node (node (lf 14107824649) (lf 24184383512) (lf 14107824649) (lf 14107824649)) (node (lf 5948486421909898250) (lf 11288263542792) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 6489413298765205544) (lf 34420609084) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 199939)))) (node (node (node (node (lf 99979) (lf 218393) (lf 99979) (lf 99979)) (node (lf 16012813) (lf 41448478) (lf 16012813) (lf 16012813)) (node (lf 31864494795) (lf 18269368328) (lf 31864494795) (lf 31864494795)) (lf 8460291869348008)) (node (node (lf 44906123) (lf 213345) (lf 44906123) (lf 44906123)) (node (lf 15719492117) (lf 62971962) (lf 15719492117) (lf 15719492117)) (node (lf 32401366733) (lf 17614236567572) (lf 32401366733) (lf 32401366733)) (lf 34288291535)) (node (node (lf 7089683) (lf 34328) (lf 7089683) (lf 7089683)) (node (lf 32799285) (lf 8458289310373918) (lf 32799285) (lf 32799285)) (node (lf 23368217) (lf 34403282982) (lf 23368217) (lf 23368217)) (lf 34021427893)) (node (node (lf 19799807111184) (lf 26881331216) (lf 19799807111184) (lf 19799807111184)) (node (lf 28642216581) (lf 58542116) (lf 28642216581) (lf 28642216581)) (node (lf 120515) (lf 32004693096) (lf 120515) (lf 120515)) (lf 34023009005))) (node (node (node (lf 43326085) (lf 219445) (lf 43326085) (lf 43326085)) (node (lf 10633247847109670) (lf 27424495656) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 7754883078391948) (lf 22316862476) (lf 7754883078391948) (lf 7754883078391948)) (lf 121453)) (node (node (lf 10615529999) (lf 200045) (lf 10615529999) (lf 10615529999)) (node (lf 5588619561984091158) (lf 52478024) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 109267) (lf 17616115622932) (lf 109267) (lf 109267)) (lf 25303962933328)) (node (node (lf 28493292676) (lf 50364451) (lf 28493292676) (lf 28493292676)) (node (lf 8471207455) (lf 14592710308916) (lf 8471207455) (lf 8471207455)) (node (lf 113363) (lf 31988440106) (lf 113363) (lf 113363)) (lf 65400503)) (node (node (lf 7394316839) (lf 13213492084752) (lf 7394316839) (lf 7394316839)) (node (lf 54365831) (lf 61921363) (lf 54365831) (lf 54365831)) (node (lf 64342725) (lf 8386961177345074) (lf 64342725) (lf 64342725)) (lf 6885977045520137278))) (node (node (node (lf 52240007) (lf 215361) (lf 52240007) (lf 52240007)) (node (lf 16380782791822) (lf 33331671086) (lf 16380782791822) (lf 16380782791822)) (node (lf 27836386959) (lf 13487825778700) (lf 27836386959) (lf 27836386959)) (lf 34020383437)) (node (node (lf 27829018251) (lf 213369) (lf 27829018251) (lf 27829018251)) (node (lf 16257413687) (lf 33876932686) (lf 16257413687) (lf 16257413687)) (node (lf 8600134121530516) (lf 23933772836) (lf 8600134121530516) (lf 8600134121530516)) (lf 17624594501840)) (node (node (lf 14955029) (lf 14044987168798) (lf 14955029) (lf 14955029)) (node (lf 13219822918814) (lf 8458018995867712) (lf 13219822918814) (lf 13219822918814)) (node (lf 32817757) (lf 46692402) (lf 32817757) (lf 32817757)) (lf 34559356661)) (node (node (lf 15829951401606) (lf 49176) (lf 15829951401606) (lf 15829951401606)) (node (lf 31327621829) (lf 32804497468) (lf 31327621829) (lf 31327621829)) (node (lf 64868007) (lf 34411153464) (lf 64868007) (lf 64868007)) (lf 34560930545))) (node (node (node (lf 22720877189) (lf 218447) (lf 22720877189) (lf 22720877189)) (node (lf 7664330261) (lf 25817546806) (lf 7664330261) (lf 7664330261)) (node (lf 15192072783) (lf 37253134) (lf 15192072783) (lf 15192072783)) (lf 17074789935)) (node (node (lf 21242383) (lf 211867) (lf 21242383) (lf 21242383)) (node (lf 8202774043) (lf 34157427836) (lf 8202774043) (lf 8202774043)) (node (lf 108183) (lf 15964957601828) (lf 108183) (lf 108183)) (lf 16807930421)) (node (node (lf 25677346447) (lf 17070935568468) (lf 25677346447) (lf 25677346447)) (node (lf 36419) (lf 8458845508642894) (lf 36419) (lf 36419)) (node (lf 25473617) (lf 60870716) (lf 25473617) (lf 25473617)) (lf 32298555)) (node (node (lf 22726396040) (lf 17479207775256) (lf 22726396040) (lf 22726396040)) (node (lf 61710027) (lf 22315813896) (lf 61710027) (lf 61710027)) (node (lf 32407670441) (lf 8601230923323460) (lf 32407670441) (lf 32407670441)) (lf 220075)))) (node (node (node (node (lf 3412485) (lf 203041) (lf 3412485) (lf 3412485)) (node (lf 28604965) (lf 27690310686) (lf 28604965) (lf 28604965)) (node (lf 31863445133) (lf 14311925774344) (lf 31863445133) (lf 31863445133)) (lf 29153899)) (node (node (lf 20193805) (lf 220075) (lf 20193805) (lf 20193805)) (node (lf 32930883237) (lf 26893914176) (lf 32930883237) (lf 32930883237)) (node (lf 32401366673) (lf 8596688995374100) (lf 32401366673) (lf 32401366673)) (lf 8953355324476590)) (node (node (lf 40709779) (lf 26218093592) (lf 40709779) (lf 40709779)) (node (lf 8740697647) (lf 7259960408300584) (lf 8740697647) (lf 8740697647)) (node (lf 65385161) (lf 34403285030) (lf 65385161) (lf 65385161)) (lf 8883537143515316)) (node (node (lf 26147) (lf 37797904) (lf 26147) (lf 26147)) (node (lf 8036632260609156) (lf 44607018) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30724709) (lf 67229804) (lf 30724709) (lf 30724709)) (lf 34021432029))) (node (node (node (lf 51726981) (lf 219447) (lf 51726981) (lf 51726981)) (node (lf 23533014671) (lf 33330098216) (lf 23533014671) (lf 23533014671)) (node (lf 8318658068973708) (lf 36730892) (lf 8318658068973708) (lf 8318658068973708)) (lf 29678181)) (node (node (lf 4866635143709728266) (lf 203119) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 25683644055) (lf 34143796296) (lf 25683644055) (lf 25683644055)) (node (lf 15726848533) (lf 34398564372) (lf 15726848533) (lf 15726848533)) (lf 34557255405)) (node (node (lf 8139287) (lf 53577292) (lf 8139287) (lf 8139287)) (node (lf 17062194719) (lf 17341768299574) (lf 17062194719) (lf 17062194719)) (node (lf 128735) (lf 8386135469876266) (lf 128735) (lf 128735)) (lf 66973367)) (node (node (lf 24607806119) (lf 16512031178768) (lf 24607806119) (lf 24607806119)) (node (lf 10890808901) (lf 62498414) (lf 10890808901) (lf 10890808901)) (node (lf 27577895) (lf 25517652024) (lf 27577895) (lf 27577895)) (lf 34560929519))) (node (node (node (lf 70153) (lf 222127) (lf 70153) (lf 70153)) (node (lf 5516420680164066322) (lf 47215668) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 7825252091006094) (lf 17618529454092) (lf 7825252091006094) (lf 7825252091006094)) (lf 16524545476812)) (node (node (lf 6132957785691270) (lf 219513) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8739121689) (lf 33341632596) (lf 8739121689) (lf 8739121689)) (node (lf 61017) (lf 26349701156) (lf 61017) (lf 61017)) (lf 64349875)) (node (node (lf 79387) (lf 17068644167710) (lf 79387) (lf 79387)) (node (lf 17480430476446) (lf 8458294947518536) (lf 17480430476446) (lf 17480430476446)) (node (lf 58043085) (lf 30776) (lf 58043085) (lf 58043085)) (lf 34559355609)) (node (node (lf 5513169417) (lf 66649112) (lf 5513169417) (lf 5513169417)) (node (lf 8177645701663940) (lf 17611012184072) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16270021223) (lf 16380765699132) (lf 16270021223) (lf 16270021223)) (lf 34560406209))) (node (node (node (lf 13763258682500) (lf 211285) (lf 13763258682500) (lf 13763258682500)) (node (lf 15719492147) (lf 28501911606) (lf 15719492147) (lf 15719492147)) (node (lf 15187876425) (lf 31712663566) (lf 15187876425) (lf 15187876425)) (lf 6597710796859939886)) (node (node (lf 21242377) (lf 219519) (lf 21242377) (lf 21242377)) (node (lf 5660817894048293914) (lf 7471065300229150) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126663) (lf 16789594470436) (lf 126663) (lf 126663)) (lf 33484564181)) (node (node (lf 15281266961550) (lf 17350645315704) (lf 15281266961550) (lf 15281266961550)) (node (lf 104131) (lf 17074673999968) (lf 104131) (lf 104131)) (node (lf 58983) (lf 131132) (lf 58983) (lf 58983)) (lf 66975475)) (node (node (lf 31182899336) (lf 16520084232216) (lf 31182899336) (lf 31182899336)) (node (lf 10354461197) (lf 22852686856) (lf 10354461197) (lf 10354461197)) (node (lf 33483510501) (lf 17624184446032) (lf 33483510501) (lf 33483510501)) (lf 206089))))) (node (node (node (node (node (lf 71301) (lf 203023) (lf 71301) (lf 71301)) (node (lf 61430955) (lf 33317503000) (lf 61430955) (lf 61430955)) (node (lf 14649952781) (lf 35682312) (lf 14649952781) (lf 14649952781)) (lf 31332864681)) (node (node (lf 37558923) (lf 214359) (lf 37558923) (lf 37558923)) (node (lf 8202250773) (lf 34139077686) (lf 8202250773) (lf 8202250773)) (node (lf 15192072777) (lf 13075775780878) (lf 15192072777) (lf 15192072777)) (lf 32409243311)) (node (node (lf 14313150027912) (lf 13422884311056) (lf 14313150027912) (lf 14313150027912)) (node (lf 16794286651) (lf 12528176360478) (lf 16794286651) (lf 16794286651)) (node (lf 25473621) (lf 43544614) (lf 25473621) (lf 25473621)) (lf 34022484709)) (node (node (lf 17055249) (lf 21244165136) (lf 17055249) (lf 17055249)) (node (lf 5840189336935760900) (lf 58529804) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120549) (lf 31995255876) (lf 120549) (lf 120549)) (lf 13378667733375068))) (node (node (node (lf 9710085) (lf 207143) (lf 9710085) (lf 9710085)) (node (lf 6319525391) (lf 33864349726) (lf 6319525391) (lf 6319525391)) (node (lf 29717011085) (lf 17623897135112) (lf 29717011085) (lf 29717011085)) (lf 62248619)) (node (node (lf 14038137640068) (lf 209251) (lf 14038137640068) (lf 14038137640068)) (node (lf 32796664980) (lf 32262643776) (lf 32796664980) (lf 32796664980)) (node (lf 16520780028104) (lf 31714236436) (lf 16520780028104) (lf 16520780028104)) (lf 123505)) (node (node (lf 11415071237) (lf 33874049048) (lf 11415071237) (lf 11415071237)) (node (lf 17062723127) (lf 17065815602222) (lf 17062723127) (lf 17062723127)) (node (lf 47643) (lf 44593194) (lf 47643) (lf 47643)) (lf 126583)) (node (node (lf 30783392389) (lf 5921851526102032) (lf 30783392389) (lf 30783392389)) (node (lf 19172871) (lf 114232) (lf 19172871) (lf 19172871)) (node (lf 62247653) (lf 13080607617074) (lf 62247653) (lf 62247653)) (lf 17419646130396))) (node (node (node (lf 18619911) (lf 210235) (lf 18619911) (lf 18619911)) (node (lf 25681546895) (lf 25815449646) (lf 25681546895) (lf 25681546895)) (node (lf 14918913551) (lf 31712139276) (lf 14918913551) (lf 14918913551)) (lf 32823885)) (node (node (lf 23526186631) (lf 215409) (lf 23526186631) (lf 23526186631)) (node (lf 16929599868054) (lf 33339535436) (lf 16929599868054) (lf 16929599868054)) (node (lf 6128983214411523092) (lf 17620142170132) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 32408720081)) (node (node (lf 48049811) (lf 99936) (lf 48049811) (lf 48049811)) (node (lf 25954180767) (lf 17069305270330) (lf 25954180767) (lf 25954180767)) (node (lf 128715) (lf 13079533877290) (lf 128715) (lf 128715)) (lf 16271069753)) (node (node (lf 31048683143) (lf 47737880) (lf 31048683143) (lf 31048683143)) (node (lf 14114132489) (lf 21788728) (lf 14114132489) (lf 14114132489)) (node (lf 62771943) (lf 32779565112) (lf 62771943) (lf 62771943)) (lf 9024756340341950))) (node (node (node (lf 4758337232222555140) (lf 214345) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 32528492723) (lf 28501387316) (lf 32528492723) (lf 32528492723)) (node (lf 10892384841) (lf 19901458446) (lf 10892384841) (lf 10892384841)) (lf 15195756111)) (node (node (lf 7259959083209862) (lf 212349) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16257413673) (lf 66123872) (lf 16257413673) (lf 16257413673)) (node (lf 111315) (lf 32792176676) (lf 111315) (lf 111315)) (lf 125557)) (node (node (lf 21247108234) (lf 16518892544046) (lf 21247108234) (lf 21247108234)) (node (lf 21998972991544) (lf 16519547371592) (lf 21998972991544) (lf 21998972991544)) (node (lf 48719) (lf 61921336) (lf 48719) (lf 48719)) (lf 17144231350488)) (node (node (lf 7661177353) (lf 22573764632) (lf 7661177353) (lf 7661177353)) (node (lf 8177645701662856) (lf 8313700577454088) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16267907625) (lf 15970863194172) (lf 16267907625) (lf 16267907625)) (lf 17695063007424)))) (node (node (node (node (lf 75399) (lf 199957) (lf 75399) (lf 75399)) (node (lf 16012837) (lf 23395327006) (lf 16012837) (lf 16012837)) (node (lf 5984586550283113484) (lf 31711090696) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 33481396905)) (node (node (lf 40705675) (lf 215387) (lf 40705675) (lf 40705675)) (node (lf 15718443541) (lf 54041658) (lf 15718443541) (lf 15718443541)) (node (lf 6056784125626454032) (lf 11289873106964) (lf 6056784125626454032) (lf 6056784125626454032)) (lf 34288293583)) (node (node (lf 27955370120) (lf 17068640497680) (lf 27955370120) (lf 27955370120)) (node (lf 17070645) (lf 17475986551838) (lf 17070645) (lf 17070645)) (node (lf 31769177) (lf 31987391526) (lf 31769177) (lf 31769177)) (lf 33484556981)) (node (node (lf 25440785) (lf 24465402896) (lf 25440785) (lf 25440785)) (node (lf 30791799493) (lf 28358768660) (lf 30791799493) (lf 30791799493)) (node (lf 124647) (lf 31998401616) (lf 124647) (lf 124647)) (lf 13378666925963324))) (node (node (node (lf 43324037) (lf 197939) (lf 43324037) (lf 43324037)) (node (lf 8468057615) (lf 24471694376) (lf 8468057615) (lf 8468057615)) (node (lf 31863442061) (lf 10189288777740) (lf 31863442061) (lf 31863442061)) (lf 65918635)) (node (node (lf 73231) (lf 207209) (lf 73231) (lf 73231)) (node (lf 7664854567) (lf 27432884296) (lf 7664854567) (lf 7664854567)) (node (lf 43603) (lf 12251946837012) (lf 43603) (lf 43603)) (lf 15195230801)) (node (node (lf 28635900563) (lf 51210292) (lf 28635900563) (lf 28635900563)) (node (lf 8471211567) (lf 14591908161582) (lf 8471211567) (lf 8471211567)) (node (lf 63003) (lf 27961892906) (lf 63003) (lf 63003)) (lf 65400563)) (node (node (lf 15692244011652) (lf 11564224630800) (lf 15692244011652) (lf 15692244011652)) (node (lf 60658375) (lf 58558532) (lf 60658375) (lf 60658375)) (node (lf 64346853) (lf 13080607619122) (lf 64346853) (lf 64346853)) (lf 13449173917023294))) (node (node (node (lf 52236935) (lf 208189) (lf 52236935) (lf 52236935)) (node (lf 16380782793894) (lf 28499814446) (lf 16380782793894) (lf 16380782793894)) (node (lf 6020685853485730830) (lf 13075507343372) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 34019333837)) (node (node (lf 27829019279) (lf 209269) (lf 27829019279) (lf 27829019279)) (node (lf 16255315509) (lf 54050894) (lf 16255315509) (lf 16255315509)) (node (lf 32939281045) (lf 11429460593700) (lf 32939281045) (lf 32939281045)) (lf 16593399697616)) (node (node (lf 12528190825606) (lf 66684542) (lf 12528190825606) (lf 12528190825606)) (node (lf 34275684015) (lf 17350626701370) (lf 34275684015) (lf 34275684015)) (node (lf 113245) (lf 8177090820087850) (lf 113245) (lf 113245)) (lf 13237654830231608)) (node (node (lf 12530342776454) (lf 53516312) (lf 12530342776454) (lf 12530342776454)) (node (lf 5912387943877872648) (lf 67223096) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64872167) (lf 16380765699128) (lf 64872167) (lf 64872167)) (lf 34560932601))) (node (node (node (lf 22720877191) (lf 212301) (lf 22720877191) (lf 22720877191)) (node (lf 92725) (lf 33870116916) (lf 92725) (lf 92725)) (node (lf 13040393801) (lf 8385307078052878) (lf 13040393801) (lf 13040393801)) (lf 17074804303)) (node (node (lf 10876100109) (lf 219517) (lf 10876100109) (lf 10876100109)) (node (lf 5624718383880622104) (lf 34154282096) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 111255) (lf 8597240898675748) (lf 111255) (lf 111255)) (lf 16808995413)) (node (node (lf 16530959) (lf 33337176122) (lf 16530959) (lf 16530959)) (node (lf 67207870) (lf 16520084242508) (lf 67207870) (lf 67207870)) (node (lf 130783) (lf 49839164) (lf 130783) (lf 130783)) (lf 33356411)) (node (node (lf 22726658697) (lf 24442858520) (lf 22726658697) (lf 22726658697)) (node (lf 54368971) (lf 6907425195051016) (lf 54368971) (lf 54368971)) (node (lf 6489413298764681256) (lf 34423760956) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 201987)))) (node (node (node (node (lf 99987) (lf 213279) (lf 99987) (lf 99987)) (node (lf 28604971) (lf 25811255326) (lf 28604971) (lf 28604971)) (node (lf 28105348749) (lf 15961199505416) (lf 28105348749) (lf 28105348749)) (lf 8741766846058664)) (node (node (lf 53302923) (lf 215393) (lf 53302923) (lf 53302923)) (node (lf 15717386773) (lf 65073210) (lf 15717386773) (lf 15717386773)) (node (lf 28105874065) (lf 22855832596) (lf 28105874065) (lf 28105874065)) (lf 34288291503)) (node (node (lf 4938833749578622995) (lf 99864) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 11126791401141300) (lf 14177443814430) (lf 11126791401141300) (lf 11126791401141300)) (node (lf 31765017) (lf 13078997006374) (lf 31765017) (lf 31765017)) (lf 34021419701)) (node (node (lf 18979) (lf 27418204176) (lf 18979) (lf 18979)) (node (lf 30791797381) (lf 43558438) (lf 30791797381) (lf 30791797381)) (node (lf 124611) (lf 67227752) (lf 124611) (lf 124611)) (lf 34560404205))) (node (node (node (lf 51714693) (lf 210231) (lf 51714693) (lf 51714693)) (node (lf 10633247847109646) (lf 28498241576) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 8317833031813260) (lf 11426238319628) (lf 8317833031813260) (lf 8317833031813260)) (lf 15195231821)) (node (node (lf 10615537167) (lf 207213) (lf 10615537167) (lf 10615537167)) (node (lf 5588619149531696150) (lf 32264740936) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 108227) (lf 19879981076) (lf 108227) (lf 108227)) (lf 25303962931280)) (node (node (lf 28501420690) (lf 50366016) (lf 28501420690) (lf 28501420690)) (node (lf 17062196783) (lf 7472305203609652) (lf 17062196783) (lf 17062196783)) (node (lf 113355) (lf 32793749546) (lf 113355) (lf 113355)) (lf 66973427)) (node (node (lf 13838868007) (lf 8457462797598736) (lf 13838868007) (lf 13838868007)) (node (lf 60657287) (lf 61974124) (lf 60657287) (lf 60657287)) (node (lf 64342693) (lf 17617734106162) (lf 64342693) (lf 64342693)) (lf 34560931575))) (node (node (node (lf 43855495) (lf 217409) (lf 43855495) (lf 43855495)) (node (lf 91699) (lf 33868544046) (lf 91699) (lf 91699)) (node (lf 32132404879) (lf 15961736378380) (lf 32132404879) (lf 32132404879)) (lf 34019330765)) (node (node (lf 23529856647) (lf 214393) (lf 23529856647) (lf 23529856647)) (node (lf 7664849433) (lf 34145369166) (lf 7664849433) (lf 7664849433)) (node (lf 8599858840176788) (lf 43020324) (lf 8599858840176788) (lf 8599858840176788)) (lf 30729779)) (node (node (lf 7656974857) (lf 14594742986782) (lf 7656974857) (lf 7656974857)) (node (lf 17480567057582) (lf 16518473629760) (lf 17480567057582) (lf 17480567057582)) (node (lf 24422989) (lf 31722100786) (lf 24422989) (lf 24422989)) (lf 33485089513)) (node (node (lf 15829952974470) (lf 62971928) (lf 15829952974470) (lf 15829952974470)) (node (lf 28104297097) (lf 67216956) (lf 28104297097) (lf 28104297097)) (node (lf 60657319) (lf 16799258171448) (lf 60657319) (lf 60657319)) (lf 34560930497))) (node (node (node (lf 27015844485) (lf 201041) (lf 27015844485) (lf 27015844485)) (node (lf 15718443571) (lf 26891292726) (lf 15718443571) (lf 15718443571)) (node (lf 13040393745) (lf 37255182) (lf 13040393745) (lf 13040393745)) (lf 6597710796861000750)) (node (node (lf 4463113) (lf 213375) (lf 4463113) (lf 4463113)) (node (lf 16524801587) (lf 11566103679006) (lf 16524801587) (lf 16524801587)) (node (lf 114375) (lf 16789594468388) (lf 114375) (lf 114375)) (lf 6705727369736931380)) (node (node (lf 15277104901262) (lf 17345813477460) (lf 15277104901262) (lf 15277104901262)) (node (lf 38467) (lf 16520352677966) (lf 38467) (lf 38467)) (node (lf 12391577405141072) (lf 61921340) (lf 12391577405141072) (lf 12391577405141072)) (lf 66976507)) (node (node (lf 31182900388) (lf 25786610712) (lf 31182900388) (lf 31182900388)) (node (lf 54367883) (lf 11425702497288) (lf 54367883) (lf 54367883)) (node (lf 33481412297) (lf 17623912863812) (lf 33481412297) (lf 33481412297)) (lf 198921)))) (node (node (node (node (lf 5509637) (lf 199973) (lf 5509637) (lf 5509637)) (node (lf 28592653) (lf 28495620126) (lf 28592653) (lf 28592653)) (node (lf 29717011141) (lf 15961199507464) (lf 29717011141) (lf 29717011141)) (lf 6525512327493358634)) (node (node (lf 9434636550935556) (lf 221537) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 32930883221) (lf 27430787136) (lf 32930883221) (lf 32930883221)) (node (lf 32401365705) (lf 17615041877012) (lf 32401365705) (lf 32401365705)) (lf 8460704723606702)) (node (node (lf 47001235) (lf 26220194840) (lf 47001235) (lf 47001235)) (node (lf 8740697631) (lf 11979762719784) (lf 8740697631) (lf 8740697631)) (node (lf 33342990536) (lf 17617730960422) (lf 33342990536) (lf 33342990536)) (lf 8883537143507124)) (node (node (lf 13914661) (lf 32250060816) (lf 13914661) (lf 13914661)) (node (lf 8036632797480068) (lf 55399466) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27576901) (lf 32811575406) (lf 27576901) (lf 27576901)) (lf 9024618900871388))) (node (node (node (lf 3936775) (lf 220471) (lf 3936775) (lf 3936775)) (node (lf 32123999911) (lf 33866971176) (lf 32123999911) (lf 32123999911)) (node (lf 106063) (lf 25538100236) (lf 106063) (lf 106063)) (lf 16806894157)) (node (node (lf 21378702987) (lf 205711) (lf 21378702987) (lf 21378702987)) (node (lf 33201942183) (lf 27702369356) (lf 33201942183) (lf 33201942183)) (node (lf 15727897109) (lf 16787446986772) (lf 15727897109) (lf 15727897109)) (lf 32409246417)) (node (node (lf 14430743) (lf 54101582) (lf 14430743) (lf 14430743)) (node (lf 17062190623) (lf 17479207777334) (lf 17062190623) (lf 17062190623)) (node (lf 114331) (lf 8597241703982122) (lf 114331) (lf 114331)) (lf 64868023)) (node (node (lf 23532490375) (lf 41434136) (lf 23532490375) (lf 23532490375)) (node (lf 14114132551) (lf 62504558) (lf 14114132551) (lf 14114132551)) (node (lf 31252071) (lf 26324531256) (lf 31252071) (lf 31252071)) (lf 34560929471))) (node (node (node (lf 9804456457) (lf 200005) (lf 9804456457) (lf 9804456457)) (node (lf 24609384083) (lf 25817022516) (lf 24609384083) (lf 24609384083)) (node (lf 8389164252632206) (lf 8177086793555980) (lf 8389164252632206) (lf 8389164252632206)) (lf 17349582640332)) (node (node (lf 7258857692533894) (lf 221561) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16257413685) (lf 33878505556) (lf 16257413685) (lf 16257413685)) (node (lf 60999) (lf 27960320036) (lf 60999) (lf 60999)) (lf 65924851)) (node (node (lf 15482395) (lf 17343522076702) (lf 15482395) (lf 15482395)) (node (lf 98881) (lf 7473269960645704) (lf 98881) (lf 98881)) (node (lf 66435797) (lf 49839160) (lf 66435797) (lf 66435797)) (lf 34559349465)) (node (node (lf 14103629349) (lf 11566088993816) (lf 14103629349) (lf 14103629349)) (node (lf 7614145052117128) (lf 19094576136) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16267923017) (lf 34409577532) (lf 16267923017) (lf 16267923017)) (lf 34560402113))) (node (node (node (lf 7048438653193348) (lf 212309) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 7126927893) (lf 47759414) (lf 7126927893) (lf 7126927893)) (node (lf 10891858449) (lf 32786409486) (lf 10891858449) (lf 10891858449)) (lf 34288819947)) (node (node (lf 19499129481) (lf 221567) (lf 19499129481) (lf 19499129481)) (node (lf 5660817894048289818) (lf 11978420542494) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 102039) (lf 34402760740) (lf 102039) (lf 102039)) (lf 33484564149)) (node (node (lf 7824008685366414) (lf 37761040) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 100933) (lf 35694088) (lf 100933) (lf 100933)) (node (lf 52803) (lf 31725246526) (lf 52803) (lf 52803)) (lf 66975467)) (node (node (lf 87595) (lf 17344721098776) (lf 87595) (lf 87595)) (node (lf 14651005509) (lf 11700579357704) (lf 14651005509) (lf 14651005509)) (node (lf 32407669449) (lf 17623922301032) (lf 32407669449) (lf 32407669449)) (lf 199949))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c9cca23258b317c8ceee1a99ec57c7cea246991e747a8ad24798f5d7c6ce6a7c5ce163b25d8f3b98ad21998e5a3d7509376390917c4ce163b15dff2b8875a24d9dfd7c3c5b27c2ce563a85d5b2b886a27565f070518031262c95e26249a31f5881d1c7c9a277c871e32e5f031d1879d7bfcd7246b9efb46c918d26aca3626a5d437508f417bdcf9e7bcce623b25eef01c82697bac54a7b8854d7b9c94a0865ee301c8359441d13a44150e347a90e17b7c0560525ed72b48e527b55edb7b48d6d7a9c6767a95ed73358d6e3d99ed376a91857b1cade7b15ecf41b90a526ac96a26a5df325a9df1759c96a7595ecb1c5886d7b1cfa23458f91464d1964645ec32b08caa3cf5ebf68098d61169a1d7aecbc63a85eb71c789a17accade3e78e623e349ab38489a97abd06e4495c3768583da70d5eab2b08f497a9c36a15c5ea324c9c397a7d1f6416d1964165e9b2b08f4d473ce9e161c5864735e7379c8e9d7a5de921538e0a38c8b317a4c26209780317a3cbc21e75e8b2af8f4d7a1c7de2a6458747491a9160c58228085857a0cee237886163c55e7f3ec86d9792ce7a2b78fa67925e7b2578dde2635e77063821976dca762999db579ccbde46a5e6f3ef86e179ac56a17ec5fa41c9e674749091798cede7685e5f015814d41bd1ea41b5e5b3489e51795ddaa469510b1d191ea44289c9794ce6e39d8b3142dd0ba42d5e4f47d90e746590e5792ceee3e35e4738b8abe3d15c17395859e7055e432899e3f2f08ea1770cad219f9dc178eca1a2438aed78dc19a70f5e333bc8f4578bc93a2305e2b39a8ec9789cb5a0d55d6b2b8868675a80920be5d6b2b8868676e9d6a0b1803126acabe26a5e230679c3d41dd1b241d502746c9025787ce663978b31786d1d24738f19785cade1a58f8e2a582f1784cefe3be8b31783c0260555e0b25c8efa3725e072d38c2971fc96a71f5e031169af177fc19a22e5dfb25a8aba26a5df725a89a977cc7122685def24b87de21a5deb2d38cb5779c96a268513744e9135750cac23108d767505de308d84c9777cade1a98d163e55d872fe9d85776cd2234b8b31775cdfe3878b31774cee21838f15773cfae772c6961b65b5f12c9b5d771ccfe3418b31770ccd63d85dbf166856976ecae21a19db70a582f176cc2ca05f82ed41fd0ba41f5daf4499dab47a91e5769cac232a8f49768cad2396867a3d75d9f1979b6d766d1d247351034408f1646c91d514cc4b214c5d972b48ede75e8f5e764d1ce763d1d247b5d8b2e38f89710dc424735d873988ade2f88b323bf8cfe3e25d8325a8e1a7128b31383cdf63838b3140dd13a40d5d7f44d913a46e5d7b3b78f1575dce6275cce2275bca363b25d6b0b282f1759caba1c489a5758c11611f8d45411c0ce41191c23fb4bab2eb8baa2815d5f3168d39756ce7a3e3519f2eb919d755c09a0e95d53019815540ad13a40a5d4f0199c0e0525d4b2d38c25751cb523095d432d38cb9056c12a2a64153054800e0565d3f28e8a0574ecb6a38e46ab0ba86a974dcb8e34e453f08d853e71a5d3339a9d2f28e8c1e3b35d2b2a69c0e20d8155431d1224315d270559d2320e88622a65d1f1d787c9746d4224e29d170c294d1744c236743c0660995d0b2e48b31741c76200c5d032c68b260eb801e1365cff00680260eb8b1e1365cfb3538cb173dca32281519f02c83a93f9cdba1334ed73f9919d3b1cec62768ed573ccc4232d5c272e980a67094fff4718ffd73bcb261355ceb2b08f45739cc5a1035ce33ee86d5737c47a0298412736cb1a0eb4fdb3f68005735cb6632d5cd30458415733c1167205ccb3178a991cfc6f2217873d417c85620c8a993d4d1c24174f433d08a723d440ab02a8a05731c6f21cf5cc302c8a0572fcb8e30a5cbb313835a72dc00e1055cb301a835172bc0a60e95cab4709045453cb063f9914d729c06a0d85ca301c9c9f2db836122cc6f602a88b22e88771726cc463128a99725c29a1645c9341791c24205c8f1bc807a2dc8735722cf823f45c871bc807a2dc8739720cc4e1055c7f28d89ad21ec01a104486f21e8a6e21b5c7b1f98871401d122401500340090c346890c171dc07a2dc835971cc06a0525c6f318812e1055c6b36e84d5719cb6e36e914b1358fe30048361331cfe24528b0532fccbe2c38cc50cdc336022844e0dc5c632e38c21072cb5630841c7071801a0725c0b7029c01717c0822de8371702dc063549c09716c122715cc4e10650ab46b91b242a5c5346d90d346590d130dcd9630ccc362c28c3170ecada70e5c4f70a82fe1f3c2ca00c47c31f389d61f05c4b3158c522a650ff44a8bdf47490fd2f6cbde2bc8bd9711c2ca04c5c43474912943ac7ee2314feb3fa90e970fcada1d687de24988b970ec75a2305c375fa980a0f19819351cc5a1064d433518b1a3505c3304a841570bd0be47190ed70ac28a0b182fd709c4920eb5c232d48c21707cc9e32b8b31706c60a5495c1712c8569704ca2e16d8e9d703c1120468a99) (ReplayFast.packedGroup 6 0x7a0611f3e38f9239b9f52771a11b38a8f41845cd163e561137648f5d843cd163e451e7479912509dcac232a886509bc276004826d842e05622661073778e9d840ca3a30487b97dfce623e39f7e3e560ff00380f983ec6821b560f73358f6583cc12200c5cdf0489cdd83bcb4e3d060eb06d88c5839cc4e735503340c8899838cee619b8f5d837c11610460db1be8a99835c0ba1f06043378a041834cb6e38d60cf34488b5832c69234c8f95803c66e80360c70de83ed830cbf63038b3182fcb5e3108b3182ec37a0fd5ef33eb9ef182dcc1e3b460b31a29e123e3595b6c4898265660af2d8873582ac77228160a73f791b9828ce5a27291f1478cb1e38e509742591e1827cdb638e609b0438149825c59e3a760931d688b5823ca5a2075f533289f51822ce5e37260872a488717c4cc167c4608301b8b6a1ce607f1d191e981ecc163b45f9f2a88a0e23d87027e76077064803181ccc163b141af1ce8b6221c41a306881ae00c606f2f39f0d421d01e421606b3ea8e623b460673e78eee818ce623e2605f3969f89302cc0a2cc605b2dc9cc5815d0e644c60533108cb9813c09a0fb604b1bf8dce77960471a882f1810c5c63a7603f79c898d80ec06e1cd60372b4827e3968fde47e8f59793c8927938f5980cc10e053602f28082f180ac9327f260272ac825237a898d808c29639e86a2162601f2a38875806c38a39f8bb1805ce7a1a88f99802ce5280250334399031804df362a6600f3358f61802ccd23d6600727e8ed1800c062015886d7ffc0660525ffb1f88b317fdc69a78b5ff370787e22195fef39c84c23725feb2968f597ecce523b789ca3f791f247591ba7ec5fe73b79fe33948f59768dda27959c117f7c0260995fdb2c78e35091c28e0915fd700680f97f4cee67f3ce523d748af71288ae1fc5f0b16d9f097f2c75a22e5fc71f98869225c7462255fc343591597efcb5e32d5fbb03c8c1a087821a1f0806e7edc10e05550db0a690d97eccf5a3a58f0e3328bb631a8d9d43fd0fe2615faf0bd8a022a58f997eac2a660c5fa72269e4e3d85fa31a99eb17e7c98a2f7912a2bb5f9b2248d623facfea4665f971d19e8d7e4c28a00c5f8f3949f8b3b78f5d471ca3a30791c61f1424712f8245392c7de22d4e3f3928b1238f5f870a282457e0cba60eb5f5705788957a9c69a7a950cb17b90c97d3ce7a3e35f3f2d587357a9c37a12a5e2f0de8591725c3867255dc30458155761cc7e3585d83316841575ac07a2dc8361717ceee3e25c4f7d58f8947ac7d622451d330787ca471c9fa3b351c37799df6098873546cc7de22e51af33586763d951a30de8581465c82a2a6518330787c145fcede770517339a8ecd45ac75a1ee405b0168062269409f0278a05459c726779516301c89ad436c28e00c4813204889243890d9454cdfa760471f25a871d451caaa7cf51430a59d6944ecae271351233969ea5447cfaa76150bb14a9f4d3dacada78b47070f29c5d12ec33a12e43730cc83711b9c6e61c1470b1b987091c3c6e61c348972b38895263c95e263498725789852bbcaca2bb4f5f2b48f5d0b8cad60b84f632b48f613d6cad23d648a32b48f69227cace228489b2b3889d224cace22443432b388990cbc32e0d0509742e90953f7d13a3f740074688005435d1c643547db47187d93f6d1c63f650bf47190bd426d1c6426501f471901d40fd1c640f511b47191692e2d1962e249cb46c89c908bd1b208b511746c91ad419d1b24194c3f4748c3d406d1d240650df47490dd432d1ea432508f47a908d415d1ea41550a34289181444d0a245850f742890f51d5d1221d5501344890113fed1223fe508b45f9089408d17e4084b074708b05443d1c245c4c3f4598c3d2e2d1522e24b074508b05435d1462c14a634478a61432d116298501b4468a61272d10e2724fdf44489c91f6d0d61f64757432875508bd01a08b40073f780050ddc3320dd5e3b2b29e3977cca322ae9df13d9cad23d95c133959c117adcabe7ad5d8b2b79d897b1ceee7b15c6714e9c6543acada43a47331bc87311cec6f21ce4dcb25c8dc9091c97609149b325a89b1269c96a26949af25a89ad1fcc6fa1fc47371bc873522ecada22e47731bd877122fcada22f48b72b688b5230cada23048c72b688c53e6cade3e64f8b2b78f893e4cade3e442fb2b882f90bbcae20bb42f32b882f13e3cade3e34f972b78f957acceee7ac5e4b1a29e49782ce6e7825c2b2b89c297dfcefe3be8d067619dd63b15f7b0a5869a0bfcae20bf5bf72408c7e6fd5f771d689361f25f731f588117dbcc123b042f72b882f57dade563a75f6701580f57d8c9421ef5f5f2c78c257d6c27e15c5eb725a8e267ad5d8b39d9d897d5ce263809dc57d4cc967945f4f147852e6795db32b89db17d2c9825e05efb2ed8ed1433cd6e7be90cd7d1c17e06280317cfca1e7cf5f4316c8e563a75f3f4738f1542ad0aa1b35f3b2438d6d7cdcef63bc8b317ccc92e2195f2f29d8a963d35f2b46c90cd)) (q (ReplayFast.packedGroup 6 0x8181498eac4162ca80318e9c06a8a463a32c383598e0e3820cb639f04584098e6cb5a8e5c06a0d663932e683a18e3d70e5ca84365d5638b2b78fca3058fcd8e1cb5a0f991570178359443d10e45563833fe90418dfcb1a32e637b0c495498ddcd9608663732e6a35d8dbd4fa5488666570636b48ba367494830a4a363632e983a98d7cd8a752635b1a086d18d2e34a552830a4e563572c8839a00c63532e683a957bd5ee5d5634f0268092128634b2b8942d8c8e322588567319c96718d1c09a0ea63430c293ad8cfd44e0c295cd8cecba60e849f727c89f6164568b19f96898cdd3860c2941d8cccb9a0e9632f29989d214d853a77d50cb18c86d117ac5ea432632b51083264c3430f0c383164ce5607196864e19096058c9c67a19996158c8c6625a2631f2e983a50ddc0820dd631b2dd8bd55d3c0a612381cd506c08a118941957bc6ca5d3541b2e183714efc10e06f535f0228b7a0dc534f44490514c0d30257b93be0c7934d4c0d35e0c283124c0535f4f383024d749c751c941a0c29381159cba672b450f143851667e456315989c615863170f598098c4ca3a040630f152899e151630b048847a104500301286e6400813d8c1dc8e1cd80620fe60331eb9c8d705c68e7055f173ee9f155b6ccea3d853f70c283164fd56c701581fe80c56bb5b196ba23796d966ac51613a99a95acc9025ac56b723588e25ad56b323a890e5ac56c723488f65b163033108cb18bfca362af8e127794d0b342876622d62fb2ae87de24a8ca61c988658bdc1a671160132b0a0118bcc7b22d580621ce62ef2d38b5e3b062eb28688de2bb62e708c811e00c62e3286a2df2aa8aed803cee680362db0a586860be62d723a8cd28b48f5a26e89be2bba05622462d347d91fa439913622489b62bb627b286890e479622761e99b210f9aed689cc4e67acb6632e59a301a81555fcd5ca5f8e27a51252c3394a22548dd23667a99a20f097e148dd2360ed83ce5fc523760b83ba689520f48392c20c792358b3d19244c5cc72af8ac273162832d88b6a3d057eb8a083d60ef97e98a0e2825f462cb674843662662c76baa2c3670841e69860df316a0dd8afdaea622843667062bb2b08cae3d262b7155a2b308d84d98abc00e00982698aac00a00782698a9ca1e240a1318a8c3be66c629f00a8016055629b0d28e2a152589f6a09b7a10a989d66dda5666d841e6b76297017a2932d983598a3cb6e0d5628b3169cd18a1dc322a65d7f75f8ea18a0c3ca666627f536952e12c950589ec30a4ec6277703a1fe05262733e986dd89bc02e794626b2d98355899c06609c53eb2e48e814f9cf564fa93e5894c9fe0a2829289488b9898caa62bb625f1a59f45896caa62408aed895caa623d8aed894c1a600c624f3739df17f0dfc22f5624b01c89b1891c07201e89a5713c71285b456f3d29c4e3d1433b0cc833a15b6243294889188fca5a224623b2d78e3901ddde601d9df588dddf6779823601dc07609962332528c1a1f2622f2529c8d88acede889ce9e7958f59888cd163e58f922768e7629c89a677d8b6a784621f2ea83ad886dc2a88582fe44e8a921da88b9885c9fe0a488ba884c7ee00c620f2a482fd759ca32759620b28c87c9881cb1a30862033ec9dc987fc06601b89a57d1e1b27d161fb5fe82a664b5c4f3bb9f5271361f71009a5187cc37e1265f477d187cf86c82fa0bd82921f361ef7948f9587ac1820638031879c0ea0378031878c06a85061df3b88f15876c10e07061d7217821d796cf8e7968f91874c0f208661cf23a91e5872cee647961c72a38865870c9de27f87c586fc76a06488b986ec30a50861b70c492fd85bc0f285b612f763907e84b61b30b1828a0bc5f870b19f8517ec2be1858ee217e61af2f5a1ab0338ffa4575fbb2529fb9869c2c62a661a323487d60d05f930a49f91705c1960bd45fb12c866217e9c15867ce56394950d866c68e06582f9865c9da2779e15829e0a63a8602f29d8a721a5a02e864c6963e3510b2b39109863cd16366618b3b88c7e3c65c170a19c15861cb2632e503305b90320b85c171989c15860caaa4735a9b19784026a6617f1028416122a17b3bf8f9985dc48a10261733238f1941ad06a14c616f306894a1f051cf37891cd85ae16a85b9a5210d987185bc41e108987985ad9b2619842a669616710784266bb61636bd989610a9a6d857cbc27b547b728787b5856c19e08653e739693e5855de563a861533d99daf76b8aed1edca1228b94011e8c7b61e88a05853cb962e48a0558cd63222e56f32a8898d501d40628896f158cc49622d537b502937a58c60ef2d4a0ed852c3120c29305851c41e69c60d783582b5479d1e62bb61432d983614dec3024de560306682ed4f6d36258083024f6613f2b88ade1ae613b3789f6b3b79f6a3d7613744d8aed84cce9e75fdd7e2bb53eb3948e564fa5107003841141fd07e47f506b441906984bc6667054533185853184adc12849de56763612376a9d8d473d1ce) (ReplayFast.packedGroup 6 0x287a131961cd1695e4feb35b8fea2265d3b2699d3a77d53d746491d922cc8b22814ea72f08a264458ea626f9e4116fc5aa16f85d24f545c3170a58559cc67a59c566318186cd596d6623448d1659656635bb8d32598658f2ad9dd1962ce2a3818b317a7de9e11b5bab1c09ba9762dd8a30865872f18e99960cbc22595d071bd9d0595fc67e7b5604b3ff8ff13a9d1167ca8ea6812879195ece7a1a78f9995dce7a1a7a11595cc37a0fa656f3068d9d440c252440656b2d38c2185ccab685c50470cc8082411641f1558b5e90763273778f15063c18e0dfa32673384a1959ce2a3819dd9958c76e2ec655f03c87c9478cb0a478655b6e3852267b65570eb87662e988c5954cba60fd654f2ea83a9952e14e30863ef2c886f62ca86fa8fb603f284a03d951c8c636188b98a0c4760fb605b01ea059298c9ca29847338a08731950cb0e2c68c2594fcc8635c653b03c83f594dc07285062b78ad854994ccb0e2c48f01855ce527f38bc6855652f0e783a202b8ba9861cc8604e988d5a6ca2e09e82b504bc12e10656872c4a185208dc6e2a6481b2068a46208567759d8672198968559dd69a19e96757ead7ce7ea652b27689de16365271b886d21a28fc57cfc7aa7cf5e7b2849e79948cf0a6ff651f36d8f01946cb0e2c98e39664d7ce8e182aa66464073b7a4057d3c68a7d365172c38b2638d57cf0aa82b25f3458316085920a384d5944ce7a3e564079019f8d943c9d22a6650b2b79c6e0458a9a3bf8415941c37a126650336ea4a193fcb5e2d889b17eadfaa65c64fb1a286d193dc7d62348cea8b48f651d8c7621f264f3313840d93bc8d289864eb3ec86e181dc1160535667061a075592d66619c867e59256675a6866a599613b394a139939c93a22f64e32d78e35937c5b6395911641d9c1215a8dce12b854d936c76a23164d73bb8f49934cd1a933c19e22f5cf72b6875a73d64cb04884a906cc1b200c60d71bf898283564c71009a71813e04e0fe59ff18499fd4d4c31e4d459ff0cf99fd926e49a47264c31d78bb192fc66e47961733b8a171813e04e03e64bb19c9fd192dc68a79f6173186a171916c93291664b31a5819a0bd64af1a58fc592acede47964a71d6a301825ce5682550ff23d870243f8aed928cb6e38e649f22f88c61d68959926ddaa7e3649723d91e5924cde6263608f1a4a27159fc612584c40217f471f3d38a321c750af2db8f4d192c63a33686ce35b919242b463f192863e59f560758196125875eff7bf8ea1435ca4a8234c773788c7e3c44c6f31d8c6e435648f1618f0d922cbea3009e11921d9c68599a65920c4162c3836191fc6f625b8a0591ee472234956191dcade25a8abe3bb9c0d91cc8ce23d959d8cac30e8ca585b6258982616646f2c38b1a30b646b6b899ba10e9b098ecc7628ec4f3f89a83562db8f3d919dae26bd89826525abf6b686ca6be46c31b086ca1b19add1b0dabe1b09ab9918dbb665e89826ea561318f9611917d28200c40db4988031035c0d600080d93a6ce9a26e8ea5916cd1a824645776aa42d914c5561518dba13652a74a980314afd2be00c5fcb06789367f2644f3948ee63349e4d912c60a1b36447190863654364430a5869a0be643f0678d32230643b252a1d190dca920bb561318d864258464330c683224ce632706380de082622b394a229862cab6862617f048a17d78fca1a78f49f71a089f58c5c64e8c956bb5ac96b95adc8ea5ad5f130f4a31546bce5a46b5f0b0a282ed143c51e14354071ed9405259ca2e7c247db3ed9f1108bc96608b46ef1bb87d91d5c6ea1d54a5f2a88a5d8bdc7ee8bd59a304599a1811c2968116027285a025370cdc22c98b1e34f8dc63e65ca31509ca17adca327ad642f3b986427f3642b334a23e3d8621323088be1daa211909de3a24391324648d71908ce7639b9e127718f9173dc96a73d5e733779e7226148af237874622441272a6812622b48131f58811907c5561518dba38d641b183a189905c8c625364133eea40f3858f41902cfc21b8510337a910184de1364775103440898d901d1ee7668f0d900d0ca7e363ff1a084a98fecfae8fdc6921b763f3394a1c98fbcd3a23162a72a9a2a58fad28e0c2922d8f9cc160fd63e3005802a052815609dc9461bc86fa09d63db24ea3d98f7c6f21be8ac232a88758f6c6fa1bda0cd840c6f21bda1018f5ca3626960b728ea0b58c0c1861fb88b95facfaa81852378c08cb23118f89297ca0e2bb45f75fa923517cc5f629785f1302cbf23024f1f2e38c522cc4f133c48a4a3c763d33208d6985dc12285d49f70de89f5849ca2e8499f095c4d7425df845a5c463cf8e3a3c2733972b5d5972a10797418f2c01a05263c72d48eb630b63c35d5972a10e97751cfc06e2d8873d340cd0e3408b318d2c84272355ef57ba3498efcada2b8a3bb002800e073416705996598edcfc25fc61b70c2a1b5500c40a103800e8e853f70459c554f1d3c64fd94011c1c20636743330cc87058ecc37e02d63af))) (q (q (ReplayFast.packedGroup 6 0x846cca28465c931779c9212e67734389daa47a89be3d6676f39a85899dac5b679050331d190311b5c68e1b5509319ba74a424a0e19d9d1ee9d8de669d2675f9c59e399d6c68e1b4675728688f685c9c43710a2619d4c6861b4674f1a586d19d2cee218696119d1ccea1f5a2d25b66743756a7332a5a045992c0b20e96183395a181226c89a44964ff7949c5d8decca62cc632b2d38ec56d8c66e99259fb3988f95677e4fe26c9df62178a3280e596711e8b9a72b595f2d58739646c7fe1e186e5467cd56221891d14acb9a148d19e0ea80ae28144f71eca7310c3c4f60c3a37a4c944f78ca942d03fc01a00380fd13cc4f6148995e14984f265944f764684f667e850667644f713d852a677591b646992213e9925657c522657850265f452314b852213f9b6103dc01a00380f512ecdae12e673f00383590ddc55e0dd673b0a5a6ee9cdca960bf67332d58c2d89cc69689c672f76aa00d9abce5a0a182be1848ee612c9e690b7ddaa4388cd222682de9ab61db024a1d96d6c2c60bb597b06da44165ad96a14584fe6d6596b65e84e665a672b610878a6f2672728e89591fac7ea23167230078026070671f08c82cd9c6caa22a9958197fcd361295d7f2879d7d3d4cde297f4afb0fe83ee026c09a0eb437772a8f520dd8afa12e671744a9d9a843671304884099c3db2e3a39b4562fce8e62f670b0af828619882e19bfceee3e89d59932c07e00e81d6033503f2cd8b7a1e38d5e2f5470b2cf83321b990be412432f2d2903e42f870a0cb6227889a6fd6e3c40e932841567bcc5e10544e313899de6d8850a6d544e313899fa1399b8d138c4e213c99ed226d0e276a88991b6c6861b6670722d88be1da81b99c0c09a0f78101889e7026238436889670310e843e61e66ff6719866110a2259becbaa82a66f7317840d45ac92645a66f308c82659bbce7a3e6489b226834226f9fe99bac9fe0bb6663346a66d1c2c2521c25cef73b841596ac78a1b956af15d9c255a9c1d24d996a624596ad647d96e65d85266476183287a1814dbd36e15363b3784a5a9301cc062fb9e11843caaa97751673868a364595607039a3b118fc63e5815f0b1a4a10d5bcca0e5bc5d03283a661318c2c67c2412f318812d73fc57611d9cfe74084197eccad27ec627725aa275885c28a8855f7f3ea9f7d82cce7a82c641b2ada41997ae5ea21a66e70de85819b8cda62108d999b7c7e23195e2b28d9e299b6c53a36e8e4578acfba3849e29801c9d680166d73658d8a21b66d32fb875e1ee66cf34597e99b2ccca99b66c72db8e459b0cc4e32d66bf2d78e4596fdc9e96f83619aec6fa1bc88759adcede3c666b330583f97b2c9427b266af3d989be90a66ab3b78f619a9c76622e512316b9121936c7de93666a330283f95bdcaaa2a896f5843cfb2843669f3208f199a6ca3677e669730487c19a4c02200a86f606e88b99a3cfc21b56493287a4919a2c9fe164643f24da43d929c9369295e832aa9e819a1c7e604c66839848e062cc8e2a98460db25ba0d999fc42a69c60d31c99e115aacaaa3c6536f83485454d9d36e4d9891a5aa667b2f08d614dbc912243936d75ecaaa75e667732a893e21966733448fd599bc19e99ac92e999c7de22f64932a8a4914f7c5d24f766632a88985997c97625c84d9966c7de96688c5977cee2320a5dd7a1cada7a141b3214883a22d41ab06a81b1996cbd61b9a65742f9159994c7de249a091993ce7a1a28f95833c7de24aa0cd2f9cbe61f064272f0a42517fc5fe47b64f72a9a4f5992cee67c75f0f2f19f0d991ccd25505da73bb8fa2769664370381557fccac225080f277c871238087c22fd9ff2830663f1bf9f71908e4223e3663b1ca89b198dc7de86f45ff79985fd98cc0422d1832d98bc23698ac07209c662702e83f5988c38602d661f16a85d24e3661b42890517cecbc27ce5f1f3949f1d985c0720d466137fba60f7078f4d18fc65a18f660b8b38d6d981cc1a3f4660318794d190fc75a90f5e8b38b9e897b0cfa23bb9ec1714c19e3468f691e4c792420dc5279045db42085d997fc5c246a9d9a31d47971d188ce1e565fb02983a95bad6ea0c1939597dcb622d79de5825cde282565f33368fe997bc06609a65eb2d88cb55bac30a5ba60a728b85b6395a0a55bac30655251b324b91b1595c66a59556cb2c68cb55afd6be24388de5ba56bf5b288ea5af65e30af8ee297865e73139c31978c66a100861a32085fe4258f1996cc62a96c65df1868f19440cab244065db250871221a65d703a8209974ce0a7fb65cf0248031841ca1284165cb183952581bca2681b65c72f0939906bc1ae21a63a301a81168e88411774cdde77465c3251886d96fc72626c65bb3828dc996dc7de24b887196ccc823c465af03c821d81fc8ce81f65ab776a579969c37a39e869e1645d971b29d9579ecab279e65a30c595cd967c8e235b659b2788a99741c71228c9d0603887bd965ca262f08746257a0a50c1c3060c593a9964c10e0876133) (ReplayFast.packedGroup 6 0x4a946d71b591228fa84721998e5a2888ee649fa8aa87392923f09252a1d86dd448e3ea11c8f562ca802a2c892164ac92caa1d81961b784163f0a5fd1b5c4723d58b2a2c8920248e912234d990a3f086d5448d23a2ca802a8fa9232a1d8196a1e44733d5927e2ca8b221118cea3529122492990a2b898de05784720a5a89291f8a3a4919242228c8de226447333a866e2cb802e136923e39688a247d905a1008b2a00a844610684726879a79637cb2a00a84461068b2e00b8b22008a2da136923e0eb98de6619a7a6829a1f1579a85661c44e687590b8fa9231448cf562c88b2a1118d4a49f91228d959070c29251448ccea19b9906448827e49859072b8801600b82961a1a47e6e7826a0aa9985448d26239688a247c9076448928e39688a247e913619b8ee61bc86f6288a8aa8ba91e649592762328a3a30787b9637d906642855e63768c31ae86d1675c4e2a3099d614068c3138851214068bf3eb99f9a2ec8de47968ab4a38aaaa2a63e34498a5d8f7e3e28f768b7190a8ada27e89e48b68b30c99335a2acaa2a2a60a309fa0a276368af3b98cd23d868ab1bc801600b802a008a45e8bf9299a29c6a27ac5ddf3988faa77768a312c86366d3689f0c8928d91fca3639aa47da26c26626c689712c9b55a24ce6a2b8829691f688f2a18a7a2814cfb2998a6a8534cf705180ee0874af733d8af633e688b2af9de5456cc3a45666db2dba6d9a21ccca92768830c79335a1fd492525870252768771d5868e52893860c79315a0fd8760ed9865855cc16366579b0ad824a93747571d5868e52847571a393861d5868e52086961a394b21a3a87618ca83e52247571a39386a2086961a3a87ea1da15618c94b216d827e2aa8a1e3958e862b29f8e3b791f27c791e6445902641da4de3a785720928dda2de82b61e383ca0cc808241390524448bd635388ea3f187565e689c9a20c68e85594ada1fe1561a394ae1a393861a5868e1b894b22888aaaa1d868e18c8e5a3b7a05e47991fa44d94aa3f094a689ea25a23a94925259e3652661579e4868e79ba15652a868e1a594b2287a876395868e18c938652294a609f85b63b99d8e7c791f22ed8bc241d9492a1b8571855de6e9e4a8761a3869618c94aa5158a1e16c948a52c94a63b9a155a1dc6861a394855f2e87665b82b25f268770aa82a660a45232b88196705a19aa1d8a8a0b289de28085222c68ba6a1ec41612968770659c1612684aa0b29d81a1ccac27a1686f0d9a539a1ac8ca8746867334a771a18c666a0f685f3058da9a0fce5aa0f9d8da16c67693d68570bb8a9277f685347d90e681f684f2f09f1d88fc7462388cd288f9fe1a12c3b66b267d7381a7d581ece6a81e68472a48865a10c00e0d8683f41f9dbf09f84b276f683b0bc82ee06586ad783c06678382697fdc29639a9ff5944c6a294462478919c9d9bedcc29be683725da1a5a0cce6a281682f1fb88bd319ca723194be33998be23b460bf3998e5e36aa0be369682b09f912173acef273a968596ac04696a682733f8c6582cc68a9448d0682c6027008802e0a7a47d41acdea094a0261669069a08c5ae683681f28d8ed1a06ce6228e8c063b457ef95697eda05c94221c681368498ee1139a519c2cade8cea52e2a1a06140dd0369c2680f0e8a33a39d9c5da02c2fa0bd8a022a5a191836c02a00b82ce836680724ca091a00cb1e30b6493094a4919ffe26a8a38f416d7c6366d7456f2af8eee15b67072d38d7632d41c70ba811e9c181c59fec8467cf5d2b01b9d29457cb5680e43372de8bd64d38335456cd562e1888605d8cf242890150ddc2260dd4ffb2aea2490cbd15a457832e3fe80d19ebcb7a9eb66572c98e452f6e6562f667f72c98cc19fcc1a244e67ef71d89ad584c60a5845fa71d19fa5892c07a89267eb8118a9680567e7065a4419f8df922815fa733a9fa59f7cee63d8489b2268a5d7dacdde3949f699f6d74a5d1855e5cc67d73bc9fed9f4e2ea33a91264389daa7fadfea22b67cf0659f4687f805a0825ef328d8e227bc67cb388a6999edcc1e9ed67c73989d2d9f0ca960bb5df77a49df59efcabe2a6659b2b0a5999d1c65693d4497994849670f65db2a988d29d15d079ee8a9229d8942759a5da08ca6f20509d067a467bb2a48a76250871a0518869228c66e33a8ee622867b728e87c99ecc53677865ab2cfa5a91e9c7a630a67af0dc934e2f467ab3948f659e9caba1c488659e8c6a606d8f9a2a38a9623189fe0bf5c9313b9c9195dcfb295d679f068848286c679b029847a0e7603f37985c680f628771b8c4e8a1679712c859a1339b499e4cfba1b865f305aa5f14adc3064ad678f07881da5ec56cb2c296c99e2e5167ef67875ef81ee61467832148cbd74fcc2a3098e6a74f616766ca166694677f066a2d9948c2ca0bb5c039489c019dec01213667771a184d96f7dbde3a39bd9956c3ce0f0999d647c85205450bb64790ba95659d714999d5676c4fa138450314084ee14699d9140d9e61409b49)) (q (ReplayFast.packedGroup 6 0x63e9b1a6cc888662381de1bf88029b580368e199c68479c6e22f82164dd40376239b1a20098fa6cc8886077821260793761e19c3a4dc40033658002001d8861109ae5000cd8a3658dea000985210c843e63898d211d9c6e8e198d608497be07c800663ca6d642e83c263a40072d68035000cd823628d963538002624843210f9a6a6729c6e2d6a38660880066c3803771d807a30699261ce400707781062018b421e19001000c446430800261a847661c84266198b5a8e183e271d835a5ec988200d81e643c40032218c3a1118bb618c843210f880604181de000900e4029016456911a1bb90f642891ee47c89222478aea33c8af67ca8aca2bc8afe2c08b822df8c922aa8ede02389ca406808608a8006012803a1e6408f5cb84765ce40030778106201888605d817a000807e023808645b900645e9175401c80630e8cf22bd8af22df90062ba90ee45ecffe04f50072b58fde47e900545bd7228e196fd401c8067e28c9245b900604f4aeb2ba8921456cc3a402901644690a233c8af62bc8b7e7e28c91430c88630e8b864d68cf245e90c264681de456591b0eca83e2d6a38671d835a5ec988200d9919649dc8e2ae887143cc7fe43c535b2e1941a9868cf1467d41a413901205d50bb1e188024d68c1a4dc4deb120850f1438dea61c842e61e4deb1108432694450f6239a6610a9aed071c8b6071850d22acb0a2c38d39146c50e22d41bb008802a06e450f2b689e222a8a99142d0ba142850e648851a65f45035788dea56e44e34678502138519f67699d5142d0ba143850a1449925456c08a45650f3646878643090f2467515b1188106456647f3f48fce3ad8f4d742ce72742644f08d826990cd54a7f9e4324ea83264bf585b616988176bcaaa2879dae7f9470b0118709198c6629ab5e732ac9e7133dc94233d61833bfa825646cb4264650ff167a1812d2caa643f40532d280518fbcc429c163df017a7018f6c486351620b1bea2098f5e3ee03651672ae91658ebe3da036630b11e9cae2c6a309834c6f283463672b0a6818b5cac298462d309fa4dd835ca16835471f2af871d79cca1279c62332aea5bd242c90a94f604328ba04188acac299d620b9a480d9873c0f288c5e770379e7559cc65a59c4053014870d730e13e0eb80ae7304e472c28b1e3998bf2a078e45865c056826611f10f842269960af01581168eb60a71aba8761ae456701b873e217a20a82b449312485654d8d3460c795cd4cfd5c64eb831e4cf53074d8a0a64c160db534938a829c31e4c6595b6569b4570dc1969c45a173559501683da1670d9a0e685da1660283ca6b25a170f183c260643bf68583be66b83c66705a176669a0e0f49a150efc3bea12602f2c3a6557fac00e00a81221f35cb70d583522c39cb57d7e71210282ca0bd5f03396a27975dd3124e0831e51c5b6361a989211898516a1da1a6cc846263e5a7b06584a9687d6ea50b937e0c89441682cb127d759873e8a11d642cd329e858df377a229584dde615089a54bdc53614e89b126fccea1958f6526ec8d22a989ba26f8aee81591e94b9c3d25f452a302e8bb67c04f5b2a987d68b4a7723d6912626e8aed49fcd7e35e9b21495caa61f58ede8b5523f396923d036c0da499523f3349fe948ecbca7c044732aea3d5036c472036929548cc8ea48e40db4a3927e1b580da4a492324a688ea48f523323a8a1e4a891262bb8a5e2a78a464a092324a7a44e1d1925649d52a376a92a24a792cf89ca36948ccade48c52a33b9a009036c0da4a3523389c9231495ca322af86f2005802e26992a277940db0368aa62aa927a8f79299036d22e1b5927e036831e481427739492e5036d22e005802e00a802209d8e4e3958e52036929e1a28fb23e38a96811990509dd22e1bc92f649da16e49585d609d925a8da894a28786f2005802e1bd802a00892ce9f9a19a58480da277929e19987ba2ed9f1d09dd22e1bc92f649da16e49585d62528a1e1bda36a584929e4b99b6219b88d22ed927a1ee827628c929a7da9281584c94a1bc86fa1bd8fb21a5a02e865a80a1ef87ba07f8bb621a9d7e23492794bdd2f64a78fb20c29dca49452f72378746287801600b802a0088ee60c292f6479925249686669f980d94bdce523b992e633a8a4679352e72878ee692f52cf3b98ee24a7a2724a652cb4b98dde4bd52c70da9a01483c5f6483521f0c9921d4aec29696952b323aa7168b852a709fa0a54a8ce2e099524f0c8924d482c3160c99209492c63a58452471a9819612952430c592b948fca1e2aa923b9c58aed48cceee83652171a8a739480c6a20a582f9448c6a275682969cd50ff28390fd11cd28e48b831e11c929e1b5922e4a39dce64147573eb801600b875675d82651d5ce623eb8ade1bc8a362698a723e3a1921a2a0251b5e89e49c4473a2792721b591228fa847249f8756481801600b802a00892520368ae29f982968b692ce91f815e23a8cd222692c51d5c01600b802a00892069a387564a88682) (ReplayFast.packedGroup 6 0x188c38a16446170039fdd0b8c6f6036a3ae06e8d12231405b01682e24e445330c493210b8cefa18584ce44385320b8805a4ea938e12c90fe4ec8fae6ad46170b8805a1a2861679f93ad185c05a4ea82e21a285324438a8e4568aaaa2f93b22879e8247791362bb9e3a23288ea4e6a0924e84583766a17114cc05a4e242e301686224e5405b0b8910e188805a54486163be8a96687a0469e594e9016c2e23be805a5498582133853117ec59a37a453353f859a12c9aa5016c05a3eb85320c29dca50a453314c8583016868a3eb86dd14cc5820b8910e0168532773805914cc53241a830a50945333eb8e623be85321d58a360c294464478ed1160c05a0b88fae160910e3b6861628891020c2872628d87562aa85fa3738f16477913678e8aee89688ea2da943250e9436301871245a4b6b3eb8e622b7869645b99f91c9cefa2a5949e50fa0461a584ce53e84b276745fb3eb8e6275b45c30c79321160e3fa01645330c2943d0b8c05a18894be3eba3f6534a1ba2b7805a18894be3eb8e6249782e21a599fa45b826e3be8efe3bb8a96811948249794ba13394b616b865e516998a6db8c0a0ab855e3b1984668f8e4602642e3016862252f8fae74594221a59ba6745942252e82e2520865e9cc94b50b8dd16508862252f8a96705a0d9016c05a534805a4438efa0b895ca5498de217185329cc84cea2594fd14cc53201682e257295264438a963b6858281194fd160c6161718a2e09f84b2395865e4738a4e79a45333be8eee38e8b5e2d4910e01685320b895ca28b8de2528a73253f8582571872682545833eca18d0b8c532016910e3be8eee572944254985c609e85fa18594fe1608e3a9288b522d782e257185c219a94a283194722f185c63788e9a1c9d1aa766a5b1178c3024ce45c31a290c26e59b9a3549b9d0b8d5260af8fb295da64e5288d1219a959e05b82e29d8902d160c5e214c805a4439526572944217e94fe1a28e7a09e85c63788efa160824a17095c695d94a219a9ba1170d52617e94fe18585c63789ba219a94a2170a6e651c45c31718de21708f5246e958640a9df25a680c655a4583443952657285fa53f868a39e86163788efa3bb8a7274e89b228c956a1c995c62f08e9a46a9d9a31d95868349ba219a858252847271a282be4a38fb2888a0b299394a21c98cca344866a561959e91c9031178c05a4439526572861628b8eda44095b114cc05a1889549140c252551405b44386222a5805a554951252f90fe53aa046687405b016830a9d39421016c502288910e3be8eee2a58a8e29c8532171830a419911a1a585e20bca1b238e8b6a2d48b5e2779d3a099a1fe01688768709e7e378919e539952a5468e568a9519f43f9e8254094f253b91d62408ea5446d42643f9429419d10e3788aaa3bf8eee2a58a8e811942a7a091de47591364458aee3a688ca92d94462f0a25a50c911a50d45332a585321669066541453314c8a96419e0465fc4533443952e18585022aa8efa3bb8a963b68a72541830a51286961788dce0bc89de74e824a14c90664758f15178ca9629c82f286c89de01d45034438efa3bb826e38f919e13385e24dd950689f85021669b554ddcde2171935a6d594fa12c9521178cefa1338eee38f910e3b694ba53694ce52d8e5616d8dde4519bb66d58f761789ba1467ca96467830a8119421467d10e2a5919e0c2a04650a519f2888a963b68616440830a811943d443ceee4ed919e44353730c2944d4d6c5c60948de665d519f5738eee2a5830a811944d443d10e3bb953254284b24ed8efa133919e18895562a595ce0c2944e4d68f723ec95da4d882f6705819a52b95aa1978cda6da517b97d91794d6ceee46786221b79555467ceee4ed862255586968cf517b36691772d58b52779516f2a58a7228d9d6e3b48b8e454515b3dc86dd446e7a67ef9df1443ceee5374623188938a18890f70c894d12f4cb3630e8bd24438ced43ccbaa730500f0c19441188c6be687862254990070c89391188cefa2a5a046133900e18890060c890f26d7938d43cca968118f766d984b24e350073be8a9681184ce403900653f45830e5858143bc2524ea50c33e18f726ef50bb68484626bc50a397a8cbd403ceee4038efa54c90a2133950a1658de9428e7323bba5a2513501b0f29ae9405c29606582fd403c60654c500b9be8591401c5961838deb12c9b4933cc01a7364c93120a7112e0c47a9c44b7f9078f2e1554b432a8a1312c0ca8225a8a6a8169c861ea88712bfc97225b8c4e2d98b312bdc9e627a847e12185912bccc422d78f2e32d4aeb0f79d55248c61a578491f25a897609a479b25a89e227387c61f28846816470b25a897698a46ef1e287091b9cc4234f442703c815108ac05625b8976043a5cd05ed71e0ab9705023d7160ab9701021c9ce94340371b99c2e24740031118d963628d8237a80026239b326c698fa04181de22180366c2a2268e19c7660783b20f8807e4679a1900dcd823628d9637a8002)))) (q (q (q (ReplayFast.packedGroup 6 0x5668cca8db8296859633f89c9b5589fc4be87946db54893a61b695b25af958237aa27e53e830a50fa33e0c2943e3c1a74e3f1627f56e93a689f8fb20c295c250f8e52a20a36f5af95829dfa7e6566949e19ba4f589fd6be5608dea56d861a1c946db56c8dea4e995225af958289f95b61b694fa0c2943e8cfe17256091ca4779daa44d9d8e93b831e570959a7cc933589fd6be560a25a4499daa1b694fa0c29d8e50fa74e57046db0c286da50f61470a5859285182fd899cd5a6ba61afa1d86d12dacb6a90856bf1fd96be56c618f9bda061842cfc61b85fa7570a4ba56e56bf56096be548579742da4495afd3a66d5a18e5af94fa7e9979656d928289c869656f8aaa81195ba16d8e560c79336897a10a75f890e23a9566566a7ba92c610b4a08bc286b9565811e27256f8aaa4a08fae398a192a06a0455afd6be89960479d795655afdb565e595b67e99e4a56f92820a5a27e897a046866a2da9dfa7ba527815e56696be5598cda1d1a10a8b8627f4cd831e4e95fa74e9a88289fa18e6d582965708ee65e595b64a08686866a2da9df9f460bc949e057959a9ee866e23a9fa6559627f28895c25e595b653ea36e763832247b9546766831e4cda33e56ea79289f633f76391f241d911609f8e5a16da1269da9f0e15c8bb6559a86e51b627f84395bd899d546785c3224e957974e9a18e4e997960c2943e0a5a2665708e7a3ec9e15899d79679b95be4e9830a50f8aaa89995ba394a8821a192829f9a77e86b949e566a7d255962675e593a66a6c30a50f86869a357974e994fa6d59796a208fb21a5a2667d79a9a527579753e9e6e56fa40a56e8e5616d827e2888ee22aa92822b295c28dba05e849831e47991f247e9336445907615c83665e5946ea0aa06e527a27e55957972eda53a0fb956672187821df97963f762cb29c8a8e21a40630b1806200c62a707fa169738c68e738627f1a3a1ad899c94699880da7d181967f6509797790969d260fb3f0a0f9891c05a5fa6223300a48a771a6ed883cc9a8de61ff23180d9857c90e85761ef24fa56d86ece623e65f070509f0586bccf67d1618f0c89545862c6963e3616706da20e92761472e9849277590c17dfcfaa7df8f8d84dc40217c508323885d64209239847c48e72b60d31a19f4580dc57a15fa6f9793dc8e5844e839be8baa3a04a537938a5280d60b319ca8ad48eca2a031923982ac4d213c609726c8a3d140c5024e55fdf3838f417b4c19a6db893a7b49fdb08680560855f8b6dba1e60865f6f86f87de74d5ad76519ad61419aa57cccd123dac19a24e88be3da8a929ba5ed30668032885a43686f5e7f6daa26579ace5675f5d9f69799be1079ae5761cb12a005d3b8509c9e3d05d37002801a0555d270208b7a86b5d17603841e5fe5cdb27589da2ec5adb9c39ad96dbc6fa6db5c436b8988210a9a5970ecd021275c2f67498260f39ad96eddafa85199d16e9c6f61be88b603659a78599ba6671842e6695ba7859843a92156776ae98761109acd58dc116733961b67b8f49583d676583961a19996356d9c1166d95ba304882156e7cd027395b9b93ca6f63d25b976ae9a4e10799ad380cabe3bc8e023d15b6f1bd9ab603659e38b29af9340cd1a0368d01592d9e259295fe19b96355d0d7565c3842a5d05b6b00980120555b6701581556d7c96a9ef5b574e9943e0c295b16d2c05e0825b0f67e94516adc93a22e5a8b662942169fe80e4b15a77017a14168fc1168ea59fb0c293b967cc90e75f59e35929619676c14a82681120bd41a306887cd675e77e0369f4566ae7e61488196975598b0c29389206c8fa1c0881917fce5a17f597f066a4e565dc40a9c4996b04a82ed17fcee6100866e17fa0e164eca1e2bb593771b887564ccabe26c592b64a99366a2850669d592b64a993a13a9a7d64ac51e13b9931649c40e1028b0ea10591b8919de5108d9d269c842262658eb3108d7674d47570048242749467f65a875664a44ff19f9489139d8ea139994613f9aa5139c516139994163ad9ae66a9915635c026004814961acb6e729415b0568409619c66e19c941d611d5ca53f94a25109ff651c58232c29fd908ec01e08ea0a95cece7a0a585925cbe7ea12482f95c8cefa36c8f995c1c1a643a5703246a1353e3ce620168f8d5bfcaba28d9de55a6daca0f399c11cdc61a877420f1cd89ad018ca9229d814624b819a21a806208354830668215501c7de7cc53772409d85471c0f247152c33948a1e84c91d729292c1473ded2358519f165a8a145bc26e9138549456e08e103511b7039d51443ccae21d510328e8e623ea9f6d430cc0a3b141c304881c141ad3aa24093ad419d3ae4e18cda4e8504754f95860c8939d40ccb0a8df4f530f284523d4502f37d8dc940acac221c4f5300e90453c5c23a0a74e9b1318dc9391ca362814e3b2b0886937ad4061ed8a0e285940d31dc6921b44c073be8efe776a1ed2dacefa3bf9dc687b475767c84ea67847272409c4286246df1339b65) (ReplayFast.packedGroup 6 0x681c45e1159a05643d90e68b844e6a362a38a8999d9cde73667d97da0f699e59cde7360f383d260f67376e183d660a57c307681ee5f0439f0e8839e2c2800a0d65a379bd8f89391c96a391599f68d999e0f49a219ccd47e52b836a542672b57395569c5c3224ed670f0da95019c1c1e663b6703006800e04066eb37e9d6d9b9e5f255566d33c0a51e94c8dc61539ca5932cae29f861ff7e482fd36fcdbea2357a737184d92e1d0da16343732e1837106fc06a01e887502ac12206f97a602a57ab2c984155e9c0a206f571f5ea97a6260971d812c6f687f534f92099e140fc03a041a4ca812813d0ccc3324d3903d9b3c12272066af8b3a2599a4cd7e814631b354a3199a0c10607790031e088022cf900180ecb6280e66771009385991d48e1009511911e646556464f99da44654d864e5396677544955a19994e9191e676191948a18d948599dd512523865e53a6613984a66b99a863a195953599ad48a19094b1995e72a6f6464718e8646539664f9868cd233594995b5d3aa5b0e86253456b75ad96c223e96d5992c66a52c65c797193b198ed4465128bc250c662b1c09515986d5de52c8cda56b6613523951219b955997fc6e297ddabe55265f35548dde551544f2ada6b54d1d38633593b90c0d34651383024ed5ccb04b9cc997acb369eb65d72c48b2632d65cf3178f0196fdfea72064837339bb58d8d9ee6696237045a4817f5c0567f581495b8e2365768c865b862373208c8e5b75edb2c4a7f5505e39e6ed53ff19da05d4fecbc67b6428f0a3941632393f90a3cc8232193fd01de23601d828e9db449b8d88499969da121129a5181ecfc281e4e033b78ee25a84a532388a2a3968cd21d18a511b7ce021b75c6b86c9c69188ce7e188443f10f9b3973dd0da73d65a339585aa3a860f7016a5857c3e71e2a65e57394a0f67959f0d33bc0da0669b6e8f543730dca61a33b659f2f396cd966ce8e6ba62770548aba89d45630da8561964ddfa723519f132919d89fc29676ca27d95dc2622aea639884c8e22f0a2114f7c5aa4f75c3b0e09c3988fc5ce1b35fa723c8bc27e962133348d6e46190e276aa23d3d6c8d23d661976e9a21171ec14271e573b1a89739443cac244345231a38521774cab2774437713a83757daca127da503f0f2903d85fcc9285f514f1bd914d4a0cfae4a0502f397902d405c1fe865469b1a690152bccd7a2bc650314ea501551c6da551656f01ba7f9661cd0633f8d120368b310cbceee661404f013832d148e7e614843770f0837573adcea3d0653f2b6a59980fc25280f650f00c81a644e64ff1a98c0526fcceaa1489bd45dd1763085c7b2519c79225c7d6225514f2c58b2e45362231a8a221491cd164915e5b7848f9915bcfa215b5dc71bd86fa87f4c073019e59386cfaa3988e1a3888dfa771a245083e69a08364f7016a6cd0e1c29a0e1858d7e6c0f24605e1b036893a6e94e1b28d8e1a2fe8ec1225c8ce225518b336a59d296cd627e6918a2969e19939ddda95e64df775a07177dca363889df51c8c72226b64d323a9b21402ce6a28d896a74c90095b6cceaa1496d992fccea26ea74592ec8ba036516375a9161811cc7e8115ef728d8e127bd64b339a9d71928c9429b461eb77c8c2983adc9a32d5ffb27782ed711c0da87a514f34086fa83a80d9228ccea2284ce3092854d337ccde338914d162c4760fa43931a6858a16484be0e4a7f16d6c20a71180ea8799f926d65def2b09ded1c5c86e21c87167fe64872818baa99264737878ecd7a8cd127a8644b2b08eee8ae8f4a3d18c9e959a4fd89fc58a89f83f990de73e10464231a9a3fa86c80da06863fb1a9990a06d8a020be4f9739e86a23e55f970ba9c993e5cf967e58f99780d8ee7809a5142ed0ba63b63f71a984a58dfc9ea703596b351a17665a482f20b884e2a6637b669a0de88942e31be82e18dbcfaa1a8a5127df8d12036618b2c7a189776cd320369dd98cfde1281862ef0f399b1890ca760bb61937399a4d862cb2634f6167066a669851ce623878dfe7768f9a12a838278451b306691b1848c19a0be523b2389239049cac604960cb33688ad811c90235a600b06280b57e5ceee3f55e432b38e5616d8bc22389e421d191a64a990e289040bf28b80be7e55fa71d1a5f139cce721625a9b96482195afc93a93455bf764a00d4a0ce628325237398a2ee48d5257396a859254e49e25446db1b692569e495bd495d5b24e98a2254886da5af95826d5925653ea40a56da25a811912684895c1495db5656c93a628895221b686864a09fa6570a68e495528356c8a224a0a00a5709a9a495c6860a595b25af958256d890231fa25a495912644c959a76a91929dfa00e52781b60bf8a92a218d69802c6860a5a76e1308e6a3eba1929938a963bfa1457e9cfae8625f4f29b8a8e3d1543f0169f4d1b6d5221b6943e79b95bd50fd5b21b68dea5af958256f95ba56da25a4499daa8cf9fa6570943e3b98e527639fd2803a00a7f894fa18c949e)) (q (ReplayFast.packedGroup 6 0x504e5760c2940b24094354f8d40a5049e564f85d5f22e88be1d99d5d8eec0ee082821e24da3b9379d4d24ea95d25728a1637958df4eb939a4d1a609285d4a233595c5284ca12637498f285898d4d8d3624ed648f4e393864ec93ae19da825810ce5281061073948ede377a48e841605f0c2938541fe82a19d907e817544ba0a867641d91f27e3431357293420c4944986dc8ea2469331178e5aa86d85e24ea67ef9e995c596ae5aa510676b13484e1964ce6a9da8591340c556340854d643c53696489ad3e3c0da067990d340c5369fb44c33408e0a13091a27ba468b1a28f8d50fcfb250f685b060821501dca3601d685710399a5983cac2983590f2c5990da14cfa61b8684b3eb86e1722cfd66be517b7229179982de3a2438bca9826847066a8558b3e2ce7ce68431a381a19d7c35285a66eb3549b1d58ddbb658d99e13e3cfae3e366232b091b22789e85928c06a66964733858ef23bda2b6302834a91c5d433bb8f9e8198f467508ec5886ce2e64c9c76155621793c9e8939cc4c239c58a76298e8e6325bdf6f79b91866dc764bd5e5b1a3a19a9d79c1511fc38211f9e597d6c8d6a194de71718de5667c3e26675bd33e89bd140fc1d640f423b29f8239245cb7624548cf88ca2150b0e232886422f0b0822d204c8ce20456bb16d9f595acd6b25ae583b07498398c6cb368c6632f0a6a62182fca3a9285f6f7db9a915cbc6a25cb472f389872d639c47a6394e5f397a6e927dc9f657b603b217a03940bcef240b5d278cba3cd1c5e6ba1c54757009875543ce13e43c41c707188bd3abceae82f4bd30f29d2508ec97608e49173548bd102fc91602f59d71a199d5a0fe16a720a225158c5b21585e5719d9e55a09ca1e79551d733591d5636cc1e636572f0a5972da07d33a0c693a9a06cac271ba4f2a0640631f7892e86f9e860b28061a06c40e102a39e04a88762c3800e6d78739a02ca0e28893a51cbc72e64c68033468f699efcee69ef67fb7399a7167ccbc267c61db16aa1d996dc7de24ba5b686f9f059fdc2be424548324e948192cc85a74a443f3f0a4b1108c42293c99d210f98999f8cd4a36767cf2e98da557dd3ba0c7934912dc64257d422f12d822d359cc8235967bf23291e5788d39e4e1939a78893a19edc3224ee45c317093919e9e5764eb5ebb1759eb99e8cbc6849524b2938a4a492679723a94399e3c3224eb506b41a939d9e1c3224ec677f6539b0a2609b359dce0f244e676b25a8a3692167633e082f59d7ca76277a7cd9d2cfaa9d1dce6863673f031953919ac2be19a673b3888a3645c5fef37f9fed9c1cc82699661b86da5ab4df831e4c365974e4830a50a65770c29445956d3724ed64db0c28aee511890e50c64bb3eaa071911c12e21c64333678f8236a63cb60e9325845d00e5525a3773999762809a3548ccaaa48c453350a853254957032aa970284359ab3738dde95d86d91c8c26228c872119ac66a9d2517b06691b227f82f9301cfb23459f0a1a4a1163018a7245e4aaf05199a9204c7022ab8811165e3ca4e285964e349ab09289aa14063cb16985ba52d5bb33b78ee654c48131d18811161cdde2aca106161a1dd582e0ea6ec463f18f960980fcbca4e0567b911954d58acc823239629475cf623d98ede3b98e5a59e4de728b8e5280f8de647563232f094ed7a3ca267a360a32b4a0a148edf0621b50cf2f290ce48e62071d088915a0e78e9e155f719c866e57d56732c3a205582d60a8c89681582d6725825cf79299cf58c5cace96541a386c81a1582e316582632b5ba94457d6ce567d6632733493a1876d0aa968544f47b9d9a51341f307c985182acab28c954ab52a95e633a95a57d4c012019a0a95add8365ad56ef2c296ed45ec9da45e5bcf0be830d5bbcb1a33056df3138b6690d56cf07fa1d95aed6ba5b396de23396ed6f0c05e087583b7f99f524e556b76f3983a1e29bc15acd6b25ad60ff83f98798a8c13a61e62331bd86fa92e60ff63b81de6b96087335a619812c01a83f601f2d38c1672e60071a0840d797c1167975f530c7a43162cd85e62a898262c5ceb603987a07c9ae537dcdf673a5d3f707815172fcb5e8ca5bd37d49c5d667cb5a667a3916f1daea6ae83da6035a3368c980d667cb9a8cc80b2667487b2c28b0e21e83a56a4c00a8f24c3b40583f50dcc46230e8371635c06a635826688c5a8f0459c71615d8566035a339c19ae5615c1e263b4bdb1e28bda96a45db3bb9ea9027c102025c0960274377157837617657c329da8455edd7c261581e25ed51070d583522c3910568bca3628e9c85688ca728075a0729da08567dc6a60c359e72a582f5667c0ae74f5793255a4da25653cb2d69cbd4c2d30a0c493c905ec17a5e4590f2cb86fa776a0495fbda326a484526f443bb8ad84cd0edc3b65fb9a210edc3b60eea55a67943b75f683b660a58e702981c1636e0069ed583f667a2a26e183b667d583760f9bc61e39835112c44a643583f1e0878660f444b68198da11298e5) (ReplayFast.packedGroup 6 0x58586525a2561758786565855db75a88209171c5c63789145732ca1e8fc50fb73290f9261c8ca377895e79e89860a8877a7ec5d434499ccb76aa40171ace167505c4f8b496ba259824a0d98bb698982b56a2e23e7b38561696caaa92a59ff99c8fc967ece5678f599f5718c8656158df184861e544502b05087e640a56975a59b166c98d566ca56975a58d5e3569b315a5e6ea6c6567f0e2a5294d1c42a45ad92e2609a5941ae71e748416f9bda21501dc076792816e9d49b0d05bc16e9d4a59505be75205ba35a8cd416f10084469d4807605b97f279b8fba9e98cd69fe9b4105bd06a1b6866e7f491fa44d91f6464905a47b9e6628784021118ee69d4816e01d9e4a1789e6e9e98cd613fa25a7ce846a05783668f5916a2938ae659f86027b58d6a6a284ae2ed8c6a38b854e0fda53a7a29f2e09780de879955e2a3a6f67c1813145ac66e7f491fa44d8a1e09da86a45a506b19b9fd247e91363948a1e3b9a75205b80762a88a5e23285e279ba7a613fa27a057a1d245a44ff3358402803866e7a7416f9d480767929e6e8d6a5966c389c613f816e5fc8fba78a86daa028aa241a9f1a28e9696637506b271a7fe67f9a8905bdb0e3b9a7a62878bc67f39f1e47d85d641691924df938699d934641a846e7ce815e05b939a70f968d5f8c68250056932af896a85a99a65ca81423cb8f2620e9f0e67740779d48076956543f1109b39507c26e14251db10a9a55425e1fa7ea842e5f240779d4a4fa01d86da42597e2377a5966c386d23b8861a39486328449d79425e40a9e98c829659b0e8d6861a84390965a491c9468e65254745f35a884a5130cd7a1b840779d4943e47680762aaa61a92d97e2287999e67e834a0d184c26c39f8e3b78e5296591ee479a35a1869e667669d7a9ada1723738c6a17c830a19a938517cc8ca494941e50d84022ae9c4e71e85f250c840a12b88de143854e50e9f6e7a444c392d8632643837a46884c212a84be5a859fb66791da986a4b601d97e22878aaa9659b0e27186d28d68ee21868e5218c94023d791e647b88ca766a1723c68c6a143a3968e68b0a2c39bc63678aea07f8d4aa04a2fa525599f476a4b601d97e22aa90ca6c39f8e96591ee8d6861a766a6b631a998b889991b8e799a5643c4fe514a64a54d4f5b3b78f5950fe75250f58d7635815150fd1da50f80765f89b0e1b486327a09d19619c35289a9cb65c0c06a143542318a861a52e54170489cc9504dd6a251a5c236a8c0272953d714e990d4c3d9a688981168e7841667b8d2295e51df71d9611476c0763c1a52545fd4320c2939945ae4da4e64fe7892a899359cb5a718443f75a9919108cc82909407739a80763f09d6e10f8a3681ea28e83e9416108468b2888a1a4e640771a286860a5a76e3f99c6a1a19db601d468b3f9868a8d68fe628d8aaa45f8dce4c3944650894524df941e96c8a2233591de47691364649e329368d6650488ea2ed871245a94394c3e7a6320998a18a909667e517f8d68fe628d8e6a2aa8ece2ed917e5119422514941e320862a335a6b64f58d6545fe7a68d68fe6320998a18a9b0e425caaa9ad91ca76a917e817500b459a1e93f9ca3639a896a388a73a3f98ae21a18296a24a76e1648a0612f80b2425a592667900a1558262943509728da8920a58e2239a9ff60e482623404fe73889ef239a8aaa9e98fe68d69b0e0c2a59613f93860af90953f9caaa9e9937e494942a288a10e5c09232477930e5a391363f9a4d913fd86613f942984ed52619ca8c57a0ca1e7a0a13a1719391925d50653b94f2287a19e925672fa09865e539667b0e383e9516de3a896955d497ca1e53894ba52d925e535938a3b9a7a2763866616da84e51691fa5309ff244da25a531648fa189529893e89650a506b2878e523d5939e41a93462a9a151795e48e0c29e557c0caaa54d952a53995163b78e5a197a27978cca228b756c354a8902546547f54293b651fa732a08479f5b093a9031c0c61e75cf71c489427e65c47004802e08d8b855a8c19e711569f4eb938e7c093995a5e4da0c2912651196939cb941d5a3d3a20c29439593d69e5a89692593968e5a58e025b64fe71c89cf52fcc90e99e44cf2fc83f5059cfe678c84cd058c1620595ebb2a18a7a8539f354deca2e7ae535789394314c2d37a4c2830a4d568c7171a139a2bc7fe90154b352c9531732dcca10668ab53985b654b68a33579ae9778c4e27788509a27d38a52d85b6536476303987617a0e49a7a068835439536a2094e15b5d6d654956c353f95d25b095257abc55608d854913fc67213f5e5750794465099e56514540f7aba2614f8ca867cd8ba293253cf4f393e250353570c79355a25c30aa189451a21ca267c7657795d9471a20d0fe579687b2888a2e572686f6c395d1a19d5f657465ab96a95c941fd48a4e4953641f94e5a09c65e521866e54365ab0c793b152cd5ea54294dea1893b5197d4b2197867654d54b3522866652c657757495ce53f94a241f93a9))) (q (q (ReplayFast.packedGroup 6 0x184ca72871459f005a0f115ae26a5c083510d9c6324e393ba4e4938a763859e19884b218491ee4df9e6684da8750c6de6e2af80761b4831a0d998d6729986a75a843e4978b0a2d68fe664c89de00782320c2a24e1a382ee0eb8c390d9de6e1b4831a16d83666c39536a1d868e100a39e693436718c8a1e01a8e2e9e4856a28c9df2a2281526689fb603c821a23287aa94e8366193940e5ae464f0c294365468422a1d456b0c2856a50aa63a849456b18ca8761a3a39e108952a8579515108c5b61009a4d0c6c01618c8a1e01d9502539950e7f4830a47d91fa509919244da8760c7a25a335931e53c9f3a7fc94ed0c1e2b67baa77a0d641b73a180da09f85b63958a2e0c8a7a6553a2725778666763a12e849a12a47c94d6373902641d96ba15a84ae06d8ce20ad41b70d98bb602e83ca0fd9475036e7a6005807654095d657690fe5358ee21868e564eb85b6451933e03699aa8978fc66e440db5768cbe5628c8e6e2402f8d0a1ae511402b541952e76395e5008e4520d68b1238a95f1005c0161b5928e8fa925225b8029005c6d64a3807638e8b2a2c592620058022330922e16d967500ad2060c7922d008c02203686f21be8b2a2c5802d005c0da00586f600aa29e05291b2499402f2ae9651008c31a49c80224968b224a380da1bd9c524539209008c64e0c6928e06d8b2200b80226db41b72c884224a380da06d83064aa8326484819a6db41b72c8928e24a80da1be81b6786a80619f8ddea2c467f4a38cee2879ba62328aee44a9d9a96392d22d292d906dcb220368d120c6864e06d99fe332892a4a38cee2cb8b1638d86f219f929e6fc9dae195a8ad2c8d28e24a8a1e1088b223328f8e49e9292483e6ae8114f8f4a3864e4934b234a3864e0c69dc62c8802200bc3264884023036801600b802a008819a5ba92bd2c8ddc66e981b60c6864e3f58b161088b2a32c892a2cb8e360368b223e3819a24d8c224ad96ea7028dde4ab4f8f06d864e0c6928e33b892a3f58b161088b2a32c8b2e38da8b22879ba62328aee44a9d9a3779dd270192d631f8326486492b108928e06d864e4ba92fa4b88a0e24a92f2896912a766a41a4b7492b4a381b648781b60369b6e0669241108ce3a036842224a9ba6332964649686f6833928e33b831a193801600b802a008927219f929a917929e39486567658a1138ec1b64a54cef1938aa22aa92ed108c42219fc64e06d801600b802a008929a4a58dde917442306d831a1938fd606d864e2cb8b1638d9b450c6d28e483831a1088c824a444232ca864e06d831a2c58cb62cb8e366cd84222ca802a19381b60c68b1632d8cee3f18f8e104925a4838b22008867e949a7060eb9a1a1b484523e09b3133bcb2a00a8416587467f19381b64b292f1108cb2a2c5864e0c68cb6483801600a867e0528aaa06d80da1bc886e24992964a4842249d467f0c6802a005814e2ca8b161938cb619f49333a39b350c6d20e2c5864e03680162ca802e1bd802a0088cee0c6a0ce38e431b2c5864e03680161be8b2a00a92ce916841224c814e0c6493303686fa4b3a806332a02a24c81b61bc80164a79296826920676b886e07d8d7a62652cf49d80761b6929e481945a4984cef03686f68eb9c5233b9267641922d483c64e4a64e3b0538cc2483464f8da92ce19386da4a7896e005802a052928e01d926248192661bc86fa232890638e927925bc0da0058b2a00b86f600a8b1600891b279b896d516c912499ca5e4499daa7639265193d28e4b381b6036801600b802a008929e4a5a45e49c8e522878aa20c992060668cee9f9a232193a7be49952cf005802e00a80224b3a45e4a392722a8a36a06d929628780da1be86f60c9920646c819a8eb9dfe23192925169276332a2cd5a2d68a6be52836bb86ca6b3496f32ea29e48341b706da29e25b8b2a2c58cba005802e00a8022483e3aa14341b71b581b6036892e6e9896e2ca8b22005802e88c96a2a128d3925bc6f603681b6714a3ae33ba3690c6ccc214342e3286a25506dd22e48181b60c6927106ec43a67441b79e48b1606e8b2a32d8b2a00a81b610480160b841b7005802a00b80228ea81b519fd2064a4a18649e41b717881ba2ca8b1625b8cb6005802e1bca2fe09a80da3ee81b61a38b2e8b682fa13689de2809f162c580160d8867e836496f005802a0b8c14a14341bb06e914e17841bb005802a05280da1be8b2a1bd84120b8a20a06e928223142e39a38b2a00a84120b880160528b222c580221a183ae25b928284080fa8f9835a14398ea483528335f850d25bc01600a814a03686fa2c58022a0180fa8f9835a00aa83d0b8c0da2cb8b164a0896e66182e21a5a8bd25bc0da4a08e622b6896e00b802a69ca2723bb9e4a0b3a20aa1ca7268095a7300a80da4a0840a005814a2ca8b1632d850d5a2e67e62656539ae886a24a8cb5591c0da24a8d1a6e9561f6be9a7210b9b39585daa61b29aa957cc4da153465b1f89c9a219465319495f2594865a5914653) (ReplayFast.packedGroup 6 0x4418569034c2ae0f3a382034467b31682b919cd5d219c95ce571866e549467303695ce57195265289bb2320861a19c91ee7668f1a2908ab219e86d919cc67282c8f629b2959d19ed526573861a5718c8247b9d9a3c48dce77c956a8d693aa28a9bb254995c653fa0a229486d21d0959e24b87de58c40db036944257495ce5718a2e1b6952619b9272528466f19e866e8038a4e9d94a2f57395c65748ab29d694a2549867b56fa5dd036e40a5724037093803603642a309ea109036d29e0a895ce3b780da4ea944228b92aa51c85d648494fe19e9da27da9f1e37386da2f39df255a52134a794420a895ce39486d28d692129fd95254aace8605b529f0368e869d6a75205ba575005c0167ae41ab00581a94a6c0164f85297005a60d4a4c016a10528f005a3b149ec0169dc4063005806111fc01611f5277005a47149cc0167965267005a5b5301c01630141a300581a1498c01674f525f0059bd12e1c0162e1525b005a4c9494c01687f524f005a33d490c016937523b005a27d48bc01693f522b005a221386c0163865227005a7f1488c0166d643930058391487c01677d521b005a44946ac01685151530059f05450c0167f7513b005a20d447c0167df50fb0059e1d430c0164304b6b0058b69436c0167424eaf0058ead0cbc0160cb50930059f2540ec016879456f005856d3d7c0165994f1f0059d0538cc0169624e0f0059f91378c0169e74ddb005a25d374c0169a84ce7005a365331c0169594c73005a2d5302c0167fc4bbf005a4892e2c0164364b330058f1d2b4c0163024a17005a011284c0168b94987005a251220c0167d147cf00587cd1dfc016830474b0059f351bac016775466b0058e0d18ac01645046030059e91171c0167a54587005915112bc016447436f0059e510d9c016784433b00591390cac01670742bb0058b3100cc01600c40db03696d60a840db4ea94d200582a25738de2810862a53f91aa7668f1296c8c6a571894603694428349dba0519a05036ca2e84e403709382a201d803603686d20d994b216d94226ae40db394938e54284ae52d403700d824e0a886d20caa75a01d8a1e39486326ec8f5e47c9076036950a5ae866a9cc40db0058e5218c9bb23d791ee766a8760ca80763a18aaa0ce94e6186909284380da82aa1de3c682ba1b68dce66a8c6a2ae9df271e94ee7e4a7d20bb819a53d433b18c8e522879a5a2aa8f5e47c907644591ee7668ad209f85b60ce9c1225996baa0a8dda3748b7a0db861a18094610dbcf1a31c8c825e389ca1ba877e7f0432b9d680760b48e521af81d24e392264ed922a3b78aaa0ca903a4e193fe47b91f67669392186a0aa8778f1a1b68dce3768dd231c9df2331939a339874a0db8bbe2e2403709382a2287803601d8e524e393b64df8ede2aa867a69685863738dde1b69df24e6969e23793a2998a8c1161c0764e3937e79891ee7669d7a186939100dc24e1619d1a005824e9568aaa0a88e523a1830a17185b600d8fc69e98c8267ca10650c86da77c9d0625a8aba38c979e582403709382a2956830a1718d4e00d86da18089c62209116704a06e4d548830a891f2900460328786d218c9f8e19a91f1171c07650945870a8a55a39484af3b785c50a8d5ea57493ba0c280160a880762aa9452543a19e16d95363b8861a16191461b68dce66a896a2ae9df255e99f257789466e088de56b806206688ce9f042a301d8e86a20424f5659592561939e1808e523b785c60c294c6562943600d86da005807628b9e5a53c949609f944a19d93fe12b946900dcdde2578aaa28b81d275090fa78c96f27408986232824e0aa82a27ec8a1284188823228035171c62a17146033538e8684244af48691f10afe4f28e79ce66cc98921109af105bc27a1b486321b88fc657193aa57295d2a1e8e5248794fe8d6a7525288a16549944283884023b982be47b9e6618084ae8a692220aa82b205b9a6a5fe80f255a8bc27189a6105bdce6102816e8ab9951488e1926b4521f18c827e48691f2763952509ec6d218c9e6e4ea95ca57395d2a1e9f8e47b91f2799827a510868653f866b09f921909ed3aa1b4863209e921a53fa35a528866a549521b41d902644585b671352138298076528520b571944295f95d124cdb2624c9acd481d2062f28bc65b4520796796f93cfda223cf514f6ba99c210e9b2538adace38a9b253f9db266ba84426224f8f005923938ed5c6036952938ac3c66864e035a595c536cc4760e9487b11d887933bd5065728e0257995725698e5aa2e47076838d4a1c14ce33138d926e8841530ec9fe2779f612cbc62a18795552cac4de77844b712d96565884b237f9a3c92c5c3224e0496f4d996a64da492b5d69f4a5c546fb63298ba26098611bdcaba11ca23a26c46f34f6a14a4d493c11b5c61a4d8467f0c2962a4dc46633248661141c67e1b59b521419bad1b5c67e14784ea6dd467f665996213b9971199c99a2b1466308285e1193c0163108b9e7cd8b3236c8f45)) (q (ReplayFast.packedGroup 6 0x21a8d4a2c29d6a729886d228c94675a886521ac17e0628c56314898d171c19a065817e0628ae20d1a17600c850e25d82c64059c4a9548d4904cc3b2066819605f818a0578d4e1fd8caa04c89d627685c63a18a363058a3a68b92120d1a40a00c8e3a92e8ec635e886a40583f64aa838a2dd92ae2f692b616993ba4e693a24ea88a24e952b753f94ee54394fa22894f52f6dac26b28bda60252ab0888caa44e83ae131855a2dd877a4aa52af4e1832252852ab6aa9aba6039af60ac9c912ddd546552953a5239542228955921ac94621a821e2a383de2dd529f1de95121869555484c94648445c725185c6484e1e26f0a141171c132326817e062834600c92122fa8c1a44e84c61718a3d484ccaa05f818a0d180321508132484885e85ba0960978a3d484c94696b813232a817e062834600c85422d9894648483de0874543150a5027e1521305f818a00c82c627689d62738c9a32a8ae228f86027e189b2131905e0ae8f023418bb12ddcbb23a6913904cc19605f9c563268caa2d9818a25187f604c898e2a4883a20ca16e22a8b76017a38640e836238382f218c8e3a8588e02484a202499e72a49995ca37795b1499e5f29e18dde785521337a819a35d99d600d827a5bd91ef33b95e138ec5429b69f8535dcfca5a24b77062813205f89462dd898e20e821d2ddc946218821d263cae2a0d81af00c91522dd4133251813203ca1d685b41332518dbe2a3813235da3862fa997e2638e0e050817e08441332518dbe04c8e0e050817e08541332d98a9632a8132580898d04cc94636f8a962a38a8629c8ae22c78baa06b814205f886a04c82fe6e7a5ce3dda6e136fca8e29c806a2ddc07a21a41af2a58a8e29c836200c83f628381ae40582ed283c6024f59f85263d13a1dc8dbd1dec626182953119dcb3e1e08b7699645ff2ef8d990c5d43656181b70c5953d00bd20a17f86da57793ae571807654081b6576827e2a88a0e2578e5a2b28e3a48485ae51d802e19d93fe69691ee47c933e0aa8bde272898a26386fe1de8dce471956d484d52a1869ab917fd20a571807654085fe53593ae92395dd295c2d29fb45ff9fb95de48295c601d95024eb8a2206d95da3b78aaa38e952a1869d8e47b91f24cf86d27669076a1da1723c6a82a17f958a31a94762958aba9f29cf6828825e55b874649995a138ece3a48241b748295c64eb8076540a79257581b654a4d0328d8e22340854e1558c1e4f5520b443954d481d1663888a3625a82969ce80168538c71443e78e57151075a884a143bc53a14d8421127db8e1274f63694a39e93c992688947f32a69c9a1fc49af26b84953cfe52200c4f132b48e0343e8ecd30dd5b656e8bc25594a2f5cf97521079725254d14e214a2bd22ad61210f472f43b94d1198d7f22f1a7ed175d842601842a5ee45b37209619148c42e69545073c49b25125c6da123c48e91944238588422919448f9df844261644234d19859053c93203f842e6bda59a6ae40ff69b9a4e3a39a61008c14e03fa39a0089402143414f1b8802212386d2500a87689c80fe053839e3ee8fbe143a39622a842228b9a0e75d44231089a0e40582067af96969c3442351e945e51884224e0448f03f848e4558b6e3d08fa60538022a30448f271814e008839e12380720d68b5a683448f0089402008850674680fe90489c6053839e123a39a683448fa14a21a12386da37a9e6e27185225f284964f340ff05380220e78b6689aa3a65b7835a45580721b480fe79b80121b88fba3cd8f263cb854e082821e8ef85b29dd82ea99791965a145b308789c68ee8c36683452312594fe4ea836a16ba1fa10a986d125e7926c38a0e79597f1123e336528434f965952503fc5e217086d2a1d840287e938e4b19381008c14e11180222d9a26a8e9915603fa1ae17840ff79b85229e486e21b4820a2718f2e12383066829a0d008c506008a28e7cba0da7059d19008c6d290486e23efa08e0539c761a386621cb8b0a2c38b122d6834e0089cd203f9c72055929618497f227182066f184969fb9ace2f18f11125c5b2175938d03fdcd21a3801a046810e0ea84a234d80fe7f289c69c09a0d03fd3020549a0e12580fd008cb0e1a3a412143967671b8416324848644380260088e024c0831225485b25a59501380c026082826a7ada7011cbc35a8e5830600397aa14346632db91568e58662143414f0538b660d6800e720807245580768d694a24eaa1fa1009525053c14e2dba3961cb414f053872f14397e21b4414f1cb9f2e76e8f423ef9e4a006a3962c38b0a8e6806a01d85e2271a35a0508d3a0e98e020539a0d1cbe3962c2806a7cb9dba1cba7d63d08fbe3ee80767929c7671c81568d6929618497f227194a2232894248192093c4c42e698414f08180f6053472f746850713783560d4a6162c480121cb86da13584de8a3a61672ca26a71d9cb6141992a10b843262c4a4f71da26a72c8f3d290c14622045c3170952528bda927d94a2b090a452132456b) (ReplayFast.packedGroup 6 0x997a62288a162abe2ae1534a1720a8a162b082be0658a967fe88a9285c82a0638ac20af81960e78ef673488a23d0884208548a32a38ac23ca8e2e21da816721482b0638ac22b88f4a16ed78a8a1439f74e800e16c42bf2b0818e6e641af1b8818f04c818e0e782be24b819a1f791b286f9d5e318827a06b89fe890439f1a38aae4a442bf04c802e993818e0af813200882d203680760e785ba2908d429cb94026ee98b610a9a9516ecd4200ba87651fa0866bc861a41f94610afc132350818e00b85ba20a8fc601d86d2a1da0860af9af269a842a10b84026249b3254c9f0221788527e6482b06381323ee8d421b4a752a1d802e8219ad20af9a6a100a8aa4e445bb06382d216e80db1fd803603645bb06381323ee816e57195d256795ca379a2121b68c0a55a425356695a64e8935a532418f04c8fce063802e3f4882a01e84ba01a9dee21a8a160949546552955a550953a29787462f2912651990e276a923e90a94ea7fda611094ca1604c8fce063807a01a9dee12e882a00b889a16e82520c8a03e4e6425301e806a77b813200b8346785886a2288a5e44a8bde44990e22b08d6a31a887668887d23d38dce5bc8b764e682525304b7722b8c5116ec1323f3818e01e84ba01c802e285882a56c956a2f294720d1a6024ea872e53485ba65b4a1704c8fce063807a01a9dee12e882a00b889a21a8fce00b9dee35b967a0d788a39ed8cd2314489b21a918676a889a55295d2567a8b6549489b466913646190e229795c256695663349e3a29188ad21ac86a56788e255a486b24388ea558482b04c8fce063807a017801200289429ee8c3a36f8f8e1f08fd22d98bee307832a0d59feea0e435f5748cd2567418f04c8fce06389423f48a3a0d78e1620a9c7603c91d120ac9420d78e1621a91c68a4435f75a9f9a0d4418f04c835e3f4818e21a9c9e2b0882921acac2385882b3d39f2e1849a220808142171ce0e0bb418f04c835e3f484ba2d98c9e3cb8f26850835a21a818e20e87e620a85c600c903a0628211171c1328508b660d68c9e43e886a0638e9a2b485c638045a753f85a64ea418f2b08ae20638a9a0b282c600c486b27389723c4418f3278ac22b8818a8aa80de153886a063a65e2a6418f0078a8a1368b1e22080621ab8d36063486b31c876e8cb45c72d9835a85089de76c89da2208a920bb818a06580323a6832a091a44e59f86ad091c2461ab44bb8bf8fd10d7c1322b89c8625a8aba3f38fd20d787e60b28a9a3c985c640a435f04c9c863f49a2e3f38b722b88e0e0d79d6a71d92064f5927640b9e8a0ca8c9e1db84b9171c84268b8ae275a9c767a2920649d435f72181323f38fd2384a69a68b8aba25a8b722b8921e00c835e0b1823640b8f12156cb1a1f88a1512ed0fa391428b2b09c760d6861242b427b05082ca9a14133251813209e8142085427b251813209e8e0e08582220bba3a671d97c1088c9460858142088427b01a805e08442233189f8904cc19605f8222715813221588623268b662ae8ac22a78a7206689461fd827a85b821e017a3860f7903a0d88e3a85884ba0a28d7a81c86e235d428b369828a43e8e023a689d62ec82b90a2c88218c828912ee20292e926509ec13208888622d98946455821d088c946088827a71d886e290a39a90c427b04c8aba0628ac2088827a29b8a6a066817e2b8834a0d18e0e00c888238e8c9292e850e8609016216a26e85b8a3e496a6fa1dc8cfa0fd422304c8aba25182222169c7696b9c85088c27a251818a04c8ac22ae8a9e29d819a06587f621b8f8e05190162908e3a088a3968e68b0a2c3a7e1088c63208884de0668196057a16e1718cca85d886a36a83f670996ae1569dba3f28e862288b764a096161de8c8a6bd8dae12e90623b58df222696b655a489b0c893ba4e8939a60d8899228cb769c595cd21acd8258745c73678da2305828b3f28dea675803647b427b04c8a762519d6a21b9ca672c8b0e2d6828a367413304c827a004a2920b1897606681962518ae271d835a1968b0a2d68d9e36a8bda220427b251818a454817e6f0803104cc17e062894604c827a00c807a3e3427b04c894621a8d9e2d68fe204c894621a8d9e2fa8b5a05f818a2b8834600c89760b1827a285874a1f88e323d3427b062817e171813221aa1ee2518da23678b5a2fa819a1dc834600c82c60658ae225d941614388a238382f20f987f615092be9b79d2a4ad89da39390da22a8fca829803609e95e655c95a65bda7d14afc17e06289461fd86127218fca180803642593b14ade6de3a682b9228ce0e00c82c60bc89762b88f7e0d99da64969d2a1508a3e18089b121ac5c604c819a065817e062894621a88a20d2834685d803214390164aa8d4a0ae836e0d99da6131854237252ab2faa551228c94621a81322288a920a252139ed95d1315c3224e64c530c893a10a2c19a065818a2519d6a504886e3e39ca60a28b0a0bc8bdb3e08d49171c13206681962518c16a178d9e3ea85c6))))) (q (q (ReplayFast.packedGroup 5 0x1a9819604c8ae21128b660afa26a77683660d68ac23398972002a286126444b0638d221a9819620a8142051844920ac18e1a9850e7fa8415190c19606386a63489c2a04c8a0e0af8a427349b4a06381961a987cd0bfc18e04c82fe06586a63489c2a1908a0e0af882a3f59ff62908a4e7349675293c5a65524a43143a1f24544a0f0638eee2b08d2e2838f4e2db8cc60d8986a06f9c6e1434a0f0638eee2b086a60659c2a2b88b660ca922e25c8f2e7828a0e132a2869414a0f0638eee2b086a60659c2a2b883468a1827a87c8031190c18e0bf8d2e2b88a0e1908ac23bb9c7629092963d39e0a25ca26a8e9a7b2866a28610895b1290ccc68a3444b4948a762a48449190c82a61981320af9c7606382fe1a9819670a8d2234b8f7a3f586ea290844a29d82f227782923e389421904a431a98a921f9925201a8416143444b06386a60658449283e7e60bf444b06f87cd0bfc18e04c82fe862844a97d8f8252889aa283a17627e832a2e98a179699add283dce663b9ade1159a5127ee17622649ab706954922bd5ce9729549112c82a06381323e0844a05f8d46228c2be226ca4214346434f28ecd112c18e3e0844a00287cd112c18e3e094a270a81320bf91521908d464a7844a2e98d3e310850d190c18e3e09c2a45482ca7faa6850bfc18e24b819a1f791b286f89fe193882a3dc8f820bf8a76190482b573954a549860e6be464f1f7892e86f818e2b08eee98886430b2898d175c64254942bf2d99cf106bddfe4e8418f06382be06b839f4a79af90afc18e0e782be74e843301a96890e7c13200b839e10c82be063961e2d9968a6be81461938852182a4d254744330e7818e7069af90e7c39e06b95490e7c1ae55685d60e782be2b081ae063813275a8a4e10c814674e443352f802e77b967a55088a223a95528bf89aa09b9862663993e10c89422268d690e7c1ae556839e175cee6544439f06b839e55482be2b0818e04c85d60d1834a228892e066a6661f791b286f89d627e864e8bd8829193d1b227587de77f892e86f814219391522839c85228ca1e556802e59e95427f888ea47d91fa43991362978aee5518a4630288ae54e464f2b0892e066a6661f791b286f940619389d620ad29a26345d72b09c7651985d677ba3a650145d7556802e59e95427f888ea4fe439f0af8ac206b818e04c8e1637d8f463d093960ca8ef62d990c271d94668e9915682fa73e17542bf0af8ac2063839e20a8a963bd869a73485b2) (ReplayFast.packedGroup 3 0x3e082fe7399c2a0a482f9148e022191849a6de9a826d398de17994b90a4c2920a59152126864662742ff1129ce6063839e3e082fe0d1888110cdade1489afd0bfc18e0e78f8211282fe2269c7606381322d982be3cba3a60d68ac21938f9e8928072108946e566954656e952256d949e23a85ce2f1860a192439f112818e04c839e2d98c420af8ac23bb864e34f9ce62e88ba63d1827a7289c667e18432165d03a455443310c8e0e80280310e7c18e176839e112818e27e929e44886466ef439f0638f867aa839d09ec17e09e449b165939652f859a53a444b190818e3488d2e)) (ReplayFast.packedGroup 2 0x59b24088ea55f45237268b62330444b252a5ad0b7c8ea0b7a3e10e7d44e76341d763d81d662142ff2d69ca61434293063839e3e081321129ce6228818e0e78f8204c844a0bf9ce6193a18a0a489fa850801213585210a4c44a063839e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9058976343613068),(1,27954043472),(5,8918926059745430),(8,34007765157),(10,26284996521080),(11,66707568),(12,19632032900),(13,8954173760795212),(19,3330936772472681533958),(20,22276404709925),(22,66975412),(24,4511354648157044369),(29,50687585),(33,17209454072986),(35,14519709495833),(37,8670640303837831),(38,15829952974473),(39,2272956331817728807556),(42,1163753641891089874493583),(47,5912987796056060433),(49,3027142627265470812697),(52,472901759726465895894020),(53,9293627408785417),(54,4584537796609622046),(61,22586398345),(63,16798735462954),(73,1192346509959135426065551),(75,53304491),(76,16588951862929),(83,16799288611961),(84,53551245),(86,4511425704497863851),(88,7259950732288527),(89,9024614858057907),(91,4584396232883249760),(94,14519709497369),(99,17482305060497),(104,25547325060),(106,14248458133124),(107,7121077155437592),(108,8390194910039181),(109,14044568524831),(110,34402785853),(111,8318657665518213),(112,7259960828305030),(113,1182790753762456314403984),(114,8742248285573317),(117,7328126371635721),(124,5005812439456777),(131,2301023187322036889732),(136,8493543890690702),(138,28357499529),(139,14816682486278163),(142,4439649310021334675),(145,2346201994551622183059),(147,4584537727890158156),(148,4476170413366388814),(155,55666837),(157,2292092597885236783),(158,14110351499915),(162,4565960655921826436),(163,17349573925400),(164,8423178235100817),(168,4584540751556596320),(174,32542149860),(175,17349583166117),(176,7332599869283460),(183,4476193597595167),(184,47270107721),(187,21381065870),(188,25543128214),(189,25543128206),(190,25543126158),(191,16249116513445),(192,33864360060),(193,8601647552490152),(195,50412688),(196,33327489144),(197,27430829132),(198,615331043145377919940215321),(202,17418570550477),(203,17557486927029),(204,3842322986454537),(205,1034912703362023575055),(206,6695977263631492),(208,11759150178276366),(211,80954),(215,17482425622112),(217,34291436772),(219,34290390244),(220,1164166402237867499014),(221,302758125655637505354249),(225,16929599869575),(228,4437993235179973764),(231,2292234089269327415),(237,11429480527913),(238,16800080815780),(239,31182112809),(264,8598478662998101),(265,14045795392137),(268,31725278270),(271,15147331840165),(274,16588416033420),(284,17139791923348),(287,2356399446548370248359),(291,8601230931728469),(292,32122162831),(293,4403831343012980876),(294,25817606201),(295,16386692308646),(299,17556950344425),(301,4582424599261642299),(302,4638654665743239360),(304,32409246401),(307,17142198389896),(312,32795871285),(313,23933823029),(316,16791486146613),(317,8741766837915785),(319,8742555639310),(320,14594315676181),(321,16248979640381),(322,32792193077),(323,61953164),(326,2310138190942297470095),(328,2328566991811278637722),(330,2273154701721228365991),(332,41492538),(335,64317077),(336,4548371009276034707),(342,4565926848232004250),(344,5588725114964827689),(345,4277589541349825160),(346,24204890277),(347,34291966677),(352,56001600059),(353,2301041589711925258906),(354,6732263973013640),(357,8033395183785097),(358,14183622296145),(359,11770663865476),(361,24452825657),(364,17626200888970),(366,9024410991835307),(367,12531135709753),(368,73786),(369,10947103626372),(373,17070850623),(376,81040),(378,3810949247288091113011),(380,4294123924717380228),(381,15965241806889),(382,6266949333707289),(383,4620675314307684521),(384,14661581083782),(388,17280318675652),(389,47262347),(392,15899748553366),(394,13287462605444),(399,17480564685887),(401,25817603135),(404,8950048045432378),(406,2171499380150898100378),(407,34136948279),(408,17074683957801),(409,17350249519253),(410,17419512173798),(411,8744180413999),(412,2347284584148238659680),(413,1035020966297852989444),(414,16662251817131),(415,4548086713699058201),(418,52478553),(422,12599194104977),(426,6768549334431375),(432,97345),(437,33860647483),(438,55673428),(439,4620602326289250354),(441,8460705126259886),(442,17144094510261),(443,3699591022661129),(444,24200683572),(445,2328657591087697848468),(446,4620284494135470604),(449,161290541498617498616967083661865),(450,28367211157),(451,11406619798702596),(453,2236315538518929937036),(455,4566455715747179209),(456,16796193483397),(457,2255782325351905339),(459,24184400405),(460,9024613790093509),(461,26130208831547),(462,15696547383940),(463,31865277069),(466,34023001316),(469,4511953607512106637),(472,8177645701649031),(476,15833181032070),(478,66093629),(479,16661581501097),(484,293118331709358220108138552),(485,5911824375046506504),(486,8177301155289736),(487,34139105376),(488,4439755275993715350),(489,4331669437105918089),(493,55636569),(496,15970888681608),(499,25543122052),(502,17419511098025),(506,16386830994574),(508,1182781566841635642356874),(516,3877714062514761),(518,5984763572326273548),(520,8811378329081498),(523,4511425017169654925),(538,27701338705),(539,16245767637132),(542,15762440671399),(544,25543123588),(548,11759150178276422),(549,22962928652814),(551,11759150042745870),(554,15147331848357),(555,33873248317),(556,2273262788112289967247),(557,16383207118022),(558,14321487285390),(559,16383207117966),(560,16383207115918),(561,16383071587470),(563,7332595706436740),(578,25303961344529),(581,2274043979364588584),(583,55388804),(584,17350625622587),(586,16795923720277),(588,16799288586860),(596,15971023931496),(601,25854790888985),(603,8458019004260928),(609,7332601479900804),(610,11969020535539732),(611,605503752594999872791581830),(616,5984586550283639308),(617,15147331848340),(618,50380861),(619,4403831617890887820),(620,16797136160916),(622,8192407150157),(623,2291985805803291183),(625,44121128),(626,7588219999861902358),(637,29978615465),(644,10671554890884),(645,13079561140271),(650,12531012810388),(651,55399588),(660,2292128880022285849),(661,62971935),(662,302766098836366164282346556),(663,47270111824),(664,295536007888346133676176406),(683,16796054021259),(692,17143691858601),(698,15828877396617),(699,24202299093072),(700,34558303981),(701,16452322942635),(702,8178604277584548),(703,16317441463973),(704,8319551822711436),(705,7011619336587609122),(709,22574039592),(712,98448),(714,32796919861),(715,33873230389),(716,17281132122852),(720,2183901960054546488),(722,7984500742729),(730,17626474858686),(735,4638442456232577172),(736,44912271),(737,8667955132437636),(738,24601498756),(746,8142874722520726),(751,17557218513577),(756,1034912703361480397316),(759,213845),(760,17625669553880),(761,8495335842613384),(764,6633563740605301321),(769,17555868975791),(770,8916310954431121),(780,17074703667368),(781,8742245459087956),(783,7516304245514867754),(788,27674319937),(789,26869010497),(792,41756302),(793,8390129952855210),(795,3626842835252187268130),(796,4566455714397384373),(797,66945711),(804,50157199),(815,33885903564),(823,3756204266270320526370),(824,9058976875225740),(827,615307366875914748528996414),(828,16173550358155),(829,27567399557),(832,17142478367380),(834,16592452820682),(848,17487022103726),(849,32123737738),(857,8742249091666085),(861,8954181155116172),(876,8105553995845254),(880,4602237942708659886),(882,17212950832818),(884,8777570214824072),(886,17549412344452),(888,12048901414532),(896,8777707670325464),(899,21380273284),(902,17556951130837),(906,16248978593833),(908,17418972417205),(911,17350658468020),(914,16383207119558),(919,34425136853),(924,16724382280342),(928,315037542049191405510224072342),(934,8813030826404499),(937,1990149329748908232970808),(939,9024343620575952),(945,34425137384),(949,208757),(965,12528191876742),(967,14664815949457),(975,5604642716716164),(976,34426185964),(980,1025688344169342310921),(982,4477019979292237),(983,14244565556868),(984,24204834858),(985,26267916753982),(986,16593392058001),(994,17626477227246),(996,17626477223102),(997,4602413868864597663),(998,17557085609150),(1014,7081983121665035268),(1015,7732335187937758230),(1017,31736273000),(1018,2039504470084979726),(1022,16796194523781),(1023,201485),(1024,3699934612167178),(1025,25461306),(1026,2301023610705018198696),(1027,41467969),(1028,207631),(1029,37558921),(1030,15950982434313),(1031,201493),(1032,204565),(1033,215833),(1036,32274501324),(1037,29488588799502),(1038,11633225438345),(1039,2678965453724169),(1041,53575756),(1045,211759),(1046,217903),(1047,4511953607518947994),(1049,16520368938520),(1050,1182781566489441867209354),(1051,211767),(1053,215863),(1056,2183901751477031449),(1057,160533),(1058,204601),(1059,211771),(1060,17418571602662),(1061,16240652390425),(1062,201533),(1064,2328621563735804318860),(1066,25915983165496),(1069,222017),(1070,16377552861231),(1071,201541),(1073,207685),(1074,98879),(1075,2039502820681732633),(1076,217929),(1077,11689678545656332),(1078,17005178898615),(1079,213837),(1080,211791),(1081,217935),(1082,16383070510219),(1083,3537202802853222485),(1084,2272848033012354993814),(1085,24176257049),(1086,33485083876),(1087,4406374602403381),(1088,17556950868681),(1089,4293595815001793156),(1090,7444104398663094806),(1091,62971969),(1092,208745),(1093,215929),(1094,4511425704498375309),(1095,34290918078),(1101,220001),(1102,16662522088653),(1104,9024618764555494),(1105,1155123526658519496760),(1106,16660762289829),(1107,31736285288),(1108,14107126602374),(1109,30645766793),(1110,17557485093547),(1111,16039071025805),(1112,8599858832296581),(1113,33480354509),(1114,6907839135394346),(1115,16796049549956),(1116,17143959761079),(1117,2291727934576021056200),(1118,1215939914241598505959057),(1119,26885014088),(1120,8775229330510472),(1122,12955628208951855),(1124,217969),(1125,2310120247737570400922),(1127,1755725650759892364853),(1128,16382802828346),(1130,2356454087879030559374),(1131,26267915415087),(1132,14252498304657),(1136,2254617815286635663541),(1137,8777703231672977),(1139,13483394603208784),(1141,6890379216408575023),(1142,13079533877773),(1143,7755433902428325),(1144,17350658477748),(1145,1173570163732780195902),(1146,11759150178277958),(1152,34273574542),(1154,63012976),(1155,4405826601398349),(1156,66649153),(1157,17555458440846),(1158,9024756732226223),(1159,8776055570896006),(1160,3644901477140733068),(1161,3428903928484924548),(1162,4602202830678086303),(1163,17626471423647),(1164,4405824854203963),(1165,2365785796659931099340),(1166,1163845406285400875548305),(1168,4620463519938734761),(1169,8988599809293969),(1170,21590415013423),(1171,9024756204031204),(1173,4475091667938863),(1175,17557486951661),(1176,8918308121813133),(1180,14663198523025),(1182,3428763190996569220),(1183,32409246288),(1184,61921345),(1187,8988675925962415),(1188,25949978244),(1189,8918858820340941),(1191,66158653),(1192,5916930096207273545),(1193,2183407864999603737),(1194,16593532572296),(1195,45646382),(1196,4405824851841595),(1198,17548074373791),(1200,2292093905975681080),(1209,5779596979229192),(1213,7755225462302373),(1216,22590070824),(1217,24196966416),(1218,32253747312),(1219,34287480484),(1231,62988400),(1235,67230372),(1239,10351427123695119),(1240,66134140),(1243,4548370807282558100),(1245,6633704478092608077),(1246,13237654829421081),(1263,7258857692535430),(1265,14594340333592),(1269,7614488510817957),(1271,12523202180153),(1273,17066891210264),(1274,8953906156130998),(1277,31855302285),(1280,23398797477),(1282,7188484775518750),(1284,2365533029099117038225),(1285,4006951485453448335),(1286,20218434833935),(1287,16796053751861),(1288,47249981),(1295,34421635597),(1298,2292234979666317849),(1312,16589218718348),(1322,8953900635320431),(1361,55617600),(1403,114368),(1405,34129116257),(1409,7084107420474503),(1411,17479216185407),(1412,7755433906367141),(1415,67229866),(1421,34426173604),(1426,17478142443583),(1427,615326643832337383469120570),(1430,8988453895183406),(1432,11263474171408437),(1436,17074704208584),(1437,61937720),(1438,8953350884220480),(1439,15903372436649),(1440,19095687185),(1441,32677944012),(1442,67196044),(1443,27690320462),(1444,2374971764676184063121),(1445,16386971770993),(1446,15964957594121),(1448,12045542301316),(1450,13378667731272252),(1452,16520376848465),(1453,8177094318133820),(1454,10915478740159513),(1455,16589230005905),(1456,16520080302650),(1457,27417975433),(1458,33885903591),(1459,14179603651209),(1462,2292126543291644975),(1464,17349573925472),(1466,98335),(1467,33885114060),(1471,17143954774724),(1473,16383070518923),(1476,16385210653743),(1479,8599512944781884),(1480,17556413734078),(1482,58545316),(1483,17548072537759),(1486,34273579167),(1488,58545292),(1491,7261128526208650),(1508,4331843912084823175),(1509,29764273862200),(1510,521850610864078156291161467912),(1513,33736451730),(1517,9776991860753),(1520,16245767637147),(1522,19899906073),(1523,8313700577473049),(1530,17557086397166),(1531,4294756899263379503),(1532,65092728),(1544,17350658477780),(1550,98321),(1551,15965241767977),(1553,4228728980262942),(1557,19094599697),(1562,32930613901),(1577,9023985629319692),(1583,2143574241583153836556),(1589,14661451063437),(1590,9024338374513288),(1591,50362933),(1593,14179207291023),(1594,17486887375534),(1602,17556538482335),(1603,34136996927),(1606,31721080973),(1607,31864463501),(1609,24204891813),(1612,17418832677012),(1613,8318657663948428),(1614,24205521631312),(1622,17624986626133),(1623,16040144767620),(1625,16034633436815),(1626,16447353732758),(1629,23398792854),(1630,27831131807),(1633,17556010557156),(1634,61955236),(1636,4257213654637769241),(1639,32265788000),(1640,27425327757),(1641,61953188),(1645,25546016830),(1654,13078079019652),(1655,8601302889474189),(1656,67192972),(1657,33738538638),(1658,16524545464485),(1659,65885834),(1661,17549286530704),(1662,6777678926927130679),(1665,16245767616140),(1666,17075108172456),(1667,31182098473),(1669,8456771172868662),(1671,98462),(1672,17280317884556),(1673,16524537583269),(1675,33477200549),(1676,14312745760785),(1677,17626457265823),(1679,11770663341188),(1686,2292234779155800126),(1693,31856872073),(1694,8386960789421713),(1695,317530398665575186217255588905),(1697,8390120671074351),(1698,1117201137924177419817),(1699,22994559117),(1700,37821063),(1702,27955369608),(1709,8493685769052814),(1711,131137),(1717,16791481905205),(1718,34423820409),(1731,34132786273),(1749,55655508),(1751,8918855859934362),(1752,8385307085921804),(1753,27425315465),(1754,53552781),(1763,16386692306598),(1765,44648504),(1768,14316640475275),(1770,9020679700910648),(1772,66125435),(1773,67196068),(1777,31174195241),(1779,13219680297102),(1783,17624996049468),(1789,4620003840698401357),(1792,4620287254184906813),(1795,8811378329066123),(1796,25854794034713),(1798,25199165),(1800,8742592823282888),(1801,32125832847),(1802,25543124622),(1803,34402799657),(1804,61429403),(1805,22992986767),(1806,2236405646243181450409),(1807,27836912270),(1808,26351310916),(1809,8667953517373066),(1810,8425243860378778),(1813,31855302282),(1814,31855302287),(1815,17626478013678),(1818,34291970741),(1819,104107),(1820,22183746186),(1821,51728549),(1822,8495681051632267),(1823,17143954770068),(1824,62215818),(1825,28506688165),(1826,17350657146940),(1827,27432946341),(1829,16930540704391),(1830,8354875116201114),(1831,32930613892),(1832,64309909),(1833,30648912525),(1834,199463),(1835,15828877659791),(1836,24203315853),(1838,16317162541221),(1839,34425133797),(1840,2273100447004600392871),(1841,17416687291012),(1842,2292092597885238331),(1843,62215821),(1844,61429389),(1845,17349582640293),(1846,16386434642598),(1847,24472538767),(1848,17419498512031),(1849,62741675),(1850,14312477325329),(1851,12393575687306),(1852,17349583166180),(1854,8882779749193841),(1855,25682597543),(1859,24198325389),(1860,24206191245),(1861,22852684296),(1862,47266868),(1863,8178677569393288),(1864,4511953607518925965),(1865,29986482867),(1866,4511425704496542861),(1867,17144231334569),(1868,17143951617705),(1869,53549703),(1873,8742592823282856),(1874,8742248823245992),(1875,4511425704483954829),(1876,27419548298),(1877,15828877659785),(1878,17626477194911),(1880,32122949261),(1881,28642218644),(1882,51734693),(1883,17625670871253),(1884,17625670855349),(1885,44113960),(1887,2183901135422660664),(1888,62740106),(1889,17075106320552),(1890,2365785726222466402504),(1891,51304494647),(1892,196477),(1894,213885),(1895,27961935952),(1897,34291966669),(1898,211839),(1900,21380014731),(1901,6167317657489540),(1903,5588619562386745881),(1904,27425315460),(1906,34426684063),(1907,34290893471),(1910,17556010027183),(1911,17556950048415),(1913,16797136956100),(1914,17349582640361),(1916,32805067465),(1918,16796599294612),(1919,14252096437905),(1920,16378089732143),(1921,8460567150432424),(1923,28507712141),(1928,5107104291511320),(1929,31320002725),(1931,8668436842238614),(1932,24206058496025),(1933,14252499091089),(1934,24204447889481),(1936,2183725623458164249),(1937,17626208774837),(1939,3970782161138707109),(1943,14041762306697),(1946,2183408072502833207),(1947,66446017),(1948,4406377427798072),(1949,14317183640199),(1951,14595956746893),(1953,8811239547181722),(1954,17419644021429),(1955,5912987796190301192),(1958,17419646130381),(1960,17555867406990),(1961,8386479753870990),(1962,17626208786637),(1963,32796657811),(1964,34291970750),(1968,17557487739597),(1969,17557486927023),(1970,8319276140536460),(1972,8493679984059018),(1974,33886689996),(1975,19364385929),(1976,30645766805),(1977,16588409740424),(1979,28497488530),(1981,34291970773),(1982,17625670856809),(1983,1118157698753278025784),(1986,17557084275375),(1988,18281157157),(1992,17557486919327),(1994,215881),(1995,34021169307),(1996,17555867385489),(1998,12956179180864073),(1999,16039743163012),(2000,13237654554439209),(2003,34426185931),(2004,2254868677379134655029),(2005,11761417921008710),(2006,14539889450458701),(2007,25547069087),(2011,27971623559),(2012,5984586550283639364),(2013,8177645567419016),(2014,12599194104974),(2016,16448428265094),(2017,23932512403),(2018,4348800023405075594),(2021,2190180382461434609295),(2023,6677217972756),(2024,17557489016479),(2025,4265084945980945),(2027,8988395661241998),(2029,27417975428),(2030,16588827087505),(2031,17350254516970),(2033,7754883076790411),(2036,26267917515835),(2037,26881366665),(2038,27955371141),(2041,73793),(2042,25546276491),(2045,17135757513375),(2047,20036262538),(2048,16245767606917),(2049,16106311741099),(2051,26267915417135),(2053,17557083483807),(2054,8389854532038313),(2055,8777501914781349),(2056,34273584287),(2059,17350253193396),(2060,14389802781321),(2061,2051487105161052909223),(2062,31862131341),(2066,26881365641),(2067,8176540945817732),(2068,16524814698700),(2069,181071),(2070,28507736741),(2072,17626477228782),(2073,34291970798),(2074,17556950077656),(2076,17625670345385),(2077,14041762306692),(2079,22967089928777),(2080,16864778488461),(2082,17213353486002),(2084,16383207118025),(2086,19364911748),(2087,8883743705385140),(2088,2290930479855857177),(2089,17480430476334),(2091,28096404105),(2093,17625670849193),(2094,15967526408840),(2097,15967526408868),(2098,6020791612624900655),(2101,678095970094618283689914902),(2102,47259700),(2103,32123737741),(2105,17349582608037),(2106,2328621563323759043738),(2107,34426180325),(2109,17555861104815),(2110,17143546867375),(2111,14312746809361),(2113,2292234986791676472),(2117,50412640),(2118,17626206423733),(2119,15831159361167),(2120,14250474810513),(2124,2183901960056381496),(2127,29980716206),(2128,31856872068),(2132,1173497824663765557310),(2133,9024342813431977),(2134,14321480180360),(2136,32793761908),(2137,16383072353937),(2138,44648588),(2139,16588423123601),(2140,51035544123),(2141,62740111),(2142,17556546639550),(2143,34290095759),(2144,8988608013636778),(2147,9024756204002475),(2149,8388202029718660),(2151,34139075191),(2152,11759152459979278),(2153,4511425704497856147),(2154,6505733887642307588),(2155,50675246),(2156,49888915),(2157,14175569232465),(2158,17557086395582),(2159,14321487258247),(2160,15969947823752),(2162,1173497366922792041531),(2163,8494304110138001),(2166,2183407450398947383),(2168,31856872077),(2171,8495820638098089),(2173,22832772655),(2174,11702210941977),(2177,11765270238502474),(2183,2051487103508289498246),(2185,61950092),(2186,8918235100058308),(2187,8493823476189841),(2189,12392500370052),(2190,8883537143519924),(2193,17556950080692),(2194,16797136145029),(2198,24204447887437),(2200,24202298040397),(2201,15958114345532),(2202,31856873637),(2204,34291942047),(2205,8811377792983181),(2208,8175923277681316),(2209,8812409392309419),(2210,62740109),(2212,31853726340),(2213,31853726345),(2216,18810697745),(2217,11704360836745),(2219,55650955),(2220,32528492181),(2221,16800080816804),(2222,17626208783053),(2223,31181576296),(2224,15965778661437),(2225,31183161448),(2226,17276559788172),(2231,24206058500176),(2232,24206058496073),(2234,24202299088457),(2235,11278062211593),(2236,31328406153),(2237,14247790450827),(2239,34022468292),(2240,14321486209675),(2241,8178469798251177),(2242,22995357327),(2243,14663736976548),(2244,8775843361131652),(2245,1118157697169370673174),(2246,12674016471191592),(2247,16447352950406),(2248,7049397632553526),(2249,14173287538200),(2250,32262667376),(2252,16035036089990),(2253,23395353134),(2254,16448428265639),(2257,15829951401609),(2258,16314620021413),(2259,16378768200327),(2260,16036109831814),(2261,8139638313653380),(2262,50687663),(2263,9059457927859368),(2264,33750599818),(2267,17556950052511),(2268,9059457927827623),(2269,9058976331537544),(2270,32139992228),(2271,8811378313599627),(2273,61164169),(2274,9059732266254505),(2275,58542220),(2276,16036111405223),(2277,30645766797),(2278,31316855437),(2279,45700749),(2280,11980184308365),(2281,31853726349),(2282,11770662554756),(2285,17693302668408),(2288,61980324),(2289,9059251231756456),(2291,114340),(2292,25305574333520),(2294,32128194186),(2295,26887408265),(2299,33885641449),(2301,8988393650863758),(2302,34279874207),(2303,8387168023956622),(2305,2292234987869616190),(2306,65397441),(2307,17626208524469),(2309,2217904083270107237518),(2311,4548370463685167252),(2312,34271477380),(2313,4265088844609609),(2315,26267917517371),(2317,8248834508279973),(2318,16588416033422),(2319,17551302418065),(2320,24607800974),(2321,4259152931308787340),(2323,28501158532),(2324,12531281242258),(2325,28398221296187),(2328,9023993152580152),(2329,16793897839164),(2330,31726848068),(2331,17074032578728),(2333,17557479561867),(2334,14183081222733),(2335,2374991083310519007424),(2336,34421950605),(2337,2272956331814239162006),(2340,11971014608316953),(2341,315037362395735456014411004982),(2342,26199199117886),(2343,4331843775197945998),(2344,31720020613),(2345,27835835019),(2347,4638583953396432543),(2348,4511425016630686861),(2351,4475091667943983),(2352,8671741968487078),(2353,34404333103),(2355,8388202044415633),(2357,17626478008540),(2360,8883537143519956),(2361,8989227292389039),(2362,66970305),(2363,24202298039885),(2364,62217387),(2365,17556950050991),(2368,17350658451109),(2370,8987161398162573),(2372,17626474049183),(2373,17350658479828),(2374,17350658479796),(2375,17488635882218),(2377,17350657147575),(2379,4006810749039628455),(2380,34157491941),(2381,31856872085),(2383,4566455298993501326),(2384,17074704208552),(2385,9058972856847502),(2386,1173364702432691474763926),(2387,2051487103507484191878),(2389,3736100264967216262),(2390,33864349793),(2391,4186954599251923601),(2392,8671741968469127),(2394,8742248823246024),(2395,31327619725),(2396,12599196731528),(2398,17557083483823),(2400,13237654147853849),(2401,17557084270255),(2403,13378666917823035),(2405,41468474),(2408,13237652943831607),(2410,65073169),(2414,8813030684322482),(2415,31859496607),(2416,8495679036007052),(2417,17069303452184),(2419,17488635880619),(2420,17212540022453),(2421,33886691565),(2422,2292127780511710255),(2423,26130208045115),(2424,4405824175496735),(2425,62215835),(2426,1108826099373922340358),(2427,28493292685),(2430,15829951401615),(2431,131168),(2433,4638654321203183785),(2434,3983406231753257),(2436,34141723711),(2439,24459379257),(2440,4566453168409228433),(2442,13755324074554),(2443,14592735267477),(2444,10281334062729737),(2445,14321488044679),(2447,5987719060522049101),(2448,4511425704498371204),(2449,25815449643),(2451,8953350879502959),(2452,31998188233),(2453,9023168515707452),(2455,55405747),(2457,16383207119502),(2458,34136949311),(2459,16383072362129),(2462,15896924983431),(2464,7226434788877),(2466,16931750506150),(2468,16455824417484),(2469,8777498014091400),(2471,13378667732580412),(2473,15902170780814),(2474,26267918588990),(2476,17143540566152),(2479,8883330581113012),(2480,17349582637227),(2481,8883330574543013),(2483,62215823),(2484,4584540963213748365),(2485,9058976347293836),(2488,9023792653376197),(2489,8883532701166144),(2491,17557083487415),(2492,24199899780),(2493,65887403),(2495,17557486923423),(2496,26887657097),(2498,2365785688831270932647),(2500,45700751),(2501,33855423041),(2502,28507685469),(2503,21247109770),(2504,14179604701327),(2507,34139102271),(2509,15964965992489),(2512,34426678943),(2513,17626476928171),(2514,17556950047915),(2515,66945695),(2516,50687647),(2517,8602973934139),(2518,50683551),(2519,12392366938244),(2520,9059939213194382),(2522,4404040385506124853),(2525,8527906587098770),(2527,8601230931712085),(2528,17349582627469),(2529,33317503553),(2530,8883537142995668),(2531,32241664577),(2532,66450113),(2533,7258853519696414),(2534,12529940123279),(2538,26267917540414),(2539,1108825958292836601350),(2545,17556950848169),(2546,17139791915668),(2547,9023791847809191),(2548,2291987044768715311),(2550,28366687287),(2551,26267914632251),(2553,24607800977),(2554,34288004767),(2555,62995568),(2560,16589222919825),(2561,16593392080073),(2562,55624281),(2563,4620675443810980007),(2564,11704628443183),(2566,4566454199212137643),(2567,37797953),(2571,16383207087243),(2572,4493411031109430934),(2575,43063434),(2577,14251951205521),(2580,66976449),(2581,31736814756),(2582,14317177346187),(2585,66658430),(2587,66665598),(2588,8918854247750298),(2589,25954172462),(2590,65057305),(2591,7473132545280558),(2593,2292129433133546552),(2594,17418833472196),(2595,17281662946454),(2599,17066905072180),(2600,15958113821244),(2601,17557489020575),(2602,17066873090585),(2608,17480698911902)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29847,get4 s29847 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29847 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40a4e288ea30e1ee431b0c686e11e6d51a18695910c6ce7e0c6815201a81563649a990c6c15239fa3a601a81567eda1e22d999a26da8cbe5a1a0529e486e23cb8fa600b86d2086931a43a894e4be868212884da0f8854e1e69e0e4bc977e05b93460c697f14d1e3264ee50eb0448ada43a933327893054c6c1122b89db227a93054bece7e01a9fb632f8b6640ca0521b88fa61d28156044811a668a8c201d93aa38f9e0e6d797125284e7f73392fa32f931a5ca8a2e1b88f363c98f2e4bc911a67792e201b8b7e1b68e7e4e2531b4bea79232f52fb9029e6e5bb9eda4c692fa9d4932b05a86e14c6cc4e77082ba0198b5e4ba52fb79b81526da972a28b86e205a8d926a686d20869d520ba92ea91493092f4c78e2f4517f13c9d19107d17e10799160a997d145fd17e74591c30a9994945fd9220a997d939fe46639f841f107a1f939fd9160a997e626097dd38fce3e65182b25f14e3f0a982aa60249f327989f24c14bf35d89766726446339fa68a2ec426311896b903ec16a0d28fc638b8abe097826225a8e3e2fc83f627589ee1dba88a470803203e81421438f26417884228482152fcce3e0fd825e05a9ca22c685e25fc903a2fc814267a814d2fcce3e0fd816a728853609785e240e8fc600b850e2fc8b1a2c28cba59fa01a8d6a88a35088428c04bf31438c6a17886d218c97f205a83461ae96a21288cca05b9b0e3948f6647d91922fc917d41ac8ca7f5903a8c081425ac4e3f0e0838aa30416b669816a3cb906a3ec8fc238f92fa5bb87f64b9cbee178529b0f692e538fd9a641a8fc23ec816a2d78f2e28ba16a5ca8e3e38d929a36d88624b79d4e90752fb669906a3f0816a3cb8a2e85a972a4be930a382913a669972a28b816a3cb906a4be8fc23ec8b5e3738c6a3309c9a2a7931a4ca95d2573a4065fc532b592a35a583531b669816a3cb906a3f0972a85a8a2e4be930a2d78cc26da9c9a2668076914530b2d7a23a8279d227b652fb17892fa85a81126da82cd4bed06a3f08fb2669816a3cb92dd41ad9a605a8b5e3cb8a2e85a972a32f96ca4c1906a4be8eb67088f1e9e252fb85a99a605a8f2e32f88527678af28b189fa9fb506b85a99a605a8f2e32f88527679fbe31196ca4bb8af228b972a75392fa9e29d6670890694bed9a605aa16a3cb8cbe2149d9e2bc8eb641ae2c64c289fb35692f905ad9a685a89fa4bb906a28b972a1b4816a7538a963dd8f2694c93054beda6a4be9af14c1d2ee726a0ea32e8f2674852fb10799c927ed9a641aa16a0548c9a2188fbe3ec8a2e5ca92fa155854a27e9d4d4bed2e246552eb155850a465506b4ba85564ba8a2e85a972a66986d215292fa3ec8fbe362906a7b6a2b615d80760fb83be51c506b0508c9a41a52fb85a806645b99a65ca8a2e4bc885e5bf92ea5a4a5d6949a2b541ac9fa41a52f34bb8cbe3c9a6414bad2ea74652ef3cd886232f52eb85a92e313784e274485094b7c7f62fb466f00b8672965a55a6c3866e8cd52db5079d194b5e2ae2df850a746466319889c51bccc822aaa42650c416b14286f1058c16257f816a58b4ce7339982923cc242136467f4b5a1b623c959d0a3c28e19f96e14b5e1b64ce46f315586f10c1c4162c38b260c152d327589de02d52cf3c9a0e94b2cb667b852c707693294afd8a663152b72ca91968ad8b267b6a8554aad8d207897d14a6deda93852773138b66330415b04ba6f605652675b2a569474d1d26ed525b0459edd494dc56003a14148fe4f266252076be943e626519746581d283651ef43d94bd465d0f646594bd477c8d27dc51d3587a1e25a251974c19e6e1b88fc23ec94da53794ba53494e200d8c8e50880760e794b545cdbb672996893d8c60a1008f61448ca2e8788df5204cc6a20450f743d9389246c902246890e23a94c64c694c278d94c9433d18646690e244da0ca2919e39430ddb2318903942bc0ea22046773568675156cb0e156420f28d820d41fc0267114f8f01a8f8d418d1de10f502f2aca1050a0cdc6973422f0a0822d40acdba0ae4fe323890cd3e3c4de7d4475725d87553d6e64e00b4f130a583913abceaa3ab4e4798a952138ed2aa3524e1374597d137dd73e5d4842e5db47172c68b26313871537cdc768a4886d37ac06a0179ce9379c50e71c99a536fcb1e2c29c3934fc50e94da16934dc53694d4d2f2e6a7cd33ee72230e4ce760c842e5ff41e75c9975210e976d075c1d660581e65ef41f33399b19075c1d607c4cc76078cc65f44ce710e99bd331c43a6034c8b090854d30ec10e02980312fbc0365fc467b2e386792f6ce161554b7763794ba18294bd283ca0e4464a4f85d8215290e6ce0844a0f2af9e7d27ecdc63c049078c49171236d5824cd890623696e5228d256550489b91e8906234a1ce4cc482b556955654f954a3d69541194cd7a8058fc9193cfaa2da41e707797b1075c1e607541f307c98f512dc4b6194464b0169d590f5d69a0f599ad190d6a20c345db2129195173c4a615d84a1) (ReplayFast.packedGroup 6 0x7c9ae508dc2366214af33d38f464248fd1279d1ce3d946ef39685b6377902e79c87fe1bb41ab06aa195273c4e6151919526bcf223c0413b4c9813a54f498f040a76a46549272809bcd247c366860836e3e247cb28e8ec293086e91efca6e31947630199d4e2aea44d1c5c1167ff92e90a2c06a0a2470b15291951bbce522d0459f2cf8b3a2cd9be9114d7ca4bf43878ab936d05edae26039aea1bb9a11039d70a5d484365c9408f3168c42669407b0e1807a0239d6a1ef853a05e976d01ec76224789e227387ca023807a25aa05a2dc8a8225c89762798a6a71d845203983de1c2859e6a3871670f88720ae8caa263491f27889ce1d887ca0e1808e25aa05a2dc8a8225c89e629a8e363b49c7611483de1c29a8e1c588720ae8af22ec4763023896a816884621082290e1c7620e1808e25aa05a71d845237d9a8e08a43871d8838625a808e81689e227989ce21087ca71d870a0f78afe93c8af62ec47631d887bf0239c761c28bf62bf476325d8386023807a27989ea2c08df68e79c7668f96063249e2d1c2c96a5cf8df61cf9001114c9e22738942957438725d8972136808e75a854e01e891d05ec08e71d8c6a01e896a8168b7225c897627989ce37d817a5c28846045976200c83861d88c1a0f8867a9f69a165de422b5c2817b5d484425db408f0238072247408f05e892627889e627a89ce1c28b6e14e822a1f1975211489ae8e5973e37d974a5d183e2307802a02385e616393f24f793ed114d75227389e208a87be1f189265c29002110973e390976d08ac17a1c2853a45697465d48b6e24989e227989ea27391568e183de1ee9732163a7da9a4977a2ec8afe5cf9002179845208a84a2590515b5d4976e37d844226b9709390cd8e68949af24999a11c2c92a5d4896a109d546182952105ec9ce109870a05e805e727a14245689ae47b417b27389e21f18b5a1c28426249897225a9e264008c1a307973e3909a26123817a551861e533417b25a971e05e93a5456d74a5c5851e5e0442724989e22739cb27298b5a10987c53d7cb5a72949273d7893e2498a8227889e629a89ce47988762d992b61f1915640083de5cf8afe313a0e6263cbb2263915a35084861b452b72d990025cf8afe2fd9cb9479cf5e21489426a38df543bd73e400d70a10a97513d7c9e227387be356e3861ee498f2a28a862a089ea29a8b22687894276c82ee062898d301c96a93ca286301a5cd322c74a8a145333648d8a35e8c8a0129a5e698853269a4c8b012842a6b99af214c9ae92beda6210a9ae9144d876144851e6174803578950a16d93b51e6d58604e933919dd0ee85a44c310a9a4d0c6c2363569af210d99c908ddae610d99bd040d2ea7ab8236138919500ac31a32f810200a84c2364a4f2720800e0489292150c21617845332008675130c02a313831a3308b6604099e1116e55a573431b1b8802a3139e6e32e8b4e68990320408fba8af831a198839f96f831f1a3a4f10c6cb4e31383031b4a0068a08af900ac31a79b802907dc302186853100ac31a1b88d92362845a2d984c20408c6a1b4802a0c7987a6b99aea69481f604290027109c760ec844a0e785c2100a8750e7c9c611285e10c7c6d218c86e23f0a4ea0c795ce54995ca5749586926a1710c7c39e563939e00d831e4cb439f01d8632150a8761e6a2a217095f64d8839e4c7479b087a3de520a47a5fb45432a9a5966c3a55a3b7839e925402b1b88fc293a86d6087805e455836211282a201d879a1a2802a965861a956402b2a982160878092017948205fa47a00c8aee15091268589daa00a8c8a10a9a5d322d8be61d46d71b585c1146cdde85844c3130831b0c690325a18cbe040a16a5a28b660088f363c98f2e0aea05231285e232290ea3d7851943ae16a892807a01c90d710886d93d7c5e285a83623d790d6090823215350d785a906a1b6826a108506b39f88a93d7e0327cf820a0fd80a62264e7f2758a322538f5e2314c8b04097425a1903285a8b660ae8c4a32f9c9a6d789761b6a05a7bb8421146d68640ca16a2d982ba312a052085821e024805e03c83622268bf214696b1226c11e284877332282cd116c10285a431b32fa2722b890325a1810285a8b6600882ba81486e21b48f36a1d868e0c69e025d49f950c6cc4a2b8831a5cf9a6a72682ea3d69222927431b2b8842a5c29892726845a0ba9851040c1520c6805605581022268ae276c89ea1dc489b054831a081810232f90325a1805605581126d98e7e22680f28e9932939fdd9e2d982ba1b88f362fc489b0c68056055a7020409b6a5ac906a2b689e21dcd2f21b841030c68056055811a05482064059b6674d813631a9e6e5bb86e23ec8d7a3f088be1b48102878a3a60f782a203c84a201d87721ae807618c9db2a1d868a2779e021e6889a2a98aee449912a76a90de00a90d6207a19e47987d656b4103054831a0159b661b886d23f08d8a79b9eda5bb81560819b6a74d816a1a1929276ca7762be92b627789fe)) (q (ReplayFast.packedGroup 6 0x18c8c9e3c980223ee831e324a006997a28674986da15088ca17897f20d3816e6c38aa273243130039c8243a41c70048f36018802a02690ea85081c607dc31219d86d9071c06200a80123cd8fbe3e990ee5d08c9e3c98832210905e09084da2c784d21a3a8760638d3a07181f60eecf5a69a41f710085c1004c06200a809a004853607d885671d84223f083ba735a5d68398c465d090ee23c8521108c06207d802a2158422735a5d68398c465d090ee148824294984d9108c6d201881f671d8d7a108897237184c6721844a14c831e178453300a88565d085e21488532a1d44c71088dc600484c625c806200a809a14d81f61b48d7a3ec884220c885677e9d26021a286134853fa1d818e14cc2ea144c6d678044d30b3811e1504423018802a026801214d81f671d86d23628d7a210883244e8d0a1349dfa73683de0878421134c06271d9c861128423178868e9dda72231843bb9f29d327214397476987d07dc06200a80120c485360268b661b68422313a0e607d82ba35e83ba313a00693c839612743bb136802672043132ae92f507de5d63648fc23ec802a31a9c8204892c22a78aba1b686d218c831e085845a0c481f6377a40683f9349004c06200a809a75aa53689aa1420ec800e004a5d64659c82858851214c9c41004c02a018809a8508ffa004a53675a84d2435a142017a26a4bea0ba494409b7288dba14e8f2e9b19d6a1bd406301883ba85aa2263138f2e00a8b5e7ef902a3f08d92608809a2ae92c272043bb0188dba0ee8f2e1b4a3ce733816a1a5a7762c087550eec6d26698116079a3c20188dba7349cfe324a3da317a39e14fa3fe28a84da6da8c5a1f88b0e2a6855a20b8aba38d8eb63eb8fc23d9409b9798c4e00a8aba25a885e20c88428e38a9a3c98dc630190a1018d1ae00a83ba2ae896a4d1806205a8c4e0269de6274932a371a285026e5e62178832210a38e2a685e26e899ed018c02a2ae8062979831e0bd82f27d78de2277872a77940632b8802a77c8aba25a87f685a883a21788526779de67679d12019a7524a4a2b21b48b1e2c98dc61a5a8760219c0e1d882ea18080620868d4a02680de7809d868b083be27e947a00d802d0eed1ae4d193521b492e2733816a6e586860eea89e131935797b85554d4d34646ba16a1b49c820c792d54d1d1ae3ee8fc297586d20ee816a31393290eec6860ee532b1b4a0060ee532329da2854b0c1167f152736cd99ce10e9af5490e2ee6ae51af669a22648f9cd22c9a35a0ee51a32938d9d447c41a351a179432caea72b8209228d0ca53a948e2289559432c32248493864e892564e34f7b3b9a5d9148d05e14848b33de88b1400ccca8814dd31fb8031370d52618e94a134cd82e7c497d5348ca2228793b133dd32a4e347e71f99b5d31dc2929bb818d292cd5262444d79bc8616171412731d8a4a0d18dda04984d531dc19631d4a4b71a808e33da37a97596ca77a8dd21b983ee03780ea0668a4933dcfaa341924131dc4d61a99fa27779ff634891aa8ad8b1232d8ac76698a538a2a225135c3463769c6a13586a67778d320a4929e46aa7c64004a4b7e086a20a58339135dce671a834637682924a7888271a83463988ae23e08f8675c97ae2b1a6425a241271358e622b8818a05fa1767098a4a0d1829200c888271a89760b18f823e19d720494a4b8a983e9135c6a28089ff60a58882447a1b242b82fa0668dc213583460238dd10d3c5c20d3865e31d834e1978a4a3ec952a5498fa654c8aaa54b8c8290995164e48076a2a9ace00aa4f22509b966b182be23a91a1292c34e1979526772a5950d3c34e549a79254ca40a54a807653993922889dce54d8a4a39696c2696a75a9cb46ef32a8029197c5c233d8a52546952654b8a1e54d80765398e5a79b95324e486ee0c286da50a9272197948a696944a23d94627ee951533dd52654b8a1e54d80765398e5a54a8cf64c89392965a8aa46b932e5478cd223a9e424b095163739df21b68aa2432a15146bd52a2878076539951a896912676a91ae86b4cf707485c1294d52e1fd85c200dde6e00d4a4b1708a4a545952625093929658a224cb8a5233d9291294d52654788ea54d8cd235380765398e5a1978d426969bfa3ee9531292d53654980765398e5a1709392965932e5478a522929bb29f49ce2522532f1f7892e066a1be318915208547932f08a261e4532b0c894fd4c6c01e36c9c29147c51e51952fb362a0e54bcc01a0079ced436d52657495ca55a8ee6a214dcb0658c61163d0da2e2858e3728b9a0ae52b70db8f99479c2322a651cf5029441456cc1e981509386c9a1d421e78657244eb13a9ad540be456549451f53a836a52342af6b880466bd994a91982ae147825a42185dd400c94e5ac9ae52cbd19653544ef2cb91ed13ac4ee14784ea6ac44ef65584ee650443f2ae843d3e2d86a1434f675a5802d319cde23184b436ce9b423559b212c0cc463c040b302c80aea0ca52d2bfc3de8d14af756a88e255d41f3) (ReplayFast.packedGroup 6 0x63a8760b783023ef8f2e4cf85c210080fe63a9a6a335a8650c0c6d687d85c1094c2de00d86d203e82521788e861b6802a1fd844a116a78a146425385a8b66094801200a8f363e98f263278f2e43aa1628508e8e15380da8ab858e1ae42df3a180361b4825243b974285a80fa00a87f600486921a392e61788f363c98f2e43aa1628508e8e15380da8aba3869c785da087425361d84c26ae41b373080960fd40fb06c802a2ae803603e8c4e71b82520b78cb65b290a277a9166254839e0c086610b7c036094a38e00a80fa2ae896a3c9a285094c02a03e81b22ae896a00d831283985e23c98ae28a140fb06c803600aa16a2d980fa850843e3fe8a363cba51a32d40fb00a803685a8b665d081b22ae896a1fd8012094a7ee17880fa087821601780921b482de83a82be284a7ca4b9869213484536b99a5e10a98850b7cf263cb854e22687e618040fb00a803685a825217881b29fb8b662ae896a0048c6a2328842250892e58489da2828a365fc82de3e98f263278f2e008993296e90ea1b4825e0ae863203e8bb68e19db605b85226c342df5fca7ee85a8b665d0802a1fda0ea0af92e611692662a58f9a03686922f085121bc9625094c03685a81b200a82523ee8fa63c98c9e3cb871e00b818e1b485c2a1d840261ca86633584fe69a81da4b18d664d08bc2698425300da16a2d9974206c802a2ae896a83aa74e00da16a0af802a14f86d106cc03600a87f63ec8fc23ef8d8a36481b285a92e606385c21b582529d482de4a486d287da0a50b7c05e0d19bc675d425385aa14234f805e37a845106cc02a1fd839e4b940db2be988900ddcce00d81b20b782521b48fba9758b0200b802a14c806a05882be03645331a180122b8802a214885e28b9d9e74882c614ca5ee15184e6246879d14cc4725bf8e22743425300d82de094802d0b7e74e06c425306c8ae200d802a20e88620048fc63c98f2e09482de25a99de6d79d4e019a6f206385490b7cf2e3c981b273380121b6853215082de09b45432b8802a2148862217801224a9c0e150818e15484f2534454371c867e76745331b68f2e3c981b22b89cce00a8862217854224a932e7039c727b7841e4ea425300d8fc63cb8f2606c8ae2733802a2148862217801209485321b6854224a9c0e4cb9c72767855213c8919150c06697ba2ae05282c698845332b88862217896a6779de675389d646c425306c80363f18f2e3c98ae2733802a2148862094896a6779df2753886a0639d9d094dcce00a885214ca1e209b9d9e23a825114cc1b200482df152802a01a81622ab814906cc036733802a20e8862217801205a85e29fba1e28e981421b4863206c8fba3e98f263cb854e9c7808658486da97b89767a185321509b0e0c282de4e8454305b85e114cd7f2178816e1b6a5966c38aa29e59cc9148ce523d689e506cc02a1788142733816a8e9a1e200da7ee214886211682be06c8fae3a1866e19c9e7699ba596487a80a48c85220c293a106cc036733816a0af9cd6116a5d61b4802a1788142878a7ee214886221780123f186921348bf29c7936e58489d628281b21449442148e59648c9439144c45a144a5960c292324e844d311685e21fd84d2144a5960c288ea2b9890e9789e21144d4a20d3861a87d44d351088ea243943a994943100dc02a1fd8fb23f08fbe4b986d235e8fbe733802a00d806a05880db826842100dc0127338fc23ef8ae21a184d218c82d200a8c9a35e8fb221488621fd8a2e76789ce6e5854a9479d4e74880363da80da08c8ae6348a5ee2008f1e33b44d3448a1e246589ce2ca80669bc9309131c55245f444b3ec80350c4c01200a9c6e338a0e63cd8f263cb844a21084c60c4a141131c54e720a2ae04a8086584444b9b382150e5c0760a841f714da62d026cd8a35ea56244e40130268242018801201a811200c802a6a482ce058cdda063409b004806200a809a34d8862677885e20ea1e28e98b6607d84be05886da24a93062a69c9a3ec8fbe9b4416300a8862677885e058801a01d9a9240e8e3e4ea416327d8ada2b891524ef86da01d8396058933907dc012018802a0268d3621899de2178b661b6892a11293063ec81f5112cade07dc06200a809a0048862214a3a62d9844a07d8fba3f089f200b9cd674b886a2fc444b00a8012214883a0188b662b6844a99988ba35e9331112c06a405a09a063a15aa3041f7018802a026801234d886267786da217806a8e9844a0439016826818e1b4974e0fd8d8a3f18f261ae81f65a8444b0049cce004806200a809a34d886267786da11284c63ef84d107dc1f61d544d300a8012217806234d809a2d9a65e07d9305131c06200a818e4b7444b1128fc635e8421112c0120188b663ef85e22b8a65e4c1442317886d2144a8750e5d8fe63c898263341f75c69786260975d004c0121b441c70e59add004c0123c980623cd802a026831285084225d090ee07184be1a181f621084d24174423018802a02680123cd83128508fa6))) (q (q (ReplayFast.packedGroup 6 0x1a38b6e8e5806a0f78c3a42593ba4e3834e4ea840200f92fe0589d36055939e046925695593a100fd8e207897f9007c01214399a60058b6e8e583b261a84de728853a373801e2ed83e28e18eb642597f203e994e6ab85e207482264df93aa2b58076287938e0a18e563a591ba00f8ce615797f500fc03e09590223fd80ca035874e02097363f740fb8e18b6e8e583e20ec986a1379ca214e86be03e9aaa6ae9a12652837660340fb10b9a02693992e5fe837669240373ef844a3238459007c01214399a60058b6e8e5986a37385e2028803603ea7ee3ec8fc23ef92de00740fb021850610b8d5e6974087a289ae500dc0a2178803600499a6005850e61a86d22dba3967288df608183f6425808603e816e251892e9fb8c821168fba3e98f223818a3e5d5882e80d8e8202b8f1505bc0121438df6669801600d85e202880862dba39661a8dce01a816e0078fc20a3416f3ef8f223cc894e2b6a641021c20601a8942252a05a0a3815604681123c88f32021a64227b87c5028c012028801503ec50603f845a3ee8fbe971a7ed028daee669850e61a853a6999aae179834d00dc0126698016143986a2dba3963738e2238b801e1fd85e21168bee3ec803500acc826bb401f11686d218c81525fc801e3ec844a0a88aa6323a4066c3401f116801205b4017004850e669806a005801e055802a75a86160bf9c7e05380fa5fc402b02886d218c801214399a601a801e055811a0449fb66da802a005834a0738bb60f8a3866a688ca365a56e0a782521a58686a1d82ee00b8fc6a0489fe30780fe25397063328d6e4619daa47595e90a7de8a2af8ef22cc9069094c1ce004850e669806a007815600aa3866a68d96028834a1b4811a6da9d360058df611682529498fc60a78ade3df8f821e88e7e9524253143a56e36599a68e183e20d2806a7ed8fae28d84ce307961225393d629ca08a03f82baa0487be34994a201d86b9073c012007814e03e97f23ee8fc2116816f0a3825103ec01205380a21b4863214399a601a801e055811a0449fb674d802a005868e1a58686a1d82ee27789fe2808ece57980fa0fda556572865e5698f7a56340fb01a9fb605583de03c8206a049c8e8c0a88a248964d028c6d2004850e669806a007815604681127ed802a8e580228e680fa2c28b0e053868e1a586860bb83a227789fe2808ece0b7947a6ad8705007c02a005801214399a601a81620079d6a0bf96fe05397f1007c0162ae8012669802a143806a05881421b4801e03ea386037814e48797f1007c02a0d480162ae8012669850e01a816205086d203e801e5fc8fae3ee8fc24879e7619b401f00499a600a850e01a81621b480fa0d286320d4821a057801677c81421fd8df63a1844a0538c222e58d66392839e0289dfa1539096274801e00c81ce12f869205ba5966c39fd247e937e40d938d007c012669850e01a81620508df60079e760ee82ce92c43bb3dd86ba01d93a9028c34a3088b920f8853618089922e19e76028a13e952439f00499a63a187f600a844a0059df20538d66143806a058a7ee1b480fa2ae814226c86121808f4e79d845a1348c826c643530058aba00499a600a850e01a8162050884608096125bf89b25fc86021b492d203e83e2053402b0058012143815277c80121439fd61788012669850e6359c7204681120548aba01aa09a37d8ae2676868e1a5a8760bb89de58490622118986170840200a8d420ee402b3ef84227128e39005c01214399a61b686d218c80161a58686a1d835271ca2ae170840214399a601aa09a00a9a4e69498e264b86d60aa897e25e8fba3efa8664bf93aa4f993ae33581ea85443531b6850e669806a0589e0e816a4669df802a10b91690c0c6da2ac8f0619c83029659b0e332a5de764a7dd005c01200597f23ee8fc20c7c45a00de7ee3208251005c01200a85e200d86d21b699a6143814e377a3861168fa63efa7ee0059e0e81690969df8c864e74017669850e0538b5a0f88e8601a81422b0831e3d38a8e1d28bf628f9c8600588662e2820212886b900adaf600a9b350c7d9a63a1814e3608b5a2e38fc60c4c74a7a6403700499a61b680361b4850e8e58b0a8e680fa1a386860e88312683806a783816275d43134058c6297b40fb14399a68e58b0a8e68022271845a03e82536bb80ff186834d03ec0fa10b9aba6ba9bc60f19a128d186822ba40fb6948f0a69b403700499a61439c76008806a1b480fa3798156058803503ec50e669806a0d4854e8e58b1271d8022009a77600dc45a9dfa4663c2802b10b9a6d004c0fe03e86d200a9c828ab831e313803600485e20c489ce7ef84c503fc6d200a831e72080fa00d8fba3cb85e20c492d500ac03600aa16a03f82523ee8fa65fc818e96a9341094c0fe00da16a1b480fa00a87f6094839e3ec8fc204c8bed0e7c25285a802a0af82de3eb818e116830300b867219ba596a02923299b968d0b7e4ae5fc42531788302a1d40ff00da16a094802a1b48696) (ReplayFast.packedGroup 6 0xa7c10e70384a63dd8f010a6cb1e2d78cc2218883a3649ca27338a2e5ca80663ab8faa0a689ae7038a9a08c80310a6c39a026428f57b9b5d0a1d55e1829bca6f5a4c6a1f88de5af957d095ccaa01a815604486ee57b81528e98ca201e8c1a85b80f22529cc61599d2a1d78749094c60a6f5a4c623da47a5af9491093e17608642433f29bb5089cfce6ed420f3f59bb5073cfc22c8403700da22505bc4e21c240371c599a5000cc16000a39a4ba810200d8eb28f099a6079a5ee04599ee305a39a4ba8066040803205b91964bc84e105bc1160199d525bf8aba92c82ce0c18f1205640370008c168e6803675b8e5e39a80ab8ad898d00dc002305a39a4ba810297b40038898bfa305835a01c80367898d022d6835a0039c7659d850e12394020c199ee1059d8239aa57a2c6800228e8c123b286da2ed8fce31c958256d93a63219991000d2062d680360d6800e789850e0c184162c68c2a500a0fa57b8e6a7609c6e71d848e08a8d028e18d963af800205b8b8216489fe0a588b608780a900dcb5a307850e0739c86123803625c8b26105800e0d8854e37184968e1850e105812205b812a009800e1038c1e3059db64cd895a25597b6a1c929d05bc1d6084933500dcc1e0739c8612396760f883b28e18e8605b84ea153966a083966e00d9205083c60a684980e6aa855e0ab416f1438ad23178b5a19e8c1e0739c8612383e28e192063ac820e3eba1ba85f825608984da009840a1a9816e4f142271a8869e57e93d20c2965d083e3863058c1e073850e2b49206317820e3d380362d6914a08a83463ac850e2b48c5e71ba38a0568a9a10182428ea84da0a683920b3420f721848e59d820e2b0958200b93a632197cd083c0363f341cf2d68a360838d0245841770f58d3105ce0560b8413f85d82fa1219969041dc6e75a81be88d887503fdae68999af103ec84601ba07503dcb5e9b0406315384ea465404b8c89501008cfa23d040173298b69004c01603e8022496801288980fa00d91562c3802200580f610540231b480360048016012a22603e805e01889c64558b0e008a386105887a048a7020859eca252828e38a40634a49401012c03603e801600482061b49cd22c38c5a4559b66012868e48f404b1fd804a3ec8fc23ef92e5012cb1a9fb96969508eb6402822500dc3b203e801600486d2018a3860f780fe111868e1a4848212181ce03c824e00d8206367a7ed00dc04a00b80368ed404b03ea38600486be3f9821659d81d20179aee62398fa5da9a1a5dc9b32041808a2de941a412904e414909a3ff9012444817205d8a560b582da223888a2519c8e6c2804a2cf813e9eb8bd62028e8a24c8e8e3a4910a727853a29891ca1379aae17b825218b424f07496960818fe6076988e63e9a1a6cc8106022941a413901205d887e3349b0e0d741db3549af21108a49073c6d207380ff03e80620f7a3861b483b2093801604b80128e7840a739a7129bd822a04a8256a1d81da5dd80fe6bb41db0958fe60a184426bc9a1263b8d52022a5ea07694a600d93150a1d87a5c380ff03f8a9a3cc94ad095da8642e84426d8424f00580fa018805e8e1a39e649824e005840e2c3a6f61028012095831e3d39cc67a28285095c0161038b2610280269bd9ce600496761b4869665da77600b89de280854e3f98ece8ab82567a282dd093c0161038b26102812a009a6f601899269c49ce600480fa1b4a39e59d812e017a38618c8fb23f08fbe36788ca0a78ae218a99769dd89ea27f83862a6a5462a78aba09386d617082a21e698790a8d5f63489cca87294aa56989ba563424f03c82a21a28aee0d3880233b912a160824d0a7c3961ae42878ab8495095ce8e24c8d526cf4063005923e00586d2004a2267348b1a03e8056045868e11d83ee0188eb6052815603c87f65fc844a70840631b4868e018854a1389d19089c06215292d903ec01603e8226095801603e923d095c58a1b44227089801603ea75a48f42533c38edea1b422700480fa00586d20898252271801203ea22600586d27348b1a2c38cc649081e210e99ae4a6914e3098c928dd4253331930249081e210e99ae0ac92fe32492a9089c01203e8fae3ee8fc2331845a08981e22714227320802d078dace0f399c503ec0161b481e203e8c9208240fb07880fa1b486320059cd201a8b0e2c6835a0fd82261a484821a3821a365a56e0948942213a7ee3088e863ee8ebe11688aa0c042536688015089e39e00541e30059a8e078968200492fe05bd6760ac816e60341e30058c921b441cf1a385e105bc2b2007816311097b103ec6d20058c9203e820a00586d217884761a1840a33c840d03ec0161b484768e740a3697842e6b9408310b992d00fd9a6143a3968e68b6e053401f60782b26b3401700499a6005850e61a86d2728853a01a801e1a1a8767e180a200f8076a04842e64b9a4a6809a4e0aa855e4e34077043a09a062803100fc012669850e005986a14e9ca20079f861b4a8761a18696)) (q (ReplayFast.packedGroup 6 0xf6c50e5b290ee83a83ce1a89f860b281b200c429b09c95ee0a683da103a0e6102440f09c83da0a695ee0fb8f2e102c22a05643db09c829a0fb8f323f5a0e63ad8272739929e6bb8fe609c81da482429b09c83ee0418b6e0ec84460a68f323f58fce8398e863ad8dfe3d59dda4a79aee3f989166bc429b09c83ee04183da0d195ee2db840a3f58fce8398eaa3ad822a85f9c6e46a887621c829a1ce87ae0fd440b09c83ee04183da0d195ee2db8f2e3c8822a71b8a9a21d887204a873a1ea87ae0fd837e00c82c668743ef09c95ee2db968a481a6c22b08f2a16e43db09c8e2238b8fd65a2a0e6481410709c9ca275a9c9e00383da0fb8aba11c84060418fd5101dc8248143ef7289d6a0f683ee2b09c9e00385b27289d6a0f683ee2b081073cb81050fbdc9e003a02e10543db474850e3cba5d61bda6bd0f5c27226a43cf09c9a1d0f1c80e1109ae10efc0b205b43bb4d381bb6be81ba6ce439f0d78d2d0e6cec63b48e661ba43976f1835214183da0e1439310a9a690e3d8966238f0a61e408302099490e1d81e10b97f9020c0826534163058981d0dddaee3218179001c0066c64353693842e6b3434f2b0874a0d38e063d1434f1d2832a7aa425f09c8013004825e3859eae85a8012669825e217a2fe3859355097d9a632b83520048b226ed8f2e3c9825e85a88522178146050834e0dd87c203880310ddc0120d499a632b9bb63cb8f2685a834e2c888520dd9d9e4549f6e21aa3290d3e3ce25d834e4c143772149d9e0d8917a859437325d82c64c1436321a9209097d9a66ed8f263cb8b220d480128f3a16a28b825e748834e454836230ca56a40ea6790d8cf2e3c9834e77ca5ee2df434f8f382321d585510cdc5ea18b42671f7a6a5004c336004835200b40136eda16a66980120518d4e0d38cae3cb8f265ca8a2e09993050d7e16a21499a50d4ccaa66940130048b210d3d0f652f80130049bb50cde8523bba16a6698a2e0cd9bb63cb91ee0518ade74882670d38266142434f1d5823213c43370c3a16a6698eee0cd9d5a47b8f2e4b8433766991ee6ed8f2e2ca433386c8c3a1f3431f99a84b50c2c576273430351c95ca55a8bce43642df0819e5d07adb22070db121e19825022db226c487826cb403b1d283663f2403735380363458d06344808a0ec81ea3608d863e082de8379aee6ba9ae66b7987a201803a63ba0fe0709a122ba980e1e3903d070c45e4c5403b6bb8b3661e9ae663981c2684980e73a803a2f442df07a8f823618d820228d1234580363539aee143806a6ba9ae62cd82de33e81c22859a120cc980d0b7da526b79ae60ec98ee115931668c83de6848336239891259641eb3459206837961d022cd12345808a07a84920709afa684980e360901907acd1600d9afa3618f8263b9ae66b782de684845e07a93150b7cd163419ade63b8aea8c79a3200693161158d46694408b6be8d123418d1600d8d863e0808a12482de8e88a1651542df0709cea4c441c302496ce070850d022d31283f9a328e88aeaa04963a58f88ee6b94037889991a88999a6045808a07999ee7c2803667d8d1604599ee95e8ade12a8f9a2768a026a4a54d00dcd16669a22604599ee95e97ea00d808a2b7a79a1209ec63e689da89da516127408b2b7a2266628d160b799a6045808a11e84827b1803667b97223e689da0c08c0289d8e350c0d0160fc408b66299a63458f566bb830211d9af263b83b23539a1202283710c0d98a345830217f8f910c0cfb26628d160c08f9a2a582f60c343033ec89250b7cfaa85542db2d490290b5c012482403f00c811600f42ab8e182a90abdc7688942ab6d999a50a8c05e2bf83de2c283590a7c402694a4f26bb429b11d815909cc0121b840b3728809a85a8c4e02c9fbe6788d922d78cc2a0fa2ae267899a4b0416b716821502cdca2026a16a039a38e3ca8f3a8a1409b7288b5e019809a02c8f2a3ce816a40c8cba02b8c4e5caa641097c116044972a28b9d2105ac0b23278f2e7289cd26ed40b302680667288b5e7338cbe7ef9cf29e0972a28b9d9e2178862311865a703823200c9bb628b972a004820e3aa8eba3ad9b96025a2c64a683fa27e947502bc97228b8c4e0ae409b0269ca2920409b0268f2e7289cce5ca8a2e0a782720a68b5e330885e3628d92478982226580b22d78f2e0a78cc200480ad02cc25e28b972a019915202c8bae2ea87ba813a52e0a5816a0c340b30fb83be75d409b3cb9cce728972a28b829e09c829a0268faa947409b2c78f2e2d7829e33088620199d227038232004803202b8eaa3ae809a0e380b102bc76e2c78f2e2d798223f289960db8a0602b80990a7cf2e3118c9a199911909cc0123cb9cce7288b5e330883a28b88625ca82ba36d8a9a7539c0e09c8fca0a7823235e8d8a36480664a7a71e01d86527809f8a0e883be515429f491a71d09cc0660ae86ea36d8dfa47982710a6cb1a0a696ee2188b1e2c68d7a7289cce28b972a93891e2097829e0199ffe8d59105) (ReplayFast.packedGroup 6 0x6c84163a184e613a8bc20128c3616a84c61cc9baa56244c73bba2ba48b84c652944eb3a184d21829bd9139c27212d8e861348eee06c8ade10583be2f09bda1398b76486845aa0684026a844e710587320f29be6138c70255144d33bba0ee762425309c8f0606c82525549fa2116a74693144cf12c804912dc2729bf9f223e88eee3c181b212d8252554845a53aa0620b69ce610087da69f849512de6fe3e89da615b873210584b66f284d255184ce53e44d39bf9da63e887020f294f2133c5aa6e444b706c841613384b61829545133dda606c860a0f244b718282722dd8fa212d8cca3418cfe3448e320e888123d044b73e8a11a7c8925e717a4d62808e7629b997624744af2f090ce46243a309c95410b4c2724e5426f09c951106cd52609c900654441270948f064219fe606c82da0b48d0604983a209b860e401426f09c9dde8db864609b43a309c84967778faa22b94a28db83a212d94fd0b4c27242181b23ea84ce0948f0694482d222b85a66e442d31058c521898aaa5fa8efa3b68faa8ba912a7668f1a31a84ae36641b3443908613383027f982520b4841613484461a9819686c84e2549959e4ea84e63328fe212598467fd812606c44e7679a1b9138c6a63c18a1a2aaa2de44a9d9a138a1ba3b6877a9a744e3286a2de44c9192332a3d1134d2ae133825213484e21899af20c89065138c27242184ce0c0825210584d2286a2de44c91922aa9fe63c18cca9828d6a1258c6a049a37a13b9ae60a4894d134c2720948f0622b8dc2133959e336826e6bc44cf7f9819a4218e626428252133921613482721919ade4ab9e0204b88c627589fe27890f242e44cf09c9086398990a0949fe6133864609b84d309c8f06183900622b44cf0669201126c50e85a8b6632c426f6b78f826be425309495ca573a81e549a8a653f9fa25289ef656ca0663e78eee105826e38581263d18496a038ac20da95861cc8702690426f56c90f609b872e1819981094c3224ec93b609c83222c882728198cca7e8a8a61919ef610593924e982522a893ae78ea60a44f849642d812643d849a598428749e800e44742533ea82da7699ef6385a06690387320a6a74a7d38d7e0948285131da36931441755a8c5610544c31829bbd12dc36a68e44ab09c9c8900dc272756a0163f5865200d449f2a288b1125c4962c59471125c27251944930658219121cd8a363840511cdae660387866b8445f1e298ad116c2725234457015805e889444b09c9555105c27254e43bf09c954d0a0c27285aa22631380e68e38a720a0815a105800e6788f269088fc90a0e2264d3a16a8898fb63ea82820e7c3be273423f364a78105bdd9e8b1878e38440b302c9b6a85a40b37b684da02c9eda136816e32f40b332f80b227340ab0c2a16a28b972a02a80b227384da08f9b6a44e839e3ae8ba90c2c30a15d83bd10fc6ea3b1439f0e79139108e22673499a5102c40a0ee440f09c9839102c40a850800e72091d1102d1d248199a26a3941272c44076f298421e19bd50b6c4063ea8e62465a24693d8d0633fa06a3b28c160b68e1a09b856a13944071018faa6af440709c8a363ea919609b850263799810fbd1023418cfe1ba439760381d26ba9aee3679af2252820272398ee6b8807e011878a0e5a1aa8c643a788983a614343db09c904688987f620183c688b80050f2c27254f43a7087a386468437715596fe45b436309c84ed0d5c902243955d0d1c27266789aa6bb430309c83610a6c2722c841b309c919e47b410705e81b20418302549417b09c85d6552410706c829a06582725528e86041834605e829a0d593aa549a44290b91f241d902651c8e5253f9dbe09f96ba43d83ca5e64357065a4390c0c272552829a06585d63d583463a183020d58222561435709c8f560d1954a0a681961758e860c0956a041817a394a42e47c91163a78b3a47d90e641d84460d5959e4a2928681f88963329ea653f93aa1d18bce5aea0a24d7896233790510a6cf560d182990d5c2723d5819a06c893a0d583761ab9c2a0b0800e7b44377a0081b10d5c19a0d1829a7de8a925af434709c954a17493a906ccf5606c429b09c954a57494a2195952690b91fe09ed0b670686cd06cc2723a18fd297f417b09c8e525528ea240b91a5041e87a4ea40f709c96e9002c27203d8b6e041835a45581b25a2850e3cb8fd63ad827a09c800a14396ca0e99a0e31a9c761fd929e518829e05e427b09c968a3f3850e7358efe97596ca0d6800a4559c761fd844693983aa05ec2724a7817906cc0f62db81060d6800e10180f60419c7606c8ac23cb993506cc27203d8b6e041835a003800a0d5915671d8fd63f3a0e63ad8dfe500827267b844677684164a7a1ba2c69bc636c837651d40f7678a16a8898f2e03d410709c9ca22db810657b853a0d183ee0a6850e3cb9fbe0af8fd63f38efe3aa8eb63aea1ba06c86a60f341b309c8fce14396ca43b83da212929e0f39ae61a89f8606c803209ea2f619f9209)))) (q (q (q (ReplayFast.packedGroup 6 0x29e8a8601b84ce12f8daa367803a7128ba23438b9ea238b8a3dc84120d244bf67b84bd133cc163679c4a3808e221baa0822e8a1cd131cc1638044bf09c8bea00e961d12dc14e069422f217822e079849f25a807a721422f09c883621695ee2a6410b0f284e210540cf09c912676a80ce0048109033c2724499daa033810b12784ad033c2724e585b63958a1e44b91163a88bb67048dce409912a437827e2c880ce0ef9f32252856e0089ec20e8954631a83ca83591dd033c2724e585b63958a1e44b91163a88bb67048b3a44a8b224de8bba12580f203383a2a1189de7dd40cf09c8b2212580f23bb8dce437939616d827e395983a2878aca23a84b6551895e37589ca1d480ce0a9898204290462509815042cc8647740cf09c87764098bde437827e49a926e0ad898a835804625080ce0f28fee3fc95121f58b0631b822e3ba8cce30f881e0428fd912dcabe28c9df23d3a88a0f28c6a98f44af09c9559127dd8e544444f09c91ed0dfc6266bb42ff0bf99a505bc16e0d9c7c2105434b09c863e1ac84310c0c2723f5968a481a0e667842f719a8f450bcdea200442cb1f780378248415004c272004929e00d804a0b28faa6be42cb069805a6ae42879958d925ad416709c8cf653a40bf4ab8459016c27298780bd00dc04a00482961a8a36e06981be00d973a059828500dc036004804a06f805a192a0163609ae900dc2721058012012a36e06981be1a88bb62f384960a1805a83d864a80580361948d8642ba37a5ad8c76723428709c82961a8862239e92ba725a02212f82868db82ca940834a6f7814e0d986510b2c2961a88e721888e7a4ae9c9680884be0a1a16a4c3923a09ed13a05441bf09c929d069c2724219551059ce7248a4127344a7e9012c27200481b20128126183a71622b4127004804a0498e8612a404b09c81b210583be004844a012845a552a3fa4ac83a1012c01211283be3208446012829e06c40bf06f94e9012c012112861a06c401309c816602f845a105804a3e7955212d83be2b782f24c99fa60e881a6004812e09e8a762a2815909eceee0bd8f8294fa49d004c272069816612d83be02f845a0128f9e55484160bc93267e983a225b827a2f08eee2b780120b28c6a9d8a53e256a49e2308a6e2a089d627f876a1d98f4e8879c226a79a4611399110b2c27205984b60ef804a3e7955210582f225b827a53a8e562898bc20c0401309c81a605984b60ef80be116804a3e7955210582f24c99fa60e8896e09e94ea3958a262f082c60b2801231a83037bf81bf16d9395004c2722a48a761058a262f09f2e3738e9646d919235b8cca22fa49e5e4801206f8031069c27212d804a3e781660ef95521058bc202f827a0bc845a4c99fa60e8896e0c091b64648d7231a81a69c48de50c0c2720ef841653a8bc20df42f305980be116804a3e7827a12d83020e8827210583be55494ea33682f10c0c2720128f9e059955209e94ea10584b60ef8bc20c0837f25993950c0c16602f837e46e91360c0437f09ca1660a49ce6004430309c84160f282e255240bf09c804a3e78166554827a53a8e5610584b60efa3fa0e880be12590824e540bf09c8166105a3fa0e884b60ef804a3e7955209e94ea02f8cca0bcde424e540bf09c81660bc93261a9804a3e7955209e94ea395841628984b60ef8bc23bb8f9a39b8e7602f9f2a434918e46d8e96373929624283c902fc27212da3fa0bc81664c984160e8804a3e795520ef80be4e542f309c8416059a3fa0e8874612d83021a9804a3e7955209e94ea39583be3bb939686c85b6960827e790879246da31633286fe43495463e69a7a7a38abe2768a0239d837e02e89a645d922601c83f909ec27212d804a3e78f96059955210583be2f0827a0c083a21d18cca1a882960be815e3fa427b09c81661a88296103a1224c9416709c84b60128f9e12b841606c8126059827a13194fe3e5829628f8ade0be849e0bc44c75718bc2289863616aa5a25e591bd09ec12610584b612b95c62f08a2618c86a253f85aa968827a46f44af059812601284b61b086a21a98f829e3841612b912e44584c512bc90e0c982e22979336560949e85984ae56644c71058bc2289a5a253e94862a884ae90994f6321832653ca1664c7425318d84d1059c27210581b212d8126059825213184ce139890e2af896a0128f9e3bb8ade13a863a13b9f3a35c8cca31a8f963e68f4e7a289da2808e2616fa54a6e144ef243918e0c886c63a989de0be9fe6065938513ac416049825213184ce6b784e718c86a213983224e344e716a90aa67e44cf1318166105812628981b21338dc213986a287694fd139c1b2105812605984c61338dc26b744d316a9b79133c6a68fe829a567a7e64ea8ace1d194fe18d97a24a944c718281b1094c4b6443416704984b61058bc2443404b09c84b63bb81b21059d5a0129ef62af9e4613491ee059825204986066f684ce1b7425309c94ea0ef955212c8bc26dc404b0948eee75684b6) (ReplayFast.packedGroup 6 0x155854a0199cfe0cc420f8e9820e0f483ce2b884960eda3723af8eb63ac92e21138556152806645b833225a857614a43d308384b90cfc78a6b8420f0a6805613083d28e9820613884960ef99b25d497560cf820e03f983e2e9a346755a4420f3420f217a3a62d393062a5844e4c8825e08383773ad8375138e3a60f48056132ddc205592ee32f972a28b8f2670344c31308299096daf66b88046652a4660a9852e09641fb6b981fa60344c30f4a3a607f8202130841680e96b67818b9a13844c307fa3a613084ca138c3b612544cb07f82021f080a68d4a3329f983cd130c1fe8e9806e12e84960ed8b9a30ea11e13d44bb8e9a73612543d3362a3a666c9aea12583d26ae44b36df9b821e09b85121dae66ba87826b842871218285122cd526ba446b1f096b610544672528415100cc623cf437f0e888ea0e2436b1d6841509fdfe6138426f320837d00dc8ca23e8035094c48a85a40b7004827e09b827e0e282521a983be09f845a0e0863202d84960da8b2e0b684b2069856243f82d241c844a2f7856e92495450dac4ee125838225282d216b832e06996ba41e906e44d91a6100836a8e49a29100c1a60b48a223e89f421128dce12f9e3277c83e67cc83ef23483a10dac4ee68aa33a369432f3048faa4408e6228ea70a0fb8e1e1f28b1a49340b702d83bd09fc16609483be0cb86a618c80b609f900609f8496168860a1b390a642c9056423913612e81a628780be100836a0c8924a119846a2bb815e2219ea24e844bb3eaa74a93180bd09fc49616895265289c1a100836a1b393aa429827e415906e11a96ba15c8cca0698e4e5fa8c123ea8a3a9c28efe1f2432f09486a618c83be2cb832e5498f62528432f13182da069832240184b20cb80b77ee80b685b432f1259a8a4e142530ef832e12e84c206994fe0f5825254944bb0e2832f0ef84ba86c83be220838213081a6395826e0b4805a0cb8b2e13284c617e432f13081a609b832e11281be3b89146373872212f44c30b69102387864d12ec32212e81a63ea9dde4e4828213044bb987938e4e486361829b790efd5c69e383bd077d89a49f81de640427309c84b9089c272089403b09c8039090c272090420f09c820d0a3c2720a344f709c909113cc27245644ef09c851d13ac272228431709c831506dc27206d44e709c8af104ec27204e44e309c9325134c27220a44c709c8b75091c27209144bf09ca6e50a4c2720a4449f09c8d75124c272845447f09c9679118c27218f443309ca6450fcc27298443e709c90450e9c27291f439f09c95ed0e6c2723f5438b09c95490e0c27253a436f09c8fcd0d2c2723f4431f09c86b50c3c2721ab430709c942d0aec2721ac422f25d8159088d02a27341cf17d83f2125414b3138412716a82d048c23297b40030488a762a28a7e2a58002217814a8a1a169052c0023268b622109d6a71d814a3059a2e0e690fa1318d7a38886ea721875e74783de2ec414b09c800232a885e02d81222a58a7e2a28a768a18d75000c1220009a062518299000c12229f8a8a29d884605299a60a681ce0888d9e36883ce05684222c684921ec84f68f18001088d9a60449d81073c272048829a01b9a1e08882ea220414b048806e073811205240b776981222a58a7e2a28a7602d9c7608ba22666988460449c3233f97ea367a46e1c4a5160568a962c9a5860c1898d08bc0b671d81222178c9a70ca16902dc27202d8c9a33fa1ee0049a1d073c27204c9a1d02dc0b6329834902dc12270c80b65a2885e58740b70489c32073806e21781126699d6a02d99863458f8210c822e0a0c272191422f2e28e7102dc2720489c32073885e6699d6a044884601b836e2a58d9e87b8f9a0f983e22fa9c860ae8e0a96ea5d23a693d600c89d627780b60ba86421aa41cf85a83ce04c8299048c27208b82820c788422d88c9a32a812235e8d8a0c383a6073803a3f28f760e08dbe09c81c60e283de11886450e2c27207183f60e28645073dd6a68b84c638886ea72181ce03c9d1d0e0cf763dba4f211f9b8d0c3c2820c7812208b830e85a8d8a93c9c8283180265e9839d048c31e04883820e9c27212795ee4174383048822e0c341230c7934e09c831e2158caa2d888420a0822e0a683829b88c160f98bbe35d821204899ed0e0c27229e84be0e09c860e98a4e35d43a768ba0722f885850e0c27203c821285d98da35d431f09c831e0e9893e08b8282251883e12795ee2098a9a0e09205133ce2e3d044bf3e18b690e0cb72365850e073827200ea6f667b838281283f50e9c22e0e982990c7c22e889428308b9c760a08842889428371d822e0a0830f8e3a226039905d0a0c31e08b9c7609c82820c3431f0c79c7608ba16a29e8a8629c9416085431f08ba85a71da83e08bc85a217822e0a69c7a0c79c768d8431f217831e2c3834b2dc84210c7c29a216885e71e822e8d88272217829a2169c7a08b884675a81320d29a2e12f8daa367803a3dc8d0e67b86b60c784310d2c272)) (q (ReplayFast.packedGroup 6 0x739cde11d8f9a28082fa0f341ef278807a905416b4fd8169074c78e1e0984a10b980106dc0028b2412313a83e5029c9fe2779c76356404f6c0878a6c5404307b827d00eca8629e8a964b3400b002803a013806e2178b621cf8152055811204680960109a99025ccbe40c874a0a340430108039014c122025404f002803a01380526be80a601a8b660e7811f0f380d74bb837201d821a214a78274d81563c9a37e10040a70029afa00f83fa00e800a733803a0149afa0298f2e3c9800a4bb804e00f8e1228b972a0979032446841e035a56a03ecbda142844d035c3b207487760358ff2407825a66c40d31669586235959d029c00a0149afa00f803a9e0839a460811d025cf2e1dc407f01a9a9a0554053013803a0028286105894a2f9a69606da16e11aa35e0ee404f09f81fa00e991e00240433649af900ec03a09f9856002804201a803a8264043669800a0299d626bc809600e80fa6b899b20458cc66bb9ffe2e0994a63b807e010833e453a736013a319010c396025800a00e815207f80a62e68cc66698b8263b807e0459ffe65287f66bb99b22d1804203e9ae26ae851698c80d2410877643180529199c223ad9af907fcd966be40a70ed83ea125409700e81fa09f403b6bb800a011809600e83be0e980862e380a6051814207f8b56657885a072823a3d78ac508edaee02183a62e38c824878e227db83122bd9ae507fc04600e811d029c03a10580460299c8e11c403b02581fe0029aee0ef80466be803e0218c1e09384aa0e98b8e303803a13c823a4ea93a223a9ae500ec03a7a68399093d80e0ac9ab907fc00a011809607f9af908ecb8e90f8d1e8378e320bf41ff00f9aee0ef999e0e9808613c9ae6166a4a690f8156837a4a1025c046002809600081fe10183ba06d841507fc0460258002002803e85b811d025c046002809607f8da23678c1a00f41ff07f99a6011824d07fc096011800a06d9fba71d41b711aa16e8e640a7105800a33181f211c878e457914d011c046251894a025c00a02580a6032c3ba668961d025c06e72381fd011c0466bb83be12280ca3219aba60383ce0ac82924e74047002a56e6bb83be3208c8606d80466da9592055823a09a861691d82721334047002a56e05089422139afa01199a60f399ee025423b4e78156045909506dc00a01a81460198cc6470939d032d9a66bb800a1229d620f49af9011c0a60ef800a3d784de00f83e2029811e60382020ec81d26bb8c7a3219ae263b9a126ae804601f82b20328fee3fc8ff672a90be422941a1c39af23598e863ad85de919855e14d9aa9047c47210540a710580a63658471029c33e105400b13080a66bb980e047823a1058512481800a97083da365845e62a400b02992060479aee0ef8c8206d9a220029e9a0db95ce0299aee320823a004a55906dc0a66bb84c20ef8c86144823a253999e082819a06d423b130821e130894a0ef80a66bb8c86130894260396760ac939d06dc1b650d411f0299aee14384c2047851225287aa0ef848a85d8209047c0a68899c8e13083ce004818d029c4ee85a8512029a34a0298416047833d029c20a13b974214484c2252a16a2d9894232e90ee32f84fe7269afa3cb90329a4877604781d260384ba0f380a606582e643283ae74c8349047c51213b90ee5d084c2363811e13d89423108cbe6be84fe726823a0d2820a0f382e706582ea9fa8282071423b144811e13b8d8e130894232f84fe5d084f643b9c9a6be8eb21e8820a0b983cd047c51236384ee85a84c2047820a08e9afa3e7851a253819a0f3451b06383cd08ec512082811e36384ee85a8b6643b974259ca56a3598cba2e49afa0d28f263e685da0ba83cd047c51236384ee43b97421308cbe8fb9dea5b29266212892e3119c9a6be836e3ac8ebe86e823a082811e0ba82cd144c21e1304503362968913fcf366be44f72d38d8e2508cb913be6ce08244e32b099ee3d3413b0c98139130d80e130827d122c48a6bc433f603833e6ba44c307b987912edaea6849a526bc8f5261e43d30fd803d082c20a5a0827d0e9dae63559af10e5daba8bb980d0ccc01a043840100fc03e0a6420f41f830d027ce0e100403f125803e027413310083cd00fc03e083845601aa7360ed99a636599667f6409f08381320cc9d3600f81567ed81166698df68e6839e0f3840227789fe280809e0818d860e5409f6a687ba027433371d806e07fddc2669413300f820e0a6814205189460f380025f0813212599a638382ee405a30a0ed409700483a500fc29a0ef803e0839aee1259bc6081808500fc3ce08380960698c320cc805607f80e2318803d0cce39a02584960838332277834a12a83b62e6972e751a5fa7cb82ed0ccc4965d483d228083320ed43d312597520259a0a08399a60ed99660cc82fa15f8f7e4fa43332b8852a0a5a7e692140973ac8ebe2b8820e0cc81fe318a3860aa81e602591510ccceb6083a39a12599a60ed92e26598b9a4c6833274397ca4e24333) (ReplayFast.packedGroup 6 0xd588fa5614023034a17606680360c5401f0088136010a2262af8ac2008804204d8a9e3c19206011801e3cc84568e183be04d850e8168fe602d83c60768316560813e8ab848d02de05a04d8fe61679aee6cd97725da9b0a02081f66ab84fa36b928224c83ca551838a37b87fa2978ed6449909e0cd401f008804200284424a0801e0b4408304d848e1094047008813601092063cc8ac2011809a06981364818d9602083da24c408309f813a1e6404300881362b08f363ce808201099e22d9a3865a29156689a0726b681a5020cf3600881362af8ac281699e1010c0223cd813667880223cd804604d8ac26c480423909689010c0223cd804604d8ac25a298266cb9a261e284162528041011c0b6008813600140232b0802201183ce02080a200880460f3808202dcf366c840832b081522af8a7608182020bb9e0e0b480823cd8f3a733873e0a583820b49e0e0549b126ed810a8e991c6069954616da461020c00a2b080ca3cc80b666883860a9808102dc00a331927203082a6113852664540a307c99a202840470a680462af8ac2889a05a62080b60ef80060088a9e06795460f2838a0418a5e105912a24d90de26883a1067cc860f240b72af829a011800625280222b08109011cac23cd8f3a630968a6788e42689809a4af81a5008cac20088152621989a3cc9896011809a36581a66228e8e61d40472b08022054827e6268f366238326667402300880463cd9abd011cac202d81f203099a60b7804611340b72b099a2028820600286ca0d440a30289b19008c1ae02d8fa20088f3a48140b72a78abe06b809a06987b602d8aee4499daa621809a0698abe2b0894a105819e04195c290b9521067d59690b9519041df9e2d2824a373819d02dc1ae02d8491008cfa200898c235f925d02dc09a0698d4e04195d29bf80b506bc1ae2b0999e0788f3662641e36bb86ca62841af0f383be2af8ac22a78a6ea028aee44a90de0c883e64e98c86206881e10587d606b419f2af8ac20678f36889a05a123419f678a05a1be4103573a71611240b32fa8c02088810102ac43666e40471878045026cfb60268e16102409b3ed8f420ee809a5a2a01e3b1409b87887da8e9408f643831e66d40670b69dde0cb801100bc02e07981960f3402f00b808e8fd83cd00bc1e66698c4a0238b262c680aa00b83be93399a60899d9e0ca80d100bc09a019802e2c984da27340ab079802e0238b1a85a99a6214820608084a202a8c9674d82429ac83a902ad9a6019802e3118b262c680aa6ed80af85a99a62148f2e13292ee3e384e62f6844d02ae16a9e099a5026d9a685a8b1a2c980ae02c81e60ef802e02380aa2188dca0ae84621298202067809902ac97600b99a63118c4a02a82ba2b8a1a502ad9a685a80b22c68b2602b81e600b808e1298202067819611880a902ccb262c6913a6da40af0ca9b6902ac3be07e809b0db80d26f84067019823207899a685a80662189b69019e16a01981e60238b1a2c399a65a880aa2b7a3f6026885e0d7886205080ae0b38659026cb0e2c68b266698c4600b80aa026802e02c99a5026cade85a99a60ca80ae283809a8ad40ab85a80666698b262c680aa325832a07fc4ca6ed40ab02a824107ed9a6326822502ac08e85a806607996a212885f22c999a602a8225079d9a685a81e62c98b1a4988c460239bb60db839a86e86a617841e72c98b1a09e41e36698c463128b1a2c380ae5ca8a9900bcb262c68b0e4a381e2023a34e85a901612884a60dea16a01581e68c4857e15e99a60238b262c68b0e02b972a02a8a0600b87a685a80568c499a63b489068b18f2e08f89fa76741e71258b1a66981a60c2802e7528bc68b141e32c98b1a2c3928e669817695c81e60789d463258241079c08e85a81e61529eae15585ce019810e5a89ffd079e57212584c60e541e305d84963ad9c2d05dc3fa12581764a6969a606416740e8c620f3413f383813d045c3be03d91cd030d9a688981160308cc61159b6682b90160598002073d7c217183cd059e2260308cc6669a0ae0ef81662949695072cbc2069416788980c233199a60459ede82b81f24059b6611581ca059837606e416788999a60308cc682b9b665f0a22666980c23319b6607981660738ac294241cb0efa2f21ec885a21aa636099921e07240c302e800a03081bd059c39a06e40c3669a22604580c20599d526daa451059c0ba88999a607e81661088b1a2c39c6e079839e000834e15697c291aa22a36584161e2914d030c0ba88999a607e816671ba39e10881e60e7a57212581e2000855a5f0a22a2518416030827d078d9a688981528e780ba95c849607e81661088b1a2c3800a078843a66b929a0f0914e6668c2e11e9ee507ec11667b8e167a69d52155416705981cf0d281b9059c4222c38b262c6a226669a39e4a381a604599ee7a281ce2eda54259c81fa0a6800a0f5821a23289429c6805a79a816507ec47a0fa41cf1088b0e2c98b1a88999a68e7928e0459d82))) (q (q (ReplayFast.packedGroup 6 0x3b8009062c6a605582f9061c36a22e4183087827d05fc21609f4177086827d02ac0aa09f40a7029827d05bc46609f408b022827d01fc07e09f4147051827d05ac94609f416724b827d058c93a09f415b081827d03ac0ea09f4157065827d037c0de09f4153062827d053c19209f4143066827d04fc17e09f413b050827d04ac18609f411f060827d046c4460a740a30288005045c00e0c041130b18245004e36e004403b29c8039043c386002410b003a6c1041c00e0af40fb0039cf103dc00e77a40f30038cb503bc00e06f40e70038cbd038c00e5bb40d700396c9034c00e8fb40cb1dd873902dc7ba10540af1c6841502ac94210540a703b8415025cc1a105408f3048415022c0f210540872ff8415020c7b2105407f038841501eca32105407728e841501cc00e127406b1898009019cd4e0e6406301f8101004c0120198faa398a0b5014c30e0b0404f0038101012c0866bb40430758037084827d003c00e0a6402736283b9007c7c2105801e1f0841600998121e3804d009c7821e29815008dae202a9881007db1660687866c1400f009800e010801e0818052002401f01280260038042669806a00881566a680a200d83be02681a60aa99a601a8df600783ce2b8814e3c8a64100dc03692980d1012c02200380ca009404300380260089b66668800a03084c5008c04a2518942003802201080c1012c04a0098146086806201d83cd018c026012821a0e78146007806208b8c6612086c201bc0f60c14063012800a00380530e183520ac86ca0b4404b00380220308026050820640581660a240230098142003801e01299ee0088f4a006903a131803d012c026003801e6698f8a75a8f4e18484c60818009008c026051801e25d800e05084e2727a3c20568c660f3401b1318009003c0260068142720801a0098142003901609781668e9401b009800e08180560559dc20068b668e980f28e1a3060e781120469d366da901600780223c98f2e703828e27aa5ee100892a6d540230228415006c01e5ca8a2e7038f266ed400f0099cce009802280e800e0068caa055806a0ee8d8a364816d006c026008a03a105801a21481ea0068026051839e32b811d006c3be003802200280260559d5240c806a6ed8f2e03e8416069a56a2f0a2c1003c026003814200681fe00981420069a9a044810e046801e2d9839e67aa69207b9c99006da9a009810e050800e006802280e800a0078ca236491726ed9b120128026050810a1828e460f9404b79389de04c40230098022217873e01b8b62055811a0449a9a2528095008c026733804a00980223bd8ef23c99bb61dfa3a5008c04a2d38026007806201aa3a6878825601e80222fd839e0509d22302834e0358051018c01e00280265ca8a2e097911a10782d21829391012c01e00987c28708202214894a40c804a4fd80620088175018ca963bb874a0bb8b66023404b00987c2214894a40ca1c2733804a3c9874a2d99bb5012c026214894a40c9686007804a008c07a008404b009894a080801e5ca8a2e6ed911a0f382fa91086a602b402701c850e08a804a00783ce2b880263d38b6e208812a0b19c361658209009c3ce01c9206143804a0078a963bba6f667b8f221a6818e70d802676c97a6085820a277a03222aa2ae12393a601883460c8954501fc09a0694073012807e01c8caa250804301083cd01cc07e01c804a2d9801e9a48082252807a32e9a263bd8c4a5d08a9a0f380a603c9155029c20a0ba82e60fc81c5020c07e01c83ce0128b660208d9232e9a262538c4a06692224558209020e4f25a2407f01c804a2d9801e087821605a805e45580f25d0968a43b83ce3c9819a05f888200482ea06387f101cc3ce0128b660078ae2065a7e6085820a0a8a386017915690890c206389ea27f8a029a48bb232284a1012c0e68e3a22685a801e8a18f2658d40476ff984e1e29bed010c04a063402301a839e990401f2b0801e01180720a68a6e010850e23291a208580220ef40430118ac200780422afa05a01c807e115829a2328156020841603c80a60cc83cd020cac201180ca3cc8042668801e01c877600d83be02684b501fc8ca00287c2105808266881d214140730a680462af8ac2010a05a007a38601c841601f808300280821e18161020d8821109b0901fe386232807d01cc0420a68abe2b0a05a0078a6e01ca16e0ef80d277f811501cc0428e1800a2d680462af8ac2816801e8e6835a48180723cc848e020958262087fe62340472af8ac2010801e29b8f363ce804609f815202d841609fa05a232968a6898106369a80630692ca65688d9041d68a85d81dd02dc91223f9585011c0423ce8f362b0801e011968a689809a06980b68e19ad902dd68a2328a41011c0422d98f362af8ac2816801e29b806a7ed8046095841623281c28e18089011c8ca0efa05222f80d1010c01e2328ac229c8a6e29a8a66010a22606e80c266981523cc8a0e6d9821a00892ea0b540433cd934d00dc416) (ReplayFast.packedGroup 6 0x33810101fc00605080920618c62015807e374404700080160e08e560f2838a2a9800604d83a201c87d693b9d7e84c912644a8bb643890de205881e1bf8f0a0d981e2011409776381b1001c0020f2800e040838a00181969d581b1001c38a05f800601c81420f3404305c8895005c096069806e06c829600584ae06b845a0e280020f28aa609d807223d81420bb8a922328185005c00201ba7429fa80420e280160028072028409700083ca0e2802e06c409305881d100bc00200d8102063861a323a7566bb80a6022808e038a296125983e0f39d5600b81a101cc00201c406b003806a040402b0508029021d38692f93b901cc3ee0f24007000800e114823649d8005018c0620ef401300483bd012c1aa0ef404706783bd010c1260ef403b353849900dc09a0ef402f0c283bd00ac2f20ef402735380e5008cd4e48d401f3ea83bd006cfa20ef401736183bd002cd7a0ef4003103800e00080aa05a83be00284962f280160638952056801d002c0ee002801a0098021002c0020568009009c02607d8209009c0ea089401b040800205a836e0098166006821a6d04027005800205a83be02a8846214815a3208045008c102000816a0ef8c8202180bd007c0da0768fe5006dabe11f40172ed800205a83be05980aa232801600381023208d72461919a43891368b894a256781d61d18cda2248a462964017088800200ba226030815a0064003007801600a80020ef804a0088b420808211008c002005804a00a8219007c02a21b80160008042027804a5a24003005802a01080220f3800221b8ca63268026007821600e805e69da29603783de05f813e716803201c811243e820d009c02a000886e008a6d6009968a8e1803500ec02a00083ce010801e085805e020817d005c02a00e81b6000886e3298c9a024801635e92b5024c03a00a800221b83ce00481a601080221a880ee93c850201684b1021c1b203b8119020c09204fa1b200c403b021802a0108022063809600e886e88980828008b722ae80c900ec3be027a16a2d981068e1803a86e81ca036409f31381da03d81ea08540377168035021c02a0088086025c116086a18e5a240870ef802a01080223e0808603e8005021c086003810224380f2075806a03f81e68e1814a85a4087027890e238959d020e446143404b003836d010c02a0088042000886e012a16a716817d012c04200a800221b8c9a3298022012968a9b580ae05b808a37c404b716820690d4043003810200a80220ef8042012808203f82ca18981fe6249b2a10a831a0769a69020c02200a804201280d61b9810631081ba85a812a104404b00a886e889850e0709c7685d8205010c3be0038102320804a21b850e0019aee020804285d862603c404b0ef800e0408b4e034810a0b2a16a8e1800a01a81fe0e4989100ac02a01280b602580868e5802607740b7012802a003810200883be32080b66c680d20b2809d02dc04a00883be02c800e0408c8200a813a03c8d46034843269940b3003810201a86260228199027c00e0409ae66c7862607f404b01280ee6b9404b00a813a051804a000809e05da38600981cd027d016063404b00381020ef890e01290160758009012c3be238890e0038102320802a01286266bb80d202c404b0ef890e0e2402b008809e0ef800e0408c82012813a05180b6047885a21781c600a9b266c69c762dc8bc21e380ca069810e037921d047c04a03b848502dd3f635181c1027c0020079016000813a007814602780b6007404b012800205b808a02dc21e00fc0ee00f404b051804a217801e02d901601f8131012c3be03b804902ce666567402302c8022000886e08a811e05f422b063a83e720a2965a283de35e81f612840b300880b2051813a08a8daa03b822e00f422b04e814608aa3a608bc18e405809f037809d08ac13a051802200080b24d3801e35e9016720a34e027c09e0f3402303b802103ec2360768451008c3be02c804a03f80fa0418b626b9822a8af8252008987a9a098ed08ac00e0519afa0db822790883cd087cdaa8a583b907dc1560f340b302c822200b40f30e2890e0b2837d00bcb4e00980f2042802d02cc00e0878226051813a08880c2006802a11380de40583be4b88032305a51a07d80b1089e226088e386063421f087a39a077c0c213181dd087c2ae21b421b4818106678421708d80221e0a2bd084c10a5a240af02980ae0d9414f1da814e22e42070228035080cb622d581c107fc45a33683a107ecc421fa41f713583cd048c1220f9838a56794a226f95d107cdc0210f81c907bc1b2040860e6ae41eb2d880f100ac1021318029079c3a66bb41e3022803d077c03e0ee41db2d9810906acd1a06a40b727789fe02d41d71898389074c14205d41c7669885e85a416305883bd070d69606fcd9e0ef408f02383bd018e7aa9aa806106ec7de06141af055a441067cda640080b5062c15606286a67eb419b00f9af905bc16e0d9419705b83bd064cd1a0ef418f)) (q (ReplayFast.packedGroup 5 0xe04017004801500bc1fa72f802d006c0660068389019c1b22ad802a069993a1609129006cf060069abd004c00e0048101001c1fe001403b07c8005000c00200e8005018d20e001405f48c8005016df5a0014023000802200140574dd8005014c726001404b9608005011e25a00140436fd800500fe00e001403778e800500ccc7e001402f0009cfa001402b2408005009cd62001401f2f28005006c066001401700083c9004c002001802609b400b3b981b1001c40e0f38016004801a001800a1a8801e069805a07b400b000802e00296c601587cd002c02e004800a01780821f3400b889a16a313800a7fa818a10640176af8005004c3ce000801256195d2005815e0018142055959e52887d61958cea01891f247d9026439905a0d0889e22588ca27089b602c814256795d205594a233a8656054813e057818202e808a02993aa125808200c85ca11b82b60ff824a044a75d005c0125748012001802a05e801691081b253f9d8e47f90b616980ee1b3402f01a8005005c0020018016567817a56194a200381023b796da06580b205f4017058809205f805623380160bb8a92053402b004900e001401300080120f940172338401004c3ce004801600a81563188162024819205f80568654017001801600b81620508092318805600d82e2449832276a92124e1a1961958cca018403705081620618a921fb85c500bc01200a40170048016050802b3148005005c002004817e058819656b801653d8e5a048401705f816252688ca2a981b209d802e0694013005815e004820a02e817e0658a1a0b8912e7ca87964499daa00181b200aa42e484402b057817e06582e244a9d9a00181a600d81023b8860e96396aa3738c6a203838d004c006005815e004815a01a4013234801205d9b22022803d005c8d2001804206583220f3808605598f5004ca1a05f813601c40070f380020e282d228880160e083ca00188ca058819689883a244987d6010874641b90e276a8892332809612b801206281a60a082621164007000838a0b48a2200181360f2801601180720e88142024802a3188056012805101cc2e244b9f2a44a90de44990e223d8aa61f5804281f881e0578cca31a81764a881c1011c0020e282d228883ca2a9800604d80160e0807e0e880721f5a4ee44a912e43791162078c6a02381a60338046704807a12f408f0008036004808e1348cca06f4047000838a01f83ca0b48a220e8a4ee2a980160e0805a011809b) (ReplayFast.packedGroup 4 0xc00e00081020e8838a0b48a2201781b1000c01600d801600284ae0008cca00780060e282d2288801a7ac8062040401b005802a0b48a228989132464800a12b8e6234a8d1e33281b23e0801a01d80260409efa015402719a91423b08c6a2ed8025006c2d2288800e005802a8989132464912a7668aa60408056014873600b8bb60d88dce00e4003005801e01b800a12ba3fa001838a00a8aa61fa88c604b87d2006a06604082d200c9e3244a90de2078136000401b005806e0e2802a2a98382069801a026993900dc01a013401f008806d001c06e001801e008c40e050401f005838a2a9806e001836a00d9132464912e7ca9116286800a12b8ade1da89e227589fe8fea21e1d9874200a83820be82ee29d8a960b4840e012801e069849600f88a63478f820bd8021001c01601087420e2802a0e880061f59f55010c0160108389001c0160e8874227f838a00a800a12b82fa1a9800647a804343891260118a220b440230058cca27f89d604080220158f822ed833a03a83f500fc01644a9d9a06ca06685c8101008c0160088041002c00a0b4401f00780c5002c3ce005838a00a8a22898912676a803e116800a019805a0e8403f00f81b1019d97a06c9d8e))))) (ReplayFast.packedGroup 1 0x120f380160e2800200284ae1a8a7ea0a582fa0108cca057a1a200883a1))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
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
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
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
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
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
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2171:=zu 41 0 [43,57,9] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2450:=zu 47 0 [45,39,15] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2600:=zl 50 0 [51,54,58,34,18] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  intro h14 h16 h22 h24 h64 h76 h78 h81 h88 h92 h93 h94 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29847 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 5 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u22 Z1044 22),(R (R (zp true [11,41,47] [] 0 0 (by decide)) u76 76) u112 112),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1956,(zp false [3,20,33] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2667,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z2667,Z2667⟩⟩,⟨⟨(R Z191 u76 76),(zb 41 2 (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1316,(R (R (zp true [13,26,55] [] 0 0 (by decide)) u14 14) u78 78),Z1316,Z1316⟩,⟨Z2063,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2063,Z2063⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨Z383,(R (zp true [7,11] [32] 0 1 (by decide)) u76 76),Z383,Z383⟩,⟨Z1492,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1492,Z1492⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R u16 Z782 16),(R (zp true [7,11,19] [] 0 0 (by decide)) u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1742,(R (R (zp false [3,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1742,Z1742⟩,⟨bk49.1.1.1.2.2.2,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.1.1.2.2.2,bk49.1.1.1.2.2.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 17 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u22 Z1115 22),(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1981,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z1981,Z1981⟩,bk113.2.2.1.2.1⟩,⟨⟨Z277,(zb 48 0 (by decide)),Z277,Z277⟩,⟨Z1353,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),Z1353,Z1353⟩,⟨Z2088,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2088,Z2088⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1576,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1576,Z1576⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨Z907,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78),Z907,Z907⟩,⟨Z1784,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1784,Z1784⟩,⟨bk49.1.2.2.1.2.2,(R (R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 27 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1188,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),Z1188,Z1188⟩,⟨Z2002,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2002,Z2002⟩,(R u22 (zu 53 0 [55,61,21] (by decide)) 22)⟩,⟨⟨Z329,(zb 54 5 (by decide)),Z329,Z329⟩,⟨(R Z1407 u92 92),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2175,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2175,Z2175⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1603,(zp true [26,31,62] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z969,(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z969,Z969⟩,⟨Z1849,(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),Z1849,Z1849⟩,⟨bk49.2.1.1.1.2.2,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 33 2 (by decide)),Z160,Z160⟩,⟨Z1284,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),Z1284,Z1284⟩,⟨Z2047,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),Z2047,Z2047⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u86 86)⟩,⟨⟨Z349,(m.conC 0 (by decide)),Z349,Z349⟩,⟨Z1428,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z1428,Z1428⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk113.2.2.2.2.1.2⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R u16 Z1628 16),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk109.2.1.2.1.2,(R (R (R (zp false [23,27,33] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨Z997,(R (zp true [11,14,25] [] 0 0 (by decide)) u76 76),Z997,Z997⟩,⟨Z1886,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1886,Z1886⟩,⟨Z2645,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z2645,Z2645⟩,(zu 63 1 [59,55,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 6 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R Z1091 u81 81) u86 86),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u112 112),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1964,(R (R (zp false [3,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z1964,Z1964⟩,(zu 51 1 [55,59,35] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 42 4 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1320,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1320,Z1320⟩,⟨Z2067,(zp false [6,39,51] [] 0 0 (by decide)),Z2067,Z2067⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R Z402 u88 88),(zp true [7,37] [32] 0 1 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u22 Z1524 22),(zp true [14,26,62] [] 0 0 (by decide)),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk43.2.1.2.2.1.1,(R (R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1768,(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1768,Z1768⟩,⟨bk113.1.1.1.2.2.2,(R (R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 18 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1161,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z1161,Z1161⟩,⟨Z1985,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z1985,Z1985⟩,bk113.2.2.2.1.1⟩,⟨⟨(R (R Z297 u78 78) u86 86),(zb 50 3 (by decide)),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1358 u94 94),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2099 u112 112),(R (R (zp false [9,23,54] [] 0 0 (by decide)) u24 24) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨Z475,(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),Z475,Z475⟩,⟨Z1580,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),Z1580,Z1580⟩,⟨bk45.1.2.2.1.1,(R (R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R (R Z930 u81 81) u86 86),(zp true [7,14,25] [] 0 0 (by decide)),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨bk43.1.1.2.2.2.1,(R (R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88) u94 94),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 28 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1193,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),Z1193,Z1193⟩,⟨Z2017,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2017,Z2017⟩,(zl 53 0 [52,55,49,61,37] (by decide))⟩,⟨⟨Z333,(zb 55 3 (by decide)),Z333,Z333⟩,⟨(R Z1411 u92 92),(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2196,(zp false [9,51,53] [] 0 0 (by decide)),Z2196,Z2196⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [13,55] [32] 0 1 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1607,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),Z1607,Z1607⟩,⟨bk109.1.2.1.1.2,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 59 0 [51,43,27] (by decide))⟩,⟨⟨Z979,(R (R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u76 76) u78 78) u93 93),Z979,Z979⟩,⟨Z1858,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),Z1858,Z1858⟩,⟨bk113.2.1.2.2.1,(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z165,(zb 35 3 (by decide)),Z165,Z165⟩,⟨(R Z1304 u81 81),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2051,(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z2051,Z2051⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z353,(m.conC 7 (by decide)),Z353,Z353⟩,⟨Z1432,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1432,Z1432⟩,⟨bk107.1.2.2.2.2.2,(R (R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨Z724,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z724,Z724⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (R (zp false [23,27,54] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z1004,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z1004,Z1004⟩,⟨Z1890,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1890,Z1890⟩,⟨Z2650,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z2650,Z2650⟩,(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 9 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u22 Z1101 22),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1969,(R (R (zp false [3,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z1969,Z1969⟩,(zl 51 1 [50,49,55,59,35] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1324,(R (R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1324,Z1324⟩,⟨Z2073,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2073,Z2073⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z406,(zp true [7,61] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1532,(zp true [14,31,62] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R u16 Z796 16),(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1772,(R (R (zp false [17,23] [40] 0 0 (by decide)) u24 24) u88 88),Z1772,Z1772⟩,⟨bk113.1.1.2.1.2.1,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zu 61 1 [60,63,57] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 24 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1167,(R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1167,Z1167⟩,⟨Z1989,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),Z1989,Z1989⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z308,(zb 51 5 (by decide)),Z308,Z308⟩,⟨Z1381,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z1381,Z1381⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [9,24,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R (zl 55 0 [54,53,51,63,39] (by decide)) u64 64)⟩,⟨⟨Z505,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),Z505,Z505⟩,⟨Z1584,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z1584,Z1584⟩,⟨(R u45 Z2312 45),(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [23,39] [40] 1 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.1,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1197 u88 88),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2022,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2022,Z2022⟩,(zu 53 1 [55,49,61] (by decide))⟩,⟨⟨Z340,(m.conC 2 (by decide)),Z340,Z340⟩,⟨Z1418,(R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u78 78),Z1418,Z1418⟩,⟨Z2202,(zp false [17,18,51] [] 0 0 (by decide)),Z2202,Z2202⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u16 Z566 16),(zp true [14,22] [32] 0 1 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1617,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z1617,Z1617⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨(R Z984 u81 81),(R (R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1869,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),Z1869,Z1869⟩,⟨bk113.2.1.1.2.1,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zu 63 1 [62,61,55] (by decide))⟩⟩,⟨⟨⟨Z174,(zb 38 0 (by decide)),Z174,Z174⟩,⟨Z1308,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),Z1308,Z1308⟩,⟨Z2055,(R (R (zp false [6,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2055,Z2055⟩,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨(R u16 Z358 16),(zb 61 5 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1467,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78),Z1467,Z1467⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨Z750,(zp true [37,59] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,bk45.2.2.2.1.1⟩,⟨⟨Z1019,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u112 112),Z1019,Z1019⟩,⟨bk109.1.1.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2659,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z2659,Z2659⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 14 3 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u22 Z1105 22),(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1975,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z1975,Z1975⟩,(zl 51 1 [50,55,59,35,19] (by decide))⟩,⟨⟨Z244,(zb 47 3 (by decide)),Z244,Z244⟩,⟨Z1330,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1330,Z1330⟩,⟨Z2081,(zp false [9,20,24] [] 0 0 (by decide)),Z2081,Z2081⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1572,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1572,Z1572⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1778,(R (R (zp false [18,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1778,Z1778⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zu 61 1 [63,57,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 26 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1174,(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1174,Z1174⟩,⟨Z1993,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1993,Z1993⟩,(R u22 (zu 53 0 [52,61,21] (by decide)) 22)⟩,⟨⟨Z321,(zb 54 0 (by decide)),Z321,Z321⟩,⟨Z1385,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78),Z1385,Z1385⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1588,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1588,Z1588⟩,⟨bk109.2.1.1.1.1,(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z959,(zp true [7,35,37] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1833,(R (R (zp false [23,53] [46] 0 0 (by decide)) u24 24) u88 88),Z1833,Z1833⟩,⟨bk113.1.2.1.2.1,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 31 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1255,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),Z1255,Z1255⟩,⟨Z2041,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z2041,Z2041⟩,(zl 53 1 [52,55,49,61,37] (by decide))⟩,⟨⟨Z345,(m.conC 8 (by decide)),Z345,Z345⟩,⟨Z1422,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1422,Z1422⟩,⟨Z2206,(R (R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2206,Z2206⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u16 Z582 16),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1621 u93 93),(zp true [35,37,38] [] 0 0 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨Z989,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z989,Z989⟩,⟨Z1879,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u88 88),Z1879,Z1879⟩,⟨Z2626,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),Z2626,Z2626⟩,(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨Z186,(zb 39 2 (by decide)),Z186,Z186⟩,⟨Z1312,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),Z1312,Z1312⟩,⟨Z2059,(R (R (zp false [6,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2059,Z2059⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨Z366,(zb 62 2 (by decide)),Z366,Z366⟩,⟨Z1487,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1487,Z1487⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨(R Z773 u80 80),(zp true [55,59] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.1.1.2.2,(R (R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R Z1038 u88 88),(R (R (zp true [11,28,59] [] 0 0 (by decide)) u76 76) u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1939,(zp false [3,18,51] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2663,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),Z2663,Z2663⟩,(zb 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 5 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1084,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z1084,Z1084⟩,⟨Z1959,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z1959,Z1959⟩,⟨Z2668,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z2668,Z2668⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1317,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78),Z1317,Z1317⟩,⟨Z2064,(zp false [6,24,54] [] 0 0 (by decide)),Z2064,Z2064⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z392,(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),Z392,Z392⟩,⟨Z1520,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1520,Z1520⟩,⟨(R u107 Z2241 107),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,11,25] [] 0 0 (by decide)) u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1754,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1148,(R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u78 78),Z1148,Z1148⟩,⟨Z1982,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z1982,Z1982⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z286,(zb 48 1 (by decide)),Z286,Z286⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2091,(R (R (R (zp false [9,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2091,Z2091⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨Z455,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),Z455,Z455⟩,⟨Z1577,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1577,Z1577⟩,⟨bk45.1.2.2.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z923,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),Z923,Z923⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp false [23,24] [40] 1 0 (by decide)) u24 24) u88 88),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.1,(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 27 1 (by decide)),bk1.2.1.1.2.1.1,bk1.2.1.1.2.1.1⟩,⟨Z1189,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),Z1189,Z1189⟩,⟨Z2006,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2006,Z2006⟩,(R u22 (zu 53 0 [55,37,21] (by decide)) 22)⟩,⟨⟨Z330,(zb 55 0 (by decide)),Z330,Z330⟩,⟨(R Z1408 u92 92),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2176,(zp false [9,30,54] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1604,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1604,Z1604⟩,⟨bk109.1.2.2.1.1,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z970,(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z970,Z970⟩,⟨Z1850,(R (R (zp false [23,57] [46] 0 1 (by decide)) u24 24) u88 88),Z1850,Z1850⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨Z161,(zb 33 4 (by decide)),Z161,Z161⟩,⟨Z1290,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),Z1290,Z1290⟩,⟨Z2048,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z2048,Z2048⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u86 86)⟩,⟨⟨Z350,(m.conC 1 (by decide)),Z350,Z350⟩,⟨Z1429,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1429,Z1429⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk113.2.2.2.2.2.2⟩,⟨⟨bk109.1.1.1.2.1,(zp true [22,41] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u16 Z1631 16),(zp true [35,38,55] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨Z998,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z998,Z998⟩,⟨Z1887,(R (R (zp false [3,9,23] [] 0 0 (by decide)) u24 24) u88 88),Z1887,Z1887⟩,⟨Z2646,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z2646,Z2646⟩,(R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 6 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (zp true [11,55,61] [] 0 0 (by decide)) u76 76),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z1965,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1965,Z1965⟩,(zu 51 1 [55,59,19] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 44 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1321,(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1321,Z1321⟩,⟨Z2068,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z2068,Z2068⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1526,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1526,Z1526⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1769,(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1769,Z1769⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 22 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1162,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78),Z1162,Z1162⟩,⟨Z1986,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z1986,Z1986⟩,bk113.2.2.1.2.2.2⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zb 51 0 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2100 u112 112),(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨(R Z480 u14 14),(R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1581,(zp true [22,31,62] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R (R Z931 u81 81) u86 86),(zp true [7,14,55] [] 0 0 (by decide)),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1807,(R (R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88) u94 94),Z1807,Z1807⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 28 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1194,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z1194,Z1194⟩,⟨Z2018,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2018,Z2018⟩,(zu 53 1 [52,55,61] (by decide))⟩,⟨⟨Z334,(m.conC 9 (by decide)),Z334,Z334⟩,⟨Z1414,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),Z1414,Z1414⟩,⟨Z2197,(zp false [9,53,57] [] 0 0 (by decide)),Z2197,Z2197⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1608,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),Z1608,Z1608⟩,⟨bk109.2.1.2.1.1,(zp false [20,30,54] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z980,(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z980,Z980⟩,⟨Z1859,(R (zp false [27,33] [40] 0 0 (by decide)) u92 92),Z1859,Z1859⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z166,(zb 36 1 (by decide)),Z166,Z166⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (zp true [13,25,55] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2052,(R (R (zp false [6,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2052,Z2052⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z354,(zb 61 2 (by decide)),Z354,Z354⟩,⟨Z1433,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u14 14) u78 78),Z1433,Z1433⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R u16 Z726 16),(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (R (zp false [23,27,57] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z1005,(R (zp true [11,25,26] [] 0 0 (by decide)) u76 76),Z1005,Z1005⟩,⟨bk45.1.1.2.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2651,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z2651,Z2651⟩,(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u22 Z1102 22),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1970,(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z1970,Z1970⟩,(zl 51 1 [50,49,55,59,19] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(zb 47 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1325,(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u112 112),Z1325,Z1325⟩,⟨Z2076,(zp false [9,17,57] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 54 1 [52,38,22] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [11,13] [16] 0 0 (by decide)) u14 14) u76 76) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u22 Z1534 22),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R u16 Z797 16),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1774,(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1774,Z1774⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zu 61 1 [60,63,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 25 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z1169 u24 24),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1990,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1990,Z1990⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z309,(zb 52 1 (by decide)),Z309,Z309⟩,⟨Z1382,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),Z1382,Z1382⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [9,24,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R (R (zl 55 0 [54,53,51,63,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78) u93 93),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1585,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z1585,Z1585⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z936,(zp true [7,31,35] [] 0 0 (by decide)),Z936,Z936⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [23,39] [46] 0 1 (by decide)) u24 24) u88 88),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 31 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1198 u88 88),(R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2028,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2028,Z2028⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨Z341,(zb 59 0 (by decide)),Z341,Z341⟩,⟨Z1419,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78),Z1419,Z1419⟩,⟨Z2203,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2203,Z2203⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u16 Z576 16),(zp true [14,26] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1618,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1618,Z1618⟩,⟨bk45.2.2.1.1.1,(R (R (R (zp false [23,24,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨(R Z985 u81 81),(R (R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1873,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1873,Z1873⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨Z177,(zb 38 3 (by decide)),Z177,Z177⟩,⟨Z1309,(R (R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1309,Z1309⟩,⟨Z2056,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2056,Z2056⟩,(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨Z360,(zb 62 0 (by decide)),Z360,Z360⟩,⟨Z1471,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78),Z1471,Z1471⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z761,(zp true [41,55] [32] 0 1 (by decide)),Z761,Z761⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u16 Z2450 16),(R (R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88) u94 94),(R u16 Z2450 16),(R u16 Z2450 16)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z1031,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z1031,Z1031⟩,⟨bk109.1.1.2.1.2,(zp false [3,17,57] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2660,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z2660,Z2660⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 14 4 (by decide)),Z35,Z35⟩,⟨(R u22 Z1112 22),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1976,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z1976,Z1976⟩,(zl 51 1 [49,55,59,35,19] (by decide))⟩,⟨⟨Z247,(zb 47 4 (by decide)),Z247,Z247⟩,⟨Z1341,(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1341,Z1341⟩,⟨Z2082,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2082,Z2082⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,19] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1573,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1573,Z1573⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1780,(zp false [18,53] [40] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zu 61 1 [63,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 26 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1185,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u14 14) u78 78),Z1185,Z1185⟩,⟨Z1994,(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z1994,Z1994⟩,(zu 53 0 [55,49,37] (by decide))⟩,⟨⟨Z323,(zb 54 1 (by decide)),Z323,Z323⟩,⟨Z1397,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),Z1397,Z1397⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1590,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1590,Z1590⟩,⟨bk109.1.2.2.1.2,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z960,(zp true [7,37,38] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1837,(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),Z1837,Z1837⟩,⟨bk49.2.1.2.1.2.1,(zp false [24,53,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 31 5 (by decide)),Z139,Z139⟩,⟨Z1266,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),Z1266,Z1266⟩,⟨Z2043,(zp false [5,30,54] [] 0 0 (by decide)),Z2043,Z2043⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u86 86)⟩,⟨⟨Z346,(zb 59 3 (by decide)),Z346,Z346⟩,⟨Z1423,(R (R (zp true [13,41,55] [] 0 0 (by decide)) u14 14) u78 78),Z1423,Z1423⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z589,(zp true [14,55] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R Z1622 u93 93),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk45.2.1.2.1.2.1,(R (R (R (zp false [23,24,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨Z991,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z991,Z991⟩,⟨Z1880,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1880,Z1880⟩,⟨Z2628,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),Z2628,Z2628⟩,(zu 63 1 [61,59,55] (by decide))⟩⟩,⟨⟨⟨(R Z188 u76 76),(zb 39 5 (by decide)),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1313,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1313,Z1313⟩,⟨Z2060,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2060,Z2060⟩,(zl 54 0 [55,52,62,38,22] (by decide))⟩,⟨⟨(R u16 Z368 16),(zb 62 3 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1488,(zp true [14,22,31] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨(R Z774 u80 80),(zp true [55,61] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [41,59,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.2.1.2.1,(R (R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,bk109.2.2.2.1.1⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1943,(zp false [3,18,53] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2664,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z2664,Z2664⟩,(zb 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 6 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u76 76) u112 112),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1961,(R (R (R (zp false [3,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z1961,Z1961⟩,⟨Z2669,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),Z2669,Z2669⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 42 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1318,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z1318,Z1318⟩,⟨Z2065,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2065,Z2065⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zp true [7,14] [32] 0 1 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u22 Z1521 22),(zp true [14,26,31] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨Z2242,(zp false [18,20,54] [] 0 0 (by decide)),Z2242,Z2242⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,11,55] [] 0 0 (by decide)) u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1755,(R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1755,Z1755⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 18 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1159,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78),Z1159,Z1159⟩,⟨Z1983,(zp false [3,33,53] [] 0 0 (by decide)),Z1983,Z1983⟩,bk113.2.2.1.1.2.1⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zb 48 2 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2094,(R (R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2094,Z2094⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z459,(R (R (zp true [11,47] [32] 0 1 (by decide)) u76 76) u112 112),Z459,Z459⟩,⟨Z1578,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1578,Z1578⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨Z924,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z924,Z924⟩,⟨bk43.1.1.2.2.1.2,(R (R (R (zp false [23,27] [40] 1 0 (by decide)) u24 24) u88 88) u92 92),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 27 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1190,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1190,Z1190⟩,⟨Z2012,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2012,Z2012⟩,(R u22 (zu 53 0 [49,61,21] (by decide)) 22)⟩,⟨⟨Z331,(zb 55 1 (by decide)),Z331,Z331⟩,⟨(R Z1409 u92 92),(R (R (zp true [13,37,55] [] 0 0 (by decide)) u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2177,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),Z2177,Z2177⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1605,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1605,Z1605⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 59 0 [58,51,27] (by decide))⟩,⟨⟨Z971,(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z971,Z971⟩,⟨Z1853,(R (R (R (zp false [23,63] [40] 1 0 (by decide)) u24 24) u64 64) u88 88),Z1853,Z1853⟩,⟨Z2600,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),Z2600,Z2600⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨Z162,(zb 34 4 (by decide)),Z162,Z162⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2049,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),Z2049,Z2049⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z351,(zb 61 0 (by decide)),Z351,Z351⟩,⟨Z1430,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1430,Z1430⟩,⟨(R u43 Z2225 43),(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u16 Z1637 16),(zp true [35,41,55] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (R (zp false [23,27,51] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨Z999,(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),Z999,Z999⟩,⟨Z1888,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1888,Z1888⟩,⟨Z2647,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z2647,Z2647⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 8 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1966,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z1966,Z1966⟩,(zu 51 1 [55,35,19] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 44 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1322,(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1322,Z1322⟩,⟨Z2069,(zp false [9,17,24] [] 0 0 (by decide)),Z2069,Z2069⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [7,55] [32] 0 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u22 Z1528 22),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1770,(R (R (zp false [9,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1770,Z1770⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 22 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1164,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78),Z1164,Z1164⟩,⟨Z1987,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u88 88),Z1987,Z1987⟩,bk113.2.2.1.2.2.1⟩,⟨⟨(R (R Z299 u78 78) u86 86),(zb 51 1 (by decide)),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1360,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),Z1360,Z1360⟩,⟨(R Z2101 u112 112),(R (R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1582,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1582,Z1582⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R (R Z932 u81 81) u86 86),(zp true [7,19,37] [] 0 0 (by decide)),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 29 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1195 u88 88),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2020,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2020,Z2020⟩,(zu 53 1 [52,55,37] (by decide))⟩,⟨⟨Z335,(zb 55 4 (by decide)),Z335,Z335⟩,⟨Z1416,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),Z1416,Z1416⟩,⟨Z2200,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2200,Z2200⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1615,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z1615,Z1615⟩,⟨(R u109 Z2328 109),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64)⟩,⟨⟨Z981,(R (R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z981,Z981⟩,⟨Z1861,(R (R (zp false [27,63] [40] 0 0 (by decide)) u64 64) u92 92),Z1861,Z1861⟩,⟨bk113.2.1.2.1.1,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z167,(zb 37 0 (by decide)),Z167,Z167⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2053,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2053,Z2053⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨(R u16 Z355 16),(zb 61 3 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1434,(R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u78 78),Z1434,Z1434⟩,⟨bk107.2.1.1.1.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 57 0 [59,61,49] (by decide))⟩,⟨⟨(R u16 Z729 16),(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp true [37,38,55] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z1009,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u112 112),Z1009,Z1009⟩,⟨Z1913,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1913,Z1913⟩,⟨Z2653,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z2653,Z2653⟩,(zb 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 11 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u22 Z1103 22),(R (R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1972,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z1972,Z1972⟩,(zl 51 1 [50,49,55,35,19] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 47 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1326,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1326,Z1326⟩,⟨Z2078,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z2078,Z2078⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨bk1.2.2.2.1.2.2,(R (R (R (zp true [11,13] [32] 0 0 (by decide)) u14 14) u76 76) u78 78),bk1.2.2.2.1.2.2,bk1.2.2.2.1.2.2⟩,⟨(R u22 Z1537 22),(zp true [14,37,55] [] 0 0 (by decide)),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1775,(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1775,Z1775⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 25 4 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z1170 u24 24),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1991,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1991,Z1991⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z310,(zb 53 1 (by decide)),Z310,Z310⟩,⟨Z1383,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1383,Z1383⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (zp true [13,31] [16] 0 0 (by decide)) u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1586,(R (zp true [25,28,41] [] 0 0 (by decide)) u93 93),Z1586,Z1586⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [20,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z941,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z941,Z941⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [23,53] [40] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.1,(zp false [24,30,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 31 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1199 u88 88),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2035,Z2035⟩,(zu 53 1 [55,61,37] (by decide))⟩,⟨⟨Z342,(zb 59 1 (by decide)),Z342,Z342⟩,⟨Z1420,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z1420,Z1420⟩,⟨Z2204,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2204,Z2204⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u16 Z577 16),(zp true [14,37] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1619 u93 93),(zp true [31,35,55] [] 0 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨bk45.2.2.1.1.2.2,(R (R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 59 1 [58,57,63] (by decide))⟩,⟨⟨(R Z986 u81 81),(R (R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u76 76) u78 78) u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1875,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1875,Z1875⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zu 63 1 [62,59,55] (by decide))⟩⟩,⟨⟨⟨Z179,(zb 38 4 (by decide)),Z179,Z179⟩,⟨Z1310,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),Z1310,Z1310⟩,⟨Z2057,(R (R (R (zp false [6,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2057,Z2057⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R u16 Z362 16),(m.conC 6 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1472,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),Z1472,Z1472⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨Z764,(zp true [41,59] [32] 0 1 (by decide)),Z764,Z764⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [38,41,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u16 Z2453 16),(R (R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88) u94 94),(R u16 Z2453 16),(R u16 Z2453 16)⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2661,(zp false [33,53,57] [] 0 0 (by decide)),Z2661,Z2661⟩,(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zb 15 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u22 Z1113 22),(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1979,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1979,Z1979⟩,bk49.2.2.1.1.2.2⟩,⟨⟨(R u22 Z263 22),(m.conC 10 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1342,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),Z1342,Z1342⟩,⟨Z2085,(zp false [9,20,57] [] 0 0 (by decide)),Z2085,Z2085⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.2,(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1574,(zp true [19,22,38] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1781,(R (R (zp false [20,23] [40] 0 0 (by decide)) u24 24) u88 88),Z1781,Z1781⟩,⟨bk49.1.2.2.1.1,(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zu 61 1 [57,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 26 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1186,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78),Z1186,Z1186⟩,⟨Z1995,(R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z1995,Z1995⟩,(R u22 (zu 53 0 [55,49,21] (by decide)) 22)⟩,⟨⟨Z324,(zb 54 2 (by decide)),Z324,Z324⟩,⟨Z1403,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),Z1403,Z1403⟩,⟨Z2171,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2171,Z2171⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1591,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),Z1591,Z1591⟩,⟨bk109.2.1.1.2.2.2,(zp false [20,24,54] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z967,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z967,Z967⟩,⟨Z1838,(R (R (zp false [23,54] [40] 1 0 (by decide)) u24 24) u88 88),Z1838,Z1838⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 11 (by decide)),Z141,Z141⟩,⟨Z1278,(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1278,Z1278⟩,⟨Z2044,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z2044,Z2044⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86)⟩,⟨⟨Z347,(zb 59 4 (by decide)),Z347,Z347⟩,⟨Z1425,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78),Z1425,Z1425⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z618,(zp true [14,59] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R Z1624 u93 93),(zp true [35,37,55] [] 0 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk109.2.1.2.2.1,(R (R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u24 24) u88 88) u92 92) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 59 1 [57,63,43] (by decide))⟩,⟨⟨Z992,(R (R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z992,Z992⟩,⟨Z1884,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),Z1884,Z1884⟩,⟨Z2633,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z2633,Z2633⟩,(zu 63 1 [61,59,31] (by decide))⟩⟩,⟨⟨⟨(R Z189 u76 76),(zb 41 0 (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1314,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),Z1314,Z1314⟩,⟨Z2061,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2061,Z2061⟩,(zl 54 0 [55,50,62,38,22] (by decide))⟩,⟨⟨(R u16 Z371 16),(zb 62 4 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1489,(zp true [14,22,41] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R Z775 u80 80),(zp true [59,61] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.2.1.2.2,(R (R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1950,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1950,Z1950⟩,⟨Z2665,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z2665,Z2665⟩,(zb 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 6 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u112 112),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z1962,(R (R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z1962,Z1962⟩,(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 42 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1319,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1319,Z1319⟩,⟨Z2066,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2066,Z2066⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨(R Z401 u80 80),(zp true [7,19] [32] 0 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1523,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1523,Z1523⟩,⟨bk43.2.1.2.1.2.2,(R (R (R (zp false [18,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1756,(R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1756,Z1756⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [23,33,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 18 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1160,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z1160,Z1160⟩,⟨Z1984,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z1984,Z1984⟩,bk113.2.2.1.1.1⟩,⟨⟨(R Z296 u86 86),(zb 48 5 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (zp true [13,31,55] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R Z2096 u112 112),(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(m.sepC 55 (by decide))⟩,⟨⟨Z474,(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),Z474,Z474⟩,⟨Z1579,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),Z1579,Z1579⟩,⟨bk45.1.2.2.1.2.2,(R (R (R (zp false [20,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z929,(zp true [7,14,19] [] 0 0 (by decide)),Z929,Z929⟩,⟨bk43.1.1.2.2.1.1,(R (R (R (zp false [23,27] [46] 0 1 (by decide)) u24 24) u88 88) u92 92),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.1,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 28 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1191,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),Z1191,Z1191⟩,⟨Z2015,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2015,Z2015⟩,(R u22 (zu 53 0 [61,37,21] (by decide)) 22)⟩,⟨⟨Z332,(zb 55 2 (by decide)),Z332,Z332⟩,⟨(R Z1410 u92 92),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2178,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),Z2178,Z2178⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1606,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),Z1606,Z1606⟩,⟨bk109.1.2.1.2.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z972,(R (R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z972,Z972⟩,⟨Z1856,(R (R (zp false [27,29] [40] 0 0 (by decide)) u92 92) u94 94),Z1856,Z1856⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨Z164,(zb 35 2 (by decide)),Z164,Z164⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2050,(R (R (zp false [6,9,23] [] 0 0 (by decide)) u24 24) u88 88),Z2050,Z2050⟩,(zu 54 0 [55,52,38] (by decide))⟩,⟨⟨Z352,(zb 61 1 (by decide)),Z352,Z352⟩,⟨Z1431,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1431,Z1431⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(zp true [22,55] [32] 0 1 (by decide)),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (R (zp false [23,27,53] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z1003,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u112 112),Z1003,Z1003⟩,⟨Z1889,(zp false [3,9,53] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2648,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 9 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u22 Z1100 22),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1967,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1967,Z1967⟩,(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 44 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1323,(R (R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1323,Z1323⟩,⟨Z2072,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2072,Z2072⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zp true [7,59] [32] 0 1 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u22 Z1530 22),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [18,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1771,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1771,Z1771⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 24 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1165,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78),Z1165,Z1165⟩,⟨Z1988,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z1988,Z1988⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z300,(zb 51 4 (by decide)),Z300,Z300⟩,⟨Z1362,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),Z1362,Z1362⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨Z495,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z495,Z495⟩,⟨Z1583,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1583,Z1583⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R Z933 u81 81),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp false [23,33] [46] 0 1 (by decide)) u24 24) u88 88),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 29 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1196 u88 88),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2021,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2021,Z2021⟩,(zu 53 1 [52,61,37] (by decide))⟩,⟨⟨Z336,(zb 57 5 (by decide)),Z336,Z336⟩,⟨Z1417,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1417,Z1417⟩,⟨Z2201,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2201,Z2201⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨(R Z559 u76 76),(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1616,(R (zp true [28,59,61] [] 0 0 (by decide)) u93 93),Z1616,Z1616⟩,⟨Z2329,(zp false [20,39,51] [] 0 0 (by decide)),Z2329,Z2329⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨(R Z983 u81 81),(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1862,(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u92 92),Z1862,Z1862⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zu 63 1 [62,61,59] (by decide))⟩⟩,⟨⟨⟨Z173,(zb 37 1 (by decide)),Z173,Z173⟩,⟨Z1307,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),Z1307,Z1307⟩,⟨Z2054,(zp false [6,18,54] [] 0 0 (by decide)),Z2054,Z2054⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨Z357,(zb 61 4 (by decide)),Z357,Z357⟩,⟨Z1437,(R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u78 78),Z1437,Z1437⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z1018,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u76 76) u93 93),Z1018,Z1018⟩,⟨bk109.1.1.2.1.1,(zp false [3,17,33] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2654,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z2654,Z2654⟩,(zb 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 14 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u22 Z1104 22),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1973,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z1973,Z1973⟩,(zl 51 1 [50,49,59,35,19] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(zb 47 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1327,(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1327,Z1327⟩,⟨Z2079,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2079,Z2079⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z429,(R (R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u76 76) u78 78),Z429,Z429⟩,⟨(R Z1542 u14 14),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R Z1542 u14 14),(R Z1542 u14 14)⟩,⟨bk43.2.2.1.1.1,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1777,(R (R (zp false [18,23] [40] 0 0 (by decide)) u24 24) u88 88),Z1777,Z1777⟩,⟨bk113.1.2.1.1.2.2,(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 26 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z1172 u24 24),(R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1992,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z1992,Z1992⟩,(zu 53 0 [52,55,37] (by decide))⟩,⟨⟨Z320,(zb 53 4 (by decide)),Z320,Z320⟩,⟨Z1384,(R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u78 78),Z1384,Z1384⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (zp true [13,31] [32] 0 0 (by decide)) u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1587,(zp true [25,31,41] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,bk107.2.2.2.1.1⟩,⟨⟨Z954,(zp true [7,31,55] [] 0 0 (by decide)),Z954,Z954⟩,⟨bk107.1.2.1.1.1,(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zu 62 1 [63,60,58] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 31 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1254,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),Z1254,Z1254⟩,⟨Z2038,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2038,Z2038⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨Z343,(zb 59 2 (by decide)),Z343,Z343⟩,⟨Z1421,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z1421,Z1421⟩,⟨Z2205,(R (R (R (zp false [17,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2205,Z2205⟩,bk49.2.2.2.1.1⟩,⟨⟨Z579,(zp true [14,41] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R Z1620 u93 93),(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R Z988 u81 81),(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u14 14) u76 76) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1876,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),Z1876,Z1876⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zu 63 1 [62,59,31] (by decide))⟩⟩,⟨⟨⟨Z180,(zb 39 1 (by decide)),Z180,Z180⟩,⟨Z1311,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1311,Z1311⟩,⟨Z2058,(R (R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2058,Z2058⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨(R u16 Z364 16),(zb 62 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1473,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1473,Z1473⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨(R Z772 u80 80),(zp true [41,61] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R Z2456 u64 64),(R (R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u76 76) u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2662,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z2662,Z2662⟩,(zb 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 17 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u22 Z1114 22),(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1980,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1980,Z1980⟩,(zl 52 0 [53,54,60,36,20] (by decide))⟩,⟨⟨(R Z269 u14 14),(zb 47 5 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1343,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),Z1343,Z1343⟩,⟨Z2087,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2087,Z2087⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1575,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1575,Z1575⟩,⟨(R (R Z2294 u76 76) u112 112),(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨(R u22 Z894 22),(R (R (zp true [7,13,55] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1782,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1782,Z1782⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 26 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1187,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78),Z1187,Z1187⟩,⟨Z1996,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1996,Z1996⟩,(zu 53 0 [55,61,37] (by decide))⟩,⟨⟨Z328,(m.conC 3 (by decide)),Z328,Z328⟩,⟨Z1404,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),Z1404,Z1404⟩,⟨Z2174,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z2174,Z2174⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1592,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1592,Z1592⟩,⟨bk109.2.1.1.1.2,(zp false [20,24,57] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z968,(R (R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z968,Z968⟩,⟨Z1843,(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),Z1843,Z1843⟩,⟨bk49.2.1.1.2.1,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨Z159,(zb 33 1 (by decide)),Z159,Z159⟩,⟨Z1283,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),Z1283,Z1283⟩,⟨Z2046,(zp false [5,39,51] [] 0 0 (by decide)),Z2046,Z2046⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u86 86)⟩,⟨⟨Z348,(zb 59 5 (by decide)),Z348,Z348⟩,⟨Z1426,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z1426,Z1426⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk113.2.2.2.2.2.1⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,61] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1625,(zp true [35,38,41] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk109.2.1.2.2.2.1,(R (R (R (zp false [23,27,30] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 59 1 [63,51,43] (by decide))⟩,⟨⟨Z993,(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),Z993,Z993⟩,⟨Z1885,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z1885,Z1885⟩,⟨Z2636,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z2636,Z2636⟩,(zu 63 1 [61,55,31] (by decide))⟩⟩,⟨⟨⟨Z190,(zb 41 1 (by decide)),Z190,Z190⟩,⟨Z1315,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1315,Z1315⟩,⟨Z2062,(R (R (zp false [6,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2062,Z2062⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨Z380,(zb 62 5 (by decide)),Z380,Z380⟩,⟨Z1490,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1490,Z1490⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z776,(R (R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u76 76) u78 78),Z776,Z776⟩,⟨Z1731,(R (R (zp false [3,23] [40] 0 0 (by decide)) u24 24) u88 88),Z1731,Z1731⟩,⟨bk49.1.1.2.1.1,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z1042,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),Z1042,Z1042⟩,⟨Z1955,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z1955,Z1955⟩,⟨Z2666,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z2666,Z2666⟩,(zb 5 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
