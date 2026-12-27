import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s35653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 8855364976076177129488) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704884293) (lf 846766899294666764) (lf 5704884293) (lf 5704884293)) (node (lf 16040927463) (lf 134153572876356) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3408215) (lf 2885787659) (lf 2885787659)) (node (lf 1360147564766511118) (lf 136352327729216) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 100949364644899552838074382) (lf 846777894947979284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 130307497500845)) (node (node (lf 9731940489) (lf 3539327) (lf 9731940489) (lf 9731940489)) (node (lf 9002857884217955877012) (lf 9298275998224501112872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 1062953976402378814) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 112434676543674628493180980)) (node (node (lf 10551960982613777367054) (lf 1080958479508570156) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1414197357364789290) (lf 15838576723) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 15101305037) (lf 9002839863767970807850) (lf 15101305037) (lf 15101305037)) (lf 16980599019))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749897) (lf 139648580960286) (lf 15637749897) (lf 15637749897)) (node (lf 5436399625) (lf 104463000387596) (lf 5436399625) (lf 5436399625)) (lf 136905372803303)) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475229286544) (lf 123159530176596) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 6510223439) (lf 134150351650836) (lf 6510223439) (lf 6510223439)) (lf 140203907735787)) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 9150512907644345892928) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 16375873652) (lf 1728711) (lf 1728711)) (lf 9298276040563618513108)) (node (node (lf 123708011454609) (lf 1080976073842098252) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592311) (lf 6789068426640514777096) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818524) (lf 8560118010396182773810) (lf 193520556818524) (lf 193520556818524)) (lf 139104664395965))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 1351139264859291684) (lf 112161729380396) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 13758980235) (lf 7674674275065304383502) (lf 13758980235) (lf 13758980235)) (lf 15906726091)) (node (node (lf 43432789811215) (lf 3408241) (lf 43432789811215) (lf 43432789811215)) (node (lf 29140480991253) (lf 9297915704756752678942) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573325) (lf 801734202898137130) (lf 123709085573325) (lf 123709085573325)) (lf 13577312605488510992464)) (node (node (lf 253975) (lf 14227767331) (lf 253975) (lf 253975)) (node (lf 66524816023607) (lf 8855446074954330406990) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007709) (lf 101166076067876) (lf 1007709) (lf 1007709)) (lf 16712130791)) (node (node (lf 88255274378863047984037892) (lf 1144052856904466556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117047) (lf 7674611221371986198536) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 12617973816) (lf 1990887) (lf 1990887)) (lf 140204310388927))) (node (node (node (lf 1140924423) (lf 3391821) (lf 1140924423) (lf 1140924423)) (node (lf 130304812884133) (lf 138550545711156) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 1098966279941685268) (lf 114912724033677) (lf 114912724033677)) (lf 110016382146554406048989228)) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 9150404802561591132190) (lf 134702322573477) (lf 134702322573477)) (node (lf 696403) (lf 11946688562) (lf 696403) (lf 696403)) (lf 7852679219)) (node (node (lf 1261038683465875464) (lf 17046986878) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 136901614297269) (lf 950357388916310052) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056415) (lf 855787294433984550) (lf 2056415) (lf 2056415)) (lf 136905775554793)) (node (node (lf 127005875314855) (lf 6641584550441164013584) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575613) (lf 134149546344456) (lf 12953575613) (lf 12953575613)) (node (lf 7852564549) (lf 15570796648) (lf 7852564549) (lf 7852564549)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 92369580261406) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026937276964839618) (lf 6789167508031340363788) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911047) (lf 129756331606096) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3539287) (lf 11476770955) (lf 11476770955)) (node (lf 12953428113) (lf 116561923440716) (lf 12953428113) (lf 12953428113)) (node (lf 131405666967695) (lf 8781478922788425629716) (lf 131405666967695) (lf 131405666967695)) (lf 8855504637150434525356)) (node (node (lf 10805715081) (lf 878294295977984016) (lf 10805715081) (lf 10805715081)) (node (lf 34638307680295) (lf 9150666019036560490540) (lf 34638307680295) (lf 34638307680295)) (node (lf 680007) (lf 1062957274937262148) (lf 680007) (lf 680007)) (lf 139104664576213)) (node (node (lf 88521357582479) (lf 878301994975412276) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472885) (lf 76974940848136) (lf 139101174472885) (lf 139101174472885)) (node (lf 16980353229) (lf 1044938479052324906) (lf 16980353229) (lf 16980353229)) (lf 2072701))) (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 368683) (lf 105564391079976) (lf 368683) (lf 368683)) (node (lf 7046995977) (lf 114358605185036) (lf 7046995977) (lf 7046995977)) (lf 136905372803241)) (node (node (lf 112709673787525) (lf 3309923) (lf 112709673787525) (lf 112709673787525)) (node (lf 7717969971) (lf 139652204838996) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412305) (lf 103365100175396) (lf 53331750412305) (lf 53331750412305)) (lf 140203907735759)) (node (node (lf 5704425477) (lf 12215148598) (lf 5704425477) (lf 5704425477)) (node (lf 7010591510958326464662) (lf 9298113881832055013440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826967) (lf 6789167521225479897124) (lf 1826967) (lf 1826967)) (lf 9298262528114529304756)) (node (node (lf 1008911880453079184) (lf 1080980471888609364) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 69823350956063) (lf 81372987424776) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764496) (lf 855787295239290930) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139548161054572732))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 11611234445) (lf 131952938975276) (lf 11611234445) (lf 11611234445)) (node (lf 42336231399437) (lf 104463134605326) (lf 42336231399437) (lf 42336231399437)) (lf 16040943787)) (node (node (lf 113809185431691) (lf 3506545) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864357) (lf 7527046288075924013086) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085573265) (lf 882798996190953514) (lf 123709085573265) (lf 123709085573265)) (lf 1657386792662138960)) (node (node (lf 10671546515) (lf 15033172003) (lf 10671546515) (lf 10671546515)) (node (lf 35737953542185) (lf 950363984375562252) (lf 35737953542185) (lf 35737953542185)) (node (lf 679963) (lf 104464611000356) (lf 679963) (lf 679963)) (lf 17114783975)) (node (node (lf 125906229469349) (lf 98965710602256) (lf 125906229469349) (lf 125906229469349)) (node (lf 139650863194294) (lf 846777894142672904) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925315) (lf 8560226100085774745656) (lf 1925315) (lf 1925315)) (lf 1148553160883421374))) (node (node (node (lf 2751602697) (lf 3408207) (lf 2751602697) (lf 2751602697)) (node (lf 4228210727) (lf 113261912113206) (lf 4228210727) (lf 4228210727)) (node (lf 8707854109071898132676) (lf 846766899831537684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057873069)) (node (node (lf 44531361882121) (lf 3391869) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859493557) (lf 8855392005370522796062) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728659) (lf 936849888300892216) (lf 1728659) (lf 1728659)) (lf 9224480056519836713138)) (node (node (lf 2080595987) (lf 878300893987373086) (lf 2080595987) (lf 2080595987)) (node (lf 106115288703145) (lf 14161362986) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056395) (lf 114360350015526) (lf 2056395) (lf 2056395)) (lf 1121531563521933528)) (node (node (lf 1035920284480454790) (lf 9150359758868735950864) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12953575585) (lf 7231790286609372577804) (lf 12953575585) (lf 12953575585)) (node (lf 15638241477) (lf 107764890763326) (lf 15638241477) (lf 15638241477)) (lf 3375377)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 105563719991326) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172895966150788) (lf 8707664920497642422284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 134155988795496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3490139) (lf 11476885643) (lf 11476885643)) (node (lf 16174817449) (lf 138552156323916) (lf 16174817449) (lf 16174817449)) (node (lf 8781650092566125297806) (lf 12617678868) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 918841536031588368) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730988573316399126) (lf 9150404814656219037748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 581655) (lf 1071971071261786192) (lf 581655) (lf 581655)) (lf 139104933028021)) (node (node (lf 8191075032088930599054) (lf 1080962877555081268) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138551351550132) (lf 6272532570977943535624) (lf 138551351550132) (lf 138551351550132)) (node (lf 778271) (lf 107763548586026) (lf 778271) (lf 778271)) (lf 1711436586065690716))) (node (node (node (lf 2483200005) (lf 3522871) (lf 2483200005) (lf 2483200005)) (node (lf 1053936882281627786) (lf 123156577386536) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12101532530699875680264) (lf 1071944681774759950) (lf 12101532530699875680264) (lf 12101532530699875680264)) (lf 1117020816129425576)) (node (node (lf 7527046280383705464964) (lf 3342697) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1089971177462849698) (lf 139653010145376) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 5436448785) (lf 1044925284241702948) (lf 5436448785) (lf 5436448785)) (lf 1080995317913796814)) (node (node (lf 117110136283269) (lf 12885450816) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 9298239982621621616704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002143725928598) (lf 846774597486788644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523817079)) (node (node (lf 319523) (lf 1080987068958376032) (lf 319523) (lf 319523)) (node (lf 516127) (lf 882793497022201864) (lf 516127) (lf 516127)) (node (lf 1013431976446263456) (lf 12617924658) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 2089087))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 100067638165556) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 130851414065166) (lf 59928551661581) (lf 59928551661581)) (lf 1941613)) (node (node (lf 113810124955787) (lf 3309941) (lf 113810124955787) (lf 113810124955787)) (node (lf 103916265447603) (lf 9150359766565317345310) (lf 103916265447603) (lf 103916265447603)) (node (lf 132505178579089) (lf 1098971778305130538) (lf 132505178579089) (lf 132505178579089)) (lf 16175194349)) (node (node (lf 12282159239) (lf 16107044899) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119913) (lf 950349691261059092) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608356753915930) (lf 134151425392676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528440393833)) (node (node (lf 8412490009117514285188) (lf 113259361976336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 8560117987306438590472) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 9003074058645175894072) (lf 1597603) (lf 1597603)) (lf 3227907))) (node (node (node (lf 756683911430455428) (lf 3539279) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449600043) (lf 136351656640566) (lf 7449600043) (lf 7449600043)) (node (lf 8707854107422429315212) (lf 6789167512429386874900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091621)) (node (node (lf 88520417992845) (lf 3506557) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996881045) (lf 7084360464600666636328) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200348022960848916) (lf 12349341752) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 68727329415221)) (node (node (lf 221195) (lf 1144021518340046878) (lf 221195) (lf 221195)) (node (lf 864792845495992488) (lf 1728700) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810525) (lf 8560090984400371990570) (lf 1810525) (lf 1810525)) (lf 1121531562716496056)) (node (node (lf 31338833174565) (lf 9150449830861283524624) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953526433) (lf 103364831576076) (lf 12953526433) (lf 12953526433)) (node (lf 15906676901) (lf 134153170223166) (lf 15906676901) (lf 15906676901)) (lf 3522833)))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 123155906297886) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893165191) (lf 101164465455116) (lf 13893165191) (lf 13893165191)) (lf 66528037642281)) (node (node (lf 42334217674763) (lf 3408225) (lf 42334217674763) (lf 42334217674763)) (node (lf 131954281644200) (lf 131955220676686) (lf 131954281644200) (lf 131954281644200)) (node (lf 5436465229) (lf 9002947938064399990804) (lf 5436465229) (lf 5436465229)) (lf 8523735147)) (node (node (lf 10403094675) (lf 10940039198) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 9371900851529957670964) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827033) (lf 15570567272) (lf 1827033) (lf 1827033)) (lf 139104664461525)) (node (node (lf 8191210140077751713934) (lf 1008913531129298998) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 7674485120582419595272) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 130853293113386) (lf 1826975) (lf 1826975)) (lf 139105067245757))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 139649252048936) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 7674611224670521081870) (lf 1663051) (lf 1663051)) (lf 7449976939)) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 138555109113976) (lf 1482805) (lf 1482805)) (node (lf 7584096337) (lf 1044926383753330726) (lf 7584096337) (lf 7584096337)) (lf 1974385)) (node (node (lf 954862087049461892) (lf 13690830915) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655861) (lf 8265069198701746569292) (lf 3825655861) (lf 3825655861)) (node (lf 136354476007636) (lf 97867541135396) (lf 136354476007636) (lf 136354476007636)) (lf 8523800631)) (node (node (lf 1400995) (lf 1135039060579942512) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 90169080578056) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 129754318340146) (lf 1990885) (lf 1990885)) (lf 14093884494345342271550))) (node (node (node (lf 13355835527) (lf 3457353) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 116560312827956) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082885) (lf 828750302298963988) (lf 114912724082885) (lf 114912724082885)) (lf 68727060930605)) (node (node (lf 927820697673220230) (lf 3424633) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995749) (lf 8855247890182446678046) (lf 103915996995749) (lf 103915996995749)) (node (lf 1080978823360118928) (lf 855781796473192498) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16175177961)) (node (node (lf 3825393673) (lf 16644333688) (lf 3825393673) (lf 3825393673)) (node (lf 8120705081) (lf 116010826072120) (lf 8120705081) (lf 8120705081)) (node (lf 2056413) (lf 846774597621006374) (lf 2056413) (lf 2056413)) (lf 1693419988264583224)) (node (node (lf 3691323431) (lf 136349106503696) (lf 3691323431) (lf 3691323431)) (node (lf 21475369022) (lf 8707745983091911983112) (lf 21475369022) (lf 21475369022)) (node (lf 7047258149) (lf 1062953978281427006) (lf 7047258149) (lf 7047258149)) (lf 3326211))) (node (node (node (lf 92368641532038) (lf 3473749) (lf 92368641532038) (lf 92368641532038)) (node (lf 7449403407) (lf 113262583201856) (lf 7449403407) (lf 7449403407)) (node (lf 100949364644900102929465414) (lf 7010564470111323176980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104396091565)) (node (node (lf 10805715087) (lf 3408255) (lf 10805715087) (lf 10805715087)) (node (lf 6936804533563976614036) (lf 9297978760649094119464) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 127555966599272) (lf 121510330671253) (lf 121510330671253)) (lf 68727329300565)) (node (node (lf 1302559) (lf 878301994170105896) (lf 1302559) (lf 1302559)) (node (lf 1116998273120780456) (lf 14161526846) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6241820749) (lf 846777896424374314) (lf 6241820749) (lf 6241820749)) (lf 1024123)) (node (node (lf 57728185999399) (lf 8265060158517142978576) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 1098966279404814348) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 114362363281476) (lf 7449944167) (lf 7449944167)) (lf 3424537))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 9371873810140984098832) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 90169349013516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 8707908152260916215888) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033517067) (lf 3424599) (lf 5033517067) (lf 5033517067)) (node (lf 12953428137) (lf 138551351017536) (lf 12953428137) (lf 12953428137)) (node (lf 131405666967755) (lf 7674674278363839266836) (lf 131405666967755) (lf 131405666967755)) (lf 139104127393965)) (node (node (lf 10805715085) (lf 10939924496) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 9150404810258172526636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 1071961175657136190) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104933028083)) (node (node (lf 86441664369572064459407374) (lf 1116987276527599660) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1414197357364789274) (lf 15839420524) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 16980386013) (lf 101166478721066) (lf 16980386013) (lf 16980386013)) (lf 17114816755))) (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 128105521160329) (lf 94569274638376) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047012361) (lf 7674728317161321299980) (lf 7047012361) (lf 7047012361)) (lf 136904835915945)) (node (node (lf 9887797121270128132100) (lf 3539297) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 131955623329876) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 765702107344224292) (lf 7583965263) (lf 7583965263)) (lf 132507192090831)) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 9298086860234290741312) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 6567788577942053109796) (lf 2023635) (lf 2023635)) (lf 9298276040563618513076)) (node (node (lf 105563922088080) (lf 1117004870861127756) (lf 105563922088080) (lf 105563922088080)) (node (lf 69823350956087) (lf 7674512142180183867400) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818512) (lf 8707691962986127622194) (lf 193520556818512) (lf 193520556818512)) (lf 139104127525053))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 1351139264859291660) (lf 113261241024556) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 15772278987) (lf 1071960074937548814) (lf 15772278987) (lf 15772278987)) (lf 15906726059)) (node (node (lf 5301739535) (lf 3441009) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412517) (lf 9371702681051725103134) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178595533) (lf 828755800662409258) (lf 132505178595533) (lf 132505178595533)) (lf 1657386792662171752)) (node (node (lf 450583) (lf 14228414548) (lf 450583) (lf 450583)) (node (lf 3825655849) (lf 9150666041026793046100) (lf 3825655849) (lf 3825655849)) (node (lf 761883) (lf 1062952877159186468) (lf 761883) (lf 761883)) (lf 16712130743)) (node (node (lf 88255274414891845003001860) (lf 86871082516496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200686117023) (lf 93467615510536) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892547) (lf 104465953177656) (lf 1892547) (lf 1892547)) (lf 1148555360443678942))) (node (node (node (lf 2751537159) (lf 3457357) (lf 2751537159) (lf 2751537159)) (node (lf 130303739076749) (lf 139650057355316) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 10738630676) (lf 130306155323533) (lf 130306155323533)) (lf 110016824868412175078228012)) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 9371765731446508404766) (lf 134702322573461) (lf 134702322573461)) (node (lf 1745107) (lf 103366442352696) (lf 1745107) (lf 1745107)) (lf 16443662515)) (node (node (lf 153935386165256) (lf 17047249022) (lf 153935386165256) (lf 153935386165256)) (node (lf 106115288719529) (lf 950360687451242532) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 12617826342) (lf 1728715) (lf 1728715)) (lf 136905641238713)) (node (node (lf 127004935774343) (lf 7822176171160722800656) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115691421857) (lf 720657313635139596) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778560549) (lf 15839232108) (lf 6778560549) (lf 6778560549)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 94568603549726) (lf 128104447402149) (lf 128104447402149)) (node (lf 954875284410613892) (lf 846770197829599244) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911015) (lf 130855843250256) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 16174817453) (lf 123158993305676) (lf 16174817453) (lf 16174817453)) (node (lf 131405532684431) (lf 9002839851673342902292) (lf 131405532684431) (lf 131405532684431)) (lf 9298240007368015970476)) (node (node (lf 114909770817673) (lf 878300893047848976) (lf 114909770817673) (lf 114909770817673)) (node (lf 65424633258023) (lf 9372026947921477763116) (lf 65424633258023) (lf 65424633258023)) (node (lf 974931) (lf 13154648132) (lf 974931) (lf 974931)) (lf 139104664576181)) (node (node (lf 105014166282391) (lf 878307492533633076) (lf 105014166282391) (lf 105014166282391)) (node (lf 139101174472877) (lf 5460875831733246869512) (lf 139101174472877) (lf 139101174472877)) (node (lf 794719) (lf 1062952877561839658) (lf 794719) (lf 794719)) (lf 14020088513050675347548))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1409392645) (lf 1409392645)) (node (lf 352267) (lf 112161460944936) (lf 352267) (lf 352267)) (node (lf 7047094281) (lf 127552744914956) (lf 7047094281) (lf 7047094281)) (lf 1117024664621465828)) (node (node (lf 112711552868493) (lf 3342691) (lf 112711552868493) (lf 112711552868493)) (node (lf 92487031301390908245950482) (lf 131956428636256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434513) (lf 855774099891798052) (lf 62127843434513) (lf 62127843434513)) (lf 140203773485263)) (node (node (lf 5704687637) (lf 13087719478) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925158) (lf 8855446067257749012544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023623) (lf 846770199440212004) (lf 2023623) (lf 2023623)) (lf 9298276040562678857908)) (node (node (lf 1008911880453079184) (lf 1117009268907638868) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 516151) (lf 765699906710355976) (lf 516151) (lf 516151)) (node (lf 8302034753247350751392) (lf 936852088532107314) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1139548160517701820))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1006706695) (lf 1006706695)) (node (lf 15906218155) (lf 136350985551916) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162629) (lf 107761669537806) (lf 59928820162629) (lf 59928820162629)) (lf 16846250155)) (node (node (lf 87420906365063) (lf 3539313) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 7600833264370896437278) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595473) (lf 1044928582776586282) (lf 132505178595473) (lf 132505178595473)) (lf 1657386792527921232)) (node (node (lf 12282159251) (lf 15033720928) (lf 12282159251) (lf 12282159251)) (node (lf 4362543157) (lf 1004407179904008204) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 114360215797796) (lf 1007691) (lf 1007691)) (lf 17114783927)) (node (node (lf 125906229502117) (lf 100065222246416) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019871287656606) (lf 7010591485112017682440) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925283) (lf 114361557975096) (lf 1925283) (lf 1925283)) (lf 9408965512754617893054))) (node (node (node (lf 139273) (lf 3440975) (lf 139273) (lf 139273)) (node (lf 2886000655) (lf 116560447045686) (lf 2886000655) (lf 2886000655)) (node (lf 8117504253868195217548) (lf 9002749779680795328532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127639757)) (node (node (lf 1225023080250851336) (lf 3416479) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101716973625493) (lf 9371954882630858309662) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1062950677867495480) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 2080595979) (lf 918841536971112478) (lf 2080595979) (lf 2080595979)) (node (lf 136902151184565) (lf 828760193541537842) (lf 136902151184565) (lf 136902151184565)) (node (lf 1663131) (lf 129753513033766) (lf 1663131) (lf 1663131)) (lf 1121531563521933496)) (node (node (lf 8486322021408760414342) (lf 9371720687753653223440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559225) (lf 9002677717688710758412) (lf 12953559225) (lf 12953559225)) (node (lf 15638241445) (lf 114361960628286) (lf 15638241445) (lf 15638241445)) (lf 3440913)))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 11342749833) (lf 112160789856286) (lf 11342749833) (lf 11342749833)) (node (lf 1630279) (lf 97865930522636) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 130857722298476) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3539291) (lf 13624500363) (lf 13624500363)) (node (lf 16174620817) (lf 139651667968076) (lf 16174620817) (lf 16174620817)) (node (lf 8781650092566125265038) (lf 104463537258516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69826572574799)) (node (node (lf 1204243) (lf 1008913528579162128) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 7822284277342989189172) (lf 105015777091763) (lf 105015777091763)) (node (lf 974871) (lf 13959954512) (lf 974871) (lf 974871)) (lf 136905641205973)) (node (node (lf 8191210140627843104918) (lf 1116991674574110772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138551351550124) (lf 6567680476157833232392) (lf 138551351550124) (lf 138551351550124)) (node (lf 1843423) (lf 114360618450986) (lf 1843423) (lf 1843423)) (lf 14020088513050675347548))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 131952670539816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1477237857080344584) (lf 10738581518) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 1117024664621465768)) (node (node (lf 918828891648401546) (lf 3178861) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929043885775664726162) (lf 136355548954736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 1062939682751217700) (lf 62128917192781) (lf 62128917192781)) (lf 1144046262788374734)) (node (node (lf 98966046916740) (lf 13087801408) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 9372026958916594040896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 7010564478907416199204) (lf 15101272277) (lf 15101272277)) (lf 8121147447)) (node (node (lf 417827) (lf 1117015865977405536) (lf 417827) (lf 417827)) (node (lf 1040447) (lf 1044923083607834632) (lf 1040447) (lf 1040447)) (node (lf 106994141370981130044981282) (lf 8560145031993947045938) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902529118))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 12684992677) (lf 105565196386356) (lf 12684992677) (lf 12684992677)) (node (lf 100344827939109294114947140) (lf 738678309751390228) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68727060930667)) (node (node (lf 113810124955783) (lf 3252619) (lf 113810124955783) (lf 113810124955783)) (node (lf 101716973740197) (lf 9371720695450234617886) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353681) (lf 11409817642) (lf 132506252353681) (lf 132506252353681)) (lf 132507192074449)) (node (node (lf 819742003734659206) (lf 16107462768) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120639541) (lf 122606553661476) (lf 8120639541) (lf 8120639541)) (node (lf 1827037) (lf 846770199574429734) (lf 1827037) (lf 1827037)) (lf 66528440295481)) (node (node (lf 8412526037914533249156) (lf 116557896908816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028280) (lf 101164197019656) (lf 175926223028280) (lf 175926223028280)) (node (lf 8929278100447367282850) (lf 129754720993336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391))) (node (node (node (lf 79174032212100) (lf 3375445) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449436175) (lf 138550679928886) (lf 7449436175) (lf 7449436175)) (node (lf 8707854109071898083468) (lf 9002776801278559600660) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057823949)) (node (node (lf 9731956877) (lf 3539325) (lf 9731956877) (lf 9731956877)) (node (lf 134702859460773) (lf 9150395800859894513704) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879316) (lf 104466222415934) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 68727597867093)) (node (node (lf 10671579283) (lf 810740302842593320) (lf 10671579283) (lf 10671579283)) (node (lf 9150449853405433594024) (lf 1540191) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 6510321749) (lf 8707664936990316838954) (lf 6510321749) (lf 6510321749)) (lf 1121530463204868280)) (node (node (lf 22542605918217) (lf 9298023783451228373008) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194305118368) (lf 882793497290637324) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443547845) (lf 8560226106682844512324) (lf 16443547845) (lf 16443547845)) (lf 3293461)))) (node (node (node (node (lf 1597579) (lf 3359023) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 131951999451166) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035941177349128326) (lf 855787292689154060) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7584161833)) (node (node (lf 42334217707533) (lf 3440993) (lf 42334217707533) (lf 42334217707533)) (node (lf 131952939434128) (lf 136353267253326) (lf 131952939434128) (lf 131952939434128)) (node (lf 53331750412365) (lf 9003056024455457079316) (lf 53331750412365) (lf 53331750412365)) (lf 8523735143)) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 9150449851752004452406) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 1099008062188847212) (lf 1777863) (lf 1777863)) (lf 139104664461493)) (node (node (lf 106113677910161) (lf 954870336271843392) (lf 106113677910161) (lf 106113677910161)) (node (lf 532543) (lf 9002650693891923230728) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 134151828045866) (lf 1843297) (lf 1843297)) (lf 139105067180221))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 98967589650476) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 93468018163726) (lf 5302231115) (lf 5302231115)) (lf 7315742763)) (node (node (lf 1140973579) (lf 3162479) (lf 1140973579) (lf 1140973579)) (node (lf 31339638579237) (lf 139654620758136) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223377) (lf 1062940782262845478) (lf 6510223377) (lf 6510223377)) (lf 62129856946281)) (node (node (lf 954862087049461892) (lf 13691805772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136309) (lf 8855365009061525962828) (lf 66524279136309) (lf 66524279136309)) (node (lf 778333) (lf 846777896021721124) (lf 778333) (lf 778333)) (lf 7986798647)) (node (node (lf 1466531) (lf 1144046259834699888) (lf 1466531) (lf 1466531)) (node (lf 69823216672799) (lf 6567788562548890320904) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 134152364916786) (lf 1876163) (lf 1876163)) (lf 115457101795695841518534718))) (node (node (node (lf 11208417415) (lf 3490121) (lf 11208417415) (lf 11208417415)) (node (lf 15906349229) (lf 123157382692916) (lf 15906349229) (lf 15906349229)) (node (lf 130305886871693) (lf 103364831641620) (lf 130305886871693) (lf 130305886871693)) (lf 62129722466349)) (node (node (lf 927828394321764490) (lf 3449251) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103915996995733) (lf 9150395795362336374814) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855446076609906966672) (lf 936846589766008882) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16175177937)) (node (node (lf 3825377289) (lf 16644595832) (lf 3825377289) (lf 3825377289)) (node (lf 8120639529) (lf 116012436684880) (lf 8120639529) (lf 8120639529)) (node (lf 1810587) (lf 7010564480006927826982) (lf 1810587) (lf 1810587)) (lf 13872496543863466164280)) (node (node (lf 3691307015) (lf 138548129792016) (lf 3691307015) (lf 3691307015)) (node (lf 175926223028280) (lf 107761266884616) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852630117) (lf 12752224318) (lf 7852630117) (lf 7852630117)) (lf 3350935))) (node (node (node (lf 92368641532036) (lf 3490133) (lf 92368641532036) (lf 92368641532036)) (node (lf 7449600015) (lf 116561118134336) (lf 7449600015) (lf 7449600015)) (node (lf 100948774286038799349235726) (lf 8707664924895688933396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507057627309)) (node (node (lf 114909770817679) (lf 3441023) (lf 114909770817679) (lf 114909770817679)) (node (lf 9002857885867424759972) (lf 9371765736944066543656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206549) (lf 129754989854828) (lf 134705007206549) (lf 134705007206549)) (lf 68727329300533)) (node (node (lf 10551960965571011592206) (lf 1135014319756378152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1116998273120764072) (lf 14966833214) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8389369941) (lf 7010591503803715354666) (lf 8389369941) (lf 8389369941)) (lf 1040507)) (node (node (lf 57727112241161) (lf 8855355968876922372112) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 10738565132) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 127556503011396) (lf 7047274535) (lf 7047274535)) (lf 3473689))))) (node (node (node (node (node (lf 1106053) (lf 3440927) (lf 1106053) (lf 1106053)) (node (lf 10920940896786378440712) (lf 9298113855443775946768) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125908377247941) (lf 91268860657676) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 8781695128555888640080) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3473751) (lf 9597722763) (lf 9597722763)) (node (lf 11611218065) (lf 139650862661696) (lf 11611218065) (lf 11611218065)) (node (lf 131405666967751) (lf 8560117993903508357140) (lf 131405666967751) (lf 131405666967751)) (lf 9298240007368016167116)) (node (node (lf 114909770817677) (lf 13087408144) (lf 114909770817677) (lf 114909770817677)) (node (lf 1499191) (lf 9371765739143089799212) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 12751994942) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905641320661)) (node (node (lf 88521357615247) (lf 1116999921515298860) (lf 88521357615247) (lf 88521357615247)) (node (lf 1414197357364723738) (lf 5460866824533992112136) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 14832804045) (lf 855787294702420010) (lf 14832804045) (lf 14832804045)) (lf 17114816747))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 8560118005452542083208) (lf 98967321215016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7047094341) (lf 8707745985290935238668) (lf 7047094341) (lf 7047094341)) (lf 136905372803301)) (node (node (lf 9887797121270329483268) (lf 3162467) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691421747) (lf 136353669906516) (lf 3691421747) (lf 3691421747)) (node (lf 5436465169) (lf 801730904363253796) (lf 5436465169) (lf 5436465169)) (lf 140203907735783)) (node (node (lf 5704425491) (lf 12080930868) (lf 5704425491) (lf 5704425491)) (node (lf 105015642742935) (lf 9371873836529263165504) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827015) (lf 91270471270436) (lf 1827015) (lf 1827015)) (lf 9298276040563618382004)) (node (node (lf 123156108132496) (lf 1008919579315667022) (lf 123156108132496) (lf 123156108132496)) (node (lf 4362592287) (lf 8559955857719852957704) (lf 4362592287) (lf 4362592287)) (node (lf 123709890896033) (lf 9002839868166017318962) (lf 123709890896033) (lf 123709890896033)) (lf 1139548161054703836))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 116559775957036) (lf 11611234469) (lf 11611234469)) (node (lf 8634004080183119200394) (lf 12617629710) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846282987)) (node (node (lf 5301854223) (lf 3457393) (lf 5301854223) (lf 5301854223)) (node (lf 64324987412501) (lf 6641602572536254922782) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858316945) (lf 103365502828586) (lf 114912858316945) (lf 114912858316945)) (lf 13577312605488510992464)) (node (node (lf 3691241495) (lf 14227767363) (lf 3691241495) (lf 3691241495)) (node (lf 66524279136297) (lf 103363220496392) (lf 66524279136297) (lf 66524279136297)) (node (lf 680011) (lf 1098981674178215972) (lf 680011) (lf 680011)) (lf 17114783987)) (node (node (lf 88255274414894044026257412) (lf 92368640737296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551833759) (lf 8560090965708674318344) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 8560172056890246201400) (lf 1892515) (lf 1892515)) (lf 1148555360443547838))) (node (node (node (lf 1140924421) (lf 3490125) (lf 1140924421) (lf 1140924421)) (node (lf 130304812884109) (lf 105565330604086) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 6567779561946705330196) (lf 130305886822541) (lf 130305886822541)) (lf 139104396091627)) (node (node (lf 44531361898509) (lf 3219847) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447589) (lf 9150449838557864919070) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728707) (lf 855785095008075832) (lf 1728707) (lf 1728707)) (lf 16577880243)) (node (node (lf 153935386148872) (lf 774708756708950046) (lf 153935386148872) (lf 153935386148872)) (node (lf 136902151184567) (lf 1004407181514620964) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056403) (lf 104464745218086) (lf 2056403) (lf 2056403)) (lf 136905641107641)) (node (node (lf 819747502366670982) (lf 9150341744470226436112) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12953575609) (lf 6567707499954620760076) (lf 12953575609) (lf 12953575609)) (node (lf 15906709733) (lf 15973449838) (lf 15906709733) (lf 15906709733)) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 11342766217) (lf 98966650126366) (lf 11342766217) (lf 11342766217)) (node (lf 1026932878448541828) (lf 93467883945996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 134154378182736) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403045515) (lf 3391835) (lf 10403045515) (lf 10403045515)) (node (lf 16174653585) (lf 131955086458956) (lf 16174653585) (lf 16174653585)) (node (lf 8781650092566125297862) (lf 101165002326036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9298226494919463764140)) (node (node (lf 14026940553) (lf 878301992559493136) (lf 14026940553) (lf 14026940553)) (node (lf 93696104730989123407855638) (lf 9372062976718496792620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778263) (lf 1044949473497514064) (lf 778263) (lf 778263)) (lf 139104933028069)) (node (node (lf 105014166282383) (lf 954870335466537012) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971885) (lf 6051171642093026263048) (lf 139100905971885) (lf 139100905971885)) (node (lf 778319) (lf 12617859114) (lf 778319) (lf 778319)) (lf 1711436586065756268))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 113260972589096) (lf 94569476931722) (lf 94569476931722)) (node (lf 1477237857751449668) (lf 129751768203276) (lf 1477237857751449668) (lf 1477237857751449668)) (lf 9150666052579048063144)) (node (node (lf 774698310208405636) (lf 3211625) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133602945179827) (lf 136354475212896) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510223437) (lf 882795697656070180) (lf 6510223437) (lf 6510223437)) (lf 140203773452495)) (node (node (lf 10182981059645083369476) (lf 12885426211) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 9371954901322555981888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1630359) (lf 93469494558756) (lf 1630359) (lf 1630359)) (lf 2023543)) (node (node (lf 123158188531856) (lf 1135023667417153620) (lf 123158188531856) (lf 123158188531856)) (node (lf 4228309023) (lf 828750301493657608) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764448) (lf 1044938479589195826) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 9335178535360133824700))) (node (node (node (lf 2617368583) (lf 3227973) (lf 2617368583) (lf 2617368583)) (node (lf 103915460059277) (lf 138550008840236) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 114358739402766) (lf 44535388872717) (lf 44535388872717)) (lf 15772246187)) (node (node (lf 113809185431687) (lf 3178869) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 7822194193255813709854) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 1062942981286101034) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107241)) (node (node (lf 10671546503) (lf 15033172035) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023605) (lf 14161117196) (lf 66524816023605) (lf 66524816023605)) (node (lf 614427) (lf 129753378816036) (lf 614427) (lf 614427)) (lf 16577781943)) (node (node (lf 6641602578041397330052) (lf 105562780467216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650863194270) (lf 7231952413996934955016) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990851) (lf 8707908139066776682552) (lf 1990851) (lf 1990851)) (lf 3162371))) (node (node (node (lf 2751602697) (lf 3457359) (lf 2751602697) (lf 2751602697)) (node (lf 7449436199) (lf 123157516910646) (lf 7449436199) (lf 7449436199)) (node (lf 8707800064226900869260) (lf 90169885884436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127639725)) (node (node (lf 1225023080250834952) (lf 3441021) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702591025317) (lf 9150359772062875484200) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 1071957877122252856) (lf 64327135043605) (lf 64327135043605)) (lf 68727597867123)) (node (node (lf 253979) (lf 954870333990141982) (lf 253979) (lf 253979)) (node (lf 136901614280873) (lf 14161477688) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056347) (lf 6789203553321033809962) (lf 2056347) (lf 2056347)) (lf 1121531563521802424)) (node (node (lf 1035927981061849222) (lf 8265006115321614434320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115557171361) (lf 81373255860236) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443613413) (lf 129755123646526) (lf 16443613413) (lf 16443613413)) (lf 3457297)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 15637749925) (lf 113260301500446) (lf 15637749925) (lf 15637749925)) (node (lf 647239) (lf 8560117989505461846028) (lf 647239) (lf 647239)) (node (lf 7584161895) (lf 134156257230956) (lf 7584161895) (lf 7584161895))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817425) (lf 116562057658446) (lf 16174817425) (lf 16174817425)) (node (lf 8781650092016033906830) (lf 9002893894868871446548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523751535)) (node (node (lf 3422724115) (lf 1135014318145765392) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 9150449850652492824628) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422855913029654) (lf 1062977066146562152) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 136905641205941)) (node (node (lf 8191210140627843104910) (lf 1116999922052169780) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138551150149804) (lf 6789041405042750504968) (lf 138551150149804) (lf 138551150149804)) (node (lf 1827023) (lf 127554758180906) (lf 1827023) (lf 1827023)) (lf 1711436585663037532))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 128654337392778) (lf 136350717116456) (lf 128654337392778) (lf 128654337392778)) (node (lf 1477237857751449608) (lf 90169483231246) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 1117024664621449384)) (node (node (lf 918828891447050372) (lf 3244397) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1089970077883973778) (lf 138554572243056) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53331750395921) (lf 1098968479770247204) (lf 53331750395921) (lf 53331750395921)) (lf 1144046262788341966)) (node (node (lf 116558232961156) (lf 13690830883) (lf 116558232961156) (lf 116558232961156)) (node (lf 1515577) (lf 9298276011418640646208) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 8707664933691781955620) (lf 16711885013) (lf 16711885013)) (lf 8523800691)) (node (node (lf 1351843) (lf 1135030264486920288) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 1062937482117349384) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 104465550524466) (lf 1892581) (lf 1892581)) (lf 14093884496544902398014))) (node (node (node (lf 13355786375) (lf 3408201) (lf 13355786375) (lf 13355786375)) (node (lf 11611185293) (lf 112162266251316) (lf 11611185293) (lf 11611185293)) (node (lf 100344237589254090412032012) (lf 765699907515662356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68727060930661)) (node (node (lf 711647915559436422) (lf 3375481) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740181) (lf 6715425577628246376478) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080987069898670284) (lf 828760198708920370) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16175194345)) (node (node (lf 1543675913) (lf 16107044931) (lf 1543675913) (lf 1543675913)) (node (lf 4362543145) (lf 116010423418930) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 93469628776486) (lf 1810643) (lf 1810643)) (lf 66528306077753)) (node (node (lf 8412526040113556504708) (lf 123154966773776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028280) (lf 12617580552) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 134152767569976) (lf 1876069) (lf 1876069)) (lf 3293443))) (node (node (node (lf 756683911430455428) (lf 3391829) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228177935) (lf 139650191573046) (lf 4228177935) (lf 4228177935)) (node (lf 1695823) (lf 93468420816916) (lf 1695823) (lf 1695823)) (lf 132507057823917)) (node (node (lf 88520417992841) (lf 3359103) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702859460757) (lf 7084369471799921393704) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308434414017740820) (lf 107764757299268) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 68727597867061)) (node (node (lf 10671579275) (lf 878300894658461736) (lf 10671579275) (lf 10671579275)) (node (lf 1116998273120780468) (lf 1827004) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321741) (lf 9002812842170206535722) (lf 6510321741) (lf 6510321741)) (lf 2056315)) (node (node (lf 57727112241189) (lf 9371810759746200797200) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 936836692819181580) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 8707800059272789360708) (lf 16443547813) (lf 16443547813)) (lf 3375385)))) (node (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 12416524425) (lf 136350046027806) (lf 12416524425) (lf 12416524425)) (node (lf 7047012421) (lf 1062952875548573708) (lf 7047012421) (lf 7047012421)) (lf 8121032745)) (node (node (lf 42334217674757) (lf 3473761) (lf 42334217674757) (lf 42334217674757)) (node (lf 131954281644176) (lf 138552290541646) (lf 131954281644176) (lf 131954281644176)) (node (lf 62127843434573) (lf 127553281785876) (lf 62127843434573) (lf 62127843434573)) (lf 8523735119)) (node (node (lf 12013723795) (lf 11275624488) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 9371810780636921724982) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023641) (lf 15839002732) (lf 2023641) (lf 2023641)) (lf 139104664330421)) (node (node (lf 123705863954577) (lf 1008913531800387648) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592287) (lf 78074452492296) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 846777896961245234) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139104664527069))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 100067101294636) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 6789203537927871021070) (lf 13893214411) (lf 13893214411)) (lf 16040960235)) (node (node (lf 1140973575) (lf 3285391) (lf 1140973575) (lf 1140973575)) (node (lf 31339638579221) (lf 139654889193596) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965201) (lf 1071947981517602854) (lf 7583965201) (lf 7583965201)) (lf 62129856946257)) (node (node (lf 116560313360516) (lf 13825761358) (lf 116560313360516) (lf 116560313360516)) (node (lf 35737953558569) (lf 8855446073854818779212) (lf 35737953558569) (lf 35737953558569)) (node (lf 761939) (lf 8707691955289546227748) (lf 761939) (lf 761939)) (lf 16712130803)) (node (node (lf 29140078370853) (lf 1135043458626453624) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 7674593206973476683784) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 855787295641944120) (lf 1876131) (lf 1876131)) (lf 140204578889967))) (node (node (node (lf 13356032135) (lf 3539273) (lf 13356032135) (lf 13356032135)) (node (lf 15906218125) (lf 131953475846196) (lf 15906218125) (lf 15906218125)) (node (lf 121510062301381) (lf 882793497827508244) (lf 121510062301381) (lf 121510062301381)) (lf 68726792233005)) (node (node (lf 927828394321764486) (lf 3473785) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702859460787) (lf 7084369466302363254814) (lf 134702859460787) (lf 134702859460787)) (node (lf 1080987069898670224) (lf 1062947379332612146) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16175145169)) (node (node (lf 153933104447496) (lf 16912769148) (lf 153933104447496) (lf 153933104447496)) (node (lf 106115288719541) (lf 134155385176180) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 8560090982201348735014) (lf 1827027) (lf 1827027)) (lf 1693419988264484920)) (node (node (lf 88859811120682653817520134) (lf 139647641436176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 21475369016) (lf 114358336749576) (lf 21475369016) (lf 21475369016)) (node (lf 7315693637) (lf 13154877508) (lf 7315693637) (lf 7315693637)) (lf 3482023))) (node (node (node (lf 1138699) (lf 3539285) (lf 1138699) (lf 1138699)) (node (lf 1360147564766511142) (lf 123158187999296) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 100949364644900102929465358) (lf 9002812830075578630164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104127590605)) (node (node (lf 14026940559) (lf 3473791) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 9150449844055423057960) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 134153036365940) (lf 134704470204565) (lf 134704470204565)) (lf 68727329169461)) (node (node (lf 10551960982613777399830) (lf 810742501865848876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228276267) (lf 14161576004) (lf 4228276267) (lf 4228276267)) (node (lf 8389369933) (lf 7231952432688632627242) (lf 8389369933) (lf 8389369933)) (lf 17114833147)) (node (node (lf 31338833158153) (lf 9298077826646756917264) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 6567779557548658819084) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 129755526299716) (lf 7449927719) (lf 7449927719)) (lf 3490073))))) (node (node (node (node (node (lf 1138821) (lf 3473695) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 8855446040869469945872) (lf 11342766245) (lf 11342766245)) (node (lf 117111747289221) (lf 6567806579146423091212) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 127557308317776) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3490135) (lf 10403029131) (lf 10403029131)) (node (lf 16174653609) (lf 113263388508236) (lf 16174653609) (lf 16174653609)) (node (lf 114912858267791) (lf 8707691946493453205524) (lf 114912858267791) (lf 114912858267791)) (lf 9298240007368016167084)) (node (node (lf 14026940557) (lf 878288798419763216) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796967) (lf 9150512896649229615148) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 936856485370658884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905641320629)) (node (node (lf 105014166282395) (lf 819754099167117364) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138605) (lf 7674476113383164837896) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980353237) (lf 936852087995236394) (lf 16980353237) (lf 16980353237)) (lf 1144052860663513322))) (node (node (node (lf 2483101701) (lf 3506485) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 100066832859176) (lf 1400875) (lf 1400875)) (node (lf 5436383241) (lf 107761535320076) (lf 5436383241) (lf 5436383241)) (lf 136904835899561)) (node (node (lf 112709673787531) (lf 3195235) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691405331) (lf 138552693194836) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192783) (lf 828752502127525924) (lf 62128917192783) (lf 62128917192783)) (lf 132507192058063)) (node (node (lf 46732801122323) (lf 13087703092) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505322663) (lf 9150539929242110165056) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023647) (lf 6567806592340562624548) (lf 2023647) (lf 2023647)) (lf 9150688575524852891828)) (node (node (lf 123158188531870) (lf 1008922877850550356) (lf 123158188531870) (lf 123158188531870)) (node (lf 8523358271) (lf 9002677715489687502856) (lf 8523358271) (lf 8523358271)) (node (lf 123709622460577) (lf 101167015591986) (lf 123709622460577) (lf 123709622460577)) (lf 1139548161054703804))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 12684992683) (lf 123156845821996) (lf 12684992683) (lf 12684992683)) (node (lf 1679437) (lf 8781505941087655018510) (lf 1679437) (lf 1679437)) (lf 16040943819)) (node (node (lf 87420906365067) (lf 3482023) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638464533) (lf 6715389548831227346974) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353743) (lf 855777398426681386) (lf 132506252353743) (lf 132506252353743)) (lf 1657386792662171728)) (node (node (lf 3691175943) (lf 14228676692) (lf 3691175943) (lf 3691175943)) (node (lf 8120639543) (lf 14161084424) (lf 8120639543) (lf 8120639543)) (node (lf 1007699) (lf 12617809956) (lf 1007699) (lf 1007699)) (lf 16577880247)) (node (node (lf 99517413531813) (lf 94567664025616) (lf 99517413531813) (lf 99517413531813)) (node (lf 105565935550622) (lf 97865662087176) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990891) (lf 107764488110136) (lf 1990891) (lf 1990891)) (lf 1148555359906676926))) (node (node (node (lf 73733) (lf 3359055) (lf 73733) (lf 73733)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 6789140490831622602772) (lf 130306960629901) (lf 130306960629901)) (lf 132507057873101)) (node (node (lf 44531361898505) (lf 3375485) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447573) (lf 9371810767442782191646) (lf 103916265447573) (lf 103916265447573)) (node (lf 1990867) (lf 882806692772347960) (lf 1990867) (lf 1990867)) (lf 16846315699)) (node (node (lf 1269787) (lf 878296495940796446) (lf 1269787) (lf 1269787)) (node (lf 136901614297257) (lf 14161313828) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728667) (lf 107763280150566) (lf 1728667) (lf 1728667)) (lf 136904835801273)) (node (node (lf 1035927981128999074) (lf 6715389541134645952528) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115691389089) (lf 6789068428839538032652) (lf 106115691389089) (lf 106115691389089)) (node (lf 16443580645) (lf 16376103028) (lf 16443580645) (lf 16443580645)) (lf 3326221)))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 100066161770526) (lf 15637749927) (lf 15637749927)) (node (lf 1026937276495052932) (lf 846774595876175884) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 129757942218856) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3473755) (lf 11476787339) (lf 11476787339)) (node (lf 12953395345) (lf 136353133035596) (lf 12953395345) (lf 12953395345)) (node (lf 8191291231262545068174) (lf 1098981673104474132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298240007367613317292)) (node (node (lf 14027071633) (lf 878307490117713936) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407757334) (lf 7084369478396991160372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974919) (lf 1062963872007028816) (lf 974919) (lf 974919)) (lf 139104933028053)) (node (node (lf 105014032031887) (lf 1008905283517022260) (lf 105014032031887) (lf 105014032031887)) (node (lf 105565801316524) (lf 6124958618387998687240) (lf 105565801316524) (lf 105565801316524)) (node (lf 1040479) (lf 104465013653546) (lf 1040479) (lf 1040479)) (lf 1711436586065756252))) (node (node (node (lf 4630618117) (lf 3506487) (lf 4630618117) (lf 4630618117)) (node (lf 128654404575394) (lf 116559507521576) (lf 128654404575394) (lf 128654404575394)) (node (lf 1477224662940811272) (lf 134149814779916) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 1080992019110461608)) (node (node (lf 918813498284261508) (lf 3228009) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 819754100241744018) (lf 138553498501216) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 7583965261) (lf 936838893184614436) (lf 7583965261) (lf 7583965261)) (lf 1144046262788374758)) (node (node (lf 117110136283283) (lf 12886237248) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 9150666030031676768320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023575) (lf 6789203550022498926628) (lf 2023575) (lf 2023575)) (lf 8121147507)) (node (node (lf 303139) (lf 1144030866671910996) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 103364831543304) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714698912) (lf 1071960077353467954) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1139544861982818492))) (node (node (node (lf 4765048839) (lf 3260741) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884139) (lf 139649520484396) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162573) (lf 129751902421006) (lf 59928820162573) (lf 59928820162573)) (lf 9224444023324234301610)) (node (node (lf 113810124972175) (lf 3277173) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716797751741530132) (lf 8855211861385427648542) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709085556881) (lf 1071950180540858410) (lf 123709085556881) (lf 123709085556881)) (lf 132507192107217)) (node (node (lf 12282224791) (lf 15033983072) (lf 12282224791) (lf 12282224791)) (node (lf 3825639465) (lf 116009215361044) (lf 3825639465) (lf 3825639465)) (node (lf 1007643) (lf 130852890460196) (lf 1007643) (lf 1007643)) (lf 2039929)) (node (node (lf 8412526040113757855906) (lf 112159850332176) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139650796011678) (lf 7674674271766769500168) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990819) (lf 127555697705016) (lf 1990819) (lf 1990819)) (lf 3187075))) (node (node (node (lf 335881) (lf 3490127) (lf 335881) (lf 335881)) (node (lf 4228210703) (lf 131953610063926) (lf 4228210703) (lf 4228210703)) (node (lf 8707854109071898132620) (lf 6567806583544469602324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130307900154029)) (node (node (lf 79724190736521) (lf 3473789) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 6715425583125804515368) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879364) (lf 1098979474886524984) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 68727329415253)) (node (node (lf 221203) (lf 1008913529518686238) (lf 221203) (lf 221203)) (node (lf 136902151184553) (lf 1540179) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956932425629850) (lf 846774597889441834) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9187586568371679461560)) (node (node (lf 1384489) (lf 8855301925681393827856) (lf 1384489) (lf 1384489)) (node (lf 12953559201) (lf 765699906978791436) (lf 12953559201) (lf 12953559201)) (node (lf 15906676933) (lf 130854635290686) (lf 15906676933) (lf 15906676933)) (lf 3490065)))) (node (node (node (node (lf 1204363) (lf 3424553) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 116558836432926) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503843527) (lf 8707691942095406694412) (lf 15503843527) (lf 15503843527)) (lf 8121098345)) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 105564660367504) (lf 123159127523406) (lf 105564660367504) (lf 105564660367504)) (node (lf 1712209) (lf 107762072190996) (lf 1712209) (lf 1712209)) (lf 7584211023)) (node (node (lf 10134659219) (lf 1144021517400522768) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 9298023803242437673012) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777875) (lf 1099005863165591656) (lf 1777875) (lf 1777875)) (lf 136905641074869)) (node (node (lf 8191210140627843072142) (lf 1135014320561684532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564735) (lf 7231763262812585050120) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 129753781469226) (lf 2089183) (lf 2089183)) (lf 139105067245805))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (node (lf 1477237857751433224) (lf 91268994875406) (lf 1477237857751433224) (lf 1477237857751433224)) (lf 1925227)) (node (node (lf 918828891648401540) (lf 3309933) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1089971177395601554) (lf 139654083887216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843418129) (lf 11007164452) (lf 62127843418129) (lf 62127843418129)) (lf 1144045712696983758)) (node (node (lf 116560313360530) (lf 13691543628) (lf 116560313360530) (lf 116560313360530)) (node (lf 35737953558581) (lf 9372062987713613070400) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711950553) (lf 9002812838871671652388) (lf 16711950553) (lf 16711950553)) (lf 8523800679)) (node (node (lf 1368227) (lf 1117024662070427760) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 10738532360) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 9003074055346641010738) (lf 1925349) (lf 1925349)) (lf 14093884496544365527102))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (node (lf 15906218149) (lf 113261777895476) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114947084) (lf 801728704534691860) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727060930637)) (node (node (lf 7600770206283894702214) (lf 3408249) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702591025331) (lf 8264952079822667284510) (lf 134702591025331) (lf 134702591025331)) (node (lf 1008921229322190992) (lf 103366039699506) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16175194321)) (node (node (lf 3825393685) (lf 16107724912) (lf 3825393685) (lf 3825393685)) (node (lf 66524816023593) (lf 122607493185586) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810635) (lf 6789203551122010554406) (lf 1810635) (lf 1810635)) (lf 1693419988264583272)) (node (node (lf 1368103) (lf 131951059927056) (lf 1368103) (lf 1368103)) (node (lf 175926223028280) (lf 104462731952136) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315726437) (lf 1044939579771912254) (lf 7315726437) (lf 7315726437)) (lf 3318163))) (node (node (node (lf 92368171745412) (lf 3424597) (lf 92368171745412) (lf 92368171745412)) (node (lf 7449600039) (lf 112163071557696) (lf 7449600039) (lf 7449600039)) (node (lf 44535523139655) (lf 6789203541226405904404) (lf 44535523139655) (lf 44535523139655)) (lf 139104396091597)) (node (node (lf 9731956873) (lf 3383707) (lf 9731956873) (lf 9731956873)) (node (lf 134702322458773) (lf 9150404808059149271080) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 114361827065936) (lf 134704738771093) (lf 134704738771093)) (lf 66528305913909)) (node (node (lf 86871821664394) (lf 819747502097350696) (lf 86871821664394) (lf 86871821664394)) (node (lf 1116994424628740264) (lf 1062972120357503038) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8389402717) (lf 97867943788586) (lf 8389402717) (lf 8389402717)) (lf 8523849851)) (node (node (lf 31338833174537) (lf 7600977371862391160848) (lf 31338833174537) (lf 31338833174537)) (node (lf 581699) (lf 1062937482385784844) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 9002947964452679057476) (lf 15369543845) (lf 15369543845)) (lf 3408153)))) (node (node (node (node (lf 1597587) (lf 3522863) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 138549069316126) (lf 15637881001) (lf 15637881001)) (node (lf 4765294601) (lf 12617613324) (lf 4765294601) (lf 4765294601)) (lf 108807751488355205487820840)) (node (node (lf 9887652990688889487364) (lf 3490145) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131954281611408) (lf 139651802185806) (lf 131954281611408) (lf 131954281611408)) (node (lf 44535523155985) (lf 9003074038853966594068) (lf 44535523155985) (lf 44535523155985)) (lf 110621361578709332567834702)) (node (node (lf 12013756563) (lf 13087604776) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 9371900852629469298742) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 15973220462) (lf 1777815) (lf 1777815)) (lf 134705544077493)) (node (node (lf 123708011454623) (lf 1135014321366990912) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523358271) (lf 720657313366704136) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 7010591508201761865778) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139104664527037))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 105564659515436) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 846774596010393614) (lf 15772262603) (lf 15772262603)) (lf 16846266603)) (node (node (lf 2080514063) (lf 3375473) (lf 2080514063) (lf 2080514063)) (node (lf 64325255864371) (lf 6641584558137745408030) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192721) (lf 11141382182) (lf 62128917192721) (lf 62128917192721)) (lf 62129722695761)) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 8855392031758801862734) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 9002839860469435924516) (lf 761931) (lf 761931)) (lf 17114800375)) (node (node (lf 88255274414894044227608610) (lf 1144050657881211000) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691372703) (lf 91268592222216) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 1098981675520393272) (lf 1925351) (lf 1925351)) (lf 140204578824383))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 136351522422836) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 1062937482922655764) (lf 130306155323589) (lf 130306155323589)) (lf 110016824881924623630630956)) (node (node (lf 927828394254614662) (lf 3506553) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 99517816152213) (lf 8264961087021922041886) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898653840) (lf 1071954578587369522) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1085498367919587536)) (node (node (lf 153935386165268) (lf 16913031292) (lf 153935386165268) (lf 153935386165268)) (node (lf 101717107974313) (lf 1310803) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 101166210285606) (lf 1827019) (lf 1827019)) (lf 1693419988130267192)) (node (node (lf 100616656707719) (lf 8855148803294062952464) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115691421881) (lf 127552476479496) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315693605) (lf 13960183888) (lf 7315693605) (lf 7315693605)) (lf 3514795))) (node (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 1360147563424301070) (lf 131954281152576) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 100949364644900102929432590) (lf 97866467393556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104127590573)) (node (node (lf 88520417976457) (lf 3506559) (lf 88520417976457) (lf 88520417976457)) (node (lf 9002839869819446395028) (lf 9150539916047970631720) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 1540256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 112434528969722038816768052)) (node (node (lf 10551960982613777399822) (lf 819749701120606252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1414164371210584090) (lf 15570108499) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 15101305045) (lf 8707691958588081111082) (lf 15101305045) (lf 15101305045)) (lf 16980599027)) (node (node (lf 57728185999397) (lf 8265069165716397735952) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 6789140486433576091660) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 130855037943876) (lf 6912794663) (lf 6912794663)) (lf 3522841))))))
set_option maxRecDepth 524288 in
private def p35653 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150c2d04f6b87463c5c78f4ed39da623d27b4c5970786064c2b687c49e67162c0b6859f112e23dc0a083b11e653cd679a88009ecf1e143c185d29ecb00fc099801701693d8e27387830dd11fce27187f29ec3138c2c285029ebf138c2814f5d908a20240bf4f5b8cae1e527acc4e309fd3d5e450889e9d7b18f43668ebc9eab046c1574f53871e33fa71ece3d02bd01ee0a08f0880f301e4002807a9ea3160c3d44ee78c4a3b9a7a7c80111ee3d3641e83d89e970cfc1ed4e998c02179474c4f498b2202fc0c04f478c260cd43b84f45854a36c27a1c7070e2a174a79dc73f0b2e1c0c386877d1e753d060b68f3f8b220ec40be4f018aee3c0279ec7790f1d3cee3e18f398d421a942e94f3786720c32777c58f1ddd3cd647b88969e6720040be4f318b320efc797c14f03253bbe2d0889711ee200447a8eee9e5b05d4063819090eb0d2c43a4ef389c23bca418c84910613cae58d8f2987ae3c9e44f88a1108921d627081410256057c3fa87f711ee23ac400887502fa150c2794efb8ae63bea792c8971e4723dc47a4f218b1219dc3d54f1f8b1e1ce41d187b49df704ac77d4f1d912e2c6a78dc58f0e720eec3da4f198f6a3c5e47a88f71e2b20f41eb4f138d2a1eda788c16d0ef216440a282a5075a0e0c41a88eb100605f2787c7391df13bb62c98eec9e1b39243c74f0b91d623a2784c591073a05b40be4f0790f62284478878e9e0b10dc781c87510ab23ac42a4f018ef23bfe3c78efd9c922c6a43bc8db10ed3bee27084f31c9a2c6a77cc58f0eee3b3c3da8ef791d23bd647588f89de713cc0af8ef190ea23ac3fb4eef82fa144c3da4eed8a6e3b7a775c6010f853ba63c785a11c9339244744ee78e7e165c31085d30f0a1a843e14ee589c61c4c32285d29dc71c0c38685d2901322844044ee18e861db276fc5830b593b76297876c9db71d6476cc89f1142237a76bc3d71dab2004769c8f710793b462cb873f0f893b3e3bb878e8d1f164c3474ecd8e7e3b2e38b8ec98a6a1db2756c1750325070601a81c08c1f183c30685309c9f192435743738e961f12190c1b706e60c84298860f1d590dce0db81e706e61d047274ec78b9616fc02981e89d8b00fc05a4ec391be3b0645087fc9d7f17943164ebd8bca1a22119c1b9011209341194ebb81e602b2128c6430112094411940b78f3e17b434640b38166001c05b4eb98c8608ba171c1bb05c53ade2f987229d6b18f41334eb38c0e083c74747df8a3614743ef42e382360b8c7394eb1831a0f1a757c57f0a053ab602e81e89d57023c1184ea987ea1144201446788b6119c2b74ea782363a9601f81328cc718ec3314ea387ca0a7a750c24904653a6e35d8e9a9d3f02040514e9d837616fc2e381ed00220ada74dc6390cbd3a66366862e9c9f183c2984773808e393a3b5c76b0a3a1dca457c8d3115d3a5e31e86869d2b16243d44e9391ee2352468c5c70d5d1f363e68002919f0fd42f084ed080520860da804505e207523ffc8e310411f860b187d78fc21ffa3d7c56908dd1c06380812d825a1f5c46847a78f4e15643d7441187f2104245ec05d0a61213e300862e8fa70fd42018701109e22f446747cf822a1b840d9884b109e1f3c3e98821119e0aac1a386fe9d2306d4020825f03993a3e02b81e89ce307940f3800f0b7e08d245cc1b51ce11f6e3ed88b8902b238c40a4e8d836a01242fb81d2915722cc330448b8b661f6c455405987f6016424586090835190631f86410add3a2e0a883309d1306d42fa86e303aa00241594473840e06d474481d10b6a16dc2394e89800a001c0f485bf04613a1e32182309d0b0fe402485f708193a0e1fc80490bee103a3f9c5350a091f5e3eb87f288e707a4007823088db11cc2ab846c9d0311042374e7f8cc639f60518e7b916e1f9644a87e4909b234c4264e79836a01242fb81d09cef22d4407c8d3101d39d63268093046539ce37182b49ce317d437182b5001207525ccc26b173139be32482308d1f15fc29985aa8d171a2c2db868e9cdb1fa4735c8f7100139a62f4862a9ccf17bc3d240dd8a2a201446d888281b7036c00780dc9ccb1b8c17087269cc7399473184af09322802732c4bd0962129459d4e03895e185c7014e6393ee128c4fd4aed8c362bb2730c6e30bce1c8272fc3db1cbb236446d88408fbf164c2d387c30ad212323eec8dd11be1f743ef88590ffa10d428881608c6b231c42c46338c6a16d43194e5b8b26138c29985309cb3164c29b85ac9caf164c260843d091d3956044824901592d2e32486b096932d245a585309ca738c40cc8e5182ea0082727c3f909fa17cc20846458c8e19142b74e4d9132392e47588749c9323ac44c445588761152723c1b5036e0892437c7df10dd1436289850d0f69391621e84689c871b9c15a46b58c9208d2359c6b50b7e1aca720c59102820d640c08e3f82c638f640088f70fe938ee3a583cc9c7316440b6877b02fe38de3da8e359012228447f4e33812208ca718c14902e60662717c6ab01b138b62f3862a9c5719ac714c67d0ba5389e336867f0ba53896152830c9c47050c09581609c430a941674e1f868e1d6229dc4e10a7613ca58dc58b0ae61682588cb1116360ce458a4b1186960cfc5884e1d828a05f270dc58b097e168a045c5750b1612d42ce4087810e022c2b74e19835e070270bc03f015d) (ReplayFast.packedGroup 6 0x1412222c3fd0889102e1fc840a881b0fe4206448f8b2a123a2d8c5930b61106e1fd841a846b06e411a422f837208ba118c1b9046112462ca8490891b165424644938b2a124a24ac59509291f2e2cb87ca8f87165c3e147c78b2e1f1a15ac1bb05690ade0dd82b6856706ec15942af83760aba158c1bb0561065e2cc8196832316640c841938b32064a0cac59903291f162cb87c48f93165c3e44ed18efa3b4285fc3c11fc13d8e3a28f6284a306e41284eb3836e3aca73ac1b91ce911ce12284729c63166471850bd8c261daa85dc76d0ed6402c39e8f94a1731e143c186a51dce3d0c3b541998b32066285bc4ed02c142d60bd854d08f542ce32b8d1ca163195c21d8452a15f050c2cec58b02c63ddc2ce50ad887a11ba855cfc50eb142a601b8070a14f042c03c50a582860c3a775c7491dd5428e3be8372a08f04ac82344ff8c3a13fa332c6651f8542861dc8faca12f0b2c1668d3aa0733f1c4014f2d8b323cb242bc6c92072215a432c8f1114221927cbc87b11e1227e2c98f9690b3105422a842f10ab215443047fd8eda1dc43838ee68ff33c0c21645a18b16168444f889b1142236c46f87f9200113fe271806f06b6425c289850f02c61fec3fe88c71142216446f84330ebe0ffc37584fea13f231c28788590869031e06380cb004140061ad806f0c3a4002400c8d511ee20047d9509d8aa2214c47b888aa137162c2d050998ef23ba27fec1411ff9425e271835b0c3a42543ae851111ba237c46388a110b21ff4219816507fe048c280509586b601bc30e909382c63b0c3ae509187663eb2474c8eb11d21e3a847c8d70ead423626781a2a1171da43d286130ca21b12844c2e706e1421e2c8814102f94216250903c9f1b06d47c6508387360f62840cf7502c541fe0918f5ea0fb1e043bf85d2a0f71314234507991b6215a816d02d0ed541de1e99075a026058a837c67120dd41ce3fc88db10820f5a838c5831f55405e3999016a00340040b1506f8cca174a836c2e7071d41ae385871b1e713f762c7877b1fb941a63ae88d511eb23dc2c788f50f69419e2c98ede867b0cf47d34f858b163e142d050659db21d72831c8f711ea415a830c89720bf23dc47a905d8ef63c4a82dc6770f4d41663a1871106c21db2789c3b30b1e3c4a82bc77b1ef93bd67f688359dea20d27f8c58f0ef61cc43ae8ff111a93eae2c9819d1f5541562cb86a90f861f1c3a583c6a0a70d14828c7330eb90dce2cc83c506e5413e2cc86a9019e1f0c2958f9aa09b219c4294fed8ef6163c7f6504b81520082278c4e109e1412680a83dca08f1bdc77950458b2616b42d4904389a6068a800c5130eb920b640288db105a4002820c63d1f8540fe2008dfaa07b105421a503b90ce1fa281cc8db1185140e29a8502a06f0cf41ed5035836a0bea819c7710c0a14c2818c73f0ed940a6200842c912b0bec81482fc8fab000c44a87d49f0716447c14e6f837239ba817c14102bd40b636687a6a05701a40b14e1d8b220eec70e5029808a07427d9c5911f65409e31a87fa90f7228443d47f190921fc2812cf750fd5219e47b8866a04700dc056501d8b1e1cc480e5021a0361b22743c1b91d0d407e1dc9000a03b1a5436487b920373c8c45f50198ed23d8c7735017828607647d3830f105220f280ac15f20273dd4420450389c6140a808c8a3201f211c1ee48c5918e231276ec51f1db940362c486770f49402e3a086210ed1402620d8530a00f16243d250058c321d72801c3a707b5140e3878502903f212440f500183b20c3a7ffc8fd103b231c40e4ffd8ef21cc47fa4f718b223dc27fdc75906570cac4744ff9873a3c260a083d71daa3c227aec39d0b2202fc7ae83d89fef3c2c41f4ff5876a38de2c78e369fe7163c3bd83591fb93f3e7e787589e33163c78c4ff191ee23d47f64fef826204bc0104fed87661ed27f5c61708693fa6296852b06593f9e21e856e9f030e6c7c04edb96361bdc76d4fad8b1615dc3bb8fac9fcb057c7618758865723ac46b4329865214bc1954fe38ef21bd43c74f999f321d5a71bce3702f93f863a58fb98b2e3ee27efc35d07e53f76398839f1e313f6e24480da9fb33b4c1ec4fd7913e22844228fd586b23cbe1cd83d68aa7156c2a98f2e9fa71bcc79e4fd18b263eaa7e7ce4b11ad3f363988ef89dd3162c2bb8ee89f970c347e4c38310563f1e4758834905323dc4144e939d2620a27e2cf2311a921fe47b887f0a293f0e3a287490ba53f062a78f1a9f7f1bac3ac48479092211a7dec8fd10db231c4364fbb8cee13442374fb98efa1f127dbc06b02c53ed638e85870f513ece1db8e1c9f631ccc19d8e249f5f162c399877b075e3eb63da8f250b413eae26985ae9f530eac6824fa787320f5a7d2c6170eb93e8e2c783bd1e253e86165815c9f3f12e42ce4f9d8c0e18ba7cdc4cb09253e6628784349f2f160426685a89f2b18947c785d29f2714440ae4f9180d605727bec58f0e723df27c7c6650f021e927c6c5eb039d3e2e25d859e8a07161c2814f89908a228444f85a09f0f1a543644eaf89c63aba7c2c39f1f013e0e2d08141114605f4405c84910153e0644f88a1108a0f627bfc33f1edd3df61dc87b49ef715b43d44f7991b620b27bbc89b1eeb236c3fc4f738e821cf42e94f719dae05f27b7c77b1ed53db641e884511ee2284400889f02fa)) (q (ReplayFast.packedGroup 6 0x1cfc3e151018e7244028d8c6270ba5446e83c88a5223510462fb8410a35f21b444e51ad875a05b486151ab8a9a05ea8d4c63d0d113e262998f88a34f0ffc3758f58a34b160472c51a3878a064a8d0c6290ed5467e1a98758a33b21b447e87b89e0b10042bc8f0509e1466e7e784f2a3330ed4843519782860ce40b05195808610328c9c58f02861ce444088ff0f65464623c8fbd0f65463e0a080c102ba46367ba9138a317226c83c8436a31314bc0c951878c520db43b55185882a03048c19138a1bf437c2795183a0f210d28c0c12b21be45fa7c9c437086a13b47c9517f8af604ac37e84f2a2fb10bc83c9138a2f7053c3a583c5065944ce375850707fe10dc899842ea2f314440b151778ad211c28bac7430ee145ce3a583c50f9545c605c81989f7f3efc7af516f8c4e103287ac16d21e945b63bb91578e62455a729c0c11ca545ae0399169802204ca8b3c71706da1db28b2c8fb0286220a8b1c7c50f860e5c348818108fa45864368806a2bf04ac779515da0fa15ba80fc4f302ba1bac288901ea2b70d4c0af91598a261d628abc6930f6545562348043081d454e2c185a8a2a300fc056514f9de20592156c747055a1ba27e0c54b0f6538767358f231f8238728a6c5150c6a10d28a5c3530dee04ac7f246a388861a8c24651498eee451e39887b2a28b02fc1de81811c6a1ed278dcf1b1f8a387a761d1211d8641428a1c03900e5450600b8132a27f1f5c480513d886e3c0e78184ee9cdf023c737513b910644e6402886b1ca544de89091359d86387a3e6c7cd101944ce288875502c544c629a85030e1e048c7ac815d07fe44be288842ea25b00dc058800f00e544ae3bd91298e621ed2893c69d0f7141fe375907ea0a30d1c8285125a01641f43d4512382860ce40b1512182860d1c0b1511f8e623eb2456c41508f5223e30f888f1159447601e840aa2371bcc7ccc6171f3144662f686869d73054475c51178a6e16a288ace6b112e426a726ce4d09dd1e6e3cd856e9e4b3c9484d51139f7a11e2888c40109e2114c887c86310f1443623f8fbd0f6d442e2788e4b1132167a3fcc57908021fe427851098d2e1b0623c86c1220f21bc4644855885a21542294feb882a3faa882c1490041440e39891018eee1ed287fc69108fd43f62008c5ca1f717cc20650f9887a1232395c41508fd1c9639585b90e4943de29b85b0a1eb1dec1d68e36a1e7153423d50f18ae61bcc877c59f1c9a13ca090c149024143b6781842ea1d721fc43948918efa1f1a3eac7d5112143a6843880911fe1a543dc50e78e961f12872c42310fd438e2f4840ca1c31aec23c50df9de20572745c1df1d15436686c8756a1bb15fc29985a8a19f229486790d707fe1bac28350db8de6387a86ac1631eea435286cc50f0859435e30b875ea1ab226c15550d39cd6434644b82aaa19f41e44528617085a143c3ae50cd8efa1f0a865c43b08f143267ac8f5f0262103285ac4530a961e42857c0470819415621e848ea09f1a541dc87b8a03f42f421a4f3f82823cfa7fec5810b513e6e34984789f2b1ddc7d14f8b8bd210227c4c57f0b593db61a190ae9dff00e401e850080ab054402a85309dcb10147ac4eb982960082754c49d0cae3a86229847910ce217a74dc6211f2939c63828ee49ca7163485a4e39a09e415247bc5771dfd23ae2c58f6c91cb162c7c447d38bc21f4a3e7c2bf0f9d238e2cc8e5291b705b47fe48d98e72407a43ac59110e9234e1da8e38918f16547cd48bb8b163e2a0e0c5e3038122c60db8eb8915306e473848a78bae3a6a450c1b91d7121260dc8ea08b471774754417f8b2205fa155c58b0b4506ce0d982aa88070fd420144f589c213d20dfc1af037d07160d781c488f7163423d44f389c213ca277c4e109dd1ed62c787b4830716440c1417b8b2205ea0c0c59103011ede2c787b68f67163c3d947bb8b1e1eea240c58d090111fe2c6847e88f3163423c447d8b1a11f20e1c1af038520e64248838911722844454881914222023f7c8a10fdd216e450885a8fa3234c3e8488f91ca223a431c8c710c51fb646387ec9107236c441481791b6205a452c8db11b1209646d8824910b23ac442486191d62182411c8eb104520664758818911323dc444483391ee20ca40dc8f7103520ee41d88b090a320ec42845b391c616ca3e6c8e30f99224e47188ba8b6722942d94891915216ca447c8a70b6515464498550911b223c2a8488b91221542444c88b0aa1221644685508a2b221428a488791121452441c8830a29220644385148fb3220428a40038fb2000a3e8c7d10005431e39890c58ef63fd60b68ff483bb17ec0d881dc9f3f162c7cf50c3828a05f62c8817c8b3f162c2cf431785ae1b8c08e831705651ee62c787b89c3f1ccc70f4eeb8b2e3baa756c5991d5943060d08fd09eab06ec7aa4edf8b2e3b7a467c033119d3aae0dc8eaa9d1f06dc7474e658bea3992739c1bb1ce522e617088b89d130b847444e438376390a35ac1b90d6907560da81d483a706d40e9440987f21022207c3f9081d1ba627386e89c6706e4719412189d204820e7c1b5039d07460da81d0839b06d40e641eb836e07aa0f6c1b703d908b60dc822c8b5f164c2d745ad8b2616b22d5c5930b5516a62c985a883d306dc0f441e7836e079a0f2c1b703c9141e27185068a03138c280450589c6) (q (ReplayFast.packedGroup 6 0x1a4434e8a43098e12342ab85a888ef14e451f872b149229145238477217e293c2a88a4b0e622c6c44b8f23203d3b6e1a98edaa03f42fc7f68a4e8aa311dc5238a450ae60d942a891ff097601ac45d88991136392c83c8f75205a28ec095901ea05b0e2438891fd0f4d11de5238a450ae628f40a18477149615448ff8a0b1f5e293c3be83c30f8e1aa452184a9243249022a8c179052a069223bca3d028615cc4918921205a293c39c847723fe0ebc2a89247147515461c4871106d61e9c3b586770c52290451184b5241911de39c81430b1615cc270816d075a46b44028e6b1012202c44b88ff1fea125c3bd88830aa21eec209847708721a442468a42a05b1df479d873f1da21f0c1f383e32059492e0ae8163057a0e0a924c12b0672057a815c35b2055491e0958339054a057c186924590521fd2921c053215147f636c876a9e9305047a450db87fa15ba395c539147e29245228a470e56436c8fe8a4ea4830a4451151fd948e2c6c44b8e6b233247f48ff8a0b00d60efc148923f80f2487286dca4d148a0f043a587c50eea436c52591f98de63ba286dca4907821d2c3e486a91486248c49087c50f063ce45268a4506ca3b9c3b584a10e2a47e47fa472b949a291c5228a3d21b6292c9208a3d0e7e48fc8ff8a0b07861f2434886a9148612a40618ff5112e219c395523f8ef2162c2b984e1124624840b691ad100639ac7258885112e45fc21c8ff51476125c1b587fd0a3612847308a42a33f1bd48cf52398762312220ec41d0eb5436e86d8ed99db22c6a90ec3b317ad484627783ff08d5452e45187f101d5448e1de8f489feb15cc2cf4e618d521232729cf35163514e651f85390342067c4e38a0b148a050473085831ca6292c0358617224628f485f8a4f0e62452c51d83891fea1bac3ab88d5226f39ac8cc4ff58f521dd47fa5123a24243c687887f49ca7160c0cf8a0b0282248c49081a1138e14dc88b84971e26293c87a8a3d06ca1d0c82c87711476184c095806b1e0a057452087f5098239ac4338e53148543d60a0873921e93c4e3be873f1da21f0c1f383e320621dc43d5870d0e06180490e4e61947e14e4522819f141605040d089c7149a15ec7898a3d226e292c379921114460d8c9168a4f0e960f0425e86172246147c2d3832d1c1a3984703522d82821ddc8fdc731228944de526857b0a6e0d943a1876d0ee21bac3099123828212f4035913d080229042c085a9098246145214f13949a271c51f9123149601ac7895123949a15ec5058141138e12f4035918114760dac8918a4f0eee1ce48a251238a6e1cfc81887710dd6184c8d6913d100a100483c8a41086a160420a85a90982290a29cca47147e14e48918a450ae612e42cf88971e4642fc82e8a4ea247448c5228a3d149615cc30b909b1db24142891ca45147a15cc58d84b90286225c44d923920f23dd4035920d245a05748918a23024628ec1c487110ed60c0c309821b1f262f8286bc6270ed514e629c8a469e271bcc89b4539a1ae14e43a7851f0a3a28fc4908a45149a248c8fd8573163612e444b889911363c8c7258f0b20f23dd48bf8a3b247e1de49218f13149d490e1e087c50f920cc43c2860b240a3d0c3b586130c4e288c0378f930f1d48fe58d88a30fe2225c25c8a3d247203840d2923f2483293c850c739214148fe03583c30f8a15b40cc80b901d548ee37e8f3ca1e339ac8d650d7948a293458d84b91136229491d86f321e2446c0ad90d6a47729345228b1b1132392c8bf8a3b112e3c8c4918921147e47ec525923b247e293c3bb8f12a47f1d0c81883c10ee21f143e48715247b18047b3523b96362264725917f1476225c79184b90ae6248c4908a3f147a48e4070920d034a288c91d8a4f1efb1ddc7be523b8e7e40c41e187710f8a1c543118f66a47328f473591ad23fd48de03586171d8548d61b292338f8a1f2481887710f0a1e0c30085e70ba548c61db8f48a45f3d9c3e1522d86de4834511522b96360eb40b688971cd6430a102c35b0c3201a41025229876205fa913d05714793bbe0b683b50ef63bba912c04103a9488e3988758a4431cc47f6521f8bda1c9a90ec63d0ba5486e1db8dc2a43301a41ad859ca42f3e5490ace3523314846034921106b6237c909cec102c548461ad920f8c321d7a8d5c0c1235611f2906c0691eda28f2905c0c102f5482644b92079cd63cfe0b68f3ea40b0f047b387c4a33305b48cc52038cae2902900c3b7147947fe4e391fd8336282a8fdca45149a291c5258b1b06d647e644c8a3b1c9645fa8fbc0691ed921464288812a3eb28ec37e8a4ca3e71ab435585d2a3e317bc20651e58f861f14348839723ca11fa8f7c41b0a6147b632b91eb880237f28f4c8e70f15479e06088aca21f15e422a910f09dd1f6678587d891131de444451e590e2202c0bf51e39102237a8f0c73923bf220c47d51dd82f6201c34b886d08fd476e05f817ea3b3170439151d78be6102241cc83911e547562208470a3a7021405651d18eea1e928e7c54b08ad47367ab859e8ccb19c433251cb887622228e4c56b08dd471e2f9840ea38b1054865510b8ae612b4200910aa387033401051c1881e17bc23751bf80ae07b28dec75519d546ee30e90529ca7105472951b9818611ea722c4c31c8922ae2d988aaa36f1cfc3b847fd8e7e1ff28dac77d2367) (ReplayFast.packedGroup 6 0x487e24d9105887611f2876c3b71c79438695692b32359388e09592aa883b0fc420e4c958de637c256ac5830ff1214e0a1814115a91fe67dc877d0e8a1ea490f87aa8a7704ac5524421829a441220ec36306d20dbc958841d066a2a9452f8a7109c2050c21086eb0dfa2ae42c190670b5e147496182a51576163c39c83af061a20bc76088811c4610540358a9b09922762210caa514be04ac29d89d91f922a3c2bc928d10e621f443387d71c461084429849709a613243fc8ab321c22a6a429c5af10a6160c3928c948843105421090ed153514ee0a18aa514be04ac270806b02c21fd43fb87d710ce392c29d84f3251a15c429f8a8f0b5e125c2608a9b082a221c23d873901822aec95f8a1c992b10042158c949f3712bc21d84151f354386257843b21c24442876c4c910a7214c2d74fc98b024b02749c2a5075a3f249564c99899216ba429c5830e4a326220ec85306c60cd420e92c914d62a8c0a190ed0dd61bd4553858320ce147430b8e9315524b0e3be92c29d271ccc9378e930eb943b61b192c914d6050c399841d15460da41b78853066a4b2c2d6851d0c2e1d6c46a8829255243b47dc83971f614b2e2c192a8a5934ac4429812b18c54b1e0a18141141d4afe8a685ad23c7147428f8f68a313478c3ae514d8ab615641e191891e370f0c3e24a038b1e16345014c95992a3e2c64d441d90a60dbc1b48363083a29ac95f85570b061c9455386f524e22a248a68413082a2a542638f1b13a612c4706514da4e22a248a689d309a616c428d8f1b152a12647064f1b891e123406786a9142e3c6c554514da4e22a24258914d152a131c706514d80d612c48a652bfa4e22a242d790c124f6125c4e98a9500d610548a6c43b018611ec4358f75224143b69378aa8883b214c09586f724e24ac41b7836906c60cd48a685830b5e430493d849721da4afc03581610fee392c946841d0e66299a95fc9cb13a21ccc2c68422a1db14440a18a6713961004946806b21d945363928c6090a70da41b192bf09c245349388a5514a215e420087330286214c2c18a610de613bc72588d71c3d214e2d790c124f6125c4e48a5700d6163420a887f10a610ba7e7c6f31f9d49c62c09270a29b4afc1b78369229a1c9453086f31a41453695f84e106d20d8c2c185af092e294452e87330286185c96389c900d6453452b84c114aa100421b885d0fae44828a6c58d082a4532963c49709c2133c2648a5514ae10042c68415085a145631a8514a58b132435852c38f520f7c7dc52c1899e16ba95fc36914b14af632b87790f214aee0359120a57310043798e009f9f3f3c27752ad828a4ab2395c12b0e554ade2e38688a56b11142b752b3901220ba8fad1f503054ac61b48136a55f1bd484c52ad875a3ec2445c88b11e14aae2bd8ef2a5531c946904e3d828a38f4861518f882a463a783cf0709e54a9e1d592a58452363a951c80f0fc54a864768f3ca53f19743c8529d90ce11f294dc51f0b59499637a9264a53317043935297808a4a562fa81d4a03b185c80e5293875a3362948c007002e04e27d7c5731f5d108e270841d10e621f4725887f0fae235c0b084230eb520c60a08e3d210d1676035859c89eb20c4443441f9f8a1d7220ec4e10a7613d420f81610fea1f5c43f88e10839107e20f842910fe23543ad518f80d6463a947c54121354a362bc84f28c0b18143018530a27f44fc0b0528b8ae613ca782c4af1e09122e2f3848aa513379c6d882c31a8d496692c859ea50f17c413181d4879f16642cb83cea50b050c0af528382be3ddc84d52818dee15e48cd44f1880213c293fcf971d9d42ae3bb90ab0f692c7e3988733163d49f64528f750eba144c0af472b8af61caa887c401221d49ee26385aea4f3150c2a08e36a4ef20c44805275a0ae23ec939cf7502bd49c626685aea4df0ebc7d8526d905e49ae760815ea4d3387c933cfc520ad49967fd8fe2a4c742ac82b5261897e167a92fca2306b6483292ec6771c8948c60a29230a47302fc91c525b817e312292cc8f5112d495e79a8ff4827b162433b8468826f04f40048136a4ab46bc23f52538de61d62928c8971e463fb2395c1430dfa1caa927c3431b8542e639f87c521721f22926c36b0ed5491e19a91a0a1d31cc41de90e8a4833c2c40152198762376a469c0bf11a548361d98dc298571d5461551ff8a6e3b861b28ee09e27160c29b8f12a2fb0eac6e1513da0c22c6a7a4c9e7068e27a2425c7110ed5122e2f287a680c30f0c76840038916018400145518b66212a29cc4b91e6511de51f853908ee06840cf89c71416292452281410aa201ac7a48a4b227a28f485f8a4f0e6213840a085910ef646640b683b510062014404888311fe104c20a87bb14861a44263848d087210f44428579148144f6035814122421fd473592309e93160c29b9117113e125c2638a4114861004060841522f9154650589c7149a1544525913d147a236c52783c10e961f2434886a914860ec405f84a5082a3d248fad16108fd44f6505913d138d3c6e3bb8f1aa27b05048d688051eea40ac9204551949a15ec29b889f1482154451e83650e861db43b886eb0c2601ac80fc401096244f22a8ca4d0af613840a0855123ea28ec095872b86723bca2a8c5370282248c490836b0ffa293c3bb83bb0e72164491888051012220c47f84130f76)))) (q (q (ReplayFast.packedGroup 6 0xa2401f84db05f2398c4c749a5932612e425689a0932726c425189a493231fe457087a70e360a8c4c3877d0f8e3ee4141828b0512264413386490d6a006c7e14991a17e3ee43a481e715c21fe43d3871b0b12160c3a2877d0f8e3954057801b010a47cc73184db1b2635a41358c4c931f0fc467b49878b12161c00c800b036a06e44c3879d04ce0a240574987836a0074005897d826a0c023fccae11f721d143968ed1217e4c343fc85710b0e160c4f085bd0e4e1e9c4be8679050632a44c98987131e25cc6978990995306d4151928892fb4c644be49e193c22b6e5708dda93c32b844f08ad986fa363256bcdd706fa36224f0c22715c21fe42c185870ae21df43e386911f721cb42978ed1217e35cc1448283048a0a2c35a800f000e005c00d808f0276238c56b8ca913c12b5e7688fb9217e1fe42c185710efa1f1c348872d07e227841528a0f07624ab24f0ca5113c22b6c56c8ad71a5e2afa4f0d1ad0756201c40e89e09a5f0d1469b49e1850209f405f81d913c11fe65708fb90efa1f1c3d5863d1da21fe46978925217e0a944945319854a25fa98bc4c10b514c5660f82391b194c4e30b8de0a62317d40e7462d891618b2987c3ab14a14c363be87c7046e35cc57092e6a61708fc695530980820732983c41d06ed41065708fb90a3a1df43e38ed10ff21eac69a904098fb2b847dc85230a3a1df476885970166162463e87f89ccf0a946d34d2f8a3a1df42c38d351a5d021e043915095c30fbc5704d358b0e1c647338f589a5f34d400d8d2ea60b347411e8cd2a6070df46694ae195c20e2c3be87c71ae64bfe1148cd2a5ef0aec65b52ad9b860aec6a44e339b060aec6964da59cea1924719856e9ae719241174d5783b2357a69ac5870efa3f0c38c93030f492b86570838b217e34d451e4d378c32419484d4d3587d60d1c6784cab90020dda570d0bf1da20e2497f8ae114e1304667282bb1955301e10981cc95c30a9452f4adb95b60a94570482b82da4ab41d6882a97fb301c5fe823b047230425fecd35047a2ff2603cd731a4e08fc6034c3d987a367a697c51d25f24c047e1801525ed31f60439287015930f6134826f1aae46fc61e4c659a5e31f469b82cb18c931f616482c718f934be6d28c77059a34ba981c51d1f7e3d642f79300a5ff42fc1c492d319c1119e31e8467015a05dc97f8196a603007400f8fc2a5ff033c35852fd8be2073a97dc03f02754be6005800d1f8520ae4158fc706fd46fe30591bea5ef04cc01083f90a014b9e1148d8ca59b161c33887190f4914fe23e853f0b3d200640092cd06de0da41b192e714be4ba452852f58aea167a979c3c3018d4bc62ba84b30b3d4bbe06980d100414bb602192eb810a02ba974c4bb00d60aac7bb9120a5cf0da414789c8a5cb170c2e486b08b9f16f400585cf02661c8c7af52e383da1d2430587caa5c3051439983bb24f3418c93c909aa0c7418c44b4f41912e39ac7a052df89663cca83fc8a51eea41fa96cc54508f143b62bb859e90030dbc1b48a5f25b2067c1b48a0d02da10742bf853321da048c7af836906c6294437588011c3d4b6e403886d100a164496d52dd8c2e01ac0b19027086d43b696c836906c629440cf8a0d02da0cd487652db81821054441854508f54b667c4841ca0ff41fc70f52d78a9611e296ac8a51f4941fe83f815e9f7f3d647df8f5ea5a70ac437386e50f894b467af8f5902363efe02381329c7b1ccc8d6816d100a38f445281231f7d4b3e3ac8fc50f654b361b48a5aa5630ee48895287807e010c28051138d3a105421d91130f75031e93680c71ca349b40cb8195029a394256fcfc30f9114ee0209286883b14ec20e836915be296a76cc08501b12b7e29d836915be0dbc52f459d8976167256fd2b115be14ec1b483630de63b6452852cb8aee426a56fc36915bd4ac620c853b06d229828adc77b24b1106629d841d06d2106452d4faf8ad211a220cc53b06de0da420c8a5e9ca7394c861441986d2106456fc53b14b1106629d836906c6294456f86eb0a760da48ad8fae819b1064066848e9f5f3ebc531515b8ae6456c1e1922b1419456e49389250efa3ee43e387490e8a1a448ad87a70ca219947148a5d14aa12cc2cf889d118a1b1a8adc3ed1f512b7e56f8ed99db2387a56fc53b06d20d8c528453b8a762b7c95886f70ae604ac2798e4b11ae21f43eb915aa593171c39352b18a760d8c9588a6b02860e5c8708fb1142e3de41e188fb20ae2aa2654cc5b058232a2958c3630a7629ac0a192b1155249be82b927724dd4ac69588fb90e8a0d8c1b48a6b05620a9467092c387da36c2958c53b15be0d8c19a8aa70dea15dc84d889b114a1d643998a6a8a770dbc29d8aa4a5071ce47d65135a0720e0a29dcadf06de14ec89a526d82e605240c9513586de0d8c5388573066a050c9414adf883a0dbc56f8aac824305cc0904e9382da1de47494ef3875a0514956816d105e20240c14adf883a4ac41b7836906c644d4550812b066a2b7c779815f0fea20a4536926f15613bce0a18a6c95bf1bdc961812b066a3bcc1cb83c315be050c9368fb0a58704ac39292c198c20fb46474ef382560cd47dc8a6d0e8a050c15282b11de6315c2b883ed0ff144d620e836315420cd4536812b02821bdc89a815e9c5318f471452ab8b121a0c3d54c79875631e2946c48909b5) (ReplayFast.packedGroup 6 0x4ac4a35257a4ae05f2921c14f066148ce12586889093022442451cd86b2057a76dc7311db518fe57686850c7e1f0a8d8c57f0a010e0627e840e86ff0e042a7837ea33b188c8d847958a6e1cfc919478d8f1a15043ca515d8cb21b1a71ec3ad068e38f2869c14502f5424e2a0854f1f05410640589010f6d3ca693390509d3b0ec474e4ed3842a074274ec5970b320eac1d98ae29ccb04049214e2f87b63b4c3dc4d4387a2165c2cc83cd1a8538a60dc82310b9200820f5c04103d53766044822c96ef17ac5b2c04103a12d265b285258a4a149c294851916ee2d226ebc60703cd36f60b69086843717ac10d803b03a136ce2df868896ef08fc5bb4dad8db20a826d5ca6b075e2aa26c5cd3303892b9e1d68ae686470c8c18d82fe9b130eac1d9839b163936160a090929af3182c0f34d7180ae07926b7c6390cc135a602981e89ac3014c0f24d5d80a6354e30381e895870ecc5614d458aee3bba6a1c39b16f534ce951809e9a5708340298d278c1607a2337c66f0ba5348e3b8876d0c423d0a67bc60b1d1d2ff61d8816d17f932e61638d4499630c8c1584ca9804e386263ec05d00ae123a61ec64304963aaa60dc5df181e39dc3304c0f805a38625fec0c10952434c0bf4bc58d3a1eda5ddc415094211ea5d9c03701de4baa576c63d0d092b866318cb7058e33c256bc5350b0e1c3c7ac4ad58d4e105c24649e18b1245724c8c4130d2212524c3c5e9007a103a4c1c5e50bda1da24c0c4a10b3d25fe288859f1e6a05f24bec14f077e066c0cb4977a39a23fa316c6931f361ce48ce45cb9e52426a2dec4b924b1122e313876e86ef185c4ab41cb8e624b3a0e4cfb90e8a2b841bb81c9003e072c85f82b71b61119e462889c86ef0ddc144897d052a06e457081bb0b9606d400e800b003216f40e58fb90e92148c297877d0f8e165c607848b0f561a2408184668917002c00c858901690dde5708fb90e921df43e38ed106ee122c36a862c891706e457081bb036a072c141848b181e25dc6d4497d8376072c6da8977a17e0eac4bf437795c206ec0e5837705220a0c6d681b9036a06ec0e58ae11da2122c60789830c2e2602245c00b003202b21bbcae1039606e40dd81b5036e122c1bb8d271a6609a4691448ba17e25dc1d581bb039636d21bbc377036e06ec0fa8d5886ef06e40dd81b709150c062f785f30f4d0b5e30b8a3283932b847dc87490e8a0b5c0e48e2713c107260e4897d05ae26443be8fb90a3a34d45708ed1217e0a3c56a83f306020dda245cd711aba09a46d943018efa3ee45fe851d1a6a2b54570828f0916072c3a28ed1217e1c6c3d385f10832288c18082b70022002403b8bb3197207cc6584419944618745768b088603288c1808987083234e456b820103ea2eea56bcd5d03e62f1220cc03900ed07264be82d713222ff43be8fb90a3a34d45708745217e2b5c60d81c917fa1df47dc851d1a6a072c3e38ed1217e0a6c20c8a3b149628f419d8c3d1ad9306e4be82d717fa3ee43a290bf05621df47dc851d1a6a2b843a290bf03931c6c3d385f103920a6a56bc77d15ad2ff63be8ae103961f1c85f86d105161e9c38d8d7325a635bc6d482691ab127863d3871b15c2072c85f92d31b61264616b85b715c23ee43a487450a561df43e3823713c238a433285ed0f52155c5fe89910165303e6988d6f0472303a5fecae113c217c45fe93151a8d072620c81c918170c0c600c11b056d2ff63be823715af35cc3e349e1846e16dc0e58ae10efa1f1c85f87ab0f4e155c38d85f513c235cc9698bfc93c33ee43a4852b0efa1f1c63e82951323263c35842d783962b847dc87450efa1f1c76890bf1f863ce431e86490f561e9c2c385890e4e26444f08db105ae0adc1f9801700122b5c0818ad515b72b6c60d8c0b0476300260dc23d26152b6e60e8d430472362a56bc29b015e099a56ac3d1051211da4f0ce651b6126467dc874515c21df43e38fc30c7a1eac2c387a70b12160c2ad8f3923e6072c29790bf05060a3c20c84db13223a2456a499187e602cc324863d15ae278415b80171c5e26424f0c3d113c12b5e1e88011056e27865fe847692fb072c5708fb90efa1f1c85f89e10d421aac31e897d0f563a742c18589051e136c56ace631b5527867dc8fc30efa3ee428e8d350f8e42fc8df8ae10e921d140f392e308320a3c00889e1056e07224f0cae107e63ee42978ed120822b542ad8991833206924c7c0f3020e123a4c3c005002204d24bec74903cd072e0e5877d0f8e2b6c5708d7315b102360c2808d01a91fe600d800d01691e766ec8d85047a306a0e4c1c90e360bea33fc61713650c260bb856e83d717c40e841cb95c21df40e587ab049642fc7dc87450e922b843be81cb0f560a0c0f58ed10cf23afc12b867f1aa61eac56b8d8f061234ac0fa897712f2389a33fcae106fa376a0f5c1b703d6005471341cb8ff20a8c5708fb90e8a1df43e385830b12261c33f81cb0f3a3ce48f9828909b6398c6ef479d8ff219fc0e38ae11f721d2476890bf002a07ac3ce82ed051609143168ad7131e35846de830712f9263e1be8d531af20c244bec1f912f11e7633f8ae104ae1e9a33fc5870ff20a8c570877d0f8e3ee44c7863d0f3a19fc97c930112f9263e57082a30ff2261c2c485831f721d143be87c70f4e1c6c4c8800d25f23ce48f9864904ce)) (q (ReplayFast.packedGroup 6 0x3ade2808eb71ebd442621d84150c2e442285ac57d216923be46288eea82b185c45291a70a1e3e92437c86f1089504e1e8940f872233faa06c4af281d345e3a7863305ae345a907c351241d4f269e4940ca8231004a06540f8af2100430b90d8a81b15e4277540b9be650262f78408a80f1b343d254058efa500e1e387c4a8030f2c68253ff8afa3cf29feceeb0ba54fee35686ab27f31c6c38585d29fff3ffc14053f7898e43729fac34d1fb940a62579028a7e73b5c0bf50d989de21e4725863511ae436284fc401213d4fc620a8854a7df49048d651e7896210ec8f353ed8c2e41429f5c5b50d614fa642083dc9d5f14cc75753e78a1e432a58cc6f516312c3e1a98347161d4f963f480eaa5bb12dc20092dca34f229483c875f234e10b29f1c7ed01d5427e6838f8b1a1936166c2909f0ff51f7e35484c724f61f7c2d445098b2214229f0cf390f854d763a587c28a1310ec060849f26ba05ec28493df910a200a9eec3ff27b71bac9944f0782563c1a9ecc3b110714f5e39983410eb14f562f2862aa7a710ec9a5529f8afa4a7a9e8c6f30f1d4f3e1de910290731de42be8838965339ac7918b28a79b219c24053cb8e6620f44208829114a3dd41868e1f058a057a935c617095e1b22882c49d018a060c8b09104904f49ac41353c990da21e2446c86d11192cb61ce83b51659077e00881df02a239cc19951d98b6a47629e3c3591ff14f162dd85cd0e454eae0f684170c161252990c5b527554c762e685c907fa4c826e6c5bb0b8618aa58cc6f3163137162e183fb0b920ff498e4c159b9a30542288dc49de702fc77953c380a203523a3c33106521d1c15a4411809210429e0c73127051b3e36787c2a77f01ac5db53bd8c3a01bc5ef53bb80f22eda9dcc3010811409681280eaa76f0bac02281d2981701148e142fb98160bea9dac5b70b721e1a9d9c11b0569107e39891290c32107a8a2c14122894ec60f281e700b6183a9d7c5331d5e43ec8d853ad9e46413a049c09304694ade2dc92b69d8701a430c8ec29f8b3f147d247498e9223ba16ac5f710410ace08d82d505654eae2df8684a753147428f832ca74f16dc2e38722a74b014403853a38782439a9cfd39f19d54e862db85c70e412d962fa825516c94e7e62f815b17694e7612b868aa7370ca4198814b05694e660a0920aa72f1d2c3e453958ef222248f445198a3215ba444c59111114a7621d80c325394e4e24d92f4a38717c40ea40c98192470a3dac731077a1ed29c8c5f503a54e3e2658490a71b3dd481550f1a1e240aa9c5c3e719fd4e263be87aaa70f1cc48625385896210549ae538386a64a029c0cdd507da34829bfc725191520e694f822910714df61d99258a53f1de494f46698cd2174a41cc83907094dee1da912aa6f30f041f944578cba026c22b5377819e0652726c4ad080239342cf537589be12429b2c35326c9014e02981eca59316dc96442f9836a0be29b9c22907091ed684987b4a6e315d484d536f8a9e05fa9b6c32b0ebd4dae1cd869707aa4da63649367918a210a862c14121893d760b68f5ca6cb4a042899046a6c71cc434a8e2f874e38ba882c69722094d867fb83d8a6bf001400380d4a6bb10ec060817b2683458423d4f1587523c547358f232681473e45f88c11e4621843da8541239d3c561ac8f14a08f15e4823535b8e6223d61d483db1ee220f42a788f4a6b31bd49abc6570f194d061d48b29a252153c8434b17887610549a04b13962e1bd43798b12962f2c5c37b8b28a6ab0fec2728530a6a7196c36342d78c3a0b5a75fcebf0bca36ca9a8cdc71ba6114460c534f880218746fd534d837606dc1974ae3873a2b8a854c051215127fe25b84b3093a27fa9a5c4e10af222129a4c943128e00829a3c92b12520082781cf0308594d167919334a6873ef4882488982da222277cc39f1df14a6e0ca81970ab64a6a9a0c7310ef61a4c8c846c18cae185c257843b082a1b0277cc7310af21bcc77c4fcf8afa10047e7528182564a0299fc4c90b56146c28f848f0ad60642278c57909e12b8e1cc839f15c5306e11f8c1a9a5f1ccc6974e238dfa388a415c2a510554af62be92bca67b1bf447b52338c8648ca827c739209d43be2b990ee99730b2c65c502d86d640b28b3c53522cd4cae1c4932a870317cc1c04f1f8eee3c7a732c20d1cc94c5e2c09316980f00ec603533b811e08b299cc5372061468e0a791a2838306bc0e048b1849622c295fc24b1141168e01785a2a36314cc8d85297833e4afa17bc2f7252d4cde2c19116a66b1dec1cf9128a667016472d4f139e263bb2998c69325ae1eda98ac383106e3f1c40488f926294cbe7cf84b9113a1d2646286ca8e8b1d243a28f671e721f1a7fdc7311ff63b3a750c43b1d413aa621d857d1d514cb603580ea977710ec5dd532b8e221e9a4cbd32b131a1bcc4cb532b8dee1bd44d64f078dfa3c1a994c5330afe3d6298fc3fd0b920fec2e184c9263d4c9e1fc83fd0b02133c23453258de63842991c5810b594c863c3856ea63f1abc2464c6b98ca322c15d8c6aa63b1abc24a531b8426074298cc56d0f5519fe33f89b0a62b05b41da87b5261b144c0be530b801a006c05680b52603134409e52f9898604f61fc83fd02794bae26592d2a5c70fe41fe85890cee11c2969c3fd07f63982967c21516ed4ab629a8500a4cf) (q (ReplayFast.packedGroup 6 0x67499f464d81de42a2049c64d012540268059008a263161c898507f868e41fa2e7c01d0b9d4b6e25292daa227126488952b18e724ac2902c74b2409216624c8858a9ab01ac925464f887e193a770c5351dc1532644b936f877a4dba770c70f1dc14dbe73594c9017e4dba0bdc0c102f611f2a69c20f053d5346312876e8a1b05fc0c0854f0a19533e25d82aaa92f0314a4b54cd825643baa65c4bb00d62f72986ce6b1e461edc3dc854f261953267918e6b077a143489154c7912e167a4f1c06b13c553161fe83f908e1530e3bb87909f433e840b146158c2a1f52998c7b90a1e4cc246cc34311b152e603494b8a98312fc8fb54bf877a1a5484987b711fe52f67ab88092136150c843527982820eec39c9278a97714d47b04f6d80de3db2033c06702520572a5cc34302c552de00a801b07f6035424750f390ce39ac060818102fe144487954b5828206029f3c49b27cd38de73592289653424c0a08731165238daa59cdc70852373a88ac575222a48a27f1c5771fc552c61ac90ce812b110404a50db89ca436aa57c47108da10f426e54ad9a5a353411e8c0293df12ec25c89ee85f306ec17c54ab898a52a621e8490a94f39243c85429887a50a424a54a58ef219643c85435887a130c2374fe78b2a3f9a203c4070a01435625d806b21a9433e30b948b0972226ca1a90ce88b7118c22d848ca94703048d54d3786b634da7ccc06b1f3146ae8d5851108fd528632c86caa93f0ec47c1522982da48a2a4bc7c30f8a1a441cb949702fe150c2a6859f235e11f2a4ec74b07821f22a4bc8071cd621b444b853e9cc310f42618e60a45302fc914549389963982a48c417118d411e0a08353208d3eee2c48fbaa8e7343447c546b871e41aa9dec6f728194dc620b8530a5bf3d8c79c50538c32414a84fc69314f141ae3be8f209e831df4a37906b0f852c5e005801d026521562578b168d1f1df471c40298d1e3f249e38a7d0052215229cc53914fd21569e38a7f0f6b05047a0948a80530a4c014468fa78e05042c88a7710aa2a1439892df0f6a185c257934f14f21324347909f14f54d3e2578f9b0d2610ec20a886b2322151c44152dfa78e21545428a7729261ed27e7ce850a0d21569e38a771f9e1df496f858329263e242d78617095e29ec26485790802503453c86eb087610543d2865110a94b7e9e38a7714fa48249b847458e8a1f1268bc4070a0d34367e3838480534f1c3a7949728e61ae49e3874f145200a43198f891f924ef453d8a77223a4d3a014d3c728e629f4a488fcf25be00a453d857328b900a653b86b928d60ae43c4874f09d61c743198d17005212e42628d0ca5bf15d496f549b876a0eb458e4af186a60d6c5785499801216e415a5473a8e64f1ca4ad38715091ed653e9371112e3c8c3da5473a78e51cc3a78379292951ce9e394730e9e525e1bd9495a92233c2a39d47329274f1c7e78fd114fd51ce9e38a7d278e51cca48c35b145151ce7e793c714fe1d2c3be87c319e238e436b947314f229dc24d8d129c5b3bac9ea8e2d0f490e060238380a91f1bdc43a548d908a3d5c155548b89720aaa947c8d5251e237a9a2d345112d52262b98a2ea0d3520c1eb4e2b8e6241a23e9c58901561a0ca1c475d808a0732397c2ad1c561eb2014d4890556226c45290790eba143c397842d086a00a43e954898972128454c5487976e32dc0f98cbea90b3c9c58d5483907a2114947cf231eae4a3aa40c4670d913f462c18fd0a8ff1c74757547d9dbe14747dc547b8dd63abaa3cc123106151de1af91bea8eb298c0958aa8a8e740341748f20a8e30e941ed546f8efa4032a36c5590f8923a63bc857b11d14d661de817ea41f4d64907546b94fe1864514535991ae3c2c9ac5469882a126421754678c2e4fc621d93f09f6717bc2f68f58905b05141db882d1f6551860b090272079517e1d8883082f721c4405817a9f9f3f3c8eed3c7150544262518415018a47727e7d45f1f924f1c53b93c7221229ec3798fcf281a29fa884d3c728be3f3c53f868f092e132453b8657221229e2a2fd45f28c146261a38733231151964018f3e9f9f517ca30927128be518426993c71f9e2a142d78d1314ee156424c8e3914f13f3ea2f946109a64f1c7e7835b28c70a4c5144fcfa78e517ca3087310d1e29dc7e78a7aa8c34f1c53e5055898a4152981d30319c1517e9e39453150551762d08a28a8b70eb47c154598972128459f4e3f828238fc0bd4f078af63c1a7c1c5771f05515e444843908dd515681c8384a8a715dca28d2092135513e379940ca89b15ec37993d706563cf2502caa708022a424feca05080227f2947d28f225147068e0846aa897133c34754498b662332a23ce6d01d551160b69314a8871344236544183b232faa1fce7b0cc150f62dd8020a8770e74a105439887a131423754378bb20712a1ac12324f950ce9b386ca9fa715ec7e9543181b630caa0bc697282d50be80983dca85b126454a542b893229a29e4c401279247123c5c45327ba1e2a7a7cf4f02f950663ef86a9098e155c2ac848d0a561f0a8e2c499238938de44b94191c6d484643d8439242150a6290856ea84f185c20a84e1231150962bd8f3ca8470d64418542191ca0f62a0fc77926c21e3aa0ecf27259516ae26085aaa837085c74854198a86426aa0bc6c9220e11faa0ad41527d1) (ReplayFast.packedGroup 6 0x3462af4c9c90dea276aa38c4ed13a6026c544470185e64a52019c4ed0066045437082c50e0136160a083590c2e12f40358d851f6d3b561d28ed528e1579e0358359097a185c1ed884120f23dd4a7dd4fb1f6d4f2e0a193caabcb39e428255e3a0224b2aaf0d00f11e5191e32383d4a0ff050c83f4831873a05b4418530d87524c327e0c80b1202201c43680c10d263f028edd1db1f4738d47d1485190a20702aefceb30ed5019620a910c8007019400155cdab9a13c2aeed1a30ada45caaedc4210a613d361d491371e993b5e1ce83411dae46b2aecc415094a11fa886c69d2219575e34e95d58ef61eda22bc43b08ad552eaa58ff4a0331cfc80c55d386825232a0ed41d07b142ae3798731215557463bf82acab9f069c0145251a4a2426aae6c87310ce4712ae5c1a11cb157260d08f88ab8f0d646e055c58a6a1c5cae1c36b206157063b4876d233a0dc28e6c35922b24732adfd01302c952ee38b94baab7b06b467f55bb806e01ccadcc00f015d56de2c084c108d556d629b819f0b6156ce0cf9066a26744cc091816502ba1d540ac54e59fde3d7aa42c5870add4d6632894c2a21f1bcc88751db817e4d628b8c55b03310e961d291daa1ab4354a72813f22e1400ea42900290630d2c095883090df19148ce464790de11f2222c647088956c63928dd48fdf1fbc4225039a07255a2ad7c16d1f0556b62f48768ab57026c5fb51278766449aad4c4890d652b0e1d88ac2a8db1cfca368e58ab4f06ec0db8328ab4b28dc1d981c91471568e32b86c4ab43087c317559f989a1b5c628559d8e621ee2acdcde51b1a56661368d629f9b15ec3798fccab2f1ddcaa25595895a3fd28cdc6f706a6466a2f7c3890e3a51fc86e93290f4e04c4206c5ef08be1032ac9c6190d9156463889186a82f0d047b551198026006406c44e789ce0ad24cbc0c3282d26564cb89949b1708fc2ef8d8a964f4e8488c4b1396262cd459386fd162926564d589950dfa26f2ac7c64b1ae61f0aac6c605081e14d4319558b820603cc0c855898a6a161c3015587819e25f2ac2cdc11a8e07c46b1509780120ada6dfcde70eaa3782640cc81212e36fa698d585057e0b2469855859a760b0c6ce5583842a3e328fac415094a03048fa552b842254aaac0c253180d55fe01c821d01ee4e9218fc31f276155f62ef823f181d3cee2c18f3aaaf719949f0557990ce3c8c865850f0f6555de1b28743065916ae2c085aaaaeb04dc6485573a0ba55c677b92bcaadf21943c9556d8a6e0dac2c1838926561c44a9a86029deb0ecc77a95689c93392497a50918e62424298ac77b02da0ed498a556b8ef60ec40b69373106e20246de4b7996f24ec46b255698ef24dcaab3c3e107d6370a9d6d3ad112d55961d394498eee15dcaa2909b1f5a225c44c88a30e6e1cd47918f0b108e1edc3c8878f07ae1a642ed834b28921bfaab1d41d210555860d18eecaabf0d547fc4f3b9e764cdaaaec3411f4d556e26094a8aab30d649b15557a0ba55564809553908e420aaa8c05d03d13cee3be873f0d9e3cec3d2554f9dce1e0c8d9554d8aee2394a8f554ba9ee225aaa4cf252669180e3d4876b0eda180c83e5547867e3daaaa2c73106b23c62aa1c2ab226e225aaa0c34b291b52341eb553f9f864332a9ec69d232154ee1d4930d1e9954e62bf8eff275d54de0958339201554d638a95338bca1daaa98c73f0f91278e03789e2aa5f17a4207552d846e08b2190ccf306fa331218fc31f064154ae12982e5039d54a633d846c9b5b096c6d65527801e001c03846bd8d7a35baa92c7670c65070e2ec81c2aa4733fc1f08d048f97053c3e595218ada0662a8fc33f1f4d4a1619f9284aa3b0384a8dc06b27754d061e181c8a29f05cc0c8500ba29e13c24bfc4c9201505fe06283a502fe25fc9a04f4f82da3d3a981d3031a09546611d8662aa2f1b643195515aa2a0b1c1608da6aa2b323415d8c7eaa27318c1608ce0aa23351c64882c11b61543e5ea84291bb9543629b84deaa17110c24a55098022005c06c51bfa37e182c06d92e50d661ac41b985b71ecd541e2288c1aaa0b15cc2ba8a88aa0710ec9ef482d8e6620b26acc3df1ab1540649583ad1235483e37a920ea87b23c47ab8ff48f4706d4a1e81d2827713a4271813a8f371e8c3cd54ff8dc60ac2869c16d21a553f60288073000e0362a7dc511086905662888159086953e61c4905aa68b4d1415554f790ce3c8c7e054f58696388aa79c3590eb151ee091947a9fbf0efc7ef523587821d2c29a9234a9e31aa48da53e79e46219c34e93e70f654e461769390a9df01fc0504c6798ce0b1469f4cad996a314c2768caca3df183c8f74f518efa3d42325c64b045d53b67ec9334a9d7161c3be87a4a9d332846ea82c71aa1046608c8132a9cf12f499654e589764cb2a71c3d1005132ae65583748f971d2c3e54fc188fe11f42878fc0a017033c805819d0aae156c2478e2f8a5a06422a7c69d1c5d12060c0817f0a22144c2a6854f09023ef43dd504f92ee413a595c0e113de12f459554e187463f6478f54df89a643daa6ec3a906960f5aa6dc14327960f5aa6cc151065914361d4850ca9af0cdc1e954a39e7651ba286cf231cd614328d5c8671cd6528a879c0c11cd6219c87983970f921a448d5533f8aee5292772c7130a6a3b92983d30706e942a61a58ff8a017))))) (q (q (q (ReplayFast.packedGroup 6 0x271c7f9877b074e292c99b8497098e290c0618064ab3b14dc583c7430c520d9c3b849e9960e053cb028eed0b0656747e8927b29fa2edc0358ff313d15816776819102ea08b494d959d9fe62c2294dc5830b5e334c61982730dae347a583cb072536555c51f529b833e0efc94d4d11874e1decaf94b078d2a1ae43d88d11092e4cdcb028a3f2ab212f425189e912fe2c1a7e2c73106b23f14ace4d118d2a1ae43d896051a22067414e4d11853a25fc07e86b31a2158162c1819f0b5e56a468f56038736376ab00c3b11a0957fe2b58468abfb001c0ea55fb833e3e22afcd2771e6d43960a1873320a24394890526b83f6448279bc143054a3cda78ed30d1e39441e20a84990d2e49ac88390ca890312ac24055f78e2e3aba998cf2310ce1a4c25593309f830f440d14c1198223362240c3a90901222e44592bc89031a4c7e080c1090157d62c084c10b5d57ce7ec87b6abe304dc6314c23898e16c25c3cb87223a308aaf7c19d29bd57b639c83b92225482e96d88830a92482aa38c76b234251c2abdc34b201554de77685032a57068c1e88476a7bf0f149cb518d90fe21cca084e6d8182129420a8141231a3eda0c1c141017e39b40c150d382da4f7c86953eb8c7a4fac8d4518580d64612720cacf0c2e2b423efc5830fbe290c4e384a506b201ac72090a3147a317e0a18c5e9c83271c1e881a3141651f406083971c81545e9a693f8a3df22f48f74f038802126420a8f02a75f002c58b93aea973007c0068133275d51c686e8eaf265217a402390e3099a18ba92ec58924b94f963a086210ee14e9e17993109da7050c46c4bf18b0e138c56b870f0a061dac76483f90bd2011c58b85270e821cf408c85d320fa2fc2600cc01056e0c0c0048ed29d2b1dfc74a92b6a63717043a69305856a0cb28b5c03922d52f260378bc89cdb39b4a7350bb8b0e14d438790baa5671c74a75523d87824e5c3529204a3ef005400f815326a947c61e08330a07714d43b8447f80d6105406184a501d640ec23f51bd828646ae19f8c54a24b1cfca98923d0f89016602c819890b3100442c50db8b2e35e49d885652365356e0ec8d5a9d1307647445043863635e2812c03902711fbe3f783d2a01704ac8054c07980e28ea80fc14329713f3e56b870f0b0e0c048924ef18286236495991228c1b079c6bc860d0f9120b60b6882c9d7f20248d64ebb832e0654297856d1e3539460f38d7103ca170c0028e509d130a946adc3ab1ab536b600d801f02ee436a68ac4b523ed34262bc901e99fb067c5054c998342326267dc0c123564f9267ccef102c1339e034816d1c7d33460cd91a28a7f01a425480c301d61fa43f68867113a14fa665c06b2a6d33263d582e90f4919c63d286712af533167c4904321b9330603580c3087603ac81d847a99470e5ca478a4f078a282a62fc06b1f6e030c8124c55a0e63eda603c12b14892fc632087a4975710741f38f888d9b1794366868696ef0b4415847cf8c7a1b44344421b8452086a190c1010165086e5f88ca3046e086c5d583210422330c3e78cc90bee3a244108cc48f9f2fc46518321042a332c10d842917550c865f88ca30ca208dc73c8cc90bba0c8466585eb2b062ddc0e88bb517de0114179845118aa33443e788ce8643086c5d58bf1194608dc73c83208f9f0bcc66884ed05b20b9466087cf1985086e5f88ca3046e086c66585d7007619446038ce3042617d42fb8cd11992339c5da8bef05b20bc41728c5e99cf04046734cf5801e02b2673d527015933761078f9c98b7087c3b1837a810b021475d4bf18476334a5daccfb17e11c062768d0a8bab13b468442d5843a0dea096cc5b05aa08dc6738cfb176a00ec10d8213180e338c3808e7905720bc416c82e50baa04b411e8cd11992317e62a8cc1198613b43e785a2825b342468d8c5f19ba46f4017812c976b2ed411e8baa99cf0b5411b85f119c62eda096c4ed0dc2045409686fe99c700ec98d4c5d807a47c216ac2d518b7334c11c8cb685ab08dc16a841118ba33ec67a85f118b601140e8821519f1316e16a841118ba33d467d823718b633f47e7815b19c531766738c5d05aa104411b8d151d7e17c4a9593050ed61b64ac182151b5a0e2434553058be21e7c179868d0b8e1ca275fc23d00be3afc2fa952b273d3afe11e8c5f08223424a388d1a9a2b08dc68a4ce785aa104411b8cc519ce345641082f10be23452673cce719863a260ad8c5499cf331411b821107d60a5a62ec237260a17c416a84111d123afc67a88212a5631740ad8ce69f9f0bb410892fc9d7f08dc9828ebf0be20b547e7882119f310a467c4fcf99fa318a75fc6d9042a3afa67ec5f128e233f4a95815b19dd345611b95831f9e08f468a4fcf99960c862148cc885ab0b5419093051d1317d411b8cff05e63f3a190c5f5046e1c5c29a870f039e560c108839519f61a2c14891b70ee21d0c74483c90642335a7e7c79f274e1a3216ac2372a2e0b5467d8fcf2bd7276404d8a8e9f9f14d47e785051cf201248b791fd84221daa7e7c5f1008a302c0e882eb042a1daa16ad51700d60b544ec4d159a2a10a468442d5846e14d416a8587046e4c142f8868b2a5647f216acfcf05aa3d62a8bc2372a2e4c128decd1b237a345267dccfb047a3312a8bd517042208543aacd211a321d5467855178e9e39e4a8b8d0b0852) (ReplayFast.packedGroup 6 0x249a928c07b10063c2c7fc833524a2425499c86eb284a251a928c16d073a3e0c4a747f38dd61fca91dc16d1ca542261e28ed0982f305c844923b108a420a91dcf571bd32c6c4a74c178e7e3d248c2895f0e7e14dc60b800d003e006c00a8de9268d46ae3758335267137a639f8f4921120fe41cc833f1f4e20fc4208f0b1eea509494284ed1a16062c6f451859da2062c7765089a112251a894c35507b9422639f8535182e165c9aa83f915ae0f44006801f211204cc1c891290a01422629a873f0e2e3b348b38f590a0a4224894c55919fe062c3e2509587f2003400f91b12652423638b8132a06b1baca1250038a6a1d0c9aa4fcf8696400a09ec4cd0279235e92986f311d2235a7ddc5831edd3e1694b8f6f8efa36b27a9c73124a134fe2c381330a0d31ae6328c6b057a0b0469f4f498b2614dc9aa4f25877e053cabb4eff8e523b7276fc3c307e53aa62e180150e86053c1df8331051e07a2563c19b2c0a2b1a73bc06f174139063a18c178b32053c9aa4c098aca1584298465f8c72177c32f8e7719512ffe5ff8c090476305a716c55b2631387612993a699fb161c7ac467582824612334c6750cd10bc602282f1039933e63c48392994714dc3b44c07882a10047544c01848a338a586c21727212c2e2bb943d24752c1667c84f088f71054200843b28d2413423d4515882a1454a344b038ef63c948944ad195a20fe456b4ad3854a3382563c389158d2b4629a8fce958f0dac388932b05120a54a9a876b1d2a0a3c6008895a06a2252562d52f08d90c165118ac7060a2b140cd8e5128812b1e51183430786293c1cb8a2303b21ce482b88fb1ef24292562ca23068606dc0ec83ab1abe35941ef8d6293d716247f349e9866e3dba2abc557149d279e1478a228aaf155c20c8a4712cb417447f87df9eae522a2f7c4a70d26552a2abc557149a292452787df149617bc51d829527ea28fa2f7ca4f0fbe292c2f786770b1225943d583891fe628fa3efca4f0bde1f7c388900d12cb15a42b6958b1f751f7e1498a2314761f7c1a7896506ca3d4a4b2cbf1180e4b5a3efca4f14761b3c51e45ef829e28f42f786cf875e25922f7c921124628ec2f78a4b068e1ce436786eb24c51b3e33b900d0f4e1dd41c483af2a8a28fa2f7c52f0a3e1624388900d0ed21dfc74d4557883229342f78a47124624845258a49149e29043ef8a3b0e221b3c52180cf0996279c4f4851f0a5a14bc463848f0ed2155c2b4940693d306440cb855b0ada1ea41c483c893cf1c440a783611f8a06443b5855b1d351f7e52785750d9e290c3ef8a3d075e1f7c51e89658e7257e482b47dfab0e3e1451f46cfa726225c3bd93e68bdf10645238a4f14821cc42ba877b076612b492c4419949a10642f7819d1dda25fc8388fc91482292c5249107148519c647e886d238917be52684190bde19c40bc85830d9e28fc94b8cfd0fbe3e244b2927b148a290c527814309c2163420a91df20ad25964e38a4b246e2922367c6cf138d0e861d091bc8fbf1ce43998b0c8d9f19c4525834102861b3c52487df149e0e8c62a46cf8d720f4414e467182863bb40cf8a3f138e46ac1cb83a31da2293a2f7c671147910663388a4d0832282c3678a3d034217bc4b28a3b21c2292a4b2c1a10bde160cae883d108ee54dc56b870f17e2011c1f6840d0f4d1b3e3388a3d141628fc19f8ff8883319c452685831dda10647e886cf15a22b1c5678e410e663f24564896515a6163c2d784c902864d3c56549659dda160c5668d188d9f581c0148f89147a05143998347212a33c420e8a228833293433886cf20ce14742c185af1f123bb44b2841913d2282c4f58a6f13ce2c0c30b806b2a3a34641108bb693d729347768e1d0fea292c95d89c688332b348668d191fb6390420c8c33083a02fc7a48cf092cb419c28e858324f628f44b28a4f219a036c6b9929a92cb43d450546cf947e1b3c4b249e9961a2c144f59237161525961e58ae31a091b3e76f86c38a3a5012338ca4d0b0627a43678a4f0efa1d2cac7837326ba1b0c33885af1fa23f6c94d4671949a27a4527877d06e642fc0d18a4d13d2293c3be935d0d9e1b0c35286a10b060dcc2c98dad09a6328c4b28ac51f8a4fe43384ca3949a27a452790bf19461b3a361d0bf0efa0dcc9ae86c319474f1c51f4acd8efa38b2361c5830b261df46d68a3f159e420c42188c512ca1a443be86170d861b2432884a30f561e9456593fb071d2b1652689e9149e43743be8373217e28fc7f086cf159a328c562470d8c2e4daa367ceff149e292c3be935d0e9642fc2c18eed266e14dc82c838f1ea21eac38686cf211a46a277fd0a3149d01c629b905880ab015477f8070a5af04dc6465147882a128c34992d7228d57c60358617097a3e9446e88df0c6a3b04a7d552b975232341b180788bdf068c2f7952aaba316bc86e952aaaf701acabd4fc58e1657424f4d5f11fe62934af88fc513d2292c7e0c10f266d27a64f48fc11f8b3f14b03ceed14953f161d383d113d2581c0148fd1159e1a547e2560793d20d6439883d10b060a7478a927b0a9e2b2aaf8ca4d13d228fcaf885ef08ee3bb4b038a0aabe3293451f95f108ee33f4b04cee12c0f05048638a4aabe33e2460395f093d327a451f819f077e3e24b028c07026e0ecc649560587123f7a4f4c3d113d2067414e89e9033a)) (q (ReplayFast.packedGroup 6 0x1c843798e0d1c025094212936c8fe7164c4e0413d827a256c4b1933511fe20243f9895f20e2466448d47f3a66a23e478583f9001a007c00d80151df215f476793db269104f62c9800d09ca007c00d80151276256c4b18581027a0d641cf931d12be42ac0bb87f326912c2e1cf8fcc938341c47dd499f833a3f224cec3f926521c74a5c49898ef60e7c3e542b7929e262449f893300c226744ad85750876128415b899b02fe246a15bd393112e3c8c99a896310ce47143488bbb0172226c452800d003e006c00a82b7268e46ec149891e933b253c4c4893f2726225c4338bbb018624124ccc0c11899262649f80611266253c4c484a1082a003400f801b002a0364482895b07362ff406182ab268a574c48d889712c64d1c43390ff056d2626250899d1276172400d823507f24c04268898907262664526499d8b92006c11a83f90f1224ec268898912460e4c4ccc2291b0d2636419898b87364dca4c4c4d1015654a24bcc499087610548dc497782e21f524b7c35b19cd25a620a8499087654f246cc7310ef64df23f9c19d28951f2e398911285ef46c417b93288ecb05b488442b7878a1f2a0a9c78f1e16423a09cc46b08d21a0c05640df87f200341fe801b0b02227c2668533238211a433d80ac81af0f141b9814f2a41018649f8c1701be01844b484a901ae267c2bb859f11461fc4061932c81af035c06f87f312d2054c09c873f01c224fc25485c90b860a4426e86b10f92377c1f18d1282731cfc2cb93550a6a0384006801500e624fc1fc85cd003e006c2dd806b01b223641b2836b0eca0adc0e9813901862e345c58b9717262e6c16184ed131923662e1801503d2172400d82350b9a007c8f882b701862e445ca8b8f17260c1c136853f12f1054e06f80e1001a005403987f3127e25a4254873f0b92006c2e185bb0a3e054c46c877112de18bc369823501b207a40358bbd17322f024b7c7f30e7e054c46c851f0ee217242e186290d61236609f80df12d20cd44e0859c82a7007c00a949d0f920f0c0a940618fe6037c06b8c17127e3b448da83970d2223644ce90bf00c226644b7814302da47d246cc7f301be305c49f88d9095246d4348808b253a225a46cc933127e12a43be873f00c22364a4b896a91b31df42cb85891b591fce4bb87f311b224fc06f896909520aac44e88c506d6257c9958711205a19443b586130d96255a4bbc96912c615dc777891b12d215dc49f80df12c612a4006801f003600544bb934701be258c46c80e1001a00541df807300d648724b4c0d7129d1fce49f8c1701ae037c4b18c43001a007c5ce8133129e12a400f85cd056a167c777897711323c2c3f9898b12d23c944c447f387f22c2c79e87f31861310e06b894f12c6257c49f80df01ae2e741fc8ad7124e12a42cf88971e46499c6218513224d310e2cf889b1eea3e42618c00d003e006c00a934892eb05b49cc40df81be258c46c80d7127e003400f801b002a2414280894f0942251c4ba9347028630c44cd891b2a02495a4bac8d912ea249c1b580d7127e24144a784a1173a3aa4799891a8a03003400f85012b8a04ca618c5c90b860f0ca9882950d6125d646c82b9003e173415a800d02661404618926712e930c639f85cd0b760d941e090bf1dfe0cb24bac01f0b9a0ae415a800d003600549a382a518fd140639f859707f214d428085590f8a3c6c1e091f692cf31ac63282bf0586319a46ccc171265037e60b80df12651ade44b939281bf24143d885c30b921adc00d893f0d3a0ecc00a88d901be25d44b38c4707c6310a4b3c5c9003608d40628d990452259a4bac69d11b2172400d8235199e30c411480c512cf0a244b348d98d3a0ecc0cd8cbd11b2050c4ba4cbd877e340a46cc19b0d3a173400f85c3002a0adc0f688d912ea33b466f8307197925d6006801f003600549a348d9801a007c00d801506de0dac9a383b30e72449c47d8f791e6e23644ba497792ee415a66ac2c719a92e764a789c18aee46124cdc16d1235201e2b687a481af035c60b893302f6035c48d893f182e24cc87b84970a6e419c403800d003e006c00a92971c8227049a392b112c5201e06b8c17126624ec2c08e5902f7067c48d40d7982e24fc06b817b12663bb42c1878902f2164c0d08dad0eea1df494d843b02da16342bc934b0a12200c8cc891682f7266c403843b0b264c640a0816d02f214dc2c9873f173a47dc2ac949d0b521a4424b817b12094c6600d801f02f205dc0b684e513824c742b885091209201e84a81790342572ca6f8559173a27044034f9b8d26301a403c80712c52e7629b85930e7e4e8c8fb4807887605b42c691991006201c9a5886d1f3626a24cdc99f0b1a05b421d94650ef24d2c84a899a8a13050428440d782f2305c49f800d0036005498c80e10182035c0398b9ca63324ec29b858127224c6448753918b0239640d08904973b01ac5ce5319899e16a24e0c77b0ef22702928c39f24a146162b9929a9e931cfc8c28f48a5af003400f801b002a4d1c9a48905127637a60a1833f1f6e01ac20087fb0c6a51a260bcc171bd224fa95dc06917a9498e29b889ea3c3050c8f09056a4a31dec34987b69bd3258c1cf8fd92bad305e60b891b215249449318de925370fe4006801f003600549a48ad712bd37a603d8e6b112e37a2931c73f0b2e14dc8fb895f20b2) (q (ReplayFast.packedGroup 6 0x1fbe3f780ea9a2b264c0d44bc398ea2f0c0ad8d829a1f1abc7278eb49a0f52bc26f4d039fb616a2676ce3b078d339e20491d72b59337e379941099ab1b5c9464ccf805a362a65ec19b25e532ee0db91be8bc32ef47a044578afa115a019c5e1006532a62bc8f02994715d468a4c9d87863aea635c5332a71319e3a5958e98cb2ef4a514c478bbe5462201c5e30805310e39f8ca28d9b18f43664b7786262dda618c58324f52e4e1fe8b92982f37140304bfda63e0182586c03b1619098e12a92ce83d7098c0f54beb8b0a3b925f2d2d300c12f7e9758060977b4be40304bbb80c24022397c5890e5d2ec62c7934e973742fca354b9986764f2a5cbc59528512e562bc9110972752dc0304af186b22bc2201c03508051ece3d988bd9f7a57621e7c3071b6907b61e781ed00b622f25c8c5b50b821d04311903b0e512e3e0b69229171b0ec481c4b8b8712298a5bfc03723a52c7e9d395e485d7011417581cc9403177c70c49c1937e4a8cabe49bf805a113c07280a0823f0b7408f8e72880f161420344dd89b24c8c26e49bd97a607cc6a049bb8b120e52321c643016d26e624d8a00832b4cec0ca49b79a1e114468349b597ce2fac15f8be49367177c6544457893e115a0cac195136305d411649af858233523a3c14f0e8d26b651281d914a126ae6808ccd04d232ea4d4d26d055e33624d3c1e71ab5037e2e485bb01bd26962698d12934313842c684152319266e252918e9327160c0d185ae82ff10ec24d817e931314748664985818631124bdc86b11f6451a43fc733028621fa3dcc3f9001a007c09993c50a09055634e83a70f71037e993815501bd25b60d094de921301ac484496b8b02067472c493f9eea4a1248bd51f1e4e4bc23abd4f7298d1ade8e288670d6d168679a90ec85df186c81e413987f2003400f85350b0a3d6484685852559037e1fc83fd099e1604235406180c2256c09c893f01be0bbc4ab84a70eae257c2bb859f11323c2c4ab94a512461684141891e8eaf129c868800d003e006c00a8e6b1e460d5c4b19341217e246c8d693468cff18646f0417b8b2e05ea1abc77b22ad0bbe4a780df12ae037c09c8061127e003400f801b002a0d5c9a4897112be1de433f92971f12266c48d82ef034224ec48287518afa142233fc95f07f24ca437589630e6245b447d88a506ee1d5a1abc0df00c20d5c49f44d58b06164c7c2435785de24ec1fc8dcd06ee40fa177c00d002a37341bb84a31c0e133c4c4890482ab02ac34340df81be05544a7417ba6823dba0aac139001a00540bd85750aee055449d895f120a4b8c985807307162e2a0bdc93f02720a5448284a90b3e225c73589751236172400d8015018608d406c817b11b2258a0bdc3c318763124138959e82ab15d42bb893b2602257a06fc13900c224fc2e685bb02aa037c0d08fc92182134c7e88f890ab616c4390851f127606840bd896d135a4a5c79881930ef226bc58f8397222505ee1fc8499080237dc379895e81bf003400a807301be055409c82ef02f6003400a807307f2007c00d8f8926922414200806b17610bbe4b58911033e4efa0aac139127e0bbc0d080df127605040b6815485df05b409c893f24e20a540a0893b02ab4e14482413d8de6054a09cc06112b624fc0308933027a0bbc1ab813912ae055433f899306b24daa0aac9570b0e52c209cc2ef027a04e44d284d51266245c0308dcd127e16341fc897b136226a44d0841509c23fd42b9910b0802393444b889b1be61d4483c887f02aa10ba4bdc2ef027a04e44998917127e1a5c03089a509aa373430b92e51c0904e661882ef126604f41ab891712f615cc09c89570b120fe41fe8617130a268e238810708d12616328932e827316241fc800d07fa006c26e813892f70bbc4a7491780c224fc4d989b71356129c7c08ff486af01844ad85cd0b760bbc0308933027a245c3908dcd06ae19fc4da9325134d0d5e2e685bb05de24fc0308933027a245c4c287211b9a0fe425389a3135a185c7fa8dfb1c0e384444d84ed09ba265483c8c9d210a37841fc82e729660d5c4bd82850725268e49f8061126604f41778917130a129c2bb8f810b3d26164db89b1137226a42508ff50de623a64748898922f018449f8917136e26c44dc84a11fae43b248bc061127e0fe41fe8917136626f425390ed0ef215dc44c8f0b257a1e44a5289a30ca226142c294c508d202ac26e491780c237341ac893f129e0ddc2508e07219e161426a42ef80c204f4499893f07f2003400f891712b626ec8d8932902660bbc17a95c6937726ec4ad837712be251c1ac86f326da50924ddc95b0b2637342c6800d003e006c00a85830efa36b41b98377268e10545bf899d828646224b8c3f9001a007c8d893290e3a04ca445c7790b1a10ec445491780c204f4499891713763fcc4db49179266018449f8917137e555492849179266245c7f993c712e1245e499813d1fe601846e6800d002a185c68c819d122e2626039806b17bd0ade6a68c2d0472365a09ec93300c224fc15b813d12b6037c49d899d1312258a4cec0df0b2627042c1877d1b5a0dcc4ce92d6938324ec48283f9002a27048d893292972450c17a8b8b80d62f524e0c95f12b60fe42e685bb128e1c8495c47f387f243746fc8401128d04f61fc85cd0b76134c09e90dd12b6251c1ac87f312be) (ReplayFast.packedGroup 6 0x1ef41e08ba719a2053c4ec8199259602e445187f129ce2acc60ad49d0d52209a5d3c10528a62872413c3c10e9615b4668814f1d7e0664a848e428f7b041431385770f061df42b6855914e2050c7888a1d07862e9c37587bd0326147c41347bd9e2228740a185770f79209e75b8123104e38825d3c6b70f7b066c2ce89d88d6f15b42ac819324da147c7df46278c4e297c52c81050eea47e2313c1050eea4abc0a5cf07154904160f6877d1c9a2a0c3de862715720d4c0828363146e2e9c557814b0efa25744af85690ab2433c55a923d293a1a443548a9d0d6e14fc54889db0ce610142688468974f1df43de81ed150604141b18a370c4e2ae40378e4d06a6156494b8a1f02da2e9cae489db017e38fa5d3ca371572187403781370e4a2a9c09586f7174e326c03c90c10c65052e09b8725154e04ac37b92c0820b1ef43a58f410f064e6c726877d0c4e2ae41a9895d12be07b454185690ab25274305920519161c942f985e70bda052c9d98eff155e041423490cf0dae2ad2082c77d0c4e322c39285590f0615a40f68a831e821ef43a58e4d15720d4c4ae895f2736527430592050be6179c2f6814b27663bfc5578e430012005c54884ad1946372460a80af020a3842651c6910c2e2ad435486b71539052e55c832d0a3e052c75b8133250e11c45488c150c2e187455a8291146d322e3be862715721ef43a58f411c9a1564645832d0a3e052c7df813711762a9a645c77d12ba1ef44af81ed15061d2c7a087832736527430592051c9a189c55c83530ab24ecc45d8aa70a0e17dc6a094e9059a323245dc35302561bdc64546278f7a1d2c7a0877d12ba257c0f68a831c9a1e0ca988365246a1e549cd8137154e2abc305812b240a31e4abb8e430022002445d86eb0ed6189c51b8077069e39da45dc57302561df42b6928b1c9622646518a1f19a222ec4ed4ca382564a2c903887298f3147c7848edc8f7b3d043be81ed150639343c182b114e60a947b787bd026e2a9c0958c788f7b54c439f877d14e60a944ae895f0f06165c73885350f7a287c6518ab519b33ce438990188f7b0a943de4ca38efa165c4ae873f12be54c4738836f146e1e0c94b8cd9155e276c25f8069203e328c3fd8a910fda2fac07591f301862a727b7c77d1c9a1e0c1588a73054a2ae47b78aaf21c2287c7a081ed1506336497489da99b3066c1d58cd89edf1df453981ed1506393494b90e1143d3d063be87751c9a0e5c0f68a83078229cc1e18a1f02da0a9489a90869e4f17a42f38f589dcb0dd46fd4ebf829e0ccc0cc832d06c633da75dd2c31b4d1ef61d687bd252539c62b685590a6a3b243b886011ce136a61b287949b3f367c3dec3ed1b511ee615283ab1351173e2ac877d0b9e1ee43de87830e463d9c7df8609022e3022647d1f309824eba589c72507222c4c6474e4d8efa2982708c3f305120e5210cc3b1030507b63be821903da2982386c4a30e1938169b08790863b0f1c6ed41ed843207b418e954d14b50c7610c831d14a107b618e877d07a20e440f6874f06b23b920f6c21914be14dc2ac8e590e7e0c743be83d1072215942cb839b1c0a376c75a818b031a07b2702c5590a6e16a472c83d119af043c0d1431d9c220c7410c8c6994be4f1c506431f834e33fa18ec39b0efa0f441c88ddb1c9a0f442ac8c6884331df41e883910736376c18f877d07a20e447268e05063a1cfc2b285970f7e08640d181ad031a14dc0f6c1ed1bca311461fc2791ac507b630781ec84331efc3be83d10722335c1cd8e4d1c0a3aec18e83711e4e0cd439f87751b620f5c41f8f0b078e067461f878f0dd60b1410c8c910a6a04da61fc577187e29b210cc76904324a2218fc3d11c9a0c7475f818b078d0c767938ebb0efa0f441c8839b1c9a381418f831d1bb50c7e1b3873f0ab20c7c634c3c5034e068c29b810f0b510c7e2b28597066631a418f4f279d761df41e8839107361e0c15883131bb53c9639f853726723c262f387709e070af46484e0587361df41e883910696370470283749dff14cc75b4ef9a72e053c2b681990e964ccc09b4ea9873a285a634c56d029e3aa40cc44858e961e0c2ac8ea91c864ecca848c690a6e30249cb84850b513aa63a58ea898d31d2c3c1877d06f64e6c1968e8f1c8616d48ec800903a631a2772c3751b813afe1e8877d0722580a75dc77d07a20e441a58dc09d6b1efc6ed431f863e069a754c3331b5f33dc9cb431f863e14dc1bd4c3f854a30fc6d74e4d8efa504a66bc77d07a20e443c18e4d056229cc1cc82a51b521efc6d78ea9143e335c61fc399054a36a40c68c3f04e6535c1bf8eb1906620f2754c2a507321dd40b683831d7e20da726ce110efa42a450f4e3b86963c22708c77d07360f141e883911bb538163c28ddb1b820c6c3df8d631bca566c13c8235011e3112273c4e909cd3806260843d22aa42b23a4c6570e924af26fdc2a51b3937e61cf85ca99f333e420c448b86da122a6fbd43f0149082610490429be708dc6b94dcd87c63ac26e2c60b28ee3a3a07ac0f52749362e36e87709b0f08346ae45198a2e14626adc35515e535362da85b70d5d32e600a801b01a932060c683e901f2068a286c50d112d30a6a648b1a8f8314ac3e0848c8897112c6138df9089e37f2225c44b1c121134616444b889611446144c69990232e463482c9191d)))) (q (q (ReplayFast.packedGroup 6 0x1df41c8814b0eea15641b38a290b8a14dc2d48497090a28440d190450b2205b426484cf021629fc53c8a770c3601bc20a857d087610d45a2909c890b077c280814b06c60d9c2e2877d0722014c2b6819d078a053c24281988b8b15b40d381ad078a053c07c81988a03077c3be940e86c707b40ef814b00a61df41c8810506c629f4499892f0e7e1e0c3c287750ab2426478386eb14f614d43b78f5925a246747468d3086c724cc497873f0f061e142ac8e590a6e16a43b8919d1452429c1a78bc883bf014c0a5873f0f0615642cb81df0a020ac41b1839707860f942e28e590a6e572c1f191f70ee2189c4948a0f13963b9c0b6818314dd189e19c8dfa8b8b29b419c82a507c236721b1c14b2a621e0c28082b100a6077c39f81050ab2165c1b185c30b8a182c39187950c4d1c8e1b7875114da3a245184363829654c4280805303be1e0c391836f06c6052ca9887230ab21d461f88e588e4714040a5805303be1cfc08287830f0a1df42ac85970c4e4a5c29b93391e4a16a48fb87710e52323c36986b08c4f253c4a58a6d1ce21cac55045018782052c39f83652b4e52743c1939b0c16077c391894f1ece31e4abb8e43001200440298105246a2a848bf88790fda15b42808a1919a2305447189d50c4e2aaa391c3c106ca569c3c1877d23fe1e5479290950e511ade1e08da88b9f12e47b641df8296014c39f81050f0615b42b486b703be0f04a4e83652736182c28085cf19a2322c0a78827182a390c0cc848918fa275c00480732995173e1e083652b4e527439f87830b2e286c48d8ee70d5239c43b58a15142e1bac25094cc8a0305b41e083652b4e1cfc3ba83b11e7e200c7e38e4b070645fc15185012aee31e47b341df80a61adc082814b0f060ac40ef85cf054a0ce41e183ab1b3e26a2280c501128d173e0a583c32a621e0c1588053020a24a45378723052a1aa437e812b139629a425490ee83bf077c8bf88731cd61cac79f8a0e83bf173c39f87830aca165c0ef85010a6a1d4450d8a0f1dce406415287710e260dbc79c93b1141254c40ec8d588ea31cfc7888a6f0e463b9ca9883e50ee11c8e5358a6f125614d466c46b78eea04140298f070d72052c3c1856d2596426444b88a3113a1bac73587f1118a1adc79f8a17078654c4348872313a633440cd82b115a629aa391c4bf0d92184c3b5833521a91ade39f85650ab2165c29a8ec91ebe3d643b48fbf06de011c79381170cff563431745cf92323c4449441df942e3c44535405383be296c08286b7029607b452981df14b60f0ca98869100a62974354829514ae272429f82911449014e2cb8925029607b4529873f124e173c19a83c32a6239c409b810503be296c2bb87830f0a1df42b68f9f11461fc40298cd1029e27240cc86278172539a029c335124e24941588a5106860eac5128c931b6a46740ad83070ed62f5c6b28b9100a5173e0a581ed14a6173c50683c32a62189c6e1880106ca35e44d68d648c4f173c50681ed14a6189c52e8c15261d189e0a581ed14a6173c50683c32a62077c52d856d07562944668814f06ca209c4e48199097e12246e545cf83be296ca29810483bf052c0f68a530ab239641f881ed14a64a5c506816d0ab2052cae589c90a6e249c492873f0f061e543b883971dce060c52e414b820a07b43be86270296294c52f8a5b252e28340ef83c1293a0ec42e78a0d2b9243744e48fdb24b5173e3928c9514b1077e0a581ed14a6189c52d9297141a05b452f81050efa32ac5288347075a077c52c86f32b61077e3c1877d0ab251e477f414b8c4e04143de814b252e2ab437a83530cfe1ef40a592970786189c3c1877d0ada47640ef83630e96468c0a781991d1e0fc49cd436394620ac453682a5134d077e31387bd02964a5c0ef82911555077e3c1877d0e46179c31387bd02964a5c5568353078604142b687750b9e29b43a58cd119160d8c0ef89d51c860024039861700d62f422e7c35302860a9439983ab24ca150c7e5414b8f7a189c082814b155a28641a98e9314da0ec4a4e95671d69052e3be85cf0e4a1ef4082814b06a61bd433fd3811bcd052e08285cf0eea052a2e7c7bd020a1dd4ae490dd0b9e28744ec816d0cfe0864559467f899a506454787511535173e3de90dd092e15643be87831dfe048cae481050dea0d4c58989c30b9e286c266941914262854035841502ca1fd43fb88671046432c7108691293a283a2e7c7830ab21df477f93b31f1214cc75d82a5141e52742e78f270cfe38461f78dc08cff0d8c1f6867f1411328e6e183ed1bb52c4e2ac877d0f063bfc09183531c211ef631381ed0f061df42ac839114fa2a041a98b131dfe048c9d98ca30f7a2844708c16d28bd328e7728a64962704dc5898c9b825629ea3dec3c50efa1e0c2ac8ef91dfd189e08281ed0c4e2a049578a528c4f04143de86270d6f514c50646278d6e04143de8a5f0c4e15b43ba855919a22724965889b20f23dd403584bb22663ba2645c3c10e963afca4e46b7820a1ef452f857714a2050c1a38ba7141a1adc0cd859d13912e9e0b6945a8d6f1ef452f8a51068e1ccc0a186270f061df42b6855907861adc0c986eb0a3e3adc0918fe48f7b041495787bd069e28d419c8a71078204142b692cb112e228c73587f11e7e2874668814f13b2066405c94e705222aca3dec1050ada) (q (ReplayFast.packedGroup 6 0x1baca7c4f3782860a544e986772656296419c8f37105f20bc7608fb69e730a5433b89d3142e05b40a08f3914d642fc554877b218e46641da8aa5100620149958fc71eea535452c4f39a35a20147ba901f052228ba758ceb1070533b67eb91a291e7554c4794b9b8e9651bc8358b9b0a460ba49a64ccd8e7235b24d8c22919991c2e1b087430b122ef482c8fc50e22147c9a68fe48c9f42e46da4523a0d60e34a37870b0e361df42cb8bbd0cee16242f087451e72148c7e18ced087e193c4d8856ea0731c44a374f35a4623cd470d502f80a646ca816c49500c140260ec83451abd3f9674d876a9a6f40ac2898d369faf15b41b94f6f86ba1c4476e8f6e9f7b029c82548e587460f5c47295469f774eb470d4fa1897e413a7c2c3c31b693e068308e1a9edf0d743a1902d0e224cac3b583312a6a33727afc365029e0efc3a183312aee3cc40b981972c0a39ccaef48e58a8223926c5cdb506c242e2386c3c50f291bee0c9852f1b151bc60a091fa82d74b544bd416986b21c32025c6952a7500960a083a90eee537437886fb069620f441f88411e323dc4735930d1e163dd439b816902d652d4a618fa1205e18e402580250fa93d161aa80691e830f6478c88410a264202193d20711cd0c96192832723dd3c2620a83bd018a4432781d05f11cd3bfe8c8854523251e2e34987770afa195c21d957910be239c3c542ef80de0bba77cc6970d813b962c08fe690a3214420146a78d4e524276cca231d8b2f546a382011bc138be77187a69a7b0d2c58a4c15aa0a426a5ffcc151afe2ffc11c8d3c9ab7033c2658491118e15ac7174b1595e2356c58a4ebf816a4bea6ddd2df2a7d325664a8da71a720b246dd4ebb9e0636c275bccb719c253fc7aa8dd59a420b346314c95992a35041618dd49c930ff47244eb587f60ff424680609d131704310872690970dac4254e7787122e2c51d46318ec618c2738c8a10c961eaa724c3fb1c92018217cc00b003a04d417c4aeb87620ecc5754e518b1a4f4a56ac56915aa41f205ac017001202d265ac2cb1969393627194849c93132c24745bf845a08bc00780170b7e171c0f482b506512e2e5c58e49071255ac506483782da1dec114883707092e2e6478b8a811302247144ceb843633aa666c21b199939261f083ef071639240ca8c729c930e249a08a629c87033c9c74c73845231ca6c0c22d267602440c84d758e6235b63bd8229076651cc7f64c738766331a638c5870a0d31be6378c711b020b146b64c6f98de31cc15e8d7498df0b2c15f8c6e917308bc11685b72bf9082e721820b065222e471f4e438e861dac3b888b90a3e55da71fc7431dba0cc271ac67701651406a8a850118d938ce00b8009015937c62c381369b6702247624ca3823600e409944e789ce328a41bc837101246626b2d4e91a93352416482cb18d9352664682cd1a8134360de834f1a8133a60b694552359336e1138d0c8417082c7c64caf80760732651c11f0add324e3bd83b51926511415e8ca296030d8c08c92b495f70fbc68e4af79b6a0e1c1f94af3817e2bba4c4c98920cd168691484bf0b410046008838719fd2bbe25f914b1c352b0671a912283cf0ca430581e6957f1d2c0a783312bba33dc0cb497380a2549c06c43cf82da0f3a008c01111a30f8467f48bf8b8223423dcd36f0d2a22fc36341e783ce07a43a594d88e4732bc67482bb19b50f3e3bd91da802336cc14183f304a60e2c1238afb079e3884391801115861ee2008c01121cd1ee6ab38d49104e0b241638df105c6324a391d601157d0f3e1f9872312e62bbc5798ac1075649b472895671aca0abc1e747238e462bdc560926d055e4c0a391c3f30e462c041d5833b2acd1c8e3918f890f722be2391c7250e46348257dcdb3050634146da8afb0e86388456180110f893886936814f032e1d1c98d8e8e9bf7014c9d14afb87660eac57d4db58e7e014c3e24db387d633fa400c2b9100201e26d4c5850a6a3d626cfc0c3221922ae2ed88aa9b3b55c482b4af995f228226b7cf8116352be657c8a269ab355a432c883323d12be65d38a30958328945608a271d262822560cac121c22be2088c56b0ab602a426280cf08d600f40884d31887a41ea0e5c541039534a60ce8eec8fdb1fb444e859e99b314dc98b4cd1874e565a655cc131a7208e46bb4c9585760afc6a84c8f87c207224e0c23f1381322e1cd83ab07622b7257ac35515e930565ff823d047e34a25fbd329215e3aba5fac4c721ed2f4683c8f7522f210ba5c8c6bb1add2bd65c88af5068e2bf25c8c33f06b22bda5a2c5d904023862589c5b51b652bfe38186e895b3162423740f381e63b6226ec4d909ba117422c851895a7086c5fb8ccd047232ca4dbc5350a6126b62c290ac935317ac10a862e934f16242354821936e2fd2130c5f104c220824b7c3c303364dda471cfbf026d0df61be8e32904f559c6a482bb1b6900463c1874b2736527430581e90022054498248238a663efa3fbcddb15b236c23dec7830f0a3ce456f4751868e45f2391c6f50dfa2bfa313c00522d1171605f896e8a03350415e8d38890b12cc72492bc86c7001c8a0410b8a6a042a0f6c3fb00c22f7c65c86a90929077e1f183ed0f29042e79387130ed104161348cbe80a7077c0f6877d0722014c3c1810505623d1453241058a020d8c08281ed03be) (ReplayFast.packedGroup 6 0x4a5c554877b07662d0c4e984b100d615f42858a95098e49ec5fa855b154a3cc4535864f17ba0d1c52c88011b95142e0328a890fbe250c0cf8947252e2aa43bd83b31686274c258858f0876030caf69113115a29ac28588691e62059c4424b43abde25fc3e5caa50f962a524a3c7df12864a5c554819f00ca2a245518947154e3bb45528855152a25fc75889d2928f1f7c4a1929715522a8c03295731511250e50b8943052a274c0328a89096201ac91480bf288d250e5518c1513a62d0c4a18aa9217e3f5a4a1ca1702da30544e987df168605044a189470ef60ed48cc8803100a3f1c7ba806b24962964ab68b9a982b1f7c5a18583142e050464c87651529107e3bb83bd06b6107a5a1caa7142e2d0c55182950516274c5c78a449687285c0b6806515122d0c14493d914892d0e4e98a17043305b410c4ae9800a56e24c1c73f0c7f260c31f44dba6ea136a563cf231ef91f7e5508065151215d46498ae9154e2d0c9a08aa90ef61f7c5358dab0c9e1ce452c9259158e3dba3efd34115523d7c1df83ef0fbd2d0e5748aa7154201945448575142e30547778897155239ac5a14f87a0c24bc27b7c4b513a53da61df8f6e9aeb407c9228ed2992701945448aa10aea2ba46498aa7154a0a544e984b50116225c7358b4311b22aa26acc1a519fd324e5508ae900ca2a245538aa325e2225c7358f23168641745544b43a68242fc50b91ad14d52cfe13d86c695d32a840328a8915d22a8c59f929f0516291259fc8f11eae3052574c065090a2a2256ac327257926663bc8d5892eb030420a84a523c90c06261925d06022b5245ed1270d3a030c45e49459f0e406c8a449419e464f3a032c94100ca49c44a28aa280cb25044a281a1033e274c032897524c62e6a4bac58115d2050486290f5218e1cb45378b4306ca14dc66c91170ee22cfc24b86130ce901960328aa88f7b376460f417d832a086a032c945088e01944a092970f7a06844e9817d15461334a0c8a9501b612944cc47bd8b0246942d78fc924e2125c26089d315d22d0c59f81410cea25d4736875325b51d163de8744928b111c03283d1207e25046ba89451ed246941f18477070e04dc554817d192629627b4c9451aea40fc5228aa9154a0e1c30b8a5906a63fc24a2c941207e25141f791a49aeb25042c0844700ca35d48d295cb13a640ec0be4d759282111c032894515522a9439890211ed235d45cd5021a18a05f21abc6170d2640841ab49459282160481f9297154a185c1f785af1f92125c260894513a5413e1c38dfaa0970fa46ed503fa07e33fa6bad2971e622aa40b38d74a0871a4c3d9503f9282111c03281a1033e05f44e9903b154a185c25e89450982377a81dc58119b2445c54a849700d625d40609446a03b35cc32591b29fcb0dac6da49978c2e10544cb4eb19d622aa27f1c3c124313f5e50b8a6b1f8705b41d681829f070d746fd4f69954a29ac30b8f289e730fa43ef4eb1954a12f41d9901c9d5312f480e4d8b87d248625cdca17270e2a924a2ca170cea2a524a0c44700ca2a823efc3b31bb5193e3678a6a82fb2a840cf8a1680cb0194544414b8a861504758406580ca193c5358143142e0eb40b6817d1cd6225c0a5948b154501963278a6b02962a8c0328a7b07320cfc1ed40658c9e29ac032814b15464d045538577097243b444c8f0b294a29141418f6d145d193e3278a7b0fbe285c75488eb828223ac1ec47df8c9e29ec0a58aa300ca2504552835907360f6e1ed87df108925061e28ed12ac62a9a327c64f142e05b403290bf293e2a9a327c14b1546019485f8aa70c9e25f4ac380b9152a516434b841524aa43b2327c9d302962a8c0a78065217e2a9c2bb874b1c36226444d8f0b102e5294522864f154a3f8c52c835d23e2075c1028283145d193e0a783c10e9654c41b2837323e20a0c2b68cf703310196554814b154601947c089d280cb2504554814b15460194aab8a7a80cb193c554877b02962a8c4be958701722a541d984a700c925063278aa902962a8c53590571efe1b3c47c88ff14f629647858f571c36274c4a08aa5158e2a9c2bb94a5051229124a0d05711f62294829828f145d193e3278aa88eb344dc44b8e1a8c9f285c0a594bf154509fe1468b9a8297052c53d875904fe250c4a3864f21460f1455392cb1146211c6c58fd51549193e0a58a7b0eb2250c50b8ea902da4f1c7c1864e8eb3052c53d8aa9073e1dec3ac954515491d664a08945029629ec5549565154e09fc1cf870b0eb229644e984bb2a811d662c4870b051a29141c78f3684ff09fc535464f954a3194553427f829629ec1cc89432a9a0cfc5538f7f15523194552852329b629620a5c759154e15dc4a189471e72514c50b814f1f862aa43a593df06e6193c7b486910d52052c0cd8a9506ba0a2c84d89d3018647c4522889703ae08a440d827e9f871d645538f3928a6285c1df8779052a274ca6784bb112e3c8c1d98bc51bd6130c54a464f87820d943274f398eb22a9c5358f391f862a9414a92e913a53f0e4a189471f860f0c6da836b21713f0e5358aa91b564a0a79cc759154e2e9c50b47599e724d045548759077e3f0c55283b3251e34141f7905b05221bac517835b24453f0e2c48f5f05160fbc5228f379ce24b9a3accf3926822aa45358dab02861ce479b8aa5068e4a3c937875914b2))) (q (ReplayFast.packedGroup 6 0x398e95e924100f52b565088a7715062b5453f44d99cc613646ef463f8e7e14dc31f4d699ad24a32949ca77150629fc53d86570802378ca048ddca51b4a3493e839d073e2882946ca1114ee2a0c53f920d15094a2e2be94c2a50f083c6b1527d879a376a92cc1a119fd35a692c8de319fe4c8434583f1273a0a0c8258dc11a8e2b0c0fe95851ad22f5292dc69513b9496667f92592095480e9018a49151a197455a5203a406106432d8a90a40719649015259a4b649641d98ab6a4b3195c92c525b87662af292ccf3915252fe66e08d472b0a07f46958bd49357086c4d54be397c62fcc2768bf8846739d4234846f0086103c2db8232827b1cc43bb813ca4af053c6c040879f5e11b42348563010d495624e9578a41b483495e512f80d641e47ba912ea4870d8c8a8523d846e2e2c1ca4ac7958e1e4291ad04b19fd2b1e56388e6a4473e5c66f521f8cba30b290ec3ef1dd948666e0938b1bb5483689b88e687cf0f9c6e052078d1637f2592c997164941ee2c0825b04b241ea8fdc3bf241932263598c88a2c31d0c3879160a3f31c3c09b51f197e255d28f4c3f119fd44be8978f909dff1ce477f51e58766455a3c5c49d0f153bfe34984151dfd3c3e1dc8f0ea0e7053c1e2874b20e53ec69228fb0a3b70de46e051d980c2033c7248c169ec30f441c741db9ec23a120a3c1db028e0c3a8e9c1310b0a345a8e5cacd262547066a68e00a0df4fe483787a4a37f1bcc2794e5da0a6397481b4e5f8682397c9eb5073a0e641aa4cbc4ab132d42b637990aca3774384537516ba62e01827aac6171b9d3a261eb8e5d29e53a068b58c6a9cef029c740448b8e2a122a69ec3d11a792e462da8e88963f175c5c84abf878a2afa57ac3d115e9270603f89c085e30bc458f49bf847e26fa66ac0fd19a936ce3a591f08d1f0a543474c7985b63d52126c24d1b652dfe1c58e76968b009c5a240ef81de2dfa321c52f18f1093e127864294f7019453d4e398d4a1a8435480610ba5356e3548e430ad2356c0cd8e38a37303f47ed4b7b872e56925bccb7b16f146be38795889f3312f47cc49bf80fe26fa74ace950f4d443e24c910ea33704ac8cd4675894a19d206cc1971d5a03628c9d07f108255723afd27d28f61d7a7ecc2db05ba3aba338c0c31fb1055634e867102a9463e173918e880f04c4203518f85d23aba7ecc69d074e43e47ec95f3107a143c2a593cca31b1c743d35189817e4fca740c4d11d011d362ca874d26e11d5e254869d0ead22b621d88aca05b0fec1fe902ca3071a440eb827c8c4b1cfc31287170e0a460a8c2d3dd26ad460e39f805327c145867579329008e14dc7c490dd0ed2068c26790e295ff45848e2410b95ae0fe4281870f0b0e14d439f91b50efa53ac08587690c7a3bac7aa8aff162e174a8bec54122c5400e03084cb1d69189629a87130c4a1da27b8c0610b2a400a571c14106963dc2456c499115920961e58ae31bb501562718054859f0b3c4128840a2f314d438b94e4a2970e9ca0e462d80d20d540b1449b8936452c90f43a3874618b2819d033083545a61a591639e320f5c2899014a2af1a743388bc4a2ab1d0c1b0876e9edb12b47b6514ba35e167a437c77d0a6a161c387850315ae40c43d483f905ce21ba8a3c26b1b193efe24780609e07195c781486f962e014c1b9873f1eaa1f0c29a84e30b323b243b48fbf1ec60dc40b9886ea28706e49734ecb8e860d84765447b893211ea8a0c1a319fd44d67859358a2271ddc783511188023772886c58d23953dee2ad8f7aa2133dcc69150ff80de059287cc3a707b13f667ec8154a1df3a0c23650eda1ea29ba873d3311079239619f88e48867104c2194e018b02380286ac4c121f14346298860f2aa1432e41f83dca15f56fc1ee50ad8736507a7c9c4bb1f253c163098f0489e749fc27950ab8bca3372853c695074e1ddcaf9509d8d2a423e1d395f28e37014c1b94681a7c6210a337c6810cdd19f638d867d200d42361348c04a117031420a84a323c9421e03584a517b942160ce8ceca10313ac3c486fd26fd41ee26090aca0230d2c8085077843e083c835507385a20cca835c74b078a490a82dc0372a4e02ba82ac1ad19e118861b0903f0c4107b61fe81ec8c430d843b586210c4a3b9c7b382ac9e1b3c349654e478026002c723829300e540fe0dd800b003a06d409a82fe867b404c19e503b8ab60642477c8ef0d8d30c619f8c3125090c1e13e830706fd40862e386b0a0371a0c8034ffd819e52aa7f8c0cf20a90bbe25182ee9fd7133c7fe4511887603148f2851122c51fee3fd86eb118a422a7ebc83f07a53df61b08f432671394672888029edf160c8da877d0e224ce462187a506da3a627a7c4b30d913c0e25986c69def0cfc83992849c0b195c7024eb18ad246ca63bc2a518ed372e03584a501d5305634e849f182923d60a088f49b57050c19f83a320ed324e1d191bc98630e648394c15a6864522604c69113112e6e2c68733068e185c2518fa5082a23544ce886725b12d0e25e897b20f2250a4a3c8f32579250e0358fea80b333b41e2814f0e96169c1b993df0ada01646044869873a05047a7480185de01bc3efc7e110b91f2e28791828c9f3c0c3c8450b9dee4dea032c7df1286067c4a3929715520194544877b0766142c5538eed18621f2a285c06515121f7c4a1819f128e) (q (ReplayFast.packedGroup 6 0x1a7c46c861e96e7113c07486b9004610ac2138de11bba1b547428de51a8e18e411f85df1bed2dbe2cd84df1bbe03a42278af5897227ea516c10919fd1136227844d1bc631746ee48a98db23782437c10f19fd20966a3823f1db11eae5ea8d471d8a07cc2f28cdd1ac51d3603589c4863f113c18f46c79b1a084c10682671ac62ecc26cc26b1889106e03589d6813f01fc071809e863f03a44e741e3862a4a22012c0251d9e3fdca6e418b87ae4c3441e418389122d2a073cc8119fd024e0c180930e9a1b1c67f819f01ce06346ed821f031250649ef86d70daa377c6f094fd08562f52073ccff033e31140c580d7043e078c1ec883f1e16039c1438f37104a02cc60f831f1e7221ba073c29700f22f543d58bd50186038c0738c1f1bbe095426386dd1d8a28b20f1c4d927ee078a0c5cc4519fe067c0c48ddb03160f24a0c81e307b220fc785841b050e02cc60f8f37104a21be0618a870136290a20dd41916e22dd457a85370e7e436c2988d6304d609e46c68de50d6a1a94007841a904b273c4ed929f138d1eae03789c489b329ec4e68a7709b212c420082871bbe377451486dd223a3a14762474d8e9a2a2c0498cff051a043c0818a471bbe307c114844f1f651d369588093051656f218fc0e501ce307c8968bd48127060c18f80930d8f067467f45a5a13e2a1226cc0b324fa28fa049cb7119fe067c04989d7151a209453f839b1bb6062c0c6829f188a030c54c806b096246f45ea8ddf14de56ec109820d0b4e035c3a68d0f04eb358c13c8de48127024c26c41e3939a030c53c418987360eac532409399fe067c14f8093031a06246ed821f03c60dcc9ef874b20ee014c24493331bc20d7c6ef86bf20d6378c10694092a1d078e10f829f073622a2049ccff033e0a7c14e8c450126053c06b8c1703c6376c10fc39b2569078e1cb81e307b220f4791821f20ba277210fc39707b220f479186c7043e4174549421f9bc62dc425b86571bbe169c2d2874d043e1eac3ba8781213a258471795e71575087e82e8abc83c729dc4e68a85096e01ac7548ddf17aa2a042d3821d044245d2049cc4519fe067c14f829d043e0f246ed827b04de09d46f28d8d1ac6024c72781e32755087e0cf8b6f16e622a41cd8ddb07b243d441e883f1082273c4e58f0b114a3dd425792bd067e43946ef89db1b8227642d3821d043e1cfc4378ce72a1e378287ac3970d8e378c87a8583271143d64c28657237a29ca363c6c704963f8a4c2d1bd14cd22a64e68a65220a01ac91b929317aa2a04740821d1d99209679b928c87cf1a5496b431f83062aac545831f19fe066c53e92050736420c5238ddb107a0a1479188a920ba0f14558431f95562a2c4ea84b709be377a18ec4af13f1060e5b78b7303060f9c4c2831f063a450441292c109a6445c2b885592b3a4cdca0c8bdf26ba1a9435090f521523fe419a8355267224747a18a24a1eb29dc5418a7902da3cfc3bc9502904b20949604d69a92a2a02412d419104a134c6ef8d69278e3fe41aa8293146935a653b849914f12096a0c8824863f0f9c18f498583060f9c5088a19130a35a279cc4c71bbd2bd657a91da9b17239c94f4cd7845228fa1f3c3e719fe362c79c8a208c4b2a4c24c8a9e87cf060c1f38625283225b4412ccd7104918960c183e703da2864545894b0762376c1e088a906de4684312806523ae4442454ca6d146207646b18d791ae222a46f28c451fc709cc6c643e783060f9c4c2941924b2335e06d8c45018b02fc06289d0930b506450a8a13104a134c24c8dde904b28544e180db13090f9e50c8aad1fc64abc536418387ce060c18f90f519ae20948f891612772377496092159426100450b51f190d238ae5108a1d23960e7c3bd83591c55335e87a91f11dda335c99b51f18b062b346f088692397286c30b8a1ca1eb28448828a8521ea4e1c540807122c2472a882c5831ea244147b7870f2397294c09b8c9b1921441653f91cb150143d61e5949b1bb51b1e1cb83d926ce19443638c8104ba31140728c1e875b09cc622418387ce48d490a8583030614dcae59105075a01c4770874323fe0d9403286eb1b821dc48f886130256056c52a8d0913910eb61d681410b06572c0b6877b21ea44dc8cc83b5125224ac4e587f5100655b40358fc7249629421d6c96312c229d4ab683ad14c64b3e19c9218a20b246448d8a212ada28343678a0f1dc20d94032812b23e1060e1f39215246a160c967910503054b6e55986931535441667f83b52095060e0a08a93156e05b41d8910503062a7c64c89dca5af2adc34b8a9ea5a7100454952cf943a288450d83b30d2a37943598c991d52270a79bc5830f123cdc20c5215a46a28645558ab1242a4172961cd2b1ac548d61f381c9072e48d2960c3cd1bb64ae61ce92b587662a12645c9cd018229e218ecc8b06394ac65238a8b13aa02cc93ec09b183d481632d82291f67378c95f8d8c9ad328841cf927c91172a6c0b6888a95db2a043798a7a95ab4fbc95e463f94ee3d744e743e799fe4ac456a8d691432068450d89191426287c48d89c30cae12dc6f18ddf264218fc2d385a5143a3ecc9028aed1ece283c3e3834707cd3ece2f68fb31bce1bcc50b52b195aa362c67f52af875a4ab61a39218a51b1a2c9018de2a4831bcc9b64ad5a4822b5450d8a13128e287a920c86915a9) (ReplayFast.packedGroup 6 0x7d46958d630bf6016c6c6823b0c76175c1358c4500a203cc2448ddf0d7e198445988b5102a203c4578a01037e187c000803103ba324419d957f1b8100de2eb8447168a204c3ed84290cc2377435f84611bbd00d601386d50c0226a405281ef004e00dc6b181c50daa351c0f98bd5006a3634133826b188a03dc14d4035806e358c0528d4703e62f540498027038a307c0168de3047e2fe40f786010daa111c0478c45009a01fc31780a30bd21f8c01a8ddc811f2d2c21e8e4f01ee01440c1808f053e035423783f12299029601386010daa02944d48d46814b024c01380371ac6071460f86010daa378c223823f005a55f440887e503c602940518d8d00fe2d2c6228489135a377c23680e9130e2f5201ac035020d071602d8d8d09b2016c6c680e799fe32041348dda80b719244244037804e180436a809316e22dd4695820f17aa35e40f4805b0c5e16dc2f58d4d0d621d2c21e8c7d21a21314a928bf90e99009e6f28027006e358c13c8c45187a566a01bc0e71bc2009c01b88d904ae049e1038e792a1d00de01380931a8e00dc0738de1038a311461e8126838b09d40738de11a8e00dc0138093038a049e6c68239024e307a0e2c8b1004d06c66f0811381262f54215950f08be377a073c02701ce566c01380e71ac6379461e844c81cf37947598c4511623f8a01bcd47004e024c22380e71bc217640898d8d006e358c0fa8127183e06be0f192a3181d049e2318465084a377a01bc027024e2f546f28037041a288c0ff8dc104e631141388af51ae1049e0498447168a20443f281e30852049a089cd4701ce00dc0138de5187a31140898c3e824f37742328c1e8227351c6f085d90126111c1288e87183e003c003801700fa00b405187e3101e3864a1b81ef03fe0ae40f28dc1062a04cca8840e781ce3634acd831b1bc9039e0138de5187a31140738d87187d041e426880f035e0fd42f184030fa207142758113024e0ae48128c9081cf009c6a38037187a31146f28bd501ce07cc4588d6281cf288c13c9286806f009c6f28093088e08dc12e824b0cf6307c6c681e30fc6203c139959b04e231146ed8eb31bc217645a28c0f17aa07bc0ff80f71d463702013cde51bc6009c07380371b1a08f460f8e652b3500de11b803719c611cc2db8d631d56113201bcde31a8e08fc01b8c1e81cf009c11b8de51bc6039c0838d8d047a307c1318de12a1e39e41039598820f11cc08340e79bc6009c6a3823b1b1a08fc11b87bc804f37946f18093088e009c6f08b1f116a213407381b117aa09246b1959b0426300412285f50bee288c6f38ddd03f2233c6e082eb1921092601d821308e6363413980f48363039c6f28093088e2c7c45b87e5085237740d88d6304f2566c6228245267506c60498447040e11cc73c8d8d04aa307c04080230145039e6f28093088e2c7c45b87e5116a203c6a38b4517aa039c6c68273188a078c60f81b12b31078e0168e9e8363083432640e78126111c58f88b5101e351c5a28bd5116e1f9435d863901ce358c0fa957d04f2307c622824901dd039e6a38b4517aa024c223820d1d8e35844248c1f005a306ca1b80a303fe01fc6e08c45062a55fca8840279bc6379401385eb042a039c5ea8c011b1a3574acc40e79bca024c22383ad042a17ac31c8473048a358c0e88f8d144639e40d885fd008a07dc6ee8c911b820fd42ee82ed05a6379c6d888cf0dc21542013cde51bc6009c5ea8d871ac6113411080f700f100de08080371ca9009e6a38de504f6307c07380271ac5039e13c8277188a039c6ed40279a8e009c2ef8093088e3acc1078607188a375c04f807f01c61f8c667869f101e377cabe86dd03fa18bc6e085e703c509ee6f2827b075b3634acd831b9d660eb213dc24904f6041e6b18279020d09ee1248eb3041e31145118dd703fa370418d827b1bb510962128ddc889b09e4622442781de3112190cdc102b63242083d33b1889024e2138ddf020e11d41908c1f012631742268ddd097210944548a8c864309741904475820e024c2138ddf0bf211d46f045f997aa109c26bc42b1bbd11d636c85e519ba48cc4128d631b1a09b46f28ebd050a3a62213c1070db6024c2cd886f09bd0fde0138d33168903d662280f519fd041e2138a2d020e378c60f83f71bbe113c04984bb139d109e5ea8de3020e307c1fb8ddf089e024c5b984b915190fde213810d07ee351c109807887ef024c2138107183e378c2cd89fb1bc2043424b84d70d721b5c6f283f703de01e21fbc5f90c7208fc0d785d700be55f460d9507101a204c6ee87db10764bd401e90fb114e187c44d8de720f21bb421783f70b65109e0838c1f17aa378c049847510de2dba083c6c7020e04042138dde8d8f024c059824913661b1c82d49b3816609246c6859b17aa109c6ef89b3188a09bc67f904b035926ce9768ddd1366137a57ac31b1bb527ee36e84d6904b12ec41249b9937227ea4d9c6dd08523782213c4271bba2f548ca85e908563782213c42717a900ae040863b192219840158e7c91b317c412b8ce2912709147374825895a2bd234fc0a51cf61af226bc10d09bd11d635c8bd50126166c5b98ddf0dba1b5c6f08de50d3e11d426b828d052610a46ee8e8510491a7e31c8de10bf2175c5ea8093085237747428d471d8a08fc4d98c1b101a204c2ba88931076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a6c0b6864d23e9193e3bb857b0cb2193a278c57d09e22e5443b854b11da1e42408c77909c215ec10688110ca2515c47348118ef213842bd86f3041a4e5490888f08a1305b428447e58b1e4782374c6e915711f8e7de846c8fa3185c09e47c1843e367a3decac11f291ebe30b867485df186c42b82ee8f57059c77a475f941a0cec5074703956e4e1c50d46ed86a6298a374ca5f22262aea370cabd0d8f4e1c50f46b595760ed450e469fa4820832332c77b23c9193606085132085020e0418ae71639020e1da80828c93483453b463194be2ae409590808c3f1f747d242a9a1de2ffa0b7c58d284d020e1d78adc800705bc2bd84e1150a1ddc2c7892d126229946c487390286415c7e588f911f60aa41538fc71e1622147ba8f7911060e14a618163061e17fc31d80830caa000a0b7c17102de15ec2708a850b1e24b44988a651b121ce40a1905711f223ec7858f751ef2220ca618f3d02c60c3c2ff86550ca61bbc0014607942229dc542897f0cae4a2c3bb8a790b4a495447345fda10620fc4208f0b114a3f4c50b91cb0ebd17661ac93c72bc217622fdc081199d17e69e389c30bef0d64169c3dd108241e47ba82d28beb27647ae8a1c8bdb1ccc852420984123f542f5d51f14e1082641f8f0b10824af45478a671fa6082454445e7928e284a2f1c39b1c09176695e8a128baf41cc0a783c503ae420c102c841102e20fc78584d7257a2a3c4e78fd3040a2a245158e5b1d5e0d7c16e8fe88aa34f1c50d83590aa229bc39983991dee3a2409184f28aa30d643a5814f078a135c27995e127fd13ce37586f31d5e2a8a26bc2e705b60cb2239c47309ae429c51084d99cc62a4a26bc47309ae2a4c24ec97f153e127432b92d711de4af226bd0a708e72adc239848d9e9a286a239cab70eee2a341e8847288eb5384537447392fe2a6455b821f22ad1196527868b016656aa22bc3d11b12115a231d2bd1e16118a22bc3d929c220fc22b8a6688b323cc22c4463907e547a22fc6571e16461422f4025952624e449a8a13004a2952230c697180d117e4308f0b21691176a178fb6804b0ea401244598cae4a2a22bc6571e164a2a012c0250a862b8a226d09d156505ae398816a88570d64214cfdd1525109e8838a9c88070d641f843f5833a0d647f98ff914410fc67ee8ab6875b2adc3388a9884f70d641ee88411fba3dd44528a6304f62aa218dcfdd13b90bb67fc8e2a85a70d64169427b8dee09ea175ca1f1b0a276a169c61700d612f4a7d427b8256473213bc7330286389213aca830eee08344738941142109c620a826f8766367a134d29f10ca115a131c57910b1095e20a858f0e72459478f42559616285a128d223253d092e2be8a8884931bcc2bd84f2848b0d6455e8a1f02824d6a109c32f05b20892106c57b27a10826299857f20fd081e4ee89db1616274a101cabb0d3a2a6a0ffc57b0de63fea0fdc257053507e64dc8a0683a73b8c3b5411d823a0aba01dc03b03a507ce0a4914e83c70fec1fe8fbe83c312343e08417245d00ae015861083bb1c0c74a41c58cca43320dfc5ed2a6506c62448cba8357001467a418f80d62eba0c1c55b2bfd049e9268db4822715643d741078ab245da07ac55b239103ce2f5884e81df353442740e980d227f2073c64b0f85035632587c6814b138c4db40a3946e0764539409f94ee29ec9e48a78812706d47b991091e860b4c374400f801e001c03b408f9d0a26b4741407f8b32576a03ece6d1435016e86a851b262d01363c28f6715be07841e340378a361474308922e806b030423d40318af201ac42c402b8a361da2013c18d0355008e2f386308003009c00086d1004600ac6f088d9022500ae30089a88047009c0008d47004607bc0158bd51a56358c0fa8e991bc100ae368805f0f55008e6a38001004e024c223802317aa00ac6c68031183e00b411c81e30fc6203c70c85d91bc2088474c40319a56358c26c825d01dd00ae95f80008047017c0118d630056363413580e7188900ae000802701262dc45ba81b904963a1c73a801b012206c42f2860113c21b32011c05f0002009c36890ab036100060138093088e378c01a8de10bae000460f8037004607bc0268bd51a56358c0fc8dc10062377c23686bf0bee39e460093b7046e00ac6c64031804e01345ea8d2b1ac600dc01181ef0061013601181ef006e009c01a8de103f6080c6b18dc119ee11cc1048c451b1a09bc6ed4023806e024c0138de3006a3784000802317aa34ac109803b1ac6013423685f71802363413580f4809b34ac6b182130063043436b8031188a451c122829a806304342448972804700d46f084d70046358c0138037006231141358d8d048a35ca018c0270dae024c01a8de1006e2dc45ba91b92b52224c6c6842904d237746ed845908ba063c3df856e8047024c0138de3006a37840008c1f004600dc2eb8447040e00c467b8d7908e608dc6228d8d01c6027c31d84290fce377421587db1d1a3a0c6ef86611d96185c43789e4806f00d46f080271a8e00dc76281f5258500de04980271bc600d46f08001183e00b411f84472afa20443f281e30146363403e86b4800300046a3825500b6363401b8bd51a56358c1358426806f00046a38255008200c46b1805b1b1a09ac0428c448063017c093400180b6363431d8447047600dc5ea8d2b1ac6) (ReplayFast.packedGroup 6 0x230c46e94a127da282c8278a0e82af1054252858d02820304736867522721d4c905405f808603442c0888500be275c4e88a0313ba185c20a84a30e621a4c4bd877722da4644452907911fe15147d281591101017e0ab805f0e06185c5a186751441055e0cf85af1f12125c032857b02ae2a643e88a9e82af1bcc2bd806b0b1a10540ab911b2541055e379857b09c22adc398824903fe055c76740ed87de3e22068c04300fb0fbc938405f942a236c54f40438b02164c02f804300fa016c260843d262e16bc86e8d150a2e146c28e8e57031a06147dc879b238101f6021805f00fa29e44e68a8114fe17e4252894300d62d0c42e8a850fae428c8908a6480fb03440d18f890086017c2c0807d13ae270c4ec89d113a605041ac861702de34643988acd13b901f64c98497034601f45598a9b143a01ac2408cfb18122aea03ec35901da51f41cb95e700fa2a62076c403089a3c541ab40d181da437424b85330086160406889d713b2274430b8359082a469c9f440d181da437424b804300be034454d816b214629c419f8c5e82d7010c1198aba81a3437424b85330b020d6406890a3282a057654c8c5f14dd03b60ae804301da275c4ec89d113a6185c1ac858d082a13844ce89cb00b205ac4ee40ed808603b402f42eb874229c2132c38d053905762c0804300be03b44eb89d913a2185c1ac84a31c0e2b3418d40ed80d603b41198abb21460572119c77b112503b61ac80d121460624af383d315322a8c537883d0b1a1054270887e81a30d641f880d1097a2d0c22640d186b22a6454f87312be1010e02f8581113e19dc26692710a363454076925d286a395c02180d104b202b2076c05f099a227c299858104ca19dc4e68a8114f201ac25280ed06a6294c1c6823319ae030c23441698e6222f2076c9cd00d619dc0768169026e294c64d844082d30e3451f823302d103b6035867701d9099602f84cd113e14cc33b87890b020bac4ec8a9b00d61294132834b14be0e3420c8233018608a4234cbc129fa30e2132c9d900d6017c44f8533154a1334132838d026e297c095844199060b545d142eb80be49c42668d15113e14cc28e835905d6240c18d89d30bc2428ca37813706ea53fc4e489cb025631da175c35900be49c42668d15113e147417590a31f7206240c6806b088224f453485e1028644847d88a568883017c26684a504ca0e341ba80c318810bae1ac8fdd00d6227c29984cd153e1294132838d026e51d45d18c830553087403c426580d6227c29984cd0cee1e242c0838f083208cc0b480ed95b211a404b83ff01da2f443f541698ad211046648bcf20460aa202fc58100be05a41759419098210f486e8a7b072609941ff8a83139a2a0453f8aed0af6204a2fcc9cd150229e453f87af14210bae1758169139a2a0453c899714fd17d64e68a8114fe48dc53242eb82d213344e68a7900d612940618bdd29fa31320b4c16920f60e4a0b4c05f0d020e440b489d900d617d4437815c82d30e44340805f278e0bac4eb816913a10bae17585f906b201ac2ff84bd07ba57c430b87cb108117fe2c08849154643742998059232629ba175cab50bfe0bac437d3df01ae32ec83945f98bf2286a2ffc9db00d617fa340c4cd21ba0e4c33d868113b22a6c03584a5018603ac3f487eb10ce41e4aec903d0d22184c36f468181a60d6434089d32bc23f4a340c7ef152a01ac252839b01861a023f7c57b21591e1e035884884e34f7c06b9073050e33da069c9db153a01ac1ac84a50736023606187ee80bf16042c9805f00b6130498b85af0a2e146c0d18e5701a60234772864510de22fc3c3405f80be21bc1388b3313ea2c9459b427190de017c4578779116627c45978b21097a09c2459c9cd14f22d0c53f48b18b4a29fa457c9f3166a2cc45a18b2290df017c2668a8321ba205e40b8a8080bf16042c9886f00be016c26093170b5e145c28d81a31cae034c04688bf1dca19143c3405f90de221402f8497089a1ddc44988a986b24d8c1f84893a5b6423a226cabb13ba2a7c55b894306b2403c42e405f90de221486e889300be113455d8849155111363bb8cd10899221655a8ab9157a276c5a18a9c90df1334938889f21ba068c28b851b10de395c069808d1dca0e4c9da867b1c0121be43784cd110a224e4498cd113b2229e3388a9a912727748438a9e910b276c8438a9c90df01e4143839290cb551c538486195723fcc55e424b8af6092a3ecc41502af055c3ec44f18cae04ac2784859a4463f4a340c68107b1215e1a58f4083971cc48cd86f7039521261ac8fd311ae23c4289921290770e7c02f8f4106aa0a1c51a4817950a1ddc53d820d11ce3c8c10f91028d3f1de430b869e8bfb0d643a786b90bf9195629991928bff0d642ff8a728c0f14cc2bf91928bff0f7480991208bd725fc54d841509461ae496d838d14961dec92888f911fa3f1c43684790a9a262a0aeca7102ba17aa188ca7507b20cfcadf42ff9b1229d41ec815d867e050c83a404f942225ac3034003950a299482b88fb1ef23dd447c8f0b1f8e1ce40a18d890eee163c496893109c215ec001888329863b3c0ae901f066a195432986eb0dde048c09481251452071c17f82a306220e0c2ff804f12ed205685389dc9027185c25e90d886af28841ab8a1484cb11a4132846a8c9b276450e86b525b6)) (q (ReplayFast.packedGroup 6 0x29e2021c033000629da019c22500662aec3bd839f000609ec1c6804314bd09ee55d877b073e03840598a4b2bd657cc5fd8c210d223204101827b053908960198abb00062a3c1c98ab908b22acc55d822521ba131c453422595761dec432839f151e164c552883b00d612c42008f41176e2f5c5a38bdd17b60cd41aa85a7098e10447c58a35064a089213dc4c70926146c8a9408da6523abc1ff8123011a51a2019c35900060b3c019838f01c209ec0358e810bee2f4c1f8828706f50c4627185830b26208c75787a5001219b458042ff9fba298a019c00306b210a43c4838d0832026c07080b307ba306442082e905ce0b446178bed182600cc03584b117a10b3e001835908520e4c43082cf21ba14cc2bf849705fe0fc466884ff050e28e217fc45f21950b3e4308cd10fde2aa213fcd3517ed072e5488a8f15262c2c54440dd8b22051439980dd2359016e20a8591028a1ccc90591388007000c7f58537099e43740e5805b154a09fc7f585371f9206740d08a5f150220c450e427f9f9206841c68cf91fd614dc28f851d1f9206740d0895b1502256450e807b073a05044018e6b1f8e20f41678abb0efa433413f867d15660f4c19f8a711f8a47cc3b28a9a859f3f240ce8feb0a6e28740b681a115021dec4c5405b859e072c0018feb0a6e147c28e8fc9033a068426790dd071e1a0c055846d02262b6480d843f0be61c9c2e0831105fe29ec270805a85ff3fcc17f43118fa6433413f86b085ff2aa4510883114c50b3e00181cb1f9206847f5851f0a3a146c0ce84cf21ba0b3c53d8933125e2844270816d00b61df48668fb904fe19f453f82ff14f2395c8f98fc51b990bfe3be908a80b73f240ce81a1142205042c892b9150a36f4398877b100a202c4418901082a1eec02d8a78859f0d649e382ce84ff09fca0242cf9fd614dc28e851b1f920674267858112323f7451085e11436472c5668e07094603e472b8a1484ab284412a8a208397000c7f585371f9206740d081cb04af2a044348a1c80b71a4402d41cb80063f240ce84cf21ba072c53d93c7142d072e0018fc903420e4c05584cf039606742c082571022284212bc1cb00063f240d083930156133c02685811022000c7e4819d0bfa286a119c35905d9072e0018feb0a6e2ae40018fc9034206748ee8a1e809b0a341c94037809a00da0aec73f0a6e310c174877080b339b47a38674808701ac42b40038b02010c29b85ad07de010c00189cd0a6e4c5c931805881a3463c766405994fe057453c40038b02010c29b85a90b5a068c0018059262e125c93180d113a2275c4e5833f02860e6440089c503961df47b7810b071e27244e9901b29ae0a9409586eb059d072e39f839113b6459c1b689d3206215ec375941e81a3010c00185810a6e16a42d681a300b2125c98b926301a105961d08a6881a303441d08a6902bb1a5c23f40d194de0cfc0ae408da04e0592001c0430006273429b931714f216042d4849700bf1054542877b0f81000e00180430a6e4c5c046805f1b1203444e489cb0d9e277202fc0430006017c04685810a6e16b40d185a9092e4c5c2c98743029e0e3c0e58a9f14c62774035834b046621043f583d31b960e5c05c81990ace15b48f7901b023e0cca119d0791eea44c4a3a8164839706144e889c9069649441cf8f16830b19c452b80d9869601ac1cf877b1e8102369318ab724c629741a5841b0a6e4c5c54c89d70b0216a424b839f0119017e1c880038006010c03885810a6e16a424b931724c6362402f80d901a227744e5877b039503666c48a850b4a29e4532858f082a1dec0a187390f7623ec47e888310da4b62068c0d1237a29d2068cc9307b2439c534405f94fe2adc20d8dab14dd000e0218537262e498c02f80031d96034406c88151399036602192630b0214dc98b805f00063b2c06894bb024616a424b8233150a01ac6c4831081a329fc23a8ab68007010c9318537262e017c00189cd13ba429c4eb40038086498c29b931700be000c5518a7b214e2aa2001c04324c614dc98b85810b5a068c02f85a9092e000c06c818504660342124c3a114e908ce3bb81cb214e29920e5d5471dfe29e20c2c53702d70d840a787710eda0b74a69832e81b3010c29b931724c60eb453f40038086498c29b931700be1d0c03e839300060346542806b05fd000e853806b000501f62708a7f15322adc12b8a6e80bf2a0c4ed8a9d0ce22af2021c05f0086160426083ef0b5d017e021805f13b22a6c035858d094a105403e9297143a0504060899b2272048c83c842f07fe46c403284e111061cb487987e91b9501f602f89d9153612940358043157601f496d80d107122dfc1f790671f1233ec28e851f00ca04dc50e812b030a10740b5833914e20efc74580d8830b2acc03c8633146a186c5d2416b883a3222068cab315762ae43bb80d100ca3e240cf864c81a32aec55c8ab30dd20e1c3278a4a80bf010c2c080d100be2dfc1f785af1f12125c0328c8f02560d4c0b589d115322a7c03586170e62187a0b5c16b13ae05644ee416b82561bdc1a9806b02d6185ca3087dd0a261d6a0b5c169156d05661a986930395017e068804300be4a5c0ac89d713a2270c0a092970eca270a0acd29702b22a7454c8a15246e29a49d18053070e2e3c5214159a52e12940ab8a1f1436472c4a190790c6a) (q (ReplayFast.packedGroup 6 0x7fc76740e98e863e2429b959d00f2339c1228bb71a1603a44f1806922262722122ca25146e444c5174115822a0e420e0ca5114e6444c53541b3867e0d2c528416b80d21d3208ac0330a6e000c15c816b03463e241c9877b046e551c122874306c21db43b88cf105ea0b7417983551f16318c6708cb71a1604540e0880d0ffe48540d98735218909161d39400846710543f2416b80661dec1c9954702d608cc0e589ca82d700cc29b800302d629cc22b8a6e82d71d0c0b54233aa8e00cc0e58d8900d63d04101c355050e289a0e5c6b90a6e000c2c987431c82053c765959d06c2339c03c876d0ee24f949a687071e860b7417986690c6e0cbc6a990d115d22d9c5b68b83169a2df45a381fd2a0d05663bd91628087010c2c180330a6e000c53b89cf00d6056452a81cb15ae1c3c74092d11d0a2f845e382c31771072e1a58a89026e04ac5d482a9191905665498a7700e23624533877b067e3d0209eca9322262952021c003008604f4019800314ee273c5498777073e01acaa38f4114ce0d54ace8a2a827b29dc54990a7151903b624c910d10be1152019c003006603b409e815883171054750415993b22aec52f815921ba3e2426984c9033a4b6c50e818b2b922a020c5c34b0752062a0acca5f151e2a9409b812b0802325c8eb84110812102c6508c6d0b72002416182b518fd055620086fd24fe13ba09ec13d0066000c0aa83ef16fe3e2403286f70b06072c7e88c9902b22a4ca068ab682b31cc49c18a8d02b22a1a0e5c9cf278227720aac13d01da00cc00181552b92273c4ee89c92bd2276c2be87311d9e0cac8cf415582aa04f407680030e4a072c1018abc8397019439882330489055609e80ed0066000c0cf8f8900ca1c940aa897f03962a4c55e86251632513c70684d3156d072e01980ed027a067c7c4806502aa000c398897f033e3e2403282450496072a122c27b152105564ee89c92226276a09ec0ed0066000c0aa813d048a437466284c904a22a1437682ec84a333140018731115229dc5088a7f14f205045d8424f94ee294c53d9047142109161228a9314c64d9455442458e62091453b8a53270629ea122c73106b2091447a8a0d2502285a122cf151425080e58c82ce82ab03b40198003027a0e440ce8f8920e205545498a6315524ef455b415592fe05541ce8a7682ab1cc4215955914ba4e0c551413d939a27241a6831a81db00cc00180ed027a0e1c02f89d9151e292cae4857d0cba2a942008155143a1ad40b68839149505564bf8a9b093210541018ea0827b03b412b80ed00062a3c55d803313b22a040ce897f1536126409e8459134a2aca09ec9d915022ae483885eb156503b6019800301da04f41c483870dc20554ae483d114f608cc5498251149d08ce1e88a7b0de6092c76788e711e23c8c43d84ef279e48520aac9cf138627744e3850b253d04f609e80ed0006055486e8f8903461324269823314ee22c453f86c114f1055609e878901da09549e38a8504ea29ea09ec0ed027a05541228d69142109161fa8fd129c638aa103d3c7142505561228a82827b03b401989c3278e2732076c03301da3e240ce819f06ad03b600180ed049605541e8838714f6067c0198003027a25fc0e5c6f303963cf40ffcf972821072e37984e115262a1c2c78731237e07fc3ec8ece827b000c4e789dd0166271c09e81ff0cba184c19a875517f63474127812c82ab03b43c480330006072c103881702aa2164554415592fe1cc458581551529081e10389cc8397072c53b40ed8066000c0768389157a276c548873112fe1dec4b48a9c81db00cc0768333071a10642c1800306ae06744bf90710b5e125c1d68aa9156e2a7c2bc92d30cb6519a1d6c97f1fe60e7653c885514fd0d5e4e6835906350cce4308a8281db000c5498ff314ed010e0018a90806700cc076804282a7318c3808d2080870ccc3c480430066019455d815314be04dc39286fd025645fc4398e6b18c2067c8cc8a1c82a700cc0018043070e038452595eb01662a3c0a98064866700cc021832580062a3c02f80e115720e2c5bf80b31496019409b95eb025601ac2008b85223a2fa202fc3891571010e01980e10006017c021878907120e2c09b80b30832019404d822597160d4c09583eb17cd010e0198065044a017c0218725157a1bcc167c13728ea3282021c03301c2000c1c38abd0166293c379804284c7281403584b104c62e1c2638a9c844b00cc032938700be15e43988033044a09ec37991bf2552067c0958a0c84f74e0c53042258af2000c1c382250eee1bcc911878e8087000c04d8042844b038405984190136054a0b4c68b240630b202fc003151200cc070805f07122dfc09b86f715260d4c095858f0e6201ac21181432a56299a02fc00315264e1c0018a9300062a2401980e11522284c88986f3033e2954690838727420bcc05b80b3148208bc56940438cba30bc61693a1016d00ce0198a8100be00cc0018043071a294c5428a7706a61cc49c18a7b2be229fc9fb816914f1010e00180e1016600cc51f838f00be010c04d822528fe1c748c78131265230bc60c90e31855089600180e1016628fc04d8a7b02a701ac2008b89223a309a02fc033150a1cc4021803315061de440b90dd0afe125c02f806b14fe15f430b92bd02a623c4760885b2265017e24b84c700be) (ReplayFast.packedGroup 6 0x1f401a80c101d206440e0814100d646049068a5c8383286c2788a0c8323030401a80250066036409ecf8900ca3bb4001836b070e032c0c840e9818200d4019802501b239642b88f8900ca3bb403e8003143e01ac0a0804b070e298498a812b20160afc86f40c1806a009401980d91f12019477680031522012c1c3813c806b009401980d91f12019427090f7092e03842c7807d0a6e000c5fa80c10382050401a820300d610048c08a5706d60e1c06580b31486026c5f94035800600cc29b802500fa163c06c90f7092e3e2403284e117ea030477680e1006a03a412841c1800600cc29b802500fa163c06c90f7092e3e2403284e117ea03040e98a148183284c543814101820702101c57d0eee14220e0c059082a1cb489d4035806600940018a9101c20e1c01a80b30832019404d826281b30fbc012407d80fa00940cf80331f12019406c81c1040625fcaf78a9f156e4b5c60342038066009403e81c1033e39642ad8f3114ea3e2403282030e56298a101c033004a01f406c81c10a6e27741018ab70cae56cc0cf8003070e1192101c19f1f1201946118a9f03a701ac061847a838314dcad98abc81b301f40018a9280fb03640e0802500fa00cc29b95b3033e39642ad897f1e623e24032877b040629ccaf68a9c83830094019819f1f12019429b95b300fa03640e089c902aa276a0e0c033004a067c7c4807d0466036472c855b1e62019429b95b304ca1ddc0e98d9d038109965398ccb14c108ce03e858f004a067c0198e590ab63cc47c4806509c214dcad98c23046627244ed89d1139645fc20a8739028643aa119c02500fa00cc0cf8f890a6e308c06c8e590ab63cc403295b300060944119812b22fe21e443e86350fae10040359469232e29a2119c58f09c2294452b8401046509462c784e1140a29cc54e8233828601ac39c8514840713840e091130466295a0e9cab51e0e297206cc07d004a067c0198e590ab63cc42b88f8900ca14dcad980031522299c52a86fd1e1d01f60128033033e3e2403285372b66000c1b5838700fa032c06c81918d16480c8f540d9806600940cf836b0a6e39642ad95b507c21bea065d1d71f161daa03ec0330a6e0094ad9877b070e067c72c855b1e6215c40018a670e72032c0a1807c81972a449018ac680fb067c7c480650b1e13846118a87082a477c89340358e2e14dc001857f231e4324793876a804b00cc01a8025009f3f047764025806a009455e804f156e000c5498a85093a398c510404f806614dc01a8003004a2a4c55e857d150a57bc6628a2115520504a7a8a63052628e41aa804f14ea01bc19e8162809f1d0c1b0876d25a61bac03780cb09dd00960128033006a2a0c03e8a7f009e000c324407d800629dcaf784d3198a284453d814100fa29941498a29068601bc769924502c501f629b959d145201f4529834f1c4501f63a1892f12660d84691876d0ee21bac3098401282201bc654887914f218d421986a280971a2c9018d1c804b00d4012800300fa11cc025402580fa00cc29b8003004a0e4406c877b0726551c50782031ff1036629b90450ae233143a183612b3a1db437580d91d9e239c478887b226e0616a088a1681b30364553404b956a012c50f40d9943e28dca08814106aa01bc065c7e110f900965488a130eee0ea4012954714ce1d0c765836104961db437593611d9d01f60198537006a164c4bf819d2bde3e242d685550ab6036403e8743029e0e440c8853106c2032c819407d92fe01f454e8ab5074629ca03ec97f08b201f4551416b953a2ad450286930315036601a80332bde000c2398a90808701bc128403580862a14019803502d629d419f8143030a0364824416b93ba14dc82c8a630696036403590ae81b3048c2819474808705ac06c8a7f139a00cc01a80430a6e074c52986cf14ca1d0c0ff806b04ca0d9c14f426597e21dc47828a7a83ff048c2818c9a83a700cc021803502d603644e68eed034629fc4978933266e125c2c187890006164c038838d14ca362405984190e72026c32d91cf169a308461686cb0542061c58986410c260db40e940d982d60364aab89d681b300cc01a816b0b061e2429b8003030a0e3c0ff80d925362b5c387850317e2011c0918b17066a438c3b487410e861cf46c48e2723a2458a06cc0d914b107fe0ac955714b9072e1a5812b22c5061601a816b04c905661a5812b073e05620b5c033006a4cdc263816b153e2a144ee80430006061453181cb03fd0616035834b2af62aa4387808c82d700cc01a9337098e010c0b5866514f105ae01980350a6e05ac1cf877b2a8e272c82c959d13922714037885682d700cc01a9337098e010c0c2878900060e34ac880b3083201e40b5809b1711095e3a183c882ab15f40aa42558afa55bc22942518fbe51a2124c07b048b05b472841ff80d6092455492d30a6e1d0c1b0959d19ce28e403c83551799072e29b918f0e2e4f94a3841158136487a01ac391022a2a144ee8abd008600cc00181cb0346288401a84d9156d00d67c48aa917ea01ac01a8a9e839704545428abd0086072c4a38ab68397045454289dd006609240e58392822b0e4408a804300662a0c0ff8a65048a367453f424583fe29940a1857d139a415c47c88fb1e163dd479e901f1f6e1bac9238a2883ff15f429b87431d960d8453d876d0dd6)))) (q (q (ReplayFast.packedGroup 6 0x29cc55a839906821ccc1ea92d5108100d60188f89006600940019419006a285c50f8a1d142a48542bc86f30876126466f910f19524f2443988790c261a44433863510c622b4a34845301c619444e184d30dbd00d6012929707260a34012929719da50647c48033006a2a045418a6514f62bb453c81430e66268201ac025252e0e4c67694191f1200d4019808d13b229c45528de9153500d6012941901a62ae2018c033004a00c40d0819d1236246401a85831ede030450d8acd239612bc0878e0681831df42c190450a3a4334a0286a50d423f1483740358062067448c891b034228440128003143e00d429b815d01d2030201ac031033a287c0d08a110006287401a85d9143500d601881a1033a287c0198cc5142e1bcc7e988f110f60612018c025000600d42c1877d071a00c40ae91b50e223af43d24031806a0e240d1838d071200cc0128003214600c454089cd14ca0d1c0a180d914fe04f496e8a7a8063000c012803307121e241c6841900620a7209ec77d0b06164c2718533256634d48d486891122061c3204031a1461df4a0c8189016e00c44ec89d3139627441ac873309c2050c2c6841507a6211c44340b78a661c7413f4031813646f4535803114d100d60128035016e04f4508891b1232077a09ec02501a2057429b803300064a5c5418933125e03a44c180ed94fe195c4e68a7b1f1601ac2008bd9044201e205bc025006a05743098537006602dc50f891b1232270c0748a1b096e1d2205bc02502ba00cc03e80b701da04f44e5846313ad04f6309873f02aa15643e28397237a04f20abc14318a904f653784b70279055630985370b52125c09e85370b52125c0a1833f0c2605547d388411eea106c0b141558cae50cc1ee413d8e9229ba076c0b7004a057429b941900c203a448183a1125102de29b80251c8241cc0db80ec80fb00944ed895d12be03b41d08a72806b00cc0128003006a02dc03e8a1113860e1c0598a0b013605a4a0c8269142901f60198025252e0e4c03e929714ca050c5408347139a17d406cd297283229e47db87f510ce25e203ec025252e2734019874b029e41cc1e293df01ae01f46e2832d197629fc99982dd091212dc5768e0c816f00d41e88393016e068a060c5e7143502de04689d905d61de4019857d00fa178c559408d804a000c04685590afe0dcc104802506e60f4401983590aa206241eb883d107e21044148f0b114a02dc39985ed24a60a1c0ec8a2e816f3f4c535408d804a000c04680b713ae08243a585d6816f0d6403e89cb0e66235c32a89d2811b0d64019802501821544a0c807d016e14cc8c9918f0066000c534806b011a2f4c17a8c6a81830094001820907ba1d2c0a79073078a075c10240b786b201f405b81431f6e404caae40b78f0e29aa03ec271004900d650f8ab9004a00d401292971506276c2fb8ab4806b4a5c541941901a500ce0198025000624dc49d80350a6e39640ae90f728da156430980e9092e0e5c8d98a8d0d2202dc0018025006600d40ae8613126e24ec29b80e9151a01f4509946d072e3bb45488e590ae20e1cae18a410dd605b44cc40b794ee4da41ec407d9cb215648d9869128da0e5c7768a9121ee125c7c48a89252e29dc36488c111963c2c423942523560f5201ac003151e00d41c48a77040e000c01a838914ee2a3c012803306b23e245448ced14ce1ccc0a1807d139e41c44bf8a8d02de2a1a03ec0030712036453b4035800600cc547807d1522009401a8a13278e29dc7c48a890de60e1c7c480031a424e8405b8d1d052a480a03ec00300662a44012803514264f1c53b838700fa273a01acf8915124a5c6768a77289a299a019c025000600d454780331ede2a42019c0330006009401a8a8f01a22a240ce8a13034229dc03d8ff910060cd47859035267100d60018033033a06841038a76806700940018033252e0e1c1c483ed07c624dc49d89cf14261e545478157150e506401a40338066009400189371276273c53b8a1301b2030454783a114ce03b61b0870c81d31ff477382e905a23d8a06cc0250006428c1d08a66818301ac0018a77004a03045448fd9231e45ec0c489848183000c548884914ed01f65c78a40806b1a2c9018afa8067000c31f4025806a0304019802500062a4c55e857d01b243dc7c4849700ca03a453186fd25a6504443c886300fa2774a6f84c9156e42c454f407d804a00cc06c8f8900ca00d40608abd01d2298c37e80031526504443b88ed10e6219c2be807d144214dc8f38a9f18463d6c55b40e9804a00cc06c8f8900ca138403e80351442030455e8003152614dc1b58387149e1de40b6865d01964b4c07494df240d03a655e8a93149e19742be89dd0166026c0768c25153e308c34540c1804a48740194035800600cc012807d006a030406c80e91f12019487b816b027a0644264815514ba3e6c52b419182aa272209ec025027a00ca0b5c0030066009403e8035018203640748e590ae23e2403290f7092e3bb44ed8ab509922a740b58693240657341c3812b14c103a687b84971dda284c54889cf0eee13247848a86818300cc012803500fa25b44e18003139e14dc0a080d91f1239647768bf500ca15c44ed89d101d203044e440e9887613841c389c71112362a060ce230e560d3c4e58b07138900d6012803301b23e2403290f7092e) (ReplayFast.packedGroup 6 0x94018838f0722016c03e808d01820d6406882d32376286a068ca0d1dae2942060c993092e160c0298fe126ba0e5c34880c1069a0f4c41e88431cd6231494e80d10906034c0d185ad074a059c28c40d38e9e286c8e586c881a348a450a40c19eba2832046c03107220d6401290a30e9e0dd4001838f00b6160c5668f55011901f652a834d00fa284c0b68ed480fb0d348518a6707ba0e645cc405b8b061d3c02994190cf21e9403e80c101a2284453c816d00b61d2c4ba40d180a6160c33c87a500fa03044c9941901a612c4029874b1fc24d7406883970d220d340768a1502da4622076c43b0186191a068c053141a295c062c16d0a210306a0c874f21460dd4a7f81890182294c5328a79161e1ccc152858d082a050c13b8b6b09e903068518165096202de20a8cc080fb50640298a5514ee2a1c1a6807d142605b487089750e96299a03eca772146299c0c48156806700c411b803300fa0e543c4858307de3e2472c832513b100ce0198003046e02cc018802500a601f494b93a3072a48f405b809b1386272c114882a816f00c41f78f89026e0f441128a7a80fb08dc018838e806b50640308a9b127a3cea019c237006200940018937127600d4547803314ee3c4c1ca4035800600c452a802500a600cc53b92972746284c8708a6680673d84018c033004a000c0188179006a3e2403e87890b063bb41c4838d131216bc20c80c10d22125c14e84c9016e196c06880c5154a538c53d40d194f2538c54d40c5880215e40c540b780522aca03ec035004a000c03e80b7018a14dc87b898301a20e1cae1836b24060bd408140d1806600d47c4807d016e0094062815d0c2643dc2648e590ab246cc34880ed0e7e14dc0018ce7130600c406891ed1cc629ea068c0d114fd040e086939e81db2a9c55a8a9d082a47148269028818b02dc01a807d1f1200c40198025000603141c38065240603b40818c99099215642d8851d07c21f12081c57909c2040c4458ab282071bcca278a99080210ec24c877904a903b601980351f1203140328579000602dc1c392030d1601f4012805f156a2814257861701da4fc454e40ed895e32642648559020637d47758e68818b00c401a807d016e03140148a8102d200ca062ca8329c62ae205bc07d052a013403ec00300fa02dc1c38035009502de03e80351f1200c40bc8033004a02dc4998a7f14f62a0c49789cd09c215e425b816d0ef203145408e5902ba51b42ac8eeb23661a4407686ab1efa0f1a076c591191629e421d888d08f903167c4944f14f502de03e8035006200cc0128003016e14dc4c1946d1f1205e41e3836126721bac0b790b3030902de0b5807d804a506401a803102f20314a184035806205e40198025000601f43c485830efa0e241c68419006a3dbc05b80c1159a03b453f8a8114f6196c2bc84af0c2e100408184c927e229e2081c617095e502c70140ed804a01f401a8031071203b4087810282ab2a6c57f807a820705e4361915281db00d4087807d004a00c40bc877d26ba1d2c2c185931b5a454c28f80ed0d561ab408187a51992545a081c03500fa454c28d80ed0a3e0e241c68003004a00c40bc80c10efa4d747f083970e96160c7b78acd016e00cc328879f235217c408480f90532123c1af821308720c8c091815502062a942578b9482ab2acc081c16d284503b603e80250efa4d741c68583006a000c01881790712030405b803327d61e948eb8103089503062c985830efa36b4a0c90450182145c28e8019003a4334222830881a70f1c36b889080fb00c40bc802501da00d40d081550a6e1cfc0ae807d078e1f143e485590f0a180496285a881a32a8c0698a9880fb0094068815d006200cc1b08f2526721bac3838185032224cc497807d224a13248f98eb103c1064699c86eb1cc605be0b78aa2830b2a0c553816f80f6200c725941082ab00d40d080ed006200cc0aa816f21ba13240b58a7f15023be453c416f80620554019816b0afa29fc57686570ef20c9c3c9416b806205540198169278e00c20b4ce63156505568ee8ab8827b079ca4e40d59ae60352076c03503420132074c35907ad034e3bc824880fb29e453d8f3f0ef2091202dcc8b150227345328a790962016a01ac03102f20fbc0d14031804a00c401a85830b5e01f426984c920ce145c3be838d0b2626246d287890832000c9f589b080fb00c401a8025071a160c4c485af07121b5c14e403580623e240198025006a1cfc72c815d21ee15643e186910da601f426480d3142e287c50d8c071429034e87b84c9004a057439f8e590ab21f0c3698eeb252e0e4c35885b7050a18ba03ec003006a14dc012803121ee057439f8e590ab21f0c36989831f123e2c019807d143e286c32b92151bf901f60018537004a43dc0ae873f1cb215643e186d313063e24019929719da01f407690b3011b275c1d08a6e80fb009494b807d150500d60188f890066009401a808d01d23e2494b8ced01a625fc09e8155154a2acc2308a9a82ab25fc09e816906b205520b4ca95220e2a8a0aac8d70e661a7c537413d9572109c55a408d806a00c47c48033011a03a650b8a1f143a513c50d408d9f1200cc0129297011a034e5408a8314f6513c53f408d804a33b404680d281b3342c2288d1c811b000c0468209156502360129297011a0e4a069cced1572)) (q (ReplayFast.packedGroup 6 0x28f45d38a0a817b0fbc8f140bb8726019e1c3803515062a0439f80c114f629940a187790aee24c449692cb1132226c4518f0b20f23dd43f88f3d0f221bac37c86ef00ce461c53f84b90ca60a144e68f9100d6539c09284ed086e02ec05e8614818329945d38a1106da15dc38b8535050e1dbc53f86131f3e121425c889b14ee41e46d483ff086e10b40358413082a27347f88a78806b03040768035000628c41ac839b07aa21044528f752001040e1ac8a6d1462062480b403581da00d41af80c100060d641cd8ff914320f146e14035800603043a78035148e03b400180c106b229b47978841114a0a1c9f68aaa81db1d3c01880c101cf000c53e40d5a10621147ab94ce81830354060839b0b160d649e383d7143e20f44208845106622947ba8f572136150c2a0853d07060a8c872900114e628dc1af917a81ab03043a780311505030696588a3108e3f5406040d3831203a2060c74f00620304068d453142103063a780310182273400181ad25d233b453240c18e9e00c401a8a3f0aee0a14a2e40878756339203ec0031431016ea10883d0a8615044c6404f9ae6360429780e6806b08dc0188392806705e4ae74031870e00cc5268a4b070e000c52380311492514c50587790aee3ba4379806507d60e1c491892107861d140018a470ea228f406b949d006a02e434886a91482126c521403180060e1c5238577124624842428a41009e282c01889c7197a016c05b8f3c80b71bac37991d300c900c61c38003148e121452087791c363ba444d86f300ca1614018404f870e000ca298a46806701f40198a1f00be0fac1f78cf1068e33b4539403380fa00cc50e83c3070e035411483ef19da331c1d58a708067021c03e804f052a4b2c44d8f7520f222647858577070e1de494f8f3d00b6083403280c11386241448189cf07861d1401980d5254e0fb401a89ca818301941c380c1078603541f7821a8183284c2c2806b0181013e001807d14320e1c1f783c3000633b40ca8a6d0452013a043c003010e2acc556933f0aee02de4788f571f3d021e3bc807d016e15dc9658ee900b6226c37586f30cba196483c8f7500ca2a344a98957143616140628087197903164eb841b018312ec89940b780062864001894f12960e1c05b89d5033632f4003822d25fd02de0018aab0cb20e1c57d868b016e019459386f307de348205bc5850c2e12f401888c32941027e1d8956880fb01f40468295156a4824001948b155d02360b68b8d1e7d01f60bc83870006069411483b107c201f2043c1311a2d01f606a8cc680b7529c965404f868e0eac1f58d7a806b1614202871f1eb2141c16d93a8806716141c385970e8a19cc38f84051eb2141c28e82e7010e1f243698754806312f403588a520f23dd48998f98804b08dc1c94003806200940018053006600d40d095c9009e160c1c5829513123bb464c93eb0f4a4b2435885b52531013e01980352b920684018802500a6000c02785370e7e25b46da91b321ee0f7c2648f2526721dc43948eeb2041013eae4872500ca014c9d19297026e4c1c02788bb0c620ce4538404f94be29545288a6110a61bcc399944f13422974a0c8a56806b00cc03e804f006a00cc03e8583006200940298003159a0e3c02d8a771502294c53f8353095e185c046837514ca372415284c91b4231e4a7f8c850622326a046d085142205043b28a7909924374127405b804a00d4019807d0b062b340188003013e0dd4046886900b502362c18acd06ea06cc04680530b2606744bf90671312145c28f86911e5a11142b78173055e399c52f8a5d1736295a04fc583159a42147f0839718d238ec5098a1d1436472c25791071c0e132450a408d94de3d54538405b943a1d7c8e58dce806b00cc03e858300620094029800328323eac2699045198a4cdc28e90cd1f721a441cb838f0cf21e94375809f00b6023401a8155291e2a54a1680c4811b295452b93c914b1016e5098a152792285a01aca7710ea2a22019c0250066016c01a808d0062014c9d19297016e0f846da40b794be2ae450e8f1114e100d600180250062016c03e8035016e558454040b780060094018805b00fa00d4ab08a5f2152287201ad0a3006a27644e689c91396042c19b83990286274c095901507a500d6851858300a600d405b80c101a20e845408a7f0a6e1cfc8d9810b03fe12dc0a183390d2229ec2bc915f0ff6057a068c3a114a5030652a8a77151e0cdc1cc810b0286535c5448841025649ca05bd0a314ca299c5288a71021655ec5354035a146014ca0c8035016e030425880d11622317a068d1b30dae4cda060d41900c224dc79d8a8e816f299ca1580b680fb00c41c8405b806600c4012805300b64a5c9d1808d00fa276c4e489c31d26272a046c7890716106203ec031004a014c02d93a3252e000c1ca807d011a030439980d106763bcc50f857d24c90346001802500624a5c02993a3072a030403e8a5d141a2b5453040c180fa29cc5288a6f241e0a0c513408d8062016c145839480fb29545488a131d26299a02dc03100b627344e4834d00fa3fe44e1407d80b6273401280310722000c4e789c9069a1d3c851837513961ccc15293831b4e274c63c94ff1d5d016e0188391071e0094001805b00fa29fc04682191421023652990a3161e428c5328143031220bc13b407d8006) (q (ReplayFast.packedGroup 6 0x225c79187771dd21bac1b08ecb0ed6184c53f895112aa2a8c1cf8df90dde3eb43db850f0e6e18e4455910b095a10040ad843080af04f405e85771dde286c05b80bd027a0e1c02b80c521222c22062c0b7077e053c05e813d070e015c3bb857725963ba444c889b1e1641e47ba94c3253e054c0cd8ab30de6019454685850189054e0cb933b0435015e2bb8eef06ba1ddc7658ee90dd61dac3098a1b00ca2c6c44d8f7520f21ddc77483bf00ae066c20d8f9313ad015e3a1835d0aee053c2a981971d5a0cc499d805702a6019458d88991e16530c10d8a4882ab44f4032415386c21d0c9a68f7122f1052eac38a9a827b02f4094d061259502f60188ab7016e00c405e81291d9635bc554412995761214549835921321bcc5548585219d03ce0188a84817b00c4542838725962264785933f149d02de05b80312296553453a40b7817a02dc07941279dde286a05bc0b7024b428453740b7870e15dc85080b7147903ce0188ab7070e15dc0188a4f016f02dc99f40bd806229fc54287790aee362453287390b79018e0d38d04806f0d6c8024031817a00c40018aae806b150c2a0898a806300d403180bd00620f44001894b129e03cc50c80372abe28c2079c031000602f401a806307a203cc53683a1009a2752031c063017a00c400180f590d22862060c36d0e2a435a031c035017a00c41e8839300060f445558779018228c41aa9129107a20fc420882910663c2c7ba92bd1516049c550857b284a1e4437786f90ca2194c1cd806314da0f141b0814f157e06b412c80f9021e03d40cc406386aa000c4a6894902863bdc0b181250252018c0ec830f0e761f5411581710709049ea5d812321fd0306001877907a20db41cd80c114da45ec84182a3107a20cc1c1816723460a140d640c18006050c19f845d050a275201ac0bd006a000c55640378e7e0db406091870c52500c38a91b70e8a1efc01b40f386c245ec0b582dd230d03063148164817b00c405e956310d2287a05ec03107a20e4c01880bd018203544ed40c180060f440d68ced018102f605e8031073603cc1b0917b0546420c0a5942081e700c4079839b017a29cc146833f156a3bdc795891702462a9ca5d8a9081e7558c01840d187365082060c3d10312507205ec031006a558c55c40678e2a4492018c06701a200c41b580bd01e607b406080e707820b7409e40c181a200c405e80f3070e019c060803103da0dac093895d07c242e2093c1ed06d6000c1c3901d15f2049c85c83e3011a283c1a182291985049e046891881832934060815481e70dac1e182952a621aa403090b922320fbc64e40bd81a200c41b58ecd00ca0e1c03380bd0782049ca4e86cd18ce04f416d82dd1c7e3e742f4815301db0fbc4d840bd81da034403380bd00062abc0018aab0ef200c41b58ecd00ca15ec001838702aa196407986eb0f2629b40ae88e681e70e1c018836b02aa1cfc818876b0a36055c6b986cd0c0203cc42783e10b6e1f141f7829b0d6215a44c78ad282af00c41f0953081db0344018836b1d9a01941c3806701da0f04093949d274605ac30085690f0a04f435882db05ba40c471f851b1f3a33dc2f4848f092e054c2b9859f112e39ac0ab81d31e66286a0a9c47702a503b605e80d100620dac7668065070e03b205ec0d1070e00c439f8f1b0ada019c05e896f0535074e77e933e817b0f0ca98873f1e361e141b586b10c0202f43b840d18006034453e40e79d961882068ca8301a2039c033816ba0e64f7c67b80d681cf000c0738a7c82d3184cad140e79506039c5328ba71421039e07381690e7e019c541857702d607045328a7b1452050c1a1806f0b3a27346ad8a790942260420a889911363c2c83c8f751e7a42dc21741c18e2e061629a876882d715dc5328a7f0b9e28a20afc8cd0dfd039e07380671bae299451483431aad039e0b4806707260b4417482e50ece0ae4073892f12664062073c7671bae2994514818903b22de4692824704b23a8c12d8d55180a03842fd8d6a80cf000c033874b06be039c01883c12b4e1f143c18785024e46740af894e824f0f043a581270ee20b749d4415f80ce1d2c07383c100621f143c2878306be569c765919d00ca05ac375815f12bd05ae1078e3e81cf05ac073409f82da027a0b2c35f230e391c8db87070e2a07b471c816482d705ac0c241b78e2e14d48aa418581a22a0a0b5c06702d205ac1af917b05ba0d7c3b5416b82d6039a0b7c707055905ae0b5816f0c5206145414191912e39ac0c5cf3f142106162bb8539142105be01a8b3528a62b920b5d07700cd05a601a8a8082cb00dc8d940bb9fe21ac2033c00300ce02ec0188aaf02ca05a437583691d9a01942bd838700063cf44738a6d02ba291a0b2c003070e0f0c39f8f1b14da0594523416986d23b3403283872062461c05e800314da15ec001815502ba239ca528aaa82bb20cc50c83b702da55a20aac003148d02ee0018a7d00cf02ec1b480311d9a01940aa86eb00ce057450f922b14e505761b48ecd1e020192033c0bb0062055437583691d9a019439f80671e360f0c3ba815d02be29cc0b2c64b254d057e3ba88f682bb01942b98f0d1499055605d803106d23b3403280672062461c05e80ed81da15cc84d88971cd605540abcf3f143d05562b9909b11323c2c99f8a1b174e29ba076ca4d0183) (ReplayFast.packedGroup 6 0x228c423908300ad054e1cd805682a30f641ee839f06b22aea09ec83d108a3c8c7ab8b1b1552415c535412d87b20e7c8948a38822700141c683890a0641b476640f3800a0e3402b9083107a21144198f57213600d4a458a4881cf2c6c84d80351489016e1cd805a817730c453a408387360f6441e88332906508401a8a4e80af00141c48057000606b404180bb01ce28444e6892f0a46445453b40e7800a0e24497838d147e148c66b804f016604b45f740bb800a0e24542838d147e039c04180050712015c1c69591052d020e002838900ae273453f84bf010606441554083800a0e240418a85071a015c00181ad19ae013c6694083800a0e2453f805700fb3e044e64057800a0e2403e8a7700ae020c3478a792726225c735818b000a0e2403e8a7700ae020c3478a792726225c41490a3031229940a180bb15021ccc1a3830f03b2518a05dc575000a0e24ac88f6d1451020e0028389150a0e3451f80e700ae00141c4807d14ee15d4ac88a2901063db45324083800a0e24ac88a290e220d84765876b14f612b403786132b2a10048c54057800a0e2403e8a770aea000c53f84b30b3e225c7358f87150a015c5088dbd072e3b4407940578aea00141c48a7f0966167c44e88c5113622941c68a3f0cb6015c54081132146001202bc005071229fc1c68711236a1a4414c80570d8901f60028389125e020c29180050712000c05d8a1100fa03ce0198a8080fb00141c480bb01061df449987111da2401c33e866b00fa0f1a05dc005071229fc041877d0b1202ec54080f3219e0d1c1b98a6481e700141c48a7f010602ec5408a7b1636226c45280f302274fb453240f3800a428c04140bb800a1df41c683890e2246d480382990cd60db4818876b0a36188c05d4083800a0e240018a8512ca29fc0798a11034e05b495c808316522a02079c00507122a144b28a7f125e24cc1c68a3f01ce017e388805e81cf031454040a384363402041c0050cee0e241c68a3f0e221c2c80683cb0106028c3ba8d011006336c10d40e5800a0e24388873f01ce5012051c0831b7901f6002877d0e223f141b08ecb207e4ff43b5405f8b1219dc2688e77201a15b408980a90842562a02bc36d2179013621e84c5287203347de40318ef646640b688031f8e262a002c04d00062abc002804d00622af2002c005009a015c50f83a911d5015e00283a700ae01f41ac906880af001402688e514e6015c02f8a4d01aa0a344ed4005809a0014541804d070e293405183b3106e287a051c04d070e293405180c51571028e02b804d0b320dac09e806509c61c5c29a9187276229cc0518a370686357a002c04d000a01f4541804d070e0314526407d809a2ae2002c04d000a29341c3804d150500161b08743009a015c11b8a831d96001403280cb05220f841f7829500fa01e405984d7065a0b7416c876b17c632b436c823f273d001611b83610e86015c765829107c20a5403e8331065a0b743b58d530db21b7400281ab158901f61b0851f02a23b7458393e505ba07a4194405f846e017c1c9404d80fa000c0188ab1000601f40268aad01ca334453e40e5809a01f402b8003155a000c1d9956706b60a44518404d809a03943bb807d00ae000c53e89d5074e0e4c7a2828714610136072804d00ad03963bb807d00ae000c1c3836b148e03940798a6d075e055c375871700ca15ec0a98a19034a05b48618ce91006089c785821b0f25054e0018a6d075e291c114829107c20fbc518834302a5055e00189d506d6461c518834300d201e41f08bca81e7000c4ea8387148e017c5c78a1880bf0fbc02f40e5852a015a03ed56301ca01f407940e5a29601f407280311502087c88f40e5a29615dc03e80e52596226478594c311363dd483c88971e4642643a7877900620ae44e684bb00d624b449885db043e3fb43db85130a1e1cd439b86391f2210bc2d984ed02bd0396072828d00ad03961c9807d87de01f41c3803101ca293c2bb8eef1415039603e83870062293c02b807d01ca0e1c8488a4a81cb16641c3836b00be0a540ab806509c61c5c29a918705e24ec4511806f00f203945df4157870e2c6c44b8f23244d03965dc81f117a502361168ad280fb01f401880e5011a28820aac195198d039601283ef0aee1de496588991e161e441f080e482a706546bd407d846e01f41c940e5846e05f205ecc0d047e34b205bc69d1ffe2f1203ec3ef00f9027e1d992a480fb0ecca9140578006015c557807d000600c402b8ab080fb015c05b809f006201f40018b2d079a018a04fc057013e000c555409f870e02dc02b80031432291c7ca8835013d02de05b8057000629f48538aaa816f015c00180b71555017e1b5814f077e017a05bc38700ae000c5238057000602f405b89d4817b19641c3819b1a3a228497f40b78cb2417434a8229076623e447e8819103a2314121828101ca457202fc743066255dc16e80bc80af00c402b8abd00ae2ad402b805f0ef64274541405f80ae2ad401880b700ae2af41c38a4d00be031639883b31ada150c58140b780ae00c455e8057018a0e1c05b8a4c827b2c6c44b8f2320ae29ca062cecb02a902f6aef8196816f417434a8229076623e447e956714e63f1c40e830680af04f402b80bd2596225c79180b7072608dc0629221156503162bb92cb11323c2ca61889b20f2))))) (q (q (q (ReplayFast.packedGroup 6 0x43dc29b874311fa273c24b8771118a05a20c5c9c313b627744eb841f13b103ae145815b010e06440c58263040603ac1684203955628641e78ab081d701a42bb92cb112e3c8c10180eb04eb417451042639386276c4ea8d4513b9080e55b936f1435062e0a7818a82b7064404383c102b6070e00183f282b7021c145820303222afc0ad81c283af0d6c1a78a5e82b701a40eb815b1565075e034835b00f22eb20e1c9c313b6514c4ea415b955a2bcc50e414594ea29bc3bb89cb258e283c7d19122810f09dc0088275010e29b41458a7314ea075c9654087810e23440ad4087810e05141318a6c828b021c0c881c313b235d455d4087851605141e182190412021c53789cb06b609f2043c191068a021a0a2c28b028909d60c8834319e1051610c820904ea05142bb8d2f04fe272a169cf751a6d086610c8aac84ff29bc5388a6d258e09fa121ca370aee090a075ceef156e02fc25f80ea85a3287c55e875915690b3e34a894484fb386c13e889b0a264e3213fc27f20550ace1c58000855b4e1c50442a794364e1c559425184a228c2150c3c31fc90a6636789ca8503407c13fcf771c3509f630c90651c3509ee9c389c284ef000c67f414593b629cc0a28a1e84eb275c5378145143509c64eb85c5143505160a290f084d34b2c0b5889a84cb276c10689dc84c729cc53a909114e109561d58a6c84a32ac4557820d14d9086655c85770431093e2478491082e393a122c24500c909265048a35147243a451942459472289476d8a30848727145138a3914663e845184241953e4b5c29f4233947227145048a37245a28d2115c6e50565089ea9393c2844b119c781421994e22acca6089d884271cc48cf420d9da60ee493b9100841729cc4ed8d75157908265368aab1d862752103c5771a5d081665c8c1683b70b7c0ed850483f7329415e8ca681e71c44425932b06d603cc10a81fa80db12fc036861b03a6264421a40eb8fda03aa101c3c102b507a609b81a518c5079e1648c5283c3422408541df8b8617243578eb483b3030c3ab41d7912e417c53741d39f3e12e430d9480838f4bdc67041c3868a33c20c8c3eb23d1062e1df819724da003c1f9931b0e8e039c1418e8e83130d3c0348ba0830f01a4577417f8bd219fa0bec36d038e03ca0b9c3c91bb505c63258d7322e504463be811082d73dd480f41659b7e37020b1d5270459057e0cd83f282bb0f0c8358daf01ad010e0218f2082b73f9457b4157800a0bea0aac0031bc5054e0018dc082a3001444a4147868e17b209ec005247904b600282f8822700144dd4111800a3ed2081c005196103d600282fc81e7001418140e7800a0e52072c005071d034e002839081970014ac040c180063d4205dc0051d2102765118099852228fa041c2b91d6d017e1b2820a80b7001439740578aea05fa021cbbd060100d616e84e68063030c60a400f9fbe00160018005006a0e2453e80f50006001401a800f00622a2c1c68a47071229f402b90a314da050c19f82290086016c14989d5016606b404d804f17dd016e0018aad14fa428c0814043801e000c01a800500622a2ca7881132b222a5c5508a310802010a02bc0050712000c01a8a7d00ae2ab41ac8aab00622a2c1c68a470cb625344a482b9073608a41ea883d107e210440d882910662064452837f0486090404c809d00b629b43998e5d028e414415387cd0385016e0028003006a0e345238229071229f41cd800f0efa41cc8c1917280af000c01a800500622a2c1c68a4707122aac32d8a7d001e1df48da83731ae629b4114833f05320db406087cf1afd003e0028003006a0e2453e805715620e7c04195911462003c5368ed3105220f481b400f8006001401a838914fa56445188355071a291c114803115163b2c1b08aa1019610040378bcd1afa003c11640578006001401a838914fa2ac4aab8aaa8063000c00280350712252c02b85230006001401a838900ae19dc1c6805f14fa2ac41cf8a47035a00c402d8a1880bf015c0018005006a0e2453e894b129e020cac8805f1462557c50c408395620e7ca768aac80af00141c4838d053a000c01a8aab0006001401a838914fa03d40028003006a0e345238389045229f46a1955715621df402b8b690b12252c4a780bb1fe23f9c041852b030e1f1205dc0050712000c01a8a7d2aae2ac405d90a314d9015e2c48e751142015a05dc003006a00141c48a970d2e163453e833f02860e3452382290736128c20a80bb06fe03941c285490a9a034a072c58d0a8e152c069c47910d621c4441881f061609f205dc003000a00d41c48a7d07363f1c7eb4083887a13140668fe702ea05cc088802080b708a40aa89b124ae0f2202bc22f045a376404884710b6e001c726840e806b00141c4805701e600d40418189071a02ec02d877d01a620f442288331eae039c155909b0e3a161c96684970a8615042ba946f1f1e2f941c18937054636ea02dca4b14e20e6419f805b07ad02ee002803501e6015c81c81132a0a0342041c0f3000a00d402b838d0712000c8518c67034e07b466980e501064f1c1148a0a810708a452540358176015c002838d02a6054441e88330106292c01a9420817700141c4805702ae03ccac8838d0f1204b441e813d1e4613ac281929b024641b405d90bb20ae24a20abc00501e63b2c38595052136) (ReplayFast.packedGroup 6 0x5aa034c0d7217e00dc02f8295156e1ed4510403780d2031401b806d0522017c06b90bf0b3608340c0406d80be035c14a815d041101a600880ef00bf00dc008829100be01a40cd806d00f22922036c05f00d2035c0a783bf07de004404f933b22e239c2034c05f006e0efc148814f0022065c05c8069051e01b403ccf81138d01b634a822920ba0ecc7ff406980220efc0ca8c731491017e06b806900be3d7a034c0d7217e2aec06b90bf00be003c3768cf080bf035c85f8037077e0a4455b8011149e053c0cd83ef13ba12fc70d889d0452231402f81990ab638b4738865118762cfc6c7405f949e08a499d8d8c806f035c85f803700d228e402f806d1575017e00890bf149e0efc7b4805f1a1a298a034c145006e035c008806900f2066c14d407982be053c1df80111ebe065c05c877b04520ecc05b814b053501a60a28037077e035c008829502be01a4770807880d3276451a806904520ecc6c7816317ad01e606b8037052a0efc0088f69026e16fc03c82291785057e00883d114963b8423b8f5e828b00dc1df80d70466004492f801100da2dec1148f531a0a363c2b883ef1ce101b61ad8e1119e100de06b806d052a05740a28209055a1cc40af83b3251e00da0afd0c51435051606b806d02ba42fc0a28aba82bb0a5485f820c828b035c85f806d052a2adc51c835b041601942c390ce825338dc51040ef9416035c85f8a4f1dde15ccb048a4480db01b42cd8d5880db035c85f800507de04a4036829519e2075c0c3406d96fe0014008859b01de39e49888caf0eba01b4638806503120912094cb7f000a42fc77080650ae604a414a81fc8253166c09581e881df2dfc1f7801101de288c5278a0b14960ed48638351251e4c548ac82c3194d03be5bf83ef19e232dc0de82bb14724c5450440eb837a2b0a06bc2330022293407580ef077e0a3c4ed81290e960a448358171156a12fc11487c901ae06c46c94129846603ac14789db052208cc09440ef81d60a3c1198a1f0022039c2cd89db034a08fc55a875926f22af2075c0ef02ba08cc07580650ae6514450f40ef81d608cc10183bf157a0194077958712fa0a5454e80b90bde2ad2077ca37028a276a075c24901de057c075819b157d03ae119824901de057c1e08a3715720d6c0758a1e82bf08cc55c801101ce2af436383bf02bd03be00880e70b3603bc0ae81a526f103be1198a3704922ae41ad8abd23f603ba124c2331d9628dc00880e7149a29840de834f1a7632bc5e44245848a28d2121c2c91a4109060cd8dfb06ba0a3c55f423f8522546a119c7890022039c00041db85c2076a113ccb71a3a08fc5fd42199aa2385411f8c2e841b3b84032820b8ae607f2104cab3297e2872103c6cf14dd0046144801083fb426c44b8e6b1e4607f4a288274840701942b98a1f1dde2af20fecf3f143505a60b48825063a281a0c4c12b0311062e2b285610c0a41f2008c2b30021061e124816d1411060650e8aad157627649b7816b912e533a0b4c4bb097a12c459e415b9abe2efc0fe8d248253056c55e40ef957a2ae439889db11a6287a008c2830021019e75d921880bb1ddc774401180ce28dc14580110252067c0778067123a271448f8a331412050402e86b70f7a28e202ec0110252067c03380ef0466067c50489c503220f049d1855900ba527405f83b10a3e340c624412980ce0644077812902ba28e45188a331f022712094c067146628c450485a1138903be145801101de067c0338a27146628247e189c481df00440d28067144e28c412183c300f21d341d58bd6810f1004258843680cf0a2c033406d93ba09ec4ec406780220fa404381910022019c03681290a6e1d0c3b8819f02d201a4077816a825b07c45dc40ef825a286c34a83b301de37ba096c3bd025905ae51080bf07622f5c1138c4882d3270c4ed89dd242e275a094c19f031604a455d8ab3143a0ef40a080bf0302202455c88ff1f2904a6034835b00f22f4a036c06d0022021c145812882b73e0455a4129834a0efc094814580d248fa096c07917ad04a64ed89d50252275a036c087002206941df806713ba2af455885772596226c83c828b029e2adc1208187017206642b5806c810f019c0438011033e04b4539828b028904b6132812d041a3bc450f412d944248c40b58804810f019c128828b041615dc0438a7514de1a540e94087841a27741348abc80cf00440c8806707821d2c1458087252e4e8ca4e85590d22017428f85a91fb604b4321884f0ee104b6096815b247228720adc15b04e101769d187850ad21594a4e874b0b2e36cc67b8d270c16434402e86b10b4e123a0adc51f027e16a40ad84972b25056e4648ec1205504b64e189d906b603ae1d88dc2810f019c008819102ba0692033c0110322021c94b859701d614dc39f933923ee1dc41f48db500ce571409640eb87d203ac306815b141e1714538415ba01228741a1921a810f00440d283c30516021c4ed8a73155e0a0455a40878322021ca988db50d225714032857b02b629b412a924e82b72c6c44d8f7502b6407c0e98a6e82b7272c2e789d6810f08641048087259615dc134889b05a629ba075c9c3139627641a2882c810f272c4ea89d7040e2762008c01102b6021c0c880eb00060a2c0b483bf07e505a60b48069277505a64ed89dd13ae062c92d905d234a)) (q (ReplayFast.packedGroup 6 0x442e685d10b760dbc1f2829b1c7254c206ec0110062005400f801b001a38a410d85c90b7607b43438d1c81af004407340c5a98a11ac26186868187172400d8231013902fe03083f907fa56da05bc91113a6442c489409d84ce2b6c018404f87320a941eb883d108a20cc7ab804f213502660a19248810f544c65b407ba08252d2025c39b07b2210483c909d1a221a6c34c88ab111e021a021c14f077e065a018c031009628fa018c04300620ecc5274031806201ec5059297148e00dc0618a3c80f7010c9008043072e00c401b8a47034201ec5278f83038501ee1de80428097012c527839f0085012e0258a0b0762010a025c04300620eac1cd8a3d048228fa021c0b7008602740258a4700f602fc52680e72b5e026450540bf816e010c04e804b148e00dc51e9341141605b47298a452b8a042a04ec0430096291c01b8a3d00f600c452780bf0aae027205fc0430096291c01b8a3d2506293a04ed2791415012e05b807b0096292402180312b923bb48d290f7148a29043459203099210046fe8a4323ae3e2c04e8c43149d02de03d804b149200c452580bf148e106405b944f1f92290205fca4b008600dc51e804b149200c405f8a0b01870a3c18240bfa97a237c05f407b8096292402180310342066c5238037141652f451e88df00f6292c05fd05313cd01ee01880430342291c01b8a3d0336282c93c8a4f07a211dcae2810b00f5012e02182950061010e0218a4708321e2400180310096134c267928c813b10643c586930139012e0218a470096000c6ef409d980e2912025c043148e00c40258a0b033a25fc52184a3093229249388a40809728fc02593c71495012e0258a491ff20cfc1aa8a3d2b3a288a025c4190096398c520404b8a6e3fac0184043947e012c072804280f756bc526404380f6248425c8a49283a293402184ad148101ee2508a42809728fc15588a3108e012c0748a4a809728fc15588a3108e225c735804b149e027451e807b14164224a0e8a4c813b3d2c51f404f8a8615041c1404b947e012caa18a0b0062248c49082ab112e228c79188472baa1a447a58a3d0d3a1a545218a4922563fb406788c70d4e390c525872d0a3615a4221836102de174c7a194d0809728fcaa08a3a8063012c52789c70062291c25d809d147a1ce41dc80bf013a28f40258a4f07721ce44e38031148e12ec8ad80c51492027451e804b149e0ee44e38031148e12ec0278a4b0186248c49085750aee290452684c315a242ec6f583df01c9031604e8a3d0096293c4e380311f76291a05fca450ae6456a025c9c70096292404e8a3d0062291c25d804f14960eac79a8a0b017e28ec0628f85147d031619b948c817f00c452389c7013a28f40258a491e6a282c00280d5009e292c0188a3f01d602661508ede8097027451e804b009e292c0188a470186271c491892129e21aa48178a4d2a9e0704aa684770132547204ec9c70062291c01b80d5147d012e0278a4b0e7e293c3a1804b1479013e01880c5013a293c06180dd141602fc51e83ab009e00c4523892312423ea466983c319ae039406b8e5f053a293437586a9038a1e9a06ec9c70062291c5af80bf147a027452780c31e6a46b406e8a491cd6104c44b8e610116290205fc09d149e00c4523803719da28fc9e38a0a813b1cc40188a470186271c490804b147a00dc51f80e5073e55249a28fad0aea12fc5268a4100862922025d05711fe3d5c0188a47299e271a018c0ef138e012c525803108ee02dc20c80c3025215ec379944f0962100452490d90c3a0272025c0bf149e03bc51f84190f12030c4e38cd90096067c23b8a0b21ba125c2638a4924061ee2025c0c319b214dc20c87891846012a05fc0ef147e10643c480c3138e248c49092972832282c2c88145149614dc35b873f19b228f40598a410d16480c1db8779017e15f46f68b81185a313c869829b07d22eac9af84491bfa3e248e3876c828b030ca0c8a4901de10644e38031016e11dca278129abea2902077c3d1018603bc5279419053903be1cf812914961ec41e88003028a29240778172828b429c20c412988323f3405b40efab3a0a5a06dc7772679030e52180db148e271c06184a90556228c3f88dca81d728fc1e18477018a292cae28db481b703ac5278a43138e030c4918921083203bc50580db025228fc61984770062292c35b95c5147a3c4451d412987a2068c61940ef8006271c94b8a3f025228f41e2839b01de33ca094d297074228fa077cc45031a376a075ca43138e1294061869d01d61ecc075850f04dd03ae2a087770832076452340d7872e5072062c9c7148e06b401b92e9147902de5228031016e3e240ce89c6816f282c5228031278e28fcae489c6806302dc01880c5252e282a062ca3f0bee14cc2bf8a3f09fe288c03580e114920d64299857f0006227c8c9815317aa28f41af8e808063293c05b80c501ae2b3c05b85330afe106444f85a91592131c0188aca81af1064afd8cd1147d031652784bd0c2e0b3c20c40b79eba28fc0bc85330afe02dc06283c10b5252748dc9238818b10649168a4e816f14cc2bf8e3d1479027e1a4834d146901e609e83e100f2086c6598d01052203aa03cc3e100220fac14885be80db004414a8e3480d3079c62c4037832200da02fc2a7156d00de02f80d7217e00dc03489dd0252) (q (ReplayFast.packedGroup 6 0x442e485bb12560314060868d127601ec4ab92f1113622941bb905080f702dc030807b09964ba448240c180d601841fc83fd0b9216ec06040c580d601841fc800d07fa17241fd801b0b761fe405685851fe234c448d868724f2524c4b140c18b0a031205fc01100620fbc11340b7804e256a058c97100d50216035858700c216541fc800d07fa1394002879f0f36046428340738b761f3c042406f80d64fdc030406b816201cc00185cd004e16ec035806e80e701cc058c06b004e003400f801b002a257c4ad86f3269101ce013807300d617342dd872101a6379a042c6db1d6901ce4a780110062021403980b10cb2255a058c0110b9216ec03580730d0e173401385bb00d61c8470a8995000a378a039c085002200c42e680270b7601ac3908061001a17241fd801b00e602fc7308be501621a3414881d101de02dc10c40bf806e258c850892a80e72f7c8ec807312c502de0028994810b01ac4af407b87f2112a037c7211bcd01ae035807b00de009c006801f003600544b1895b2692246c4a78085006e4b84495408598522414013895b126600a478e86911d6a03ec816406b80de01ac5fe807b040901ae2c1807b00de009c035896312b63c5448d407b80de01ec032808512c64764008800d003602b44a780371256241405b90631fe902de1fc83fd092e12d44d3893a810b01ec008803100c200342e4801f003616ec00a8583033e49ec2d78e2909821a244d8407b80de009c4b1895b1fe624ca037c00d003e006c00a806f00f64d244a78b1b1146211c841893280f70184a0c802701821bac001877d001a007c1fd801b002a255c4ad9349281a24ec05f8e5725560212037c4d503920e5c9a090bf001a007c00d8015269224ac48d923b129d01ae03084c7172643044994027816e01bc008807b0ff201ac2e485bb0d12009c006828f03a203ac0858ed080f701bc008806b004e01841fc85c907f6170c2dd84c51fe2078c75a86af00f61a1c23680f101b901ee2c4817a80df01ac013806100de131403d933701bd01ee4a7802700c201bc262806b03c6255c07c84b91a2501be03d806f129e009c3c4806b12ae24ec94d84b31fea227446280b70e7e43343488f4f26a600c4142861b123d02de03581df00d6009c07e8c1680f716ec03585c90d0a01bc4a7802700c20fe41fe83fb00f602dc4ab893b131e12cc41040b780de2e74035802701fa253c03083fd07f6125434889571276257c1128f9e80f701bc0138061034e033c08781e280df009c03084c903c603e487b406b804e01845ef90031c92132c8ec8691017201ac4b693371266246c4b1895f07521ddc03d406b804e2f7c8ec806f00d624cc4a78073806e24ac93c891a80df01ac4a7802717be476409a891a80d7009c5ef8962804f009c4a7890501e6018493184c7127612c43f9402781d224cc013914b00d5009e4b1806b0b36003400a80f300e603a42e685d10b7638e48169531072e009c9df890f2a9a56bc48693df120d01ae079806107f201ac92e895e80d701ac275929a80d7166c006801501e601cc1fc806b122a24444e980b7080204ac5ed890b00de5644484406b9276003400a801f00364d24006801500e60fe4035840117b504d61d494bd212623fc3db86911d6a40b424b80b90a1a0aaa079c0e9001a005448280f30a6e06b40a540f381d2241409a812312ae04e49338927126603cc0ae8155027e226c4518f75108e057c48d81410c5a05f448f415f9c82547c495415582ba03a448281350246255c09c9267124e001400f8015001a006c9a4893322d6057c0d18e41125605542c18f490f52258c3ba954682ab24ec4ab85c90b7605544af415f9276255c1fc85c90b763bb44af86850cae175468d415d920a04d409189570272499c49385c90b761c444af815d22d624ec0aac6850cae05520aec905026a255c091813924ce249c388895f003e0054006801b26921bac474813e829701cc9df4139920a0fe42758535212a04e4282929b027e24ec37588990cae3c2c3c6413f929e2e749304135801a005403980e900c2003400f801b002a24cc4ab813f035a068c84a85371c8204d49a4892b00d612f419f814317462c14260893a827f01841fc800d003e006c00a813f212a14dc2d58135269243f449d413f81d224cc4ab894f173a498444d8f75250a24ac006801f00d63e445cf813f1ee204d2094c073031d03ce14e80e981d204a40ef80f3212a04e426f40f382520044006801f0b7604d40a581d501e616ec00881290b921a1c0a585bb0022172400d8231001a02b40ea800501d204a41028c170062258c1d9879d031a2ed20a5c1290b92004400d82310b760574343814a82bb03a409482050b92004400d82310296000427283fd0022258c01880610b2a003400f801b002a0fbc3cd8f5f02ce33349a3414b8022003400d80ad029600c20a9c3eb0a0104a62e48011003608c400680ad006216ec094829103a2052e061814587de2b4a094c6db0da23ad2085c01107c2030a077c6db018503ae2e485bb01ce1a3406140e98b9a17442dd80e91c7207b41e1953081d3018439f859509ca007c00d80e926821df485f8177172627aca8691f681d31cfc07487c51e360fa406e40e98036004400680ad0b9216ec34380e701861cfc074829b042a1dc429b83f9020e137c0b48dde81d3) (ReplayFast.packedGroup 6 0x1409e803f01520fac0998011261200c40568b8a807f0014008930907d60fbc0188b8b1c6601b401f80691ce6037a036c011053600440029309191e02d41f7803100da01e403680111c6606ac04483e107de00c40f289aa816b0fbc05a8011000a002c09e83e1018e490c984803102762e2a063c0a9018d04f60088007052a02ca09dc3eb0276037a05ac3ef00220f840ca83eb07de00141f0813b002200c40048b8b016a1e7c64a40b587de0fac00283e1027600440188ad300130fac00880311716001473c8e1d00124bf43ae8c7118de02d4032823d025626d209dd26d1c420aba006c00d031504e600692ee809b00340264093801a024a03fc00d00fd04d6006866e825b00347de4129801a3dca064c00d01910466006956c80b7003402d410b801a3ae207ec00d2339031e00680c681f700348f940f5801a41f2079c00d1d3503c60068fee81df00342e94021801a008205ec2b7295a08ec05e40eb834209da05fc79f017d03a600687e281cf04cc09b804719f901a603480e7058e32d2073ccef059a329a06fc0df135e07ea06fcc5718b20aec629406980d2318206ec0d701a503665788d3d15f903164f78b2b13d9030e6788243196d03061f78011003a00c205ccec9026d02de0ad89bd03ee04b2004c0111171001e0038011000a22e41f780110062086c00440b5816a02dc6d182c51ba102de05a82cb057a36da004c3ef0012347205acc9f18f60afc6434007800e02c600880311716039a057d4ff1ac902b67398d64800f02b40038009000a004407380b5056a39cc37387a50b0e3afc1f58d64815b002405f406b802205140184007801200440188007028a001400883eb1eca1402003c3eb016e004473a83e1000e00c499d8d730f8e02c403583ef037a02bc001822d045e065404880e70f4215bc290950b015a0a3c5618c10815b136c0568b5a80d714a4293832d00d502c6126951480d7002400880311d3a1492003c3e1015e004473a8009000a000c018933b1ae6039c3d0879900d602e4147822d0b7e001c04880c1016215ba060c13b16c62d4415e8b6081734dd426d80ad1a9502de008864a81633a745a440af8022002407380af0b0e192c3d240af815e00440029291045902be1f589668013004445083eb00221a2c0188b8b0f3e4adc00280af056a4ecc00491c31ac902be008868b00622e2c3cf822918de098464a40ad815e02b4058849f09522cf2058c1f9015f27fc05784a7095627e2057c9ff13ee12fc59c40ad968226e425a8b3a8137003400595c080f71cfc12b400b80f6002c49740858696172a00eccd3196e08e45fd400b80162574ab18084801700744b0892527ea002a00ec085124a0d2c02790a91252428c48c40199ad609b47094013996e33841618d208017021400e800b0032004c4ac81330a063f3c9a44085929624940da81bb0016007409980032a2101ee03d83eb00f602140088031171606e40da81bb192a1e7c1f08827013634e46bb823b1b71026e0dc81b506f9021606b807b8022450c0184073927e23ea037c5591f5d01ae0088dd880c3001401b80110e220dac425932b03ba17940ab821502ae054484b81d0803f00344a980050e221e9c0df91af1546007c55585732136225c791905920ae29ba00fc00d0f4e06fc2c185370c05005600a92691c3e2adc46a92971cd646b450d4015956a050c1a3874f0dd61bd43798a5d1546001400f8a7f002a2aacae484f30246106c0b087d711c2414430982d706d20592013c4470136197434580b31839007e3798aa32a9a181c555401b8ef6048c00d941714fd006e93486eb075e050c399834720ae23ec7bc830d054649bc52e80f5028e3dd4794836924d628ca00ac03714de2acc1d5801101ce4ab2006c06b004e161c0068015016205ec4ab894f12c600dc495801b123647647dd89048037005401380b1129e00dc495806b0b0e05ec4b192e1016d0056006806b004e161c05b893312ae25c4a58894e801b01ac05b806127ee003414a803307f601841fe800d2926476448d400d804e2ef4030806b27ee0fe4006801b015e0054042801f00de0044060406f80d6009c002806f07fa01842ca87991c9a047c00685bb0062075407281530279007e00a8005001a007c099406f80d6009c1fc800d003e34fa00ac0150b92006c11a4015801a006c0138bbd015e01ac00f801500de19e404e8287231a1e8a037c027177a01cc018800d0036009c5de80af00de018403593f7016e16ec04e81d1042206b4499835919d501be0138bbd001a16ec00880730522074404e4027815a01ec0068015120a009c06981ad0251009e0378026815b257c05680271c9202e4801869107f601841fe949323b202dc4b1891b22920ea447f8809296902b603d8932804f16ec05685c90d0a255c4af893b0cae02dc01385c30b7618ac1bb8e0e818306b449d80d917f502b60358061015a14cc98b40ad804e01ac03d8585016e01841fc83fd0b86030c06280c108d619ec26281ad27aa02b2062c0c3129e02dc03085c907f616ec22d869112be4b2c44b8f232292258c730825d0d0d030e03d806b0b0a009c05b806107f2170c2dd8e451a6218ac0d680ad86ee346203dc0ad00f600442e485bb0d1a1fe44a7806b07f2000c17b80c2815b01ec008806b001a006c06080ad2b92253a03dc037016e)))) (q (q (ReplayFast.packedGroup 6 0xc4026c99f001e429c53e40318eee003c018804b912e3c8c10f87b6806315c47cf401f804e003c4cf802100522abc55e8a83003e16145538695074e2c6c44b8f232ba9007e014802700422af400781b50d2a012c01f80a7004a00c46f286b31a9a131421e8ff1019a34c402681170a36007a018c5f100623792025c029004e008455e800f0d2a06d4021804b004a3792025cabd0d2a02ac6f240438d66353445f8ff12872105c01881348053012c02180ab005101562ee8662809700840328000808700140214029805200fc09f810700be3a32021c029007e04fc02187a6803f007c74140438ad216243cb871d1d0611c2010c02700421acc0cd800f07ce347a010c19b004e1314067843d1fe2033412781f300860084296903a804f009c036404982520292020ca65150a1b3c5294027804e162433b84d1052602d4236806f16ca02ec3d6402789a20a4c05a80270082562c0f5818280830a5414980b509a2510c36c80251bbe10946f04027852602d414a84d1036a147c296852f029a05240a780e903ca17c4333802711b21b6436880c1008a0104308800501de2f5404983790641010e05381750129009e2f8808900cd00860da8021025a009a020c5690ab20104013c04908d5007e0da80f103b6048200dcc1317da0b14617401589d25424243807e801f0054007801b14ba2adc01b82068037006c00a800f156a2adc01b812480370054007803714de050c55b806115660d1c00d9274802b29fc55b8953003e275c00a83a7004e010c02580d11a8615cc2bb857515462ad4546850302460154537805980e6415a02acbeb0e2e14d4271814f036e0034302805a80971dec1d38a1b024e550ca5e95af0ae615d424b88ff156a2a8c54687b70a6a140c2038691025e128454c80c92951010e0258ab6804f297455b802727ea2aca013c01f002a29744aa8951156e009c55a80db2891009e55b801f002a009c52e8f2b1546140c091917d0109009e1a58a5c803f035455b8aab003e009c55a877700b2010c7b58a6e8087010c559801f1556164c00185330afe01643a180e11b820d9c51980552575016619f8a6f156e2aac00f8027156a0e7c0218ab30eee15fc299895300b20d2c1aa8a5d146657dc38b81b7025e04c47ac916f0ce257cc54c86910272556a02cc48d156d010e55b8aab003e009c6688ab4804f010c5598f7f14de4fd40388a5c803f2aac55b802700b22ad40a38a6f13d2007c52e414780b22ad45518ab7073e1dec03881cb14b901c6038804a806308dc74b4011802200c20a2c23722a104d609a80308283406c018413fa55600c209ec7d3006104ee11b8e32826708dc6ec4113846e044a08cc2372b05045e11b9224822b08dc32540eb846e4a52072c2371815031e11b88a0818308dc97e40bf846e4cea05ac2371cf102ce11b8e74815b096c01840ab84a600c2054c25f0061028e12c8030811b091c0184089846e074203cc237052d01b6146803080d30a1c01840678cf600c2032c23701c9017e142803080b32adc55187771e0e29742bd839f1fe6551c7a28ab314de28cc29b8743091619c487c8a99107e44d470040298d0600c2013c015001e2aac0138ab514fe2adc014801f803e012e7f98ab2803f14dc00f807106da29bc6ba8a3280532a8c546957b14b9009e5518aab002a2adc001824b00522a34013823712aa25443bb80e119a20e7c7a290f9283e20fc37c86ef1e164a2c20d804a804f1e2407080270061010e86e80030a061c3c56b87a7008e103200ac015155600a455b89d700862a344b5848c8087010c55a839f0eee3d3450d897f22ae2a62021cd29143642a452e807121d900a60078a7e802b275c5558015033a017a00acaab001e2acc014801514fd00fe0558030802b2adc50d897f15320d64398854e801f2aac0758ab7001e00fc0cf8015156a275c0088043006100565598731033e2ad40088031002a29bc3d58f30807f2adc0078ab50eee03ac4eb8a1b007e29bc39c91448087469402c403f81d62adc007803f14362ad43bb89d700861bc4559404386ba14dc76591ff0e861dc403286eb0c26010a02cca8d0d1602cc08a40438a6e275c20d80591a122a6466c8a8c807f286c55a877713ae0044018800314ba009c546803f14de05047838aa30a66010c55983650e861dc466c86130cea2a62021c21306a6237c20d9212807f286c00183bb259d003e0758ab7001e297400186cf14de00fc50d931500be0ed41518ee1026e019a01fc0110006067c1df8f31008649b499d8f7b1ce61fda007c95302322acc39890c51436067c0078a6f0836415c0a1801b068e44fa00bc2a51395002600b8009007e0fac0088031171602fc64a4017802e1b8c2e38009007e0fac1f7801100622e2c002806906c608c40604017801200fc1f583ef002200c45c58005056a4ecc00b80690f3e0232004c03f000a00440e781cd2932002201fcc8f07c202d41f78011006200140018dd9007e01b43cf94ff006e2bac051406d80da00fc08d8011000a4c241f583ef006201a45c5403f80da13a4008803f1bb204f4089800526120fac1f083ef00622e2c03c8117192a001409b800b0f3e13dc27e87090e32268c2af843f01de183c4d540798022001498483eb07de00c406f8b8a80db004401f813d0152001498483eb07de00c45c5813301be) (q (ReplayFast.packedGroup 6 0x9400f800f006a0cd41b3804515522a844728a6a808b000c0228ab100b229b2022cd891e5500d600f8005026e009401a8026801f007c0128005026e009c007803586963232007c005001e0dc200fc025000a04dc013800314f629f458d889b1eea0264532800f0026000c0138a7d1636226c7ba809914ca3bec63181ad06ce352400f910b14ed00960138c9b000a000c095947515422394535800f000a009c09580031542326ca3a8025035a0e9caa084b905262a8a012c027193600140138003069604aca3a8cf1154223945358367001d004e01380050006069c009813700e6318a009c07d0026011428180dc8027000c0d380270026140c05280528027000c0d38cb703de14d42758027000a03346858ad7004a02b401a88511a3a004c2288ea717f50116002804500b603ac01a407d8006069c06e8535004e0014387858715ae4b44746801280b708548fe4029800a47e406e400f801e00a41f5806501ba02b4055805b00fe140c013805318c61bac0428c9a80b700a41f580650156016c03680dd001e1d0c01380050b32053c38d8071043e021c1898d04801f00a41f5833500b6001400181a70e36019406e806d0f12003c03e839b07b6029a038c005026e138c29a8ad70e1e1da4023817e8053016c0138005000600a405a80f902120fbc0d3871b00ca0374036878917e201f409b8d650736029c280811f0dc601c40819421016e522205ac0b50052009c00280df026e2fc406e40b580521d0c0138005016a02e46b240b5805202c601382e315c1016e01380c90012019406e80ad015601fc570800900ca02b406e80c900b6053c05a831300ce02c40c940b58012032406e8065015a02ac025807f8e8600140058027026e0d8c271853515ae1c3c2c380470ed24b4403f87a51e4e042c30280f480b7002403280ab01ba0324013800500b604dc29a870f0b0e02d2066c4fd09f202d6968801280b70fac0648027000a02d40438cb700b6316c18a8d1903ea32fa014c0290155032600183ef035902d601380030352014a058c55b100d0296012803480ff02945a9407d800629f40078a8500fa28a414f905d0d2a23fc7ab92f114ee04f403f8a7880fb29f402f807c814f009c0018ab10ef60e7c9fa81590162048c053407380e6326a052cb5d05862d5a04fc0051d4d01ce01f812b142d002600480dc80d3028c04680270022037403480c90f1202b405280b500e6027c1a88a80816b374c6c18c19010218ec05a83811b8d029605681ef00d2032400880cd1a82374c6c18c190bbe0294223877326a1033606080268193037403480ad004e001464a93b30dce37c43d24073804e027c51440698022009c002800300d218cc02f81ad15c101a6008806900da01cc82a40c58292238a060c34b06a62a0205dc0bb138502d601785dd08a239fa01bc03713b901c60388198806f00dc14c8026806f030401b89cd006e034c3bd839f016a274c2818123016102d605a8fcf004d030601b8027139a4fd44ec40bb807e273201bc037016b000c4ea40b1a2d2009a053caad1542140c55740a5847206ba015c741005502760c88cf080d701ac04e409582220782044c319045501fe25182ee80e72c5415c834f01b1017600181ac809b0a3c00440358dd6009c0018035007e021450c870f143e40449654035802228440348a7f000629f401a80730dd602b4002800b004e346468e8efb0d7e1aec53d8d131a3e1c14387871300be46e402680fb191630ca026c00314fa2a1402e8a82806b0044314805f009a000c31189a900e6028c3b180ad004e00d403f80df0e4613ec27e8d06806b083c01a87630ec2001400580110dc603f408f86e3000a034c158939b0f421e6404483cc8127071c67840898b2e19148d94085804e000c01f8a191df6285a01ac76300e6009c002855509c615742b18565006a04dc5ac8b55057a2d3a03fc027000a04dc06f4073800600440d34071829e0472037cd2d18ea0b346cd4067862e1b8c08f8b77032501863cf80d2809b000c062803f009a286202dca09007e28a202bc02700a7375465b404d897612e44ef404b810e009a021cd770586366a01fd0a9004d00c63c480d2804f0014001802714b500a60028e1d02321daa013c027000a02c4529402787a2034c018800514be009c0bc803f14c600a42818123073e1dec5f8833522c500fe01381790062001452f81e10051009e018800514be0f44013806501a600fc52e94bf14c6014ca1d85730aea296452a870f028100fe013800502da0f44069803114be00fc7a68a62807f002ca788c6514ae015c52a4031800a0d6401895e314c100c61ac800505fe0d64002803114a21cccaae8841108a22947ab93d721361bac2ba8a5528de3e9452e4031800a014c1b983591ff2009a014c027000a29642b980b101a6294c014908914c60e7c002942114a500a60028a5114b20e6400281b31e55009e0028a0c804306cc529833914c9007e013800f003e1a447fe83e6803f007c013800f133e008455885770052131406794a91fe2182435784b903a618f47048a390cb2017a014c00f0d662a7c2538e0b021e347a010c01f004e003c4cf8021005206d4018804d14fa00fc0258a78807f267c53e800f098a033ca548043007e12e40128dde809715dc3bb84a70096167a026c01f004e00848a5804c8063) (ReplayFast.packedGroup 5 0x32c0038097017a0064015800900c200b411c805d196d002604b80cb000e00ac05e8009043a009c00280d70f3e35946518c94803300ac00c82210013002403c40198056004411080190daa0a7a00cc221005600c40288019007a01d200cc007012e02b406580350dba1ae40188eb30442009c002844b0032365c6968d991aaa364c6c885dd0c721af4a8388b503e221346c185a32afe13ac0378b91004500660568097089602b401d8019010218ec017403b9bfe09b46b3402f8bba00bc73e8660806b0884008802b053d00c600380311b0e00ec01a8d9904f2355201dc007187631441368c36806b032c008822100560a7c36e86b9006a09cc70540358c76113c1398d4f0bbe50fc4df4031815a001c6cb8e1304e6313a015c031019600ac11c8109196d00ae018802b015a03dc62782731c2634ac1358d6a806300ac0658097000e365c0568109003900b60038d2d004e00140218d9b00de046c1648d83204a0b5404481848057032c04b80070ca202f407b810d00da00ac0168d2d1876364c2ef89c1089e26fc3f387db0d7a36646958d5503ea07c46ca8d830bd21804ad0402d821a0424016844f1a2500b604080cb000e025c32880f700d600b43f387db006a00c46234035986a09cc1358d4f1a563492016c0cb000e025c32880bd02120384050802d196d00ae0658007012e194408680f7017a0424070844b005600bc01a94ef0142020461d4035800e025c32880bd00d6334c3f387db00620152015c0071b22312c139826b1bfe34ac6b34025842e00ea003c08d018e02cc6f980bf00ca54b409981150122001c1488008800f0fbc003811323aa11bc5cb84dd003f013406e4015844601da007c0051b6a002a006c0271826300c1608bec8017001400580130b32003c29a806501ba02b45f885030e1e161c3d280c50efe00343a18367030a03cc038400d80260014007853501ba140c38780e7001a38c41cb858700ca02b43d2877f0f021dd45f883350f12007c013809b0e5a029c78c804f14e9003600780dd0a06003400283630056385c29a870f01ce004c012926d15ae011c03280ad00160f2403d80152a12023c03f402b800a003c29a80dd0a061c3c0738013004a49b42c380c50c4e2fc42718599019e0f2403d8367177601c2012c00301f206b2006c00f001a004a00fc013001e007c006c0dd17d6161429a84e30b32001400585030e1e019406281410f0203d400680490c1e1824015401f803e2734001800f004e037456b81ff07fe29f453b84b5011644bc44d401f8026003c29a8599000a03745f885030e1e161c062801f00821d0c1b38070803f0194036400f8006))) (q (ReplayFast.packedGroup 4 0x311c45a880f2afa07bc67b9486803300245db800d17f6000c66a831f1a25003e1368cbf1d66346410086bb0cbd0036002800d002204ec752800f07de0032007c011000e009c00289b10a760fac570400d800e001400181ad001a003c054853b1361003e0038cd3004e0014001805315c2021c371806716ee018c007801906e900360028363028a028a004c00d01460022006c01b00c900260658009001a3064013800518060b1c15d8bed1946304a00dc00d0012001c00280270022006c60c80cb18060b2416382bb185e2fb4655811b1ce5006e065801b000e03b4008401b801a006c0138d65013e325200dc79f01ad00361f5800c802b00141b8400d801a04040118005002a1b8c5bb800f05a90056006805d003600540254023804601740138015001a006c0294023801a006c00a80ff00ad006e002941a801b00540048027000a08741f5800d004a2c342dc801b16ee003c1bd400d801200540068bed004e300c1668c2f07d608743718b771842001c606800506e20c548464015800a005410e83eb06f500561f58029007200143138137001614d439f80150ed1002601582a90011006618a810480130024008802b0196009c00c805d0125006600480110056000c0d68019019602c200cc02b05520024008802b0196009c02e80c28013) (q (ReplayFast.packedGroup 3 0x1c6c004800c8027000c0078011001a0014003800b0e3603740108095026e3234004c05f0029001e0078011001a001401380c10036003c00680e10012001c5e98d83014602ac60c80691a8202041fb8dce8007003c0088013001e00440068027000a000c00b801914220d340d38cf10037017c1bd4019801e004400b800300660032007c00f00c9005e50e803f1501003e00f800d8192001c0068027000a03740078011136200743cf80e5013a34841658c62801f03740068bfb00122edc0138065001e30cc0718037015602ec67680170105003e3c480ab015a34740048bb7000e334c0068bfb196e003c68f8019088e) (ReplayFast.packedGroup 1 0x800f0156004c0918003001e00440138005000e002c38d8009015e1402004c003000a003c00880070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35653 : (runProg 6 (evenMask 217) (s35653,get4 s35653 0) p35653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h36 h64 h76 h78 h87 h88 h93 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,Z4885,Z1005,Z1005⟩,⟨(R u36 Z1742 36),(R Z6937 u30 30),(R u36 Z1742 36),(R u36 Z1742 36)⟩,⟨(R u113 Z2602 113),(R (R Z7832 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3718,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R Z5154 u14 14) u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2022,(R Z7248 u30 30),Z2022,Z2022⟩,Z2779⟩,⟨⟨(R u88 Z391 88),Z3886,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1358,Z5415,Z1358,Z1358⟩,⟨Z2203,(R Z7373 u16 16),Z2203,Z2203⟩,Z2971⟩,⟨⟨(R Z749 u16 16),Z4354,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z6697 u64 64) u128 128),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u109 Z2357 109),Z7595,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1034 88),(R (R Z5072 u14 14) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u36 Z1844 36),(R (R Z7015 u64 64) u128 128),(R u36 Z1844 36),(R u36 Z1844 36)⟩,Z2659⟩,⟨⟨Z270,Z3763,Z270,Z270⟩,⟨(R u88 Z1253 88),(R (R Z5178 u14 14) u78 78),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u36 Z2054 36),(R (R Z7292 u64 64) u128 128),(R u36 Z2054 36),(R u36 Z2054 36)⟩,Z2815⟩,⟨⟨Z455,(R (R Z4130 u14 14) u78 78),Z455,Z455⟩,⟨Z1395,Z5771,Z1395,Z1395⟩,⟨(R u107 Z2232 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2993⟩,⟨⟨Z823,Z4636,Z823,Z823⟩,⟨(R u23 Z1577 23),Z6754,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7692,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z5094 u14 14) u78 78),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u109 Z1925 109),Z7131,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z309,Z3827,Z309,Z309⟩,⟨Z1315,Z5206,Z1315,Z1315⟩,⟨Z2077,(R Z7321 u16 16),Z2077,Z2077⟩,(R Z2861 u64 64)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z4165 u14 14) u78 78),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1420,Z5843,Z1420,Z1420⟩,⟨(R u45 Z2300 45),(R (R Z7452 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z906,Z4732,Z906,Z906⟩,⟨Z1605,Z6812,Z1605,Z1605⟩,⟨(R u113 Z2512 113),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3255⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3672,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1139,(R (R Z5125 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1982,(R Z7186 u16 16),Z1982,Z1982⟩,Z2757⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨Z1342,Z5255,Z1342,Z1342⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z4186 u14 14) u78 78),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1443,Z6306,Z1443,Z1443⟩,⟨(R u109 Z2320 109),(R Z7531 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3080⟩,⟨⟨Z971,Z4786,Z971,Z971⟩,⟨(R u88 Z1653 88),(R (R Z6883 u64 64) u128 128),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u49 Z2530 49),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,(R (R Z5057 u14 14) u78 78),Z1017,Z1017⟩,⟨(R Z1778 u100 100),Z6961,(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u113 Z2613 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3724,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1241 88),(R (R Z5166 u14 14) u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2032,Z7254,Z2032,Z2032⟩,Z2783⟩,⟨⟨(R u88 Z396 88),Z3988,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1371,Z5503,Z1371,Z1371⟩,⟨(R u43 Z2216 43),(R Z7379 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2978⟩,⟨⟨Z755,Z4424,Z755,Z755⟩,⟨Z1558,(R (R Z6730 u64 64) u128 128),Z1558,Z1558⟩,⟨(R u109 Z2363 109),(R Z7600 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z5078 u14 14) u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u36 Z1853 36),(R (R Z7026 u64 64) u128 128),(R u36 Z1853 36),(R u36 Z1853 36)⟩,Z2672⟩,⟨⟨Z286,Z3773,Z286,Z286⟩,⟨(R u29 Z1267 29),(R (R Z5182 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2058,(R (R Z7298 u16 16) u30 30),Z2058,Z2058⟩,Z2821⟩,⟨⟨(R u12 Z474 12),(R (R Z4142 u14 14) u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1407,Z5777,Z1407,Z1407⟩,⟨(R u107 Z2237 107),Z7413,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2997⟩,⟨⟨(R Z827 u78 78),Z4680,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1582,(R (R Z6763 u64 64) u128 128),Z1582,Z1582⟩,⟨(R Z2482 u128 128),(R Z7697 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1124 88),(R (R Z5098 u14 14) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1950,(R (R Z7151 u64 64) u128 128),Z1950,Z1950⟩,(R u113 Z2720 113)⟩,⟨⟨Z330,Z3831,Z330,Z330⟩,⟨Z1322,Z5214,Z1322,Z1322⟩,⟨Z2084,(R Z7325 u16 16),Z2084,Z2084⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z4169 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1424,Z6070,Z1424,Z1424⟩,⟨(R u45 Z2308 45),(R (R Z7467 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3042 107)⟩,⟨⟨Z924,(R (R Z4755 u14 14) u78 78),Z924,Z924⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z6839 u30 30),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2516 113),Z7754,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3682,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u23 Z1159 23),(R (R Z5131 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1990,(R Z7193 u30 30),Z1990,Z1990⟩,Z2764⟩,⟨⟨Z366,Z3874,Z366,Z366⟩,⟨Z1346,Z5299,Z1346,Z1346⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7356 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2942⟩,⟨⟨(R u45 Z631 45),Z4204,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1450,(R (R Z6446 u64 64) u128 128),Z1450,Z1450⟩,⟨(R u109 Z2325 109),(R (R Z7556 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z985 u87 87),Z4810,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u88 Z1659 88),Z6910,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2551 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1026 88),(R (R Z5063 u14 14) u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1782,Z6988,Z1782,Z1782⟩,⟨Z2626,(R (R Z7848 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1245 88),(R (R Z5170 u14 14) u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2046,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2046,Z2046⟩,Z2787⟩,⟨⟨Z401,Z4020,Z401,Z401⟩,⟨Z1386,Z5595,Z1386,Z1386⟩,⟨(R u43 Z2223 43),(R Z7385 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2985⟩,⟨⟨Z772,Z4454,Z772,Z772⟩,⟨(R (R Z1568 u78 78) u93 93),Z6735,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7617 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1091 u87 87),(R (R Z5083 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u36 Z1860 36),(R Z7065 u16 16),(R u36 Z1860 36),(R u36 Z1860 36)⟩,(R Z2678 u100 100)⟩,⟨⟨Z296,Z3800,Z296,Z296⟩,⟨(R Z1302 u93 93),(R (R Z5186 u14 14) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u36 Z2062 36),(R Z7302 u16 16),(R u36 Z2062 36),(R u36 Z2062 36)⟩,(R Z2836 u87 87)⟩,⟨⟨Z505,(R (R Z4151 u14 14) u78 78),Z505,Z505⟩,⟨Z1411,Z5784,Z1411,Z1411⟩,⟨(R u107 Z2241 107),(R Z7435 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4696,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z6772 u16 16),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R Z2486 u128 128),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,(R (R Z5115 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1962,(R (R Z7171 u64 64) u128 128),Z1962,Z1962⟩,Z2734⟩,⟨⟨Z341,Z3848,Z341,Z341⟩,⟨Z1334,Z5219,Z1334,Z1334⟩,⟨Z2091,(R Z7330 u16 16),Z2091,Z2091⟩,(R u88 Z2870 88)⟩,⟨⟨(R u107 Z558 107),(R (R Z4173 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1428,Z6174,Z1428,Z1428⟩,⟨(R u45 Z2312 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3054⟩,⟨⟨Z932,(R (R Z4761 u14 14) u78 78),Z932,Z932⟩,⟨Z1625,Z6843,Z1625,Z1625⟩,⟨(R u113 Z2520 113),Z7764,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3321⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3688,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u23 Z1163 23),(R (R Z5135 u14 14) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1994,Z7217,Z1994,Z1994⟩,Z2771⟩,⟨⟨Z381,Z3878,Z381,Z381⟩,⟨Z1350,Z5342,Z1350,Z1350⟩,⟨(R Z2177 u44 44),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2177 u44 44),(R Z2177 u44 44)⟩,Z2953⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4252,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1460 u76 76),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2329,Z7583,Z2329,Z2329⟩,(R Z3103 u128 128)⟩,⟨⟨Z991,Z4865,Z991,Z991⟩,⟨(R u88 Z1668 88),(R (R Z6923 u16 16) u30 30),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2555 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,(R (R Z5068 u14 14) u78 78),Z1030,Z1030⟩,⟨(R u107 Z1828 107),(R (R Z7000 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2646⟩,⟨⟨Z257,Z3759,Z257,Z257⟩,⟨(R u88 (R Z1249 u87 87) 88),(R (R Z5174 u14 14) u78 78),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u36 Z2050 36),Z7281,(R u36 Z2050 36),(R u36 Z2050 36)⟩,(R u23 Z2802 23)⟩,⟨⟨(R u65 Z437 65),(R (R Z4122 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,Z5642,Z1390,Z1390⟩,⟨(R u107 Z2227 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2989⟩,⟨⟨Z776,Z4496,Z776,Z776⟩,⟨(R u29 Z1573 29),Z6742,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7631 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3191⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,(R (R Z5087 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1890,Z7101,Z1890,Z1890⟩,(R u49 Z2682 49)⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,⟨Z1307,(R (R Z5190 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u36 Z2066 36),(R Z7315 u16 16),(R u36 Z2066 36),(R u36 Z2066 36)⟩,Z2840⟩,⟨⟨(R Z509 u76 76),(R (R Z4159 u14 14) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1416 12),Z5818,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z7443 u64 64) u128 128),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4716,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1590 23),(R (R Z6792 u64 64) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2508 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1135 88),(R (R Z5121 u14 14) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1970,(R Z7178 u16 16),Z1970,Z1970⟩,Z2749⟩,⟨⟨(R Z349 u87 87),Z3860,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1338,Z5243,Z1338,Z1338⟩,⟨(R Z2098 u100 100),(R Z7345 u16 16),(R Z2098 u100 100),(R Z2098 u100 100)⟩,(R u88 Z2879 88)⟩,⟨⟨(R u12 Z573 12),(R (R Z4178 u14 14) u78 78),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1432 12),(R Z6254 u16 16),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2316 109),(R Z7513 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u23 Z941 23),(R (R Z4765 u14 14) u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z6865,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7772 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3327⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3712,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u23 Z1167 23),(R (R Z5150 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2017,Z7240,Z2017,Z2017⟩,Z2775⟩,⟨⟨(R u88 Z387 88),Z3882,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1354,Z5361,Z1354,Z1354⟩,⟨Z2199,(R (R Z7365 u16 16) u30 30),Z2199,Z2199⟩,Z2963⟩,⟨⟨Z724,Z4268,Z724,Z724⟩,⟨(R Z1464 u76 76),(R (R Z6626 u64 64) u128 128),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2334 45),(R Z7588 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z998,Z4878,Z998,Z998⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6930 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z7822 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,Z4888,Z1009,Z1009⟩,⟨Z1756,(R (R Z6945 u64 64) u128 128),Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z7833,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3719,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1238 88),(R (R Z5155 u14 14) u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2025,Z7251,Z2025,Z2025⟩,Z2780⟩,⟨⟨(R u88 Z393 88),(R (R Z3978 u14 14) u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1359,Z5451,Z1359,Z1359⟩,⟨Z2204,(R Z7374 u16 16),Z2204,Z2204⟩,Z2973⟩,⟨⟨Z750,Z4358,Z750,Z750⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z6698 u64 64) u128 128),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 Z2358 109),(R (R Z7596 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1035,(R (R Z5073 u14 14) u78 78),Z1035,Z1035⟩,⟨(R u36 Z1847 36),Z7016,(R u36 Z1847 36),(R u36 Z1847 36)⟩,Z2663⟩,⟨⟨(R Z272 u14 14),Z3764,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1254,(R (R Z5179 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u36 Z2055 36),(R Z7294 u16 16),(R u36 Z2055 36),(R u36 Z2055 36)⟩,Z2816⟩,⟨⟨Z459,(R (R Z4132 u14 14) u78 78),Z459,Z459⟩,⟨Z1397,Z5772,Z1397,Z1397⟩,⟨(R u107 Z2233 107),Z7400,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2994⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4640,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1579,Z6758,Z1579,Z1579⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7693,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z5095 u14 14) u78 78),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u109 Z1930 109),(R Z7142 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u23 Z310 23),Z3828,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1316,Z5207,Z1316,Z1316⟩,⟨Z2078,(R Z7322 u16 16),Z2078,Z2078⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z4166 u14 14) u78 78),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u12 Z1421 12),Z5857,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2301 45),(R Z7457 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3035 107)⟩,⟨⟨Z907,(R (R Z4751 u14 14) u78 78),Z907,Z907⟩,⟨Z1608,(R (R Z6817 u64 64) u128 128),Z1608,Z1608⟩,⟨(R u113 Z2513 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3675,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1140,(R (R Z5126 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1985,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1985,Z1985⟩,Z2759⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨Z1343,Z5257,Z1343,Z1343⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7353 u16 16) u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z4188 u14 14) u78 78),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1444,Z6310,Z1444,Z1444⟩,⟨(R u109 Z2322 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3093⟩,⟨⟨Z972,Z4793,Z972,Z972⟩,⟨Z1654,(R Z6901 u16 16),Z1654,Z1654⟩,⟨(R u49 Z2532 49),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R (R Z5058 u14 14) u78 78),Z1019,Z1019⟩,⟨(R Z1779 u100 100),(R Z6962 u30 30),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u113 Z2614 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1242 88),(R (R Z5167 u14 14) u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2041,Z7255,Z2041,Z2041⟩,Z2784⟩,⟨⟨Z397,Z4000,Z397,Z397⟩,⟨Z1375,Z5505,Z1375,Z1375⟩,⟨(R u43 Z2217 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2979⟩,⟨⟨Z756,Z4432,Z756,Z756⟩,⟨Z1560,Z6731,Z1560,Z1560⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7601 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R (R Z5080 u14 14) u78 78),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R u36 Z1856 36),(R (R Z7030 u64 64) u128 128),(R u36 Z1856 36),(R u36 Z1856 36)⟩,(R Z2675 u100 100)⟩,⟨⟨Z289,Z3774,Z289,Z289⟩,⟨Z1278,(R (R Z5183 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2059,(R Z7299 u16 16),Z2059,Z2059⟩,Z2827⟩,⟨⟨(R u12 Z475 12),(R (R Z4144 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1408,Z5779,Z1408,Z1408⟩,⟨(R u107 Z2238 107),(R Z7414 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2998⟩,⟨⟨(R Z828 u76 76),Z4684,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z6766 u16 16),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨Z2483,(R Z7699 u30 30),Z2483,Z2483⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1125 88),(R (R Z5099 u14 14) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1955,(R (R Z7157 u64 64) u128 128),Z1955,Z1955⟩,(R u113 Z2725 113)⟩,⟨⟨Z331,Z3832,Z331,Z331⟩,⟨Z1323,Z5215,Z1323,Z1323⟩,⟨Z2085,(R Z7327 u16 16),Z2085,Z2085⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R Z4170 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u12 Z1425 12),Z6072,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2309 45),(R (R Z7478 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z927,(R (R Z4756 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1621 u93 93),Z6840,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2517 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3683,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u23 Z1160 23),(R (R Z5132 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1991,Z7200,Z1991,Z1991⟩,Z2768⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3875,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1347,Z5306,Z1347,Z1347⟩,⟨Z2155,(R Z7358 u16 16),Z2155,Z2155⟩,Z2946⟩,⟨⟨(R u45 Z633 45),Z4224,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1452,Z6493,Z1452,Z1452⟩,⟨(R u109 Z2326 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z986,Z4812,Z986,Z986⟩,⟨(R u88 Z1662 88),Z6915,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2552 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1027 88),(R (R Z5065 u14 14) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1784,(R (R Z6991 u64 64) u128 128),Z1784,Z1784⟩,⟨Z2628,(R (R Z7850 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1246 88),(R (R Z5171 u14 14) u78 78),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2047,(R (R Z7271 u64 64) u128 128),Z2047,Z2047⟩,Z2795⟩,⟨⟨Z406,Z4032,Z406,Z406⟩,⟨Z1387,Z5611,Z1387,Z1387⟩,⟨(R u43 Z2224 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2986⟩,⟨⟨Z773,Z4458,Z773,Z773⟩,⟨(R (R Z1569 u78 78) u93 93),Z6737,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7622 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1093 u93 93),(R (R Z5084 u14 14) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R (R u36 Z1861 36) u44 44),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R u36 Z1861 36) u44 44),(R (R u36 Z1861 36) u44 44)⟩,(R Z2679 u100 100)⟩,⟨⟨(R Z297 u78 78),Z3810,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1304,(R (R Z5187 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2063,(R Z7303 u16 16),Z2063,Z2063⟩,(R Z2837 u87 87)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4152 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1412,Z5785,Z1412,Z1412⟩,⟨(R u107 Z2269 107),Z7436,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4700,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z6774 u16 16),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u49 Z2505 49),Z7707,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1132 88),(R (R Z5117 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1964,(R Z7173 u16 16),Z1964,Z1964⟩,Z2736⟩,⟨⟨Z344,Z3854,Z344,Z344⟩,⟨Z1335,Z5221,Z1335,Z1335⟩,⟨Z2095,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2095,Z2095⟩,Z2872⟩,⟨⟨(R Z559 u76 76),(R (R Z4174 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1429 12),(R Z6236 u16 16),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2313 109),(R Z7492 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3061⟩,⟨⟨Z933,(R (R Z4762 u14 14) u78 78),Z933,Z933⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z6847 u64 64) u128 128),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2521 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3324⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3707,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u23 Z1164 23),(R (R Z5136 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1995,Z7225,Z1995,Z1995⟩,Z2772⟩,⟨⟨(R u88 Z382 88),Z3879,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1351,Z5349,Z1351,Z1351⟩,⟨(R Z2178 u44 44),(R (R Z7362 u16 16) u30 30),(R Z2178 u44 44),(R Z2178 u44 44)⟩,Z2958⟩,⟨⟨(R u109 Z657 109),Z4262,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1461,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1461,Z1461⟩,⟨(R u45 Z2330 45),Z7584,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z992,Z4866,Z992,Z992⟩,⟨(R Z1674 u128 128),(R Z6925 u16 16),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2556 113),Z7818,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,(R (R Z5069 u14 14) u78 78),Z1031,Z1031⟩,⟨(R Z1833 u100 100),(R Z7001 u30 30),(R Z1833 u100 100),(R Z1833 u100 100)⟩,(R u36 Z2647 36)⟩,⟨⟨Z263,Z3760,Z263,Z263⟩,⟨(R u88 (R Z1250 u87 87) 88),(R (R Z5175 u14 14) u78 78),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2051,Z7285,Z2051,Z2051⟩,(R u23 Z2805 23)⟩,⟨⟨(R u65 Z440 65),(R (R Z4124 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,Z5669,Z1391,Z1391⟩,⟨(R u107 Z2228 107),(R Z7393 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2990⟩,⟨⟨Z811,Z4568,Z811,Z811⟩,⟨(R u29 (R u23 Z1574 23) 29),Z6746,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨Z2435,(R (R Z7632 u64 64) u128 128),Z2435,Z2435⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,(R (R Z5089 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u45 Z1892 45),(R (R Z7106 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u23 Z303 23),Z3818,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1309,(R (R Z5191 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u36 Z2067 36),(R Z7316 u16 16),(R u36 Z2067 36),(R u36 Z2067 36)⟩,Z2841⟩,⟨⟨(R Z510 u78 78),(R (R Z4160 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1417,Z5819,Z1417,Z1417⟩,⟨(R u45 Z2297 45),(R Z7444 u30 30),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4720,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,Z6795,Z1591,Z1591⟩,⟨(R u113 Z2509 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3658,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1136 88),(R (R Z5122 u14 14) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1979,(R (R Z7179 u16 16) u30 30),Z1979,Z1979⟩,Z2750⟩,⟨⟨(R Z350 u87 87),Z3861,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1339,Z5244,Z1339,Z1339⟩,⟨Z2099,(R Z7347 u16 16),Z2099,Z2099⟩,(R u88 Z2882 88)⟩,⟨⟨(R u12 Z579 12),(R (R Z4180 u14 14) u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1433 12),(R Z6270 u16 16),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2317 109),Z7514,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u23 Z953 23),(R (R Z4766 u14 14) u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z6868 u64 64) u128 128),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3328⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3713,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u23 Z1168 23),(R (R Z5151 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2018,Z7244,Z2018,Z2018⟩,Z2776⟩,⟨⟨Z388,Z3883,Z388,Z388⟩,⟨Z1355,Z5362,Z1355,Z1355⟩,⟨Z2200,(R (R Z7366 u16 16) u30 30),Z2200,Z2200⟩,Z2964⟩,⟨⟨(R Z746 u16 16),Z4308,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1465 u76 76),(R (R Z6628 u64 64) u128 128),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2335 45),Z7589,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z999,Z4879,Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7826 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1014 u24 24),Z4892,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1774,(R (R Z6958 u64 64) u128 128),Z1774,Z1774⟩,⟨(R u113 Z2604 113),Z7834,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3721,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1239 88),(R (R Z5156 u14 14) u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2028,Z7252,Z2028,Z2028⟩,Z2781⟩,⟨⟨Z394,(R (R Z3980 u14 14) u78 78),Z394,Z394⟩,⟨Z1360,Z5453,Z1360,Z1360⟩,⟨Z2205,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2205,Z2205⟩,Z2975⟩,⟨⟨Z752,Z4360,Z752,Z752⟩,⟨(R (R u29 Z1490 29) u30 30),Z6714,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 Z2360 109),(R Z7597 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1039,(R (R Z5075 u14 14) u78 78),Z1039,Z1039⟩,⟨(R u36 Z1849 36),Z7018,(R u36 Z1849 36),(R u36 Z1849 36)⟩,Z2665⟩,⟨⟨(R Z273 u14 14),Z3765,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u29 Z1255 29),(R (R Z5180 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u36 Z2056 36),(R Z7296 u16 16),(R u36 Z2056 36),(R u36 Z2056 36)⟩,Z2818⟩,⟨⟨(R u12 Z463 12),(R (R Z4138 u14 14) u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1403,Z5773,Z1403,Z1403⟩,⟨(R u107 Z2235 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2995⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4656,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u23 Z1580 23),Z6759,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2476,Z7695,Z2476,Z2476⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1122 88),(R (R Z5096 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1939,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1939,Z1939⟩,(R u113 Z2718 113)⟩,⟨⟨(R u23 Z320 23),Z3829,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1317,Z5209,Z1317,Z1317⟩,⟨Z2079,(R (R Z7323 u16 16) u30 30),Z2079,Z2079⟩,(R Z2863 u24 24)⟩,⟨⟨(R u43 Z531 43),(R (R Z4167 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1422,(R Z5993 u30 30),Z1422,Z1422⟩,⟨(R u45 Z2306 45),(R Z7459 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z908,(R (R Z4752 u14 14) u78 78),Z908,Z908⟩,⟨Z1617,Z6834,Z1617,Z1617⟩,⟨(R u113 Z2514 113),Z7749,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3677,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1141,(R (R Z5128 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1988,Z7191,Z1988,Z1988⟩,Z2762⟩,⟨⟨Z357,Z3868,Z357,Z357⟩,⟨Z1344,Z5274,Z1344,Z1344⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7354 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4194,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1446,Z6320,Z1446,Z1446⟩,⟨(R u109 Z2323 109),(R (R Z7545 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3094⟩,⟨⟨(R Z983 u87 87),Z4796,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u88 Z1656 88),Z6906,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2549 113),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1021 88),(R (R Z5060 u14 14) u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1780 u100 100),(R (R Z6970 u64 64) u128 128),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u113 Z2616 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3735,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 Z1243 88),(R (R Z5168 u14 14) u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2043,(R (R Z7256 u64 64) u128 128),Z2043,Z2043⟩,Z2785⟩,⟨⟨(R u88 Z398 88),Z4004,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1383,Z5507,Z1383,Z1383⟩,⟨(R u43 Z2221 43),(R Z7383 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2983⟩,⟨⟨Z758,Z4448,Z758,Z758⟩,⟨Z1563,Z6733,Z1563,Z1563⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5081 u14 14) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R (R u36 Z1858 36) u44 44),(R (R Z7033 u64 64) u128 128),(R (R u36 Z1858 36) u44 44),(R (R u36 Z1858 36) u44 44)⟩,Z2676⟩,⟨⟨(R Z294 u78 78),Z3794,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1284,(R (R Z5184 u14 14) u78 78),Z1284,Z1284⟩,⟨(R u36 Z2060 36),(R Z7300 u16 16),(R u36 Z2060 36),(R u36 Z2060 36)⟩,Z2830⟩,⟨⟨(R Z484 u14 14),(R (R Z4149 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1409,Z5782,Z1409,Z1409⟩,⟨(R u107 Z2239 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2999⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4688,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u29 Z1584 29),(R Z6769 u16 16),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R Z2484 u128 128),(R Z7700 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1129,(R (R Z5100 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1956,(R (R Z7162 u64 64) u128 128),Z1956,Z1956⟩,(R u113 Z2726 113)⟩,⟨⟨Z333,Z3842,Z333,Z333⟩,⟨Z1327,Z5216,Z1327,Z1327⟩,⟨Z2089,(R Z7328 u16 16),Z2089,Z2089⟩,Z2867⟩,⟨⟨(R u107 Z556 107),(R (R Z4171 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1426,(R (R Z6098 u64 64) u128 128),Z1426,Z1426⟩,⟨(R u45 Z2310 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z930,(R (R Z4758 u14 14) u78 78),Z930,Z930⟩,⟨(R (R Z1622 u87 87) u93 93),Z6841,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2518 113),Z7759,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3684,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u23 Z1161 23),(R (R Z5133 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1992,(R (R Z7201 u64 64) u128 128),Z1992,Z1992⟩,Z2769⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3876,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1348,Z5324,Z1348,Z1348⟩,⟨Z2175,(R Z7359 u16 16),Z2175,Z2175⟩,Z2947⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4232,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1454,(R (R Z6566 u64 64) u128 128),Z1454,Z1454⟩,⟨(R u109 Z2327 109),Z7578,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z988 u87 87),Z4863,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1663,(R (R Z6916 u64 64) u128 128),Z1663,Z1663⟩,⟨(R u113 Z2553 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1028 88),(R (R Z5066 u14 14) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u43 (R u36 Z1789 36) 43),Z6996,(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨(R u36 Z2634 36),(R (R Z7851 u64 64) u128 128),(R u36 Z2634 36),(R u36 Z2634 36)⟩⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨(R u88 Z1247 88),(R (R Z5172 u14 14) u78 78),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2048,Z7276,Z2048,Z2048⟩,(R u23 Z2796 23)⟩,⟨⟨(R u1 Z414 1),Z4044,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5614,Z1388,Z1388⟩,⟨(R (R u43 Z2225 43) u44 44),(R Z7388 u16 16),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,Z2987⟩,⟨⟨Z774,Z4460,Z774,Z774⟩,⟨(R (R Z1570 u78 78) u93 93),Z6738,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7626 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5085 u14 14) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R (R u36 Z1862 36) u44 44),(R (R Z7081 u64 64) u128 128),(R (R u36 Z1862 36) u44 44),(R (R u36 Z1862 36) u44 44)⟩,(R Z2680 u100 100)⟩,⟨⟨(R Z298 u78 78),Z3813,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1305 u93 93),(R (R Z5188 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2064,(R Z7305 u16 16),Z2064,Z2064⟩,(R Z2838 u87 87)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4157 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1413,Z5786,Z1413,Z1413⟩,⟨(R u107 Z2271 107),Z7440,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4704,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1588 29),(R Z6775 u16 16),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2506 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1133 88),(R (R Z5119 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1965,(R Z7175 u16 16),Z1965,Z1965⟩,Z2745⟩,⟨⟨(R Z347 u87 87),Z3858,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1336,Z5235,Z1336,Z1336⟩,⟨(R Z2096 u100 100),(R Z7343 u16 16),(R Z2096 u100 100),(R Z2096 u100 100)⟩,(R u88 Z2873 88)⟩,⟨⟨(R u12 Z567 12),(R (R Z4175 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1430 12),(R Z6250 u16 16),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2314 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3067⟩,⟨⟨Z934,(R (R Z4763 u14 14) u78 78),Z934,Z934⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨Z2522,(R (R Z7768 u64 64) u128 128),Z2522,Z2522⟩,Z3325⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3708,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u23 Z1165 23),(R (R Z5137 u14 14) u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1996,(R (R Z7226 u64 64) u128 128),Z1996,Z1996⟩,Z2773⟩,⟨⟨Z384,Z3880,Z384,Z384⟩,⟨Z1352,Z5353,Z1352,Z1352⟩,⟨(R Z2179 u44 44),(R (R Z7363 u16 16) u30 30),(R Z2179 u44 44),(R Z2179 u44 44)⟩,Z2959⟩,⟨⟨(R u109 Z659 109),Z4264,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1462 u76 76),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2331 45),Z7586,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3105⟩,⟨⟨Z993,Z4867,Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6926 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),Z7819,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1032 88),(R (R Z5070 u14 14) u78 78),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u36 Z1840 36),(R Z7005 u30 30),(R u36 Z1840 36),(R u36 Z1840 36)⟩,(R u36 Z2648 36)⟩,⟨⟨Z266,Z3761,Z266,Z266⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R Z5176 u14 14) u78 78),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2052,(R (R Z7286 u64 64) u128 128),Z2052,Z2052⟩,(R u23 Z2807 23)⟩,⟨⟨(R u65 Z446 65),(R (R Z4126 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z5671,Z1392,Z1392⟩,⟨(R u107 Z2229 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2991⟩,⟨⟨Z812,Z4572,Z812,Z812⟩,⟨(R u29 Z1575 29),(R (R Z6747 u64 64) u128 128),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7688 u30 30),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R (R Z5090 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u109 Z1918 109),Z7118,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u23 Z306 23),Z3823,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1310,(R (R Z5192 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u36 Z2068 36),(R Z7317 u16 16),(R u36 Z2068 36),(R u36 Z2068 36)⟩,Z2843⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4162 u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1418,Z5828,Z1418,Z1418⟩,⟨(R u45 Z2298 45),Z7449,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z894,Z4724,Z894,Z894⟩,⟨(R u23 Z1592 23),Z6800,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2510 113),(R Z7733 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3248⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1137 88),(R (R Z5123 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1980,(R Z7181 u16 16),Z1980,Z1980⟩,Z2754⟩,⟨⟨(R Z351 u87 87),Z3862,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1340,Z5248,Z1340,Z1340⟩,⟨(R Z2100 u100 100),(R Z7349 u16 16),(R Z2100 u100 100),(R Z2100 u100 100)⟩,(R u88 Z2885 88)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4182 u14 14) u78 78),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1440,(R Z6288 u16 16),Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z7517,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨Z960,(R (R Z4767 u14 14) u78 78),Z960,Z960⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z6873 u64 64) u128 128),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3335⟩⟩,⟨⟨⟨Z194,Z3715,Z194,Z194⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R Z5152 u14 14) u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2020,Z7246,Z2020,Z2020⟩,Z2777⟩,⟨⟨(R u88 Z389 88),Z3884,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1356,Z5379,Z1356,Z1356⟩,⟨Z2201,(R (R Z7368 u16 16) u30 30),Z2201,Z2201⟩,Z2965⟩,⟨⟨(R Z747 u16 16),Z4318,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z6650 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z7590,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z1003,Z4881,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6935,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z7829 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1016 88),Z4894,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1775,Z6960,Z1775,Z1775⟩,⟨(R u113 Z2605 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3722,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1240 88),(R (R Z5165 u14 14) u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2029,Z7253,Z2029,Z2029⟩,Z2782⟩,⟨⟨(R u88 Z395 88),Z3984,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1362,Z5491,Z1362,Z1362⟩,⟨Z2206,(R Z7377 u16 16),Z2206,Z2206⟩,Z2976⟩,⟨⟨Z753,Z4422,Z753,Z753⟩,⟨Z1556,Z6725,Z1556,Z1556⟩,⟨(R u109 Z2361 109),(R Z7599 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R (R Z5076 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u36 Z1850 36),(R (R Z7021 u64 64) u128 128),(R u36 Z1850 36),(R u36 Z1850 36)⟩,Z2669⟩,⟨⟨Z277,Z3767,Z277,Z277⟩,⟨(R u29 Z1266 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2057,(R Z7297 u16 16),Z2057,Z2057⟩,Z2819⟩,⟨⟨Z469,(R (R Z4140 u14 14) u78 78),Z469,Z469⟩,⟨Z1404,Z5776,Z1404,Z1404⟩,⟨(R u107 Z2236 107),Z7412,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2996⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4676,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u23 Z1581 23),Z6762,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2479,(R (R Z7696 u64 64) u128 128),Z2479,Z2479⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1123 88),(R (R Z5097 u14 14) u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1943,Z7149,Z1943,Z1943⟩,(R u113 Z2719 113)⟩,⟨⟨Z328,Z3830,Z328,Z328⟩,⟨Z1321,Z5210,Z1321,Z1321⟩,⟨Z2083,(R Z7324 u16 16),Z2083,Z2083⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u43 Z532 43),(R (R Z4168 u14 14) u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u12 Z1423 12),(R (R Z6026 u64 64) u128 128),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2307 45),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3041 107)⟩,⟨⟨Z920,(R (R Z4753 u14 14) u78 78),Z920,Z920⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z6838 u64 64) u128 128),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2515 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3680,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨Z1146,(R (R Z5130 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1989,Z7192,Z1989,Z1989⟩,Z2763⟩,⟨⟨Z360,Z3873,Z360,Z360⟩,⟨Z1345,Z5276,Z1345,Z1345⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7355 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨Z618,Z4196,Z618,Z618⟩,⟨Z1448,(R (R Z6346 u64 64) u128 128),Z1448,Z1448⟩,⟨(R u109 Z2324 109),(R (R Z7551 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3098⟩,⟨⟨(R Z984 u87 87),Z4801,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1657,Z6907,Z1657,Z1657⟩,⟨(R u113 Z2550 113),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1022 88),(R (R Z5061 u14 14) u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1781 u100 100),(R Z6983 u30 30),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u113 Z2617 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1244 88),(R (R Z5169 u14 14) u78 78),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2044,(R Z7263 u30 30),Z2044,Z2044⟩,Z2786⟩,⟨⟨(R u88 Z399 88),Z4012,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1385,Z5588,Z1385,Z1385⟩,⟨(R u43 Z2222 43),(R Z7384 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2984⟩,⟨⟨Z764,Z4450,Z764,Z764⟩,⟨(R (R Z1566 u78 78) u93 93),Z6734,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7611 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5082 u14 14) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R (R u36 Z1859 36) u44 44),(R (R Z7036 u64 64) u128 128),(R (R u36 Z1859 36) u44 44),(R (R u36 Z1859 36) u44 44)⟩,(R Z2677 u100 100)⟩,⟨⟨(R Z295 u78 78),Z3795,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1301 u93 93),(R (R Z5185 u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u36 Z2061 36),(R Z7301 u16 16),(R u36 Z2061 36),(R u36 Z2061 36)⟩,(R Z2835 u87 87)⟩,⟨⟨Z495,(R (R Z4150 u14 14) u78 78),Z495,Z495⟩,⟨Z1410,Z5783,Z1410,Z1410⟩,⟨(R u107 Z2240 107),Z7434,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4692,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1585 29),(R (R Z6770 u16 16) u30 30),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R Z2485 u128 128),(R Z7702 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1130,(R (R Z5101 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1959,(R (R Z7169 u64 64) u128 128),Z1959,Z1959⟩,Z2731⟩,⟨⟨Z335,Z3847,Z335,Z335⟩,⟨(R Z1330 u30 30),Z5218,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2090,(R Z7329 u16 16),Z2090,Z2090⟩,Z2869⟩,⟨⟨(R u107 Z557 107),(R (R Z4172 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u12 Z1427 12),(R Z6170 u16 16),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2311 45),(R (R Z7487 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3052⟩,⟨⟨Z931,(R (R Z4760 u14 14) u78 78),Z931,Z931⟩,⟨(R (R Z1624 u87 87) u93 93),Z6842,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2519 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3686,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u23 Z1162 23),(R (R Z5134 u14 14) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1993,Z7216,Z1993,Z1993⟩,Z2770⟩,⟨⟨Z380,Z3877,Z380,Z380⟩,⟨Z1349,Z5340,Z1349,Z1349⟩,⟨(R Z2176 u44 44),(R Z7360 u16 16),(R Z2176 u44 44),(R Z2176 u44 44)⟩,Z2952⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4236,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1457,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1457,Z1457⟩,⟨(R u109 Z2328 109),(R Z7579 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3102⟩,⟨⟨Z989,Z4864,Z989,Z989⟩,⟨(R u88 Z1665 88),(R Z6919 u16 16),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2554 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3510,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,(R (R Z5067 u14 14) u78 78),Z1029,Z1029⟩,⟨(R u107 Z1827 107),Z6997,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u36 Z2645 36)⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R u88 (R Z1248 u87 87) 88),(R (R Z5173 u14 14) u78 78),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2049,(R (R Z7277 u64 64) u128 128),Z2049,Z2049⟩,(R u23 Z2797 23)⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z5615,Z1389,Z1389⟩,⟨(R u107 Z2226 107),(R Z7390 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2988⟩,⟨⟨Z775,Z4464,Z775,Z775⟩,⟨Z1572,Z6741,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7629 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R Z5086 u14 14) u78 78),Z1095,Z1095⟩,⟨(R (R u36 Z1863 36) u44 44),(R (R Z7094 u64 64) u128 128),(R (R u36 Z1863 36) u44 44),(R (R u36 Z1863 36) u44 44)⟩,Z2681⟩,⟨⟨(R Z299 u78 78),Z3816,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1306 u93 93),(R (R Z5189 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2065,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2065,Z2065⟩,(R Z2839 u87 87)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4158 u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1414,Z5787,Z1414,Z1414⟩,⟨(R u107 Z2274 107),Z7442,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4712,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1589 23),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2507 113),Z7728,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1134 88),(R (R Z5120 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1967,(R Z7177 u16 16),Z1967,Z1967⟩,Z2748⟩,⟨⟨Z348,Z3859,Z348,Z348⟩,⟨Z1337,Z5242,Z1337,Z1337⟩,⟨(R Z2097 u100 100),(R (R Z7344 u16 16) u30 30),(R Z2097 u100 100),(R Z2097 u100 100)⟩,(R u88 Z2876 88)⟩,⟨⟨(R u12 Z568 12),(R (R Z4176 u14 14) u78 78),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1431,(R Z6252 u16 16),Z1431,Z1431⟩,⟨(R u109 Z2315 109),Z7512,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z936,(R (R Z4764 u14 14) u78 78),Z936,Z936⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6862 u64 64) u128 128),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7771 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3710,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u23 Z1166 23),(R (R Z5149 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1997,Z7238,Z1997,Z1997⟩,Z2774⟩,⟨⟨(R u88 Z385 88),Z3881,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1353,Z5360,Z1353,Z1353⟩,⟨Z2197,(R (R Z7364 u16 16) u30 30),Z2197,Z2197⟩,Z2962⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4266,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1463 u76 76),Z6616,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2332 45),(R (R Z7587 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z997,Z4876,Z997,Z997⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6928 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),Z7821,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3543,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1033 88),(R (R Z5071 u14 14) u78 78),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u36 Z1841 36),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u36 Z1841 36),(R u36 Z1841 36)⟩,Z2650⟩,⟨⟨(R Z268 u14 14),Z3762,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u88 (R Z1252 u87 87) 88),(R (R Z5177 u14 14) u78 78),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z2053,Z7288,Z2053,Z2053⟩,Z2808⟩,⟨⟨(R u65 Z449 65),(R (R Z4128 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,Z5697,Z1394,Z1394⟩,⟨(R u107 Z2230 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2992⟩,⟨⟨Z813,Z4584,Z813,Z813⟩,⟨(R u29 Z1576 29),(R Z6748 u16 16),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7689,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R (R Z5092 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u109 Z1924 109),(R Z7119 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u23 Z308 23),Z3826,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1311,Z5195,Z1311,Z1311⟩,⟨Z2069,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2069,Z2069⟩,Z2852⟩,⟨⟨Z512,(R (R Z4164 u14 14) u78 78),Z512,Z512⟩,⟨(R u12 Z1419 12),Z5839,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2299 45),Z7451,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z905,Z4728,Z905,Z905⟩,⟨Z1604,(R (R Z6805 u64 64) u128 128),Z1604,Z1604⟩,⟨(R u113 Z2511 113),(R Z7739 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3252⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨Z1138,(R (R Z5124 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1981,(R Z7184 u16 16),Z1981,Z1981⟩,Z2756⟩,⟨⟨(R Z352 u87 87),Z3863,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,⟨(R Z2101 u100 100),(R Z7350 u16 16),(R Z2101 u100 100),(R Z2101 u100 100)⟩,(R Z2887 u128 128)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4184 u14 14) u78 78),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1441,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1441,Z1441⟩,⟨(R u109 Z2319 109),(R (R Z7530 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨Z970,Z4780,Z970,Z970⟩,⟨Z1652,(R (R Z6877 u64 64) u128 128),Z1652,Z1652⟩,⟨(R u49 Z2529 49),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u23 Z1171 23) u24 24),(R (R Z5153 u14 14) u78 78),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z2021,(R (R Z7247 u64 64) u128 128),Z2021,Z2021⟩,Z2778⟩,⟨⟨Z390,Z3885,Z390,Z390⟩,⟨Z1357,Z5405,Z1357,Z1357⟩,⟨Z2202,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2202,Z2202⟩,Z2970⟩,⟨⟨(R Z748 u16 16),Z4322,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u29 Z1487 29) u30 30),(R (R Z6685 u64 64) u128 128),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u109 Z2356 109),Z7593,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z1004,Z4884,Z1004,Z1004⟩,⟨Z1731,Z6936,Z1731,Z1731⟩,⟨(R u49 Z2591 49),(R (R Z7831 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35653 ok35653)
