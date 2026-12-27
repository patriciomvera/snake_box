import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s22806 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 900803496814116888) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 6493992585651732906004) (lf 128107132035269) (lf 128107132035269)) (lf 7449960491)) (node (node (lf 756688309476966532) (lf 13086851100) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62126769446953) (lf 1008898681950552104) (lf 62126769446953) (lf 62126769446953)) (node (lf 679955) (lf 7010564478907416199204) (lf 679955) (lf 679955)) (lf 7852679219)) (node (node (lf 2080563219) (lf 136349643374616) (lf 2080563219) (lf 2080563219)) (node (lf 3825655833) (lf 102263037722682) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 882808885621522488) (lf 761883) (lf 761883)) (lf 8523620417)) (node (node (lf 123705863954585) (lf 12483280954) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823216672799) (lf 7674593206973476683784) (lf 69823216672799) (lf 69823216672799)) (lf 7315693637) (lf 3522869))) (node (node (node (lf 1597587) (lf 3178881) (lf 1597587) (lf 1597587)) (node (lf 1053944578863022218) (lf 123151745138716) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1053955576127045770) (lf 8707664924895688933396) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16175177963)) (node (node (lf 11476885643) (lf 1080956277062393896) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 8855446054063609479208) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002018649834406036) (lf 6936741474914936373286) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523817079)) (node (node (lf 10330573011789929414664) (lf 92369580261406) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399019) (lf 1080987063388209228) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056347) (lf 8781532987974186729532) (lf 2056347) (lf 2056347)) (lf 3178761)) (node (node (lf 1466531) (lf 13825065036) (lf 1466531) (lf 1466531)) (node (lf 35738222010417) (lf 8560136001704948105224) (lf 35738222010417) (lf 35738222010417)) (lf 7449944167) (lf 3178821))) (node (node (node (lf 11074117765) (lf 12885450816) (lf 11074117765) (lf 11074117765)) (node (lf 15906349221) (lf 1080980466318344220) (lf 15906349221) (lf 15906349221)) (node (lf 114912858300559) (lf 846766900637040676) (lf 114912858300559) (lf 114912858300559)) (lf 1080995317913796814)) (node (node (lf 9961593105863866925062) (lf 1080971125838446656) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825508373) (lf 1008911876090232878) (lf 3825508373) (lf 3825508373)) (node (lf 2023635) (lf 1044928579018096682) (lf 2023635) (lf 2023635)) (lf 136905708437736)) (node (node (lf 1946378259) (lf 116559507521576) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029098) (lf 846758099376635924) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1843423) (lf 3440925)) (node (node (lf 1035927981128999074) (lf 15033417824) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1613893) (lf 7010609501709550452748) (lf 1613893) (lf 1613893)) (lf 66527500738633) (lf 3424597))) (node (node (node (lf 13355835527) (lf 1597566) (lf 13355835527) (lf 13355835527)) (node (lf 34637770743847) (lf 9150404802561591132190) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843434569) (lf 103364830920760) (lf 62127843434569) (lf 62127843434569)) (lf 7584194609)) (node (node (lf 1946361877) (lf 116561319805012) (lf 1946361877) (lf 1946361877)) (node (lf 93696104703966975552176150) (lf 8264979114614571089974) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973286937) (lf 8781496952580097933360) (lf 5973286937) (lf 5973286937)) (lf 137455329968348)) (node (node (lf 10478164998020038557708) (lf 102266795671606) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738356244511) (lf 1071972722408276028) (lf 35738356244511) (lf 35738356244511)) (lf 1990885) (lf 3162407)) (node (node (lf 26940786647049) (lf 819738698689396760) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 1044913185855307790) (lf 15503843527) (lf 15503843527)) (lf 128108474212521) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 8560081976655523119240) (lf 83571340050456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668971721) (lf 7010501419716539875348) (lf 128107668971721) (lf 128107668971721)) (lf 15906726059)) (node (node (lf 900812294652502148) (lf 131954482479132) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1369155863667154984) (lf 819747499614322728) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1728659) (lf 1062939679261130788) (lf 1728659) (lf 1728659)) (lf 9224480056519836713138)) (node (node (lf 10671562903) (lf 376860) (lf 10671562903) (lf 10671562903)) (node (lf 31339772715033) (lf 7822320312737077985344) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827037) (lf 1071960072789655608) (lf 1827037) (lf 1827037)) (lf 7584096321)) (node (node (lf 123156108132504) (lf 116561118134336) (lf 123156108132504) (lf 123156108132504)) (node (lf 106115691372703) (lf 792708304966385672) (lf 106115691372703) (lf 106115691372703)) (lf 6778560549) (lf 3506487))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (node (lf 15906250923) (lf 100064014286876) (lf 15906250923) (lf 15906250923)) (node (lf 44535388872717) (lf 1071938082557067284) (lf 44535388872717) (lf 44535388872717)) (lf 1974509)) (node (node (lf 42333143932939) (lf 116561319460910) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825623077) (lf 1080956278002286632) (lf 3825623077) (lf 3825623077)) (node (lf 729111) (lf 855775192826708006) (lf 729111) (lf 729111)) (lf 16712130791)) (node (node (lf 10330573028832560971784) (lf 105563719991326) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94905178124558541550665770) (lf 9150666047623862812768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321741) (lf 8707908141265799938108) (lf 6510321741) (lf 6510321741)) (lf 3178765)) (node (node (lf 15369314469) (lf 16643981388) (lf 15369314469) (lf 15369314469)) (node (lf 106115691421873) (lf 7674728314962298044424) (lf 106115691421873) (lf 106115691421873)) (lf 16040927463) (lf 3408201))) (node (node (node (lf 13221798021) (lf 13826023502) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877965000844) (lf 756691601904173086) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 131405532717199) (lf 91270202982438) (lf 131405532717199) (lf 131405532717199)) (lf 1974385)) (node (node (lf 113259295359110) (lf 107215269642304) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852236837) (lf 1008916274136809518) (lf 7852236837) (lf 7852236837)) (node (lf 1630359) (lf 8560136020396645777450) (lf 1630359) (lf 1630359)) (lf 136905574121688)) (node (node (lf 10671579283) (lf 11275321384) (lf 10671579283) (lf 10671579283)) (node (lf 1548349) (lf 1004399484933111844) (lf 1548349) (lf 1548349)) (lf 12986944728738600517712) (lf 3359007)) (node (node (lf 1384489) (lf 756688302966538264) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 8707709956493916209164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 108807456308923179341512744) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 878301993096364056) (lf 40133852209157) (lf 40133852209157)) (node (lf 61027123585067) (lf 9150422816960100646942) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192781) (lf 936852087324147772) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107241)) (node (node (lf 117108257235091) (lf 131954482593904) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 900819989488533558) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 846774590507515954) (lf 16711885013) (lf 16711885013)) (lf 1126034063100707004)) (node (node (lf 10551960982613777399822) (lf 116560447045686) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956087) (lf 6936606350433440595976) (lf 69823350956087) (lf 69823350956087)) (lf 1892547) (lf 3162411)) (node (node (lf 57727112224777) (lf 1116976278525034520) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 8560136005003482988558) (lf 57729259987013) (lf 57729259987013)) (lf 136904835670185) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1008898681950502940) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 6936723450620822208532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846250155)) (node (node (lf 2885804043) (lf 1008913529518686238) (lf 2885804043) (lf 2885804043)) (node (lf 132504104607913) (lf 8265006128515753967656) (lf 132504104607913) (lf 132504104607913)) (node (lf 102762089264516544363790356) (lf 7231970443788607258660) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712114419)) (node (node (lf 12282159251) (lf 13422362652) (lf 12282159251) (lf 12282159251)) (node (lf 3825541145) (lf 9150593972437638709312) (lf 3825541145) (lf 3825541145)) (node (lf 1810587) (lf 7674701321951836094524) (lf 1810587) (lf 1810587)) (lf 3195139)) (node (node (lf 1335331) (lf 12885934144) (lf 1335331) (lf 1335331)) (node (lf 864796144299327646) (lf 7674647250169005228040) (lf 864796144299327646) (lf 864796144299327646)) (lf 15638241445) (lf 3440955))) (node (node (node (lf 4630618117) (lf 10940039198) (lf 4630618117) (lf 4630618117)) (node (lf 15906201741) (lf 1008911876090232860) (lf 15906201741) (lf 15906201741)) (node (lf 100344237589254090412032012) (lf 8560136008302017871892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826572574767)) (node (node (lf 9887797112474035109892) (lf 864791194952532022) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4094058517) (lf 1116992771199516718) (lf 4094058517) (lf 4094058517)) (node (lf 974871) (lf 7674692302657953431590) (lf 974871) (lf 974871)) (lf 2039929)) (node (node (lf 119307817394313) (lf 116558836432926) (lf 119307817394313) (lf 119307817394313)) (node (lf 105016045559963) (lf 950362884595482632) (lf 105016045559963) (lf 105016045559963)) (lf 6241755165) (lf 3162383)) (node (node (lf 30239724216359) (lf 136353267253326) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115624304800) (lf 9002947931467330224136) (lf 106115624304800) (lf 106115624304800)) (lf 16577847527) (lf 3375437))) (node (node (node (lf 2617319431) (lf 14228676692) (lf 2617319431) (lf 2617319431)) (node (lf 34637904994347) (lf 837756396002197534) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092566125297806) (lf 846770199171924010) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946225)) (node (node (lf 1204243) (lf 1080973874818842696) (lf 1204243) (lf 1204243)) (node (lf 11363716797751540088852) (lf 1080980466318344238) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 6510288981) (lf 6936777509209513541680) (lf 6510288981) (lf 6510288981)) (lf 2056435)) (node (node (lf 12550627467) (lf 13422362670) (lf 12550627467) (lf 12550627467)) (node (lf 4362575901) (lf 122607358115888) (lf 4362575901) (lf 4362575901)) (lf 1013431976714698912) (lf 3490079)) (node (node (lf 57727112241189) (lf 864774695634042904) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026930679425286276) (lf 846764700405825550) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 136905372803303) (lf 3391835))) (node (node (node (lf 9740205152082650513412) (lf 107212987154460) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 8265042151815214858270) (lf 61026049777679) (lf 61026049777679)) (node (lf 132506252353743) (lf 1098981673909780540) (lf 132506252353743) (lf 132506252353743)) (lf 132507057856721)) (node (node (lf 116558434312338) (lf 92369177608216) (lf 116558434312338) (lf 116558434312338)) (node (lf 855784546461073558) (lf 1008906380545622070) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272217) (lf 1098976173398360114) (lf 15101272217) (lf 15101272217)) (lf 8523800687)) (node (node (lf 105014166282383) (lf 12214845494) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148527) (lf 666607515399782408) (lf 34638576148527) (lf 34638576148527)) (lf 1925283) (lf 3326251)) (node (node (lf 57728185999369) (lf 837753098675372056) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 738678309751390228) (lf 57729259970569) (lf 57729259970569)) (lf 9150634525732254580904) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 105557411610652) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443753096) (lf 801722101290909716) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13429734148749317144652)) (node (node (lf 13624254603) (lf 878307491728326696) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 1008898681950797864) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206549) (lf 8781496945983028166692) (lf 134705007206549) (lf 134705007206549)) (lf 136905641205973)) (node (node (lf 6715326495144419672198) (lf 15033171996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023577) (lf 1116998269160849472) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728715) (lf 9002866895261339729980) (lf 1728715) (lf 1728715)) (lf 3318163)) (node (node (lf 417827) (lf 123158724870216) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 1044909887320424456) (lf 1581121) (lf 1581121)) (lf 16443547845) (lf 3408193))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (node (lf 12685025421) (lf 123151745384476) (lf 12685025421) (lf 12685025421)) (node (lf 100948774286038799349235726) (lf 747687708834709540) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 110620845065368920025317422)) (node (node (lf 43432789794823) (lf 107214866989114) (lf 43432789794823) (lf 43432789794823)) (node (lf 7852154901) (lf 1080966172666970158) (lf 7852154901) (lf 7852154901)) (node (lf 1777863) (lf 8560226090190170095654) (lf 1777863) (lf 1777863)) (lf 113643491687329514818043960)) (node (node (lf 972861642219094152) (lf 10604232734) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001528610987) (lf 1004407180038225934) (lf 138001528610987) (lf 138001528610987)) (lf 794719) (lf 3424537)) (node (node (lf 88859811120682653817520134) (lf 136353669906516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 6936714439023520940044) (lf 581699) (lf 581699)) (lf 15503777959) (lf 3440975))) (node (node (node (lf 11208302727) (lf 16644595832) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 86869874688030) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 1044931881311469616) (lf 44535523156041) (lf 44535523156041)) (lf 7584194665)) (node (node (lf 12013707411) (lf 13087260748) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 123153758814254) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288969) (lf 7231970450385677025328) (lf 6510288969) (lf 6510288969)) (lf 16846250171)) (node (node (lf 10478164980977407000588) (lf 15033172014) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581245) (lf 127558314950712) (lf 1581245) (lf 1581245)) (lf 876647) (lf 3227941)) (node (node (lf 31338833174537) (lf 6715326495137909162008) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 6936741461720796839950) (lf 5302198343) (lf 5302198343)) (lf 128108608430249) (lf 3318163))) (node (node (node (lf 92919001325703) (lf 100066497314844) (lf 92919001325703) (lf 92919001325703)) (node (lf 1450033) (lf 819747494782418984) (lf 1450033) (lf 1450033)) (node (lf 131956429430990) (lf 6936741473815424745508) (lf 131956429430990) (lf 131956429430990)) (lf 1085498367919587504)) (node (node (lf 1677910035) (lf 105563317338136) (lf 1677910035) (lf 1677910035)) (node (lf 1107989974220062870) (lf 8265042167208377647162) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9150593986187708924056) (lf 8781496953679609561138) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 8523817057)) (node (node (lf 8191210140627843104910) (lf 116560715481146) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216705583) (lf 936836692550746120) (lf 69823216705583) (lf 69823216705583)) (lf 1876069) (lf 3244337)) (node (node (lf 97318121824393) (lf 7822284261949826400280) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527523827993837576) (lf 882793497827508244) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7449976939) (lf 3244397))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 128104984289417) (lf 1008889885857775640) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455598217) (lf 6567779561946705330196) (lf 114912455598217) (lf 114912455598217)) (lf 16040960235)) (node (node (lf 900803497552822404) (lf 116559171977244) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1369129474381430824) (lf 1080956277062221864) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1745107) (lf 8781451909986754379812) (lf 1745107) (lf 1745107)) (lf 16443662515)) (node (node (lf 2080563207) (lf 10201579544) (lf 2080563207) (lf 2080563207)) (node (lf 8120639543) (lf 927843786276061242) (lf 8120639543) (lf 8120639543)) (node (lf 614427) (lf 936852081955274808) (lf 614427) (lf 614427)) (lf 8121098337)) (node (node (lf 123708011454623) (lf 109964048269376) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216607263) (lf 8560036922513145774088) (lf 69823216607263) (lf 69823216607263)) (lf 7315693605) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3211649) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879669925) (lf 131948911902748) (lf 11879669925) (lf 11879669925)) (node (lf 59928551710789) (lf 9002812830075578630164) (lf 59928551710789) (lf 59928551710789)) (lf 1941739)) (node (node (lf 13624500363) (lf 1080971124227833896) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376418857106) (lf 9150593959243499175976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002017000365523092) (lf 6936768496512700645414) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147447)) (node (node (lf 10330573028832560988180) (lf 10603577374) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 33539064487979) (lf 123153758814284) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956932425629850) (lf 8560226102284798001212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227913)) (node (node (lf 1351717) (lf 14227767372) (lf 1351717) (lf 1351717)) (node (lf 4362575929) (lf 8707709954294892953608) (lf 4362575929) (lf 4362575929)) (lf 7047274535) (lf 3227973))) (node (node (node (lf 13221601413) (lf 13087801408) (lf 13221601413) (lf 13221601413)) (node (lf 15906152589) (lf 1080987063388209180) (lf 15906152589) (lf 15906152589)) (node (lf 114912858267791) (lf 1044925284241702948) (lf 114912858267791) (lf 114912858267791)) (lf 131957436268750)) (node (node (lf 113810124955787) (lf 1116998271643877440) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852204069) (lf 1080969471201902638) (lf 7852204069) (lf 7852204069)) (node (lf 1728663) (lf 7010609518202224869418) (lf 1728663) (lf 1728663)) (lf 136905708437720)) (node (node (lf 1946378251) (lf 123156577386536) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029082) (lf 846758100181942292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1827023) (lf 3473693)) (node (node (lf 1035920284480454790) (lf 136355548954736) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 46734412161093) (lf 7231970430594467725324) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642281) (lf 3473749))) (node (node (node (lf 11208417415) (lf 89620398440472) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 819742002056183838) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192783) (lf 104464342564920) (lf 62128917192783) (lf 62128917192783)) (lf 7584161873)) (node (node (lf 46731190542357) (lf 1080987068958376032) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 837769594705231926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 8707908134668730171440) (lf 8120901657) (lf 8120901657)) (lf 137455329968316)) (node (node (lf 1302559) (lf 105565330604086) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 1071979319478042684) (lf 69823350956091) (lf 69823350956091)) (lf 1876163) (lf 3211559)) (node (node (lf 57727649128485) (lf 954846689523777560) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503777927) (lf 7010609502809062080526) (lf 15503777927) (lf 15503777927)) (lf 136905372803273) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 1008889887871205400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311039013001) (lf 9002749779680795328532) (lf 119311039013001) (lf 119311039013001)) (lf 16846282987)) (node (node (lf 1138699) (lf 13087260700) (lf 1138699) (lf 1138699)) (node (lf 12953460905) (lf 8264979106917989695528) (lf 12953460905) (lf 12953460905)) (node (lf 1744981) (lf 1071946878650089508) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 10268893319) (lf 12214255644) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 9150485886046581620800) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 1098981670956531768) (lf 1810643) (lf 1810643)) (lf 1729448235124916288)) (node (node (lf 1008911880453079192) (lf 123158187999296) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105015911309471) (lf 6936768480020026228744) (lf 105015911309471) (lf 105015911309471)) (lf 15906709733) (lf 3277113))) (node (node (node (lf 4630585349) (lf 1335324) (lf 4630585349) (lf 4630585349)) (node (lf 12684976293) (lf 102263037575196) (lf 12684976293) (lf 12684976293)) (node (lf 59928820162573) (lf 1098959680723943444) (lf 59928820162573) (lf 59928820162573)) (lf 1941733)) (node (node (lf 42333143932933) (lf 123156241842222) (lf 42333143932933) (lf 42333143932933)) (node (lf 3825623061) (lf 1116985075021316136) (lf 3825623061) (lf 3825623061)) (node (lf 680007) (lf 1044926379994841126) (lf 680007) (lf 680007)) (lf 16712130743)) (node (node (lf 88520954929301) (lf 109961766567966) (lf 88520954929301) (lf 88520954929301)) (node (lf 94905178124558541550665754) (lf 1080987064327864416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321693) (lf 8781695117560772362300) (lf 6510321693) (lf 6510321693)) (lf 3195149)) (node (node (lf 15369281669) (lf 1032268) (lf 15369281669) (lf 15369281669)) (node (lf 106115691421857) (lf 8560226073697495678984) (lf 106115691421857) (lf 106115691421857)) (lf 16577798375) (lf 3424585))) (node (node (node (lf 7231862348606289805445) (lf 14227767331) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877562298508) (lf 6862945487022662680606) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131405532684431) (lf 846768000148668454) (lf 131405532684431) (lf 131405532684431)) (lf 62129856946281)) (node (node (lf 113260302033034) (lf 109964249628744) (lf 113260302033034) (lf 113260302033034)) (node (lf 7852236821) (lf 123151745384494) (lf 7852236821) (lf 7852236821)) (node (lf 2023575) (lf 8707709972986590625834) (lf 2023575) (lf 2023575)) (lf 2056315)) (node (node (lf 10671579275) (lf 12214255662) (lf 10671579275) (lf 10671579275)) (node (lf 4362575931) (lf 122606552809508) (lf 4362575931) (lf 4362575931)) (lf 123709890896033) (lf 3408159)) (node (node (lf 26940786663461) (lf 83565970948120) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 8781496932788888633356) (lf 117111478853765) (lf 117111478853765)) (lf 108807751456828358694338600) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 954870333587488792) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049810447) (lf 837756400565698590) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192777) (lf 1044938478381236284) (lf 62128917192777) (lf 62128917192777)) (lf 132507192074449)) (node (node (lf 117108257235077) (lf 136352529105016) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418983) (lf 1008906378532192310) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 855781789896474674) (lf 14564368537) (lf 14564368537)) (lf 134156258083004)) (node (node (lf 10551960982613777367054) (lf 123157516910646) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356146207) (lf 7674476113383164837896) (lf 35738356146207) (lf 35738356146207)) (lf 1892515) (lf 3195179)) (node (node (lf 31339370061833) (lf 83571339804696) (lf 31339370061833) (lf 31339370061833)) (node (lf 40136939708425) (lf 8707709957593427836942) (lf 40136939708425) (lf 40136939708425)) (lf 9150666052579048063176) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 10994520702000933650442) (lf 1080956277062172700) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8560226109437932765320) (lf 6567833605142233874452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15772246187)) (node (node (lf 9597722763) (lf 1080971123556745246) (lf 9597722763) (lf 9597722763)) (node (lf 131954281685160) (lf 8855301938875533361192) (lf 131954281685160) (lf 131954281685160)) (node (lf 102762974726248130400632852) (lf 7674692301558441803812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662549)) (node (node (lf 10671546503) (lf 622620) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 1008911878103760960) (lf 8120639513) (lf 8120639513)) (node (lf 1827019) (lf 8560145037491505184828) (lf 1827019) (lf 1827019)) (lf 3219847)) (node (node (lf 303139) (lf 13422395464) (lf 303139) (lf 303139)) (node (lf 105565935583390) (lf 846751500763332616) (lf 105565935583390) (lf 105565935583390)) (lf 16443613413) (lf 3506491))) (node (node (node (lf 2483200005) (lf 13087522846) (lf 2483200005) (lf 2483200005)) (node (lf 12685025445) (lf 1080969471201902620) (lf 12685025445) (lf 12685025445)) (node (lf 1695823) (lf 8707709960891962720276) (lf 1695823) (lf 1695823)) (lf 62129856700463)) (node (node (lf 1207006483456303108) (lf 1008913531129298998) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 7852236851) (lf 100064014286894) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038938879508502) (lf 8560136018197622521894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8121131113)) (node (node (lf 720660063086346376) (lf 123155906297886) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916399648939) (lf 1004406080123928584) (lf 103916399648939) (lf 103916399648939)) (lf 15101305045) (lf 3293455)) (node (node (lf 88858040197222780681601030) (lf 13825458254) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115624206496) (lf 6936615359831718608908) (lf 106115624206496) (lf 106115624206496)) (lf 16040911047) (lf 3457357))) (node (node (node (lf 2617368583) (lf 15033720928) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349391) (lf 864777994169073694) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 1071950180540858410) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7584211049)) (node (node (lf 1543675923) (lf 113262784528460) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950965997588) (lf 116556688949294) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 5973385289) (lf 846773490995888176) (lf 5973385289) (lf 5973385289)) (lf 2056427)) (node (node (lf 837756402512576650) (lf 622638) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953559227) (lf 1044957720908464176) (lf 12953559227) (lf 12953559227)) (lf 1013431976446263456) (lf 3522847)) (node (node (lf 31339370061863) (lf 83567984214040) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 6936714440123032567822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132506789404841) (lf 3440987))) (node (node (node (lf 79791760605869319544422404) (lf 92369915805724) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61027123585039) (lf 900806795349000222) (lf 61027123585039) (lf 61027123585039)) (node (lf 132506252353737) (lf 6272640672762163413028) (lf 132506252353737) (lf 132506252353737)) (lf 132507057856689)) (node (node (lf 116558232961156) (lf 10200924184) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107989974220161190) (lf 8265006138411358617658) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885001) (lf 7010609522600271380530) (lf 16711885001) (lf 16711885001)) (lf 8523735103)) (node (node (lf 105014032031887) (lf 105565599039546) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 6936642379230459625480) (lf 34638576148511) (lf 34638576148511)) (lf 1990851) (lf 3359023)) (node (node (lf 97318121824421) (lf 8264979098121896673304) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 801728704534691860) (lf 57729796874249) (lf 57729796874249)) (lf 9150666052579047833768) (lf 3342697)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 109955994992668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302231115) (lf 6936777493816350752788) (lf 5302231115) (lf 5302231115)) (lf 1639371844329750604)) (node (node (lf 10403045515) (lf 900827139132686376) (lf 10403045515) (lf 10403045515)) (node (lf 133603213631667) (lf 1080956277062467624) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 9002857874867945439268) (lf 134704470204565) (lf 134704470204565)) (lf 16443547861)) (node (node (lf 1253401) (lf 16107044892) (lf 1253401) (lf 1253401)) (node (lf 66524279021593) (lf 1008916274136842312) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056403) (lf 7674728343549600366652) (lf 2056403) (lf 2056403)) (lf 3326211)) (node (node (lf 1351843) (lf 131954818023496) (lf 1351843) (lf 1351843)) (node (lf 35738356228145) (lf 7010609499510527197192) (lf 35738356228145) (lf 35738356228145)) (lf 16443547813) (lf 3440961))) (node (node (node (lf 11074084997) (lf 13087752250) (lf 11074084997) (lf 11074084997)) (node (lf 15906349233) (lf 131948912148508) (lf 15906349233) (lf 15906349233)) (node (lf 100949364644900102929465358) (lf 792723705108496420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192090831)) (node (node (lf 43433863667727) (lf 954868685058244672) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094107685) (lf 1116994970222805038) (lf 4094107685) (lf 4094107685)) (node (lf 2023641) (lf 6936768498711723900970) (lf 2023641) (lf 2023641)) (lf 136905775554793)) (node (node (lf 972865490711134344) (lf 102265856147496) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 102816351084699) (lf 1004417075643023374) (lf 102816351084699) (lf 102816351084699)) (lf 778319) (lf 3522841)) (node (node (lf 127005875314855) (lf 14228111444) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 6936723446222775697420) (lf 1614019) (lf 1614019)) (lf 9076870068535266164902) (lf 3457359))) (node (node (node (lf 13355786375) (lf 1032227) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 7379517371482252951582) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412365) (lf 97867272749106) (lf 53331750412365) (lf 53331750412365)) (lf 62129722695761)) (node (node (lf 12013723795) (lf 1008919579315667022) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 1117024657037197358) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120967257) (lf 7674692308155511570480) (lf 8120967257) (lf 8120967257)) (lf 16846332141)) (node (node (lf 10478164998020038606868) (lf 16107044910) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 855787288863948860) (lf 1564735) (lf 1564735)) (lf 106994141370981130044981282) (lf 3260709)) (node (node (lf 57728185999399) (lf 8264852997332330070040) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217785703672605851654) (lf 6936768483318561112078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136905372803301) (lf 3375457))) (node (node (node (lf 110511187370119) (lf 107214597963804) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622121) (lf 837761893560336424) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080987069898670280) (lf 6936768495413189017636) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1085498367919390896)) (node (node (lf 2080579607) (lf 109961363914776) (lf 2080579607) (lf 2080579607)) (node (lf 9076653868811560468630) (lf 900822188511789114) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 9002857882564526833714) (lf 778333) (lf 778333)) (lf 8523817025)) (node (node (lf 8191210140627843072142) (lf 123157785346106) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216705567) (lf 6936714436824497684488) (lf 69823216705567) (lf 69823216705567)) (lf 7315726437) (lf 3391797)) (node (node (lf 128104984289447) (lf 900803493458673688) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 1044923084413141012) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7315742763) (lf 3309933))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 792726454291169416) (lf 1080947480969445400) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107668906181) (lf 738671706507608084) (lf 128107668906181) (lf 128107668906181)) (lf 16846266603)) (node (node (lf 900812293645844612) (lf 116561319460892) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11216124835161333678120) (lf 92367432826920) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1728707) (lf 9002812838871671652388) (lf 1728707) (lf 1728707)) (lf 16577880243)) (node (node (lf 3691241495) (lf 10603446300) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558569) (lf 1008908579568877626) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007643) (lf 1044938474622779448) (lf 1007643) (lf 1007643)) (lf 8121098305)) (node (node (lf 123708011454617) (lf 12885524544) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691405495) (lf 6936741458422261956616) (lf 106115691405495) (lf 106115691405495)) (lf 7852564549) (lf 3408183))) (node (node (node (lf 1089541) (lf 3244417) (lf 1089541) (lf 1089541)) (node (lf 12685025451) (lf 136347495284764) (lf 12685025451) (lf 12685025451)) (node (lf 42336231399437) (lf 846758097833099284) (lf 42336231399437) (lf 42336231399437)) (lf 16175177957)) (node (node (lf 7453250302387237781643) (lf 107213659029544) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 1008898683964227624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778329) (lf 801731996895559718) (lf 778329) (lf 778329)) (lf 8523800631)) (node (node (lf 84628054252196339615170568) (lf 100066161770526) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638576115755) (lf 1117024657037197388) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810525) (lf 8707800054874742849596) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 10773348921001831055364) (lf 15033172044) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362543153) (lf 8781496930589865377800) (lf 4362543153) (lf 4362543153)) (lf 7449927719) (lf 3342661))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (node (lf 846773498378748044) (lf 1117024657037197340) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 131405666967695) (lf 1098968479770247204) (lf 131405666967695) (lf 131405666967695)) (lf 131957436235982)) (node (node (lf 86871016292486) (lf 1116999922857476160) (lf 86871016292486) (lf 86871016292486)) (node (lf 7852204053) (lf 1116998268757737518) (lf 7852204053) (lf 7852204053)) (node (lf 2023647) (lf 7231970447087142141994) (lf 2023647) (lf 2023647)) (lf 1121531563521933528)) (node (node (lf 3959660571) (lf 131952670539816) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 950363984912433172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1826975) (lf 3490077)) (node (node (lf 8486322021408760414342) (lf 16107159664) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412128261) (lf 7674692288364302270476) (lf 46734412128261) (lf 46734412128261)) (lf 66527500509225) (lf 3490133))) (node (node (node (lf 13356032135) (lf 107212584484888) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 7084387480700872769566) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 127554087092280) (lf 53331750395977) (lf 53331750395977)) (lf 7584161841)) (node (node (lf 5704458261) (lf 1117015865977405536) (lf 5704458261) (lf 5704458261)) (node (lf 105015642841255) (lf 864791189114060854) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 8781695110963702595632) (lf 15101272277) (lf 15101272277)) (lf 137455329837244)) (node (node (lf 10551960965571011592206) (lf 109963377180726) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356211759) (lf 1071972722945146948) (lf 35738356211759) (lf 35738356211759)) (lf 1925351) (lf 3227943)) (node (node (lf 31338833158153) (lf 1008889885857529880) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486430125394151096454) (lf 7231970431693979353102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905372803241) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 1044931881915957384) (lf 864783491727163420) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035209) (lf 6567788569145960087572) (lf 128107132035209) (lf 128107132035209)) (lf 16040943819)) (node (node (lf 1006739467) (lf 954870333990141982) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 837761898123837480) (lf 16174686377) (lf 16174686377)) (node (lf 64327135043605) (lf 1098968476816965668) (lf 64327135043605) (lf 64327135043605)) (lf 7852679253)) (node (node (lf 12282175639) (lf 12482723868) (lf 12282175639) (lf 12282175639)) (node (lf 4362543129) (lf 1080969471202000960) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 1099008059235991608) (lf 1810635) (lf 1810635)) (lf 3162371)) (node (node (lf 123158188531870) (lf 131954281152576) (lf 123158188531870) (lf 123158188531870)) (node (lf 864796144299327646) (lf 7674638242969750470664) (lf 864796144299327646) (lf 864796144299327646)) (lf 16443580645) (lf 3359035))) (node (node (node (lf 1409392645) (lf 548892) (lf 1409392645) (lf 1409392645)) (node (lf 11476967565) (lf 105558217064476) (lf 11476967565) (lf 11476967565)) (node (lf 59928551661581) (lf 7010609506107596963860) (lf 59928551661581) (lf 59928551661581)) (lf 1957999)) (node (node (lf 9887797112474035109892) (lf 10939777070) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7852204083) (lf 864791188308672558) (lf 7852204083) (lf 7852204083)) (node (lf 679959) (lf 7010609516003201613862) (lf 679959) (lf 679959)) (lf 16577880247)) (node (node (lf 88520954929289) (lf 10603823134) (lf 88520954929289) (lf 88520954929289)) (node (lf 94905178124558541550600218) (lf 1117015861346893920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 8781713131959281877052) (lf 6241820749) (lf 6241820749)) (lf 3244301)) (node (node (lf 1026913085091496068) (lf 116562057658446) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691323553) (lf 8707800026287440527368) (lf 106115691323553) (lf 106115691323553)) (lf 15638257863) (lf 3457353))) (node (node (node (lf 1105927) (lf 14228414548) (lf 1105927) (lf 1105927)) (node (lf 1062952877964951692) (lf 8264898036627138740254) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8781650092566125297862) (lf 1044926383753330726) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584211053)) (node (node (lf 113260302033030) (lf 927851487487967304) (lf 113260302033030) (lf 113260302033030)) (node (lf 7852040213) (lf 8456339502) (lf 7852040213) (lf 7852040213)) (node (lf 9076798002143725928598) (lf 8781496949281563050026) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523833403)) (node (node (lf 12550660251) (lf 12482723886) (lf 12550660251) (lf 12550660251)) (node (lf 35738222026781) (lf 1044957720103157796) (lf 35738222026781) (lf 35738222026781)) (lf 1013431976714764496) (lf 3440927)) (node (node (lf 31338833174565) (lf 819738698689249304) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276696404162) (lf 6936642382528994508814) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 108807751488355205487591464) (lf 3539287))) (node (node (node (lf 9740061028098481635332) (lf 1080971123154092056) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 34637770711055) (lf 864777994974527518) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573321) (lf 1062952876890751036) (lf 123709085573321) (lf 123709085573321)) (lf 132507192074417)) (node (node (lf 83572884127876) (lf 10200776728) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015642742935) (lf 100064014467126) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 1044932977064607794) (lf 15101272265) (lf 15101272265)) (lf 8523833455)) (node (node (lf 86441664369572064459407374) (lf 131953610063926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956079) (lf 6936615357632695353352) (lf 69823350956079) (lf 69823350956079)) (lf 1990891) (lf 3244331)) (node (node (lf 57728186064937) (lf 8264961083723387158552) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259986953) (lf 8781496933888400261134) (lf 57729259986953) (lf 57729259986953)) (lf 9150666052579048063144) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 10994736881380318601250) (lf 92367432777756) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8560262138234951729288) (lf 792714902036152340) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9224444023324234301610)) (node (node (lf 10403029131) (lf 107212987940894) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 9150449844055423057960) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 8560136017098110894116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16712114405)) (node (node (lf 12282224791) (lf 13825064988) (lf 12282224791) (lf 12282224791)) (node (lf 35737953443865) (lf 9150666030031676768320) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 8707718990081450033212) (lf 2056415) (lf 2056415)) (lf 3252619)) (node (node (lf 319523) (lf 113263120072776) (lf 319523) (lf 319523)) (node (lf 105565935550622) (lf 855758700152291336) (lf 105565935550622) (lf 105565935550622)) (lf 15906676933) (lf 3522875))) (node (node (node (lf 4630814725) (lf 1335342) (lf 4630814725) (lf 4630814725)) (node (lf 11879620749) (lf 105561572507676) (lf 11879620749) (lf 11879620749)) (node (lf 61028331806735) (lf 9002857866071852417044) (lf 61028331806735) (lf 61028331806735)) (lf 69826438324303)) (node (node (lf 9463480452) (lf 100066497904694) (lf 9463480452) (lf 9463480452)) (node (lf 3422855189) (lf 864793387331960878) (lf 3422855189) (lf 3422855189)) (node (lf 1777875) (lf 8707709970787567370278) (lf 1777875) (lf 1777875)) (lf 8121131065)) (node (node (lf 7969714099905612644488) (lf 131951999451166) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911276715) (lf 950373879711924232) (lf 105015911276715) (lf 105015911276715)) (lf 1843421) (lf 3375385)) (node (node (lf 88859811120685952419553314) (lf 123159530176596) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115489988768) (lf 6936642381429482881036) (lf 106115489988768) (lf 106115489988768)) (lf 16040911015) (lf 3359055))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060971) (lf 1008893184392413214) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092016033906830) (lf 96767761121328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584211025)) (node (node (lf 10134659219) (lf 116561319460940) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1080987063388209198) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 1044931877552980016) (lf 8120901717) (lf 8120901717)) (lf 2056379)) (node (node (lf 33537050976269) (lf 13825065006) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559227) (lf 122607492333618) (lf 12953559227) (lf 12953559227)) (lf 843877) (lf 3178789)) (node (node (lf 26940786663433) (lf 1008889885857382424) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026937276495052932) (lf 747675607227482126) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 136904835915977) (lf 3490139))) (node (node (node (lf 9740205152083657170950) (lf 10939121692) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 91276186993368266130636814) (lf 86869874933790) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123159329751240) (lf 6936723459416915230756) (lf 123159329751240) (lf 123159329751240)) (lf 132506789224625)) (node (node (lf 116558434312324) (lf 100065759117336) (lf 116558434312324) (lf 116558434312324)) (node (lf 1107989974220161174) (lf 9150449853951027707962) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564270233) (lf 7674692309255023198258) (lf 14564270233) (lf 14564270233)) (lf 115457101795695841518534718)) (node (node (lf 8191075032088930599054) (lf 109963645616186) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705591) (lf 7674512142180183867400) (lf 69823216705591) (lf 69823216705591)) (lf 1597603) (lf 3178801)) (node (node (lf 92919941079177) (lf 9150422813661565763608) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 87970862792724) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9150666052578913616040) (lf 3178861)))) (node (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 5100650524) (lf 12550758539) (lf 12550758539)) (node (lf 15772278987) (lf 7010564470111323176980) (lf 15772278987) (lf 15772278987)) (lf 1639370194860933196)) (node (node (lf 11476787339) (lf 1008913530189774888) (lf 11476787339) (lf 11476787339)) (node (lf 837769598262853778) (lf 92367433072680) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834406084) (lf 8560226089090658467876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1117027414004498644)) (node (node (lf 31337759285257) (lf 16643981340) (lf 31337759285257) (lf 31337759285257)) (node (lf 94300641436780481776779288) (lf 109959619117128) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 2056395) (lf 8560172059089269456956) (lf 2056395) (lf 2056395)) (lf 3350935)) (node (node (lf 1368227) (lf 136352864600136) (lf 1368227) (lf 1368227)) (node (lf 4362592313) (lf 7231970428395444469768) (lf 4362592313) (lf 4362592313)) (lf 15369543845) (lf 3522881))) (node (node (node (lf 13221568645) (lf 12885426211) (lf 13221568645) (lf 13221568645)) (node (lf 15906250893) (lf 136347495530524) (lf 15906250893) (lf 15906250893)) (node (lf 100949364644900102929432590) (lf 801730904363253796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192058063)) (node (node (lf 9961448981879698046982) (lf 954870336271843392) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4094107669) (lf 102263037575214) (lf 4094107669) (lf 4094107669)) (node (lf 1777815) (lf 801734195918815274) (lf 1777815) (lf 1777815)) (lf 136905641238745)) (node (node (lf 972865490711117960) (lf 105564391079976) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 138001260109995) (lf 950356288330924052) (lf 138001260109995) (lf 138001260109995)) (lf 1040479) (lf 3375389)) (node (node (lf 127005875298439) (lf 131956428636256) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630403) (lf 6936768482219049484300) (lf 1630403) (lf 1630403)) (lf 1908841) (lf 3375445))) (node (node (node (lf 10134610055) (lf 1335422) (lf 10134610055) (lf 10134610055)) (node (lf 61027123601455) (lf 819741998700740638) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843434573) (lf 846774597218435122) (lf 62127843434573) (lf 62127843434573)) (lf 62129722695729)) (node (node (lf 7748434236364146507923) (lf 1008922877850550356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 131949851967534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288921) (lf 8560136023695180660784) (lf 6510288921) (lf 6510288921)) (lf 16443613405)) (node (node (lf 10478164998020038606860) (lf 16643981358) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738356244535) (lf 1062965523153518652) (lf 35738356244535) (lf 35738356244535)) (lf 1892581) (lf 3309861)) (node (node (lf 57727112241161) (lf 711652312464211992) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 6936777490517815869454) (lf 13893181639) (lf 13893181639)) (lf 132506789388457) (lf 3408225))) (node (node (node (lf 110511187370117) (lf 102265520603164) (lf 110511187370117) (lf 110511187370117)) (node (lf 62125695688745) (lf 864783491727212584) (lf 62125695688745) (lf 62125695688745)) (node (lf 131956429430984) (lf 801730897383931940) (lf 131956429430984) (lf 131956429430984)) (lf 1085497268139327664)) (node (node (lf 1677910023) (lf 116558433779736) (lf 1677910023) (lf 1677910023)) (node (lf 4362543159) (lf 1008908577555447866) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 9003056040948131495986) (lf 761931) (lf 761931)) (lf 8523751521)) (node (node (lf 8191210140077751713934) (lf 131953878499386) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638307647519) (lf 7674584199774221926408) (lf 34638307647519) (lf 34638307647519)) (lf 7047258149) (lf 3424565)) (node (node (lf 128104447402121) (lf 8265042148516679974936) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 1062937482922655764) (lf 128106595147973) (lf 128106595147973)) (lf 8255299691) (lf 3342701))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 1044931881915957412) (lf 1116976278525280280) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128106595131529) (lf 6936714443421567451156) (lf 128106595131529) (lf 128106595131529)) (lf 15906726091)) (node (node (lf 900812294652502150) (lf 123158389325852) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1369155862660497448) (lf 6863008542915004121128) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1990867) (lf 846766893926121508) (lf 1990867) (lf 1990867)) (lf 16846315699)) (node (node (lf 10268893331) (lf 11274616860) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558553) (lf 900825483691229248) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 1062952873400696888) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8120967233)) (node (node (lf 105563922088088) (lf 113262583201856) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115691405471) (lf 7674611221371986198536) (lf 106115691405471) (lf 106115691405471)) (lf 7852564517) (lf 3424567))) (node (node (node (lf 872488965) (lf 105564055560256) (lf 872488965) (lf 872488965)) (node (lf 11879669901) (lf 8456093724) (lf 11879669901) (lf 11879669901)) (node (lf 59928820162629) (lf 855765297222058004) (lf 59928820162629) (lf 59928820162629)) (lf 16175177957)) (node (node (lf 1155085) (lf 105564055535662) (lf 1155085) (lf 1155085)) (node (lf 4094107699) (lf 9150666016837537234984) (lf 4094107699) (lf 4094107699)) (node (lf 729159) (lf 846767993437749286) (lf 729159) (lf 729159)) (lf 16712130803)) (node (node (lf 10330573028832560988168) (lf 102265185058846) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94902964506261946789871642) (lf 131949851967564) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510321749) (lf 8781587031169715273788) (lf 6510321749) (lf 6510321749)) (lf 3326217)) (node (node (lf 11342749829) (lf 16107044940) (lf 11342749829) (lf 11342749829)) (node (lf 11806208975238779568176) (lf 7674701293364533772296) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 6912794663) (lf 3342663))) (node (node (node (lf 13221666949) (lf 1597516) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877965000868) (lf 131949851967516) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 113813078204559) (lf 765703206855852070) (lf 113813078204559) (lf 113813078204559)) (lf 131407344877774)) (node (node (lf 927828394254614662) (lf 105564056043584) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4093943829) (lf 105561572507694) (lf 4093943829) (lf 4093943829)) (node (lf 2023623) (lf 7674692304856976687146) (lf 2023623) (lf 2023623)) (lf 136905708339416)) (node (node (lf 3959676955) (lf 136350717116456) (lf 3959676955) (lf 3959676955)) (node (lf 9224218816401005428890) (lf 122608298491966) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1843297) (lf 3522845)) (node (node (lf 1035927981061849222) (lf 16644030584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 8560136003903971360780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 108807751488355205487820840) (lf 3539285))) (node (node (node (lf 1122313) (lf 89620398587928) (lf 1122313) (lf 1122313)) (node (lf 34637770743823) (lf 8264979101420431556638) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843418185) (lf 134151156957240) (lf 62127843418185) (lf 62127843418185)) (lf 7583965233)) (node (node (lf 5704491029) (lf 123158389571680) (lf 5704491029) (lf 5704491029)) (node (lf 105015642841239) (lf 8265042165009354391606) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368585) (lf 8781713125362212110384) (lf 14564368585) (lf 14564368585)) (lf 137454792966332)) (node (node (lf 10551960982613777399830) (lf 12214435894) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356211743) (lf 1071979320820219984) (lf 35738356211743) (lf 35738356211743)) (lf 1990887) (lf 3326247)) (node (node (lf 57728185999397) (lf 1080947480969199640) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 7674692289463813898254) (lf 1646665) (lf 1646665)) (lf 132506789159081) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 1044931881915941000) (lf 92364077334556) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262142083443769540) (lf 747678905762365460) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943787)) (node (node (lf 2885787659) (lf 1008895937332641822) (lf 2885787659) (lf 2885787659)) (node (lf 16174817457) (lf 864783492532666408) (lf 16174817457) (lf 16174817457)) (node (lf 102762974726248130400632900) (lf 7010609514903689986084) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121131093)) (node (node (lf 10671546515) (lf 12885426204) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 8855446067257749012544) (lf 8120705081) (lf 8120705081)) (node (lf 2056413) (lf 7231979464182001549372) (lf 2056413) (lf 2056413)) (lf 3187075)) (node (node (lf 123158188531864) (lf 136352327729216) (lf 123158188531864) (lf 123158188531864)) (node (lf 105565935583414) (lf 6936777487219280986120) (lf 105565935583414) (lf 105565935583414)) (lf 15638241477) (lf 3391803))) (node (node (node (lf 2483134469) (lf 1597468) (lf 2483134469) (lf 2483134469)) (node (lf 15906201765) (lf 954868679756480540) (lf 15906201765) (lf 15906201765)) (node (lf 100344827939109294114947140) (lf 7231970434992514236436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826572574799)) (node (node (lf 1207006482449645572) (lf 13087260718) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4094058533) (lf 1008906378532012078) (lf 4094058533) (lf 4094058533)) (node (lf 581655) (lf 7231970444888118886438) (lf 581655) (lf 581655)) (lf 16577781943)) (node (node (lf 88520954912905) (lf 113260301500446) (lf 88520954912905) (lf 88520954912905)) (node (lf 105016045559987) (lf 1117024657439916144) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241820701) (lf 9003074060844199149628) (lf 6241820701) (lf 6241820701)) (lf 3293453)) (node (node (lf 1368103) (lf 131955220676686) (lf 1368103) (lf 1368103)) (node (lf 106115624304816) (lf 8781587002582412951560) (lf 106115624304816) (lf 106115624304816)) (lf 15638257831) (lf 3539273))) (node (node (node (lf 1006706695) (lf 14227767363) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349415) (lf 756691607272882206) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 1071947981517602854) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856946257)) (node (node (lf 927828394254614662) (lf 1008916280780783688) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11363716799950966112276) (lf 1008922871206674478) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1777753) (lf 801737494453698608) (lf 1777753) (lf 1777753)) (lf 8255332411)) (node (node (lf 12550627475) (lf 12885426222) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 1004417077522071594) (lf 4094124061) (lf 4094124061)) (lf 1013431976714764448) (lf 3473695)) (node (node (lf 22542605918217) (lf 837753097467166744) (lf 22542605918217) (lf 22542605918217)) (node (lf 954873085387358340) (lf 7010429358823966933006) (lf 954873085387358340) (lf 954873085387358340)) (lf 108807751488355205353373736) (lf 3359067))) (node (node (node (lf 9740205143286557491204) (lf 107212585287704) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61027123585063) (lf 864777998329970718) (lf 61027123585063) (lf 61027123585063)) (node (lf 132505178595529) (lf 1071960076145508412) (lf 132505178595529) (lf 132505178595529)) (lf 132507191877809)) (node (node (lf 954846693886673028) (lf 86871619387416) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322663) (lf 8265069186607118663734) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 1071954575231483954) (lf 16711950553) (lf 16711950553)) (lf 8523833407)) (node (node (lf 88521357615247) (lf 136351656640566) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956063) (lf 7674485120582419595272) (lf 69823350956063) (lf 69823350956063)) (lf 1925315) (lf 3309867)) (node (node (lf 57727649128457) (lf 819738703521300504) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 8781505941087655018510) (lf 44535120437257) (lf 44535120437257)) (lf 8855486620552901755048) (lf 3228009)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 10994736874783047434250) (lf 102258474074140) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8560262142083443769480) (lf 6936768486617095995412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1639371844329750628)) (node (node (lf 11476770955) (lf 878301994170105896) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 864783495888109608) (lf 3959873587) (lf 3959873587)) (node (lf 134704738771093) (lf 8707709969688055742500) (lf 134704738771093) (lf 134704738771093)) (lf 16712114389)) (node (node (lf 12282159239) (lf 14227767324) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 1080969472141819968) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826971) (lf 8781505966376422457404) (lf 1826971) (lf 1826971)) (lf 3293443)) (node (node (lf 352291) (lf 116561655005256) (lf 352291) (lf 352291)) (node (lf 105015844192414) (lf 936823494652919816) (lf 105015844192414) (lf 105015844192414)) (lf 15906676901) (lf 3350935))) (node (node (node (lf 9463472261) (lf 1597486) (lf 9463472261) (lf 9463472261)) (node (lf 15906250917) (lf 1080973869248479260) (lf 15906250917) (lf 15906250917)) (node (lf 100949364644900102929465414) (lf 8781505944386189901844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826438094895)) (node (node (lf 1171471) (lf 107214598553654) (lf 1171471) (lf 1171471)) (node (lf 7852154917) (lf 1008908577555300398) (lf 7852154917) (lf 7852154917)) (node (lf 1827033) (lf 8781496947082539794470) (lf 1827033) (lf 1827033)) (lf 8121032761)) (node (node (lf 972865490711134356) (lf 136350046027806) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015911211163) (lf 1004417075240370184) (lf 105015911211163) (lf 105015911211163)) (lf 1810645) (lf 3408153)) (node (node (lf 88859811084653856798556166) (lf 131955623329876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 846764700271607820) (lf 565315) (lf 565315)) (lf 16577781927) (lf 3408207))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994343) (lf 1080950779504082974) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 846773497706807344) (lf 1712209) (lf 1712209)) (lf 7584210993)) (node (node (lf 10403094675) (lf 123158389325900) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 1117015860944044078) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 7010609521500759752752) (lf 5973385241) (lf 5973385241)) (lf 16846315707)) (node (node (lf 10478020865789331144716) (lf 14227767342) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548475) (lf 116011630624824) (lf 1548475) (lf 1548475)) (lf 876645) (lf 3195173)) (node (node (lf 57727649128487) (lf 1080947480969052184) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 6936723447322287325198) (lf 1630279) (lf 1630279)) (lf 136904835915945) (lf 3539291))) (node (node (node (lf 9740205152083657170948) (lf 13086605340) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 91277957880799342247591950) (lf 1008893186406088734) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131955422773448) (lf 7674593222366639472676) (lf 131955422773448) (lf 131955422773448)) (lf 1085498367919587536)) (node (node (lf 1237015) (lf 102264782405656) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 864793391492759610) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711884953) (lf 8707709977384637136946) (lf 16711884953) (lf 16711884953)) (lf 8523817073)) (node (node (lf 8191210140627843104918) (lf 12482871354) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576082975) (lf 846764700003172360) (lf 34638576082975) (lf 34638576082975)) (lf 8929278100447367282850) (lf 3211569)) (node (node (lf 128104447402149) (lf 837753102030815256) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 846764700808478740) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1925227) (lf 3195245)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 15772115115) (lf 116553870065692) (lf 15772115115) (lf 15772115115)) (node (lf 13893197963) (lf 8560090972305744085012) (lf 13893197963) (lf 13893197963)) (lf 1639371844329701452)) (node (node (lf 13624270987) (lf 1080956277062172707) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376620322978) (lf 8855392010868080934952) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8117540287063797563540) (lf 9003074047650059616292) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023543)) (node (node (lf 10330428896601853558792) (lf 1032220) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 1008916276150272072) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 8707746011679214305340) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 1400995) (lf 13422805064) (lf 1400995) (lf 1400995)) (node (lf 4362592305) (lf 7674692286165279014920) (lf 4362592305) (lf 4362592305)) (lf 1892455) (lf 3547567))) (node (node (node (lf 10000375941) (lf 12886237248) (lf 10000375941) (lf 10000375941)) (node (lf 12684927117) (lf 8456339484) (lf 12684927117) (lf 12684927117)) (node (lf 100949364644899552838074382) (lf 90170691354660) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 131957436268774)) (node (node (lf 9961593097067773902854) (lf 1080969474624847936) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 7852236857) (lf 954868679756480558) (lf 7852236857) (lf 7852236857)) (node (lf 1728711) (lf 846770192461004842) (lf 1728711) (lf 1728711)) (lf 1121531563521933528)) (node (node (lf 2080612379) (lf 11274911784) (lf 2080612379) (lf 2080612379)) (node (lf 7010609527555859234970) (lf 116008409301012) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 778271) (lf 3391773)) (node (node (lf 819747502366670982) (lf 136354475212896) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1663171) (lf 846753699786588172) (lf 1663171) (lf 1663171)) (lf 66527500755017) (lf 3391829))) (node (node (node (lf 11208351879) (lf 1032259) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 8264961087021922041886) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412361) (lf 1098976176351641650) (lf 53331750412361) (lf 53331750412361)) (lf 7584194641)) (node (node (lf 1220629) (lf 1080980471888609364) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 136347898544174) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 8707709976285125509168) (lf 8120901705) (lf 8120901705)) (lf 16443613373)) (node (node (lf 85837127663780156267462668) (lf 1032238) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738356244527) (lf 1062972120223285308) (lf 35738356244527) (lf 35738356244527)) (lf 1925349) (lf 3326245)) (node (node (lf 31339370061861) (lf 8855193843688383250456) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 846754799298215950) (lf 15503794375) (lf 15503794375)) (lf 136904835899561) (lf 3440993))) (node (node (node (lf 110512261243017) (lf 107215269134364) (lf 110512261243017) (lf 110512261243017)) (node (lf 62126769446959) (lf 92364077383720) (lf 62126769446959) (lf 62126769446959)) (node (lf 696403) (lf 6936777502612443775012) (lf 696403) (lf 696403)) (lf 1990771)) (node (node (lf 3691192343) (lf 131951596797976) (lf 3691192343) (lf 3691192343)) (node (lf 3825655849) (lf 1080966172667117626) (lf 3825655849) (lf 3825655849)) (node (lf 1007709) (lf 855787287454646328) (lf 1007709) (lf 1007709)) (lf 8523751489)) (node (node (lf 106113677910169) (lf 136351925076026) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823216672815) (lf 6936723444023752441864) (lf 69823216672815) (lf 69823216672815)) (lf 7852630117) (lf 3506485)) (node (node (lf 128104984289445) (lf 9150485864056349065240) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035271) (lf 1098966279941685268) (lf 128107132035271) (lf 128107132035271)) (lf 7449960523) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p22806 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85c3b4870f0eea365c6c04325972e0ab45d882ab16ea0cec3b0839b170e0c8c5cf823f16d6023c1208bad0bf62e5c1928ba7034e06a40aa8b8d03362cd459b8d990ffa07dc5d5857b0cba18643fa870f0ed2085c129825516de2ebc02f85b5038e0bb417784971b0e1a7436384f701e9361e33e8d7f8ada18fa3fecb870bf617d410b87690e1e1dd46c0476184562e7c24c8d9117211c7638e87fc8933126406c8d8689330cec1cd831f0336363a19ec8110ec10cee0cd819703322e1c5c88d7f172e06a41158b9f057a0afc5ba8bb101b235a4341821d043e0cd419e833b093135fe0cb8b87045e1c66058871917610e6e1cd819b1afe165c0d68241008a2e7c6c3cd8716e935fe1cd8d8d17520edc0cd8bad01622ec42bf872f0e322e1c6bf81ad004a01040228b6b16ea023c2168d61046608626bfc39b01622ec438c8b870e5e2eb42bf8d8d175205545c6819b0ac216445d5865d1b3a2dac11f8b9f05660b2c5c88b751a9234d43fa8d950e1e1da46bf4d9d811e10b46af82189b1b066c024859d035935ce2bf861d885a1872397c0b117622eb42fd8b870e3308ac1d040b1975a05540cd859b035a00940208049008a2dac5d48b750e3202c42fd8d728e3336845d640b1975a160421683b70c321fe43fd87150e321e8c39783c901ce02c40478d72873705545c681c907362e446ce8b97054e0aac1568d8d173e2dd45d88b87034e08fc1208d7f16d62eb43b4876b0bf61c3c38987750fea1d8c6cc8da3050a186417e85550af606d45d581f71701368e0aa8da18cc22e326cfc7f50c311d9638a87649b3b0e6c5c88155171a36445c385f503ee2e5c5d582a705560ab45cf8b751762011411f824116d62eb4047857b0cba17ec10c87690e1e1fd430c8d99885a354c5d44d91972e3636153822b173d125e24b849b099a104c6c1c3bd00c2112c2d983e4874336345cf42158bf608521cdcb971b32360c5ba819b073634d43418bb1057e0d5c5cf439b9b222e1c0e48155171a36546bf87690e1e1dd41cd8241173e0e841414d9b8c0a181c291439b9b222e1c0aa8d951afe1da438787751b3207245c68bad1b3a2e7c1978ba70736366a6cecbad039205545c683a11b3719841424d95970e36545c64d999b222e1c6c18b7501b205545c6819b1ad20a745d88b97057e2e7c11f824116d62eb404785fb04321da43b5870f0e261dd43b186871b2b17d412882e5174d1a1e5cb80d903360a8c3438573053a01140e48155171a36546cbc1f705ca2eac5d3865d07360a126cac2d5166a2cdc5c081b3009a014c0118b6f013e026c291853701e536466c18b7501b2066c1158b9f1b22363e6b48d8e9b2308ac5cf81a9066a0cf419d821d043e36443418d8e9b270a143b088110ee936465cf84991b1f2ec46c6c2bf172d12660cd8d3501b2011459a8b371b160efc291849901e5362e2bb8023037a15dc01186af022e0be26c4c3e30045360e6c18d73970e08ac6b94d87857a2e5a6c2c019043a0a8a6c1cd83172d35fe6bf821516d617ec1218bac9b0708440aa8b8d057a2e7c11f824116d62eb404785fb04321da438787750fea36040fb8bab0af6197430b4d8183922e342fa8661074a0a126bfc08f042535f63b18d7b90261daa6bcc6df175935de1dd80490b3a0f426bac3bb009216741e94729877601242ce83d4846720443b44155846e08cc11a8223175a2e7c5b58b8702aa1ca45d48b971ae62dd46ba80f309360afc5d84d7581b20a9c5c84d73972e0af45cf4d7182e2061a6b7c7fb1adb1f643974d6b8a6e1282396c72d1ac720143d14729846a2dac0188237175a10b42c083b704662e7c1118b8702aa023c2fd819703361ca40d685610b362ec430e87f50ff21c3c38a87690f4608641e4831f064612345c88d6316e91ca611a8b6b046e2eb421685810466088c5c385fb033607cc0ff8b81172e2eac2d187290e1e1fd430e4729975a2dac2c083b7011e17ec0cb8b9f0ed21f9410c855b063e0c8c33f8b910546036415e8b7482ab023c2fd81970336002c0128049008a2ea45ba83b70b0210b40aa80b10e521cb438787150ed21e8c10c83c9063e0c8c2468b91176235a634182a29acf0eb45bc4d658ff220143ac4d6381b20a8a6b0c7290f4202c407383c89abf18643b488110fe935760cb805304c606da066c8190e91032e065801101992686341869c932b26544d0846708b226ba4cac9a1133611744ca49a19342269c23089929ab701442d181b69ab317ac0ff858b0495355e25b84b50136027c2914d55813a182411047ad90061eb22facb81171a093c5c345f38bea15742f94d478a82120c27284cc98e71504277854e880b06540c9819718e50ff620283fd09991906307864088331b6436b85768297351c0be814b0045104e20c84b90825354e1dd849b0b320f526a8c4f50271173e40a87be8b9b173c2aa85cc9a9f1f0440687408863106c2184d4d8daa1ba2322c60f0441190e32285650c85352e3a488190e690d0627b813a827b05141a7832a826704f425e8132867f0d04290833e9a9317ec30b4d47821e05240be4d458b1a17aa6a1c53f027e13ea6a0c6230c5615da69fc14d02ed34f614b82de9a77131c25d807f082913ee1b38d38894b11fc25284fb092534e608281669a6f025404c85229a6b03641504d3383260692698c03f0169) (q (ReplayFast.packedGroup 6 0x120c250449d890612723f0c7e30fc12ec60a2834d02b52ebe0ad8bad8c3a1cda24dc13f01f6126c0b340899a96048a043c087000e02225d4c5350dc92e9e073872e972f038c397c47f0e5d1d4614b8751027a1f8c3c94b9189ee04da5c6c30105bd2e1e40c87da970315141c48b7d822a05da38fc4f70e3d1db626b847f0ed92de63558b7589e6178c36348179032205a5b7c127057a04825b5c38b022a34fa39fc5410e7d2cde29f8361028e059a3dfc7bf102a1ea259ac0e702b51f0640687c0955b205440d476d8926048c3b4c7bf102a1cda3acc7bf102a1d2a39fc4ef0b0d1cbe24987c1101a1d040ad471f821a04da38cc6c30e2b1a4434a85768dd71f8c3a8461d902a1cfa2c3c5350a9d15c609f8d430937056c3a488190e790bae27486c2834b00d40d242a38b7216dc26642518c1e18fa115c5710aca01640e142158b1617b20d5c759100a1fe430b4033806606aa058c22b0ead00ce5cb80b116fa00cc1518b8682ab16bc37540338e2a126c5d38155171a094418f8155171a02c45be8b9703be064c16082c316ea2ec401982eb034a1d544088769042a35e2175c0b105d62df224dc32f0e290ff60d0849a871b13cc266433389ee04e2175c5890d922ea2151c3330e3d08ee34286c283572e5c0588b7d05820b0c5ba84991761055638a8225170e08e45b580b116fa064c11d8bad005e160c5cb81551756079c0d28759100a1fe42c3415585461c541128b8704722dac0588b7d005e08ec5d685fb0b0606ac5cb8193166a2cdc0aa832f07520bac5c081cd034a1d6440287f9071a0ff430e8ba885d7068417285af03f607020aac715044a2e1c5cb81a1174e2e440aa8b8104ce1c62151c715044a2e1c0d58b97034212ec2658685027203641518d35065e0bac5c88b80871b0424173838c87fb163c1dd83fd079a0f442758047027112660d084988e331c4c5b7429d8342361411042198c06092a109c60104d6024410b41ab84262e0414e805f03562e5c0588b7d04321c7a389c5af03f608fa0d5cb97034202c45be81c903ce06ac0e142198e322e1c11c8b6b011e02c45be802f04762eb42fd8583172e06840c981a50eaa20443b48219063e1cbc6b482c317610a761098b810e322e1c0d08b6f0eda099c1358ba7175e0b942da81c700261c4c5cf832f05391db638c8b8701222e5c0588b7d0e3e084c5c08719170e2e5c0588b7d032608ec11c8155175a2dac17283a90b0617ec01782170eda20143ac81a506160bfc55642138e322e1c5cb80b116fa07345c88b7916de0244131805305820b0c15d8b7517622e7c3418212972302c45be8ba704c21c7c0aac0b116fa064c11d8239175a05545b54b799ace35c45bc47fd81b21fbe0d0829c8ed716a431f47618122098c10b473b83420a8a397c0b116fa2e5c06c82c116e91cae29984a08e3f0aec5cf4719844a1c565cf871381622df415d8b968e23001c062470f867a1d520aac5fb011e055411982168b0f19646a443218c960c82152c1a10aca15b40e380130549126e0088019038e159c152421381b206840588b7d032634d415182d5063e0ccc0d98b870ec635ec109403381622df4012803500662ea45ba849b01b203ca190c5f90c2d055604780b116fa00bc5d381930eaa055410b82130aae17ec1908d33175a2e7c11d872a82ab05545c0876b0e261d8c3aa80b116fa00bc5d380b116fa064c2c38d330aaa06d416c8b968b0f02c45be81cd172d05563aa80b116fa00bc0ce870f175616bc3888b910b0e34cc38a8ba902aa2eb438c81c901622df4341871f0ce61cae5c681df172d1c7e2c585ed0bde1af420883bd1a8105561db80b116fa1d540178d3303921fd43d085fb02aa10b46b98649078e2ec41f3858d0bdd1c560588b7d0e2a2ec45cb82c116ea0364023849b01e51c56058871516f91c665d8871585862e5a2c3c0b116fa160c2c38589175a2ec45d4868307763502388c0b116fa0aa45cb470f8eaa02c45be802f0afa34cc0f38b968d93011c6a946c18d8212ec364470d900a1fba0a8c151029e008a375c05f038d1b8e409872a8d0f1db43b28d5c8cbb1c3400245f584ba0a122bcc50d0dcd125e3ba8282891b1c4400243d5900a1fe21e4c71f0e750e86371850f0dd50e6e03284cc867716a42f743258b5217b2191c3bb07a9090630b828504561fda0aac5fb032e023c2168154847f017c0e1422b90261dda0d5c5af175505566af82168163066c19d839b063e0c940d581ad001605545d880b11ad208bc1208b91170e0c8c5cf4155864a066c0d581ad008a2dd40208b6b004a002c6c68ba9076e0cec1cd831f02aa161415c82cb17222e7c14e822b048236545c38bad0e5e023c2168217046635820d5c59b176206ac5b5823f074106ae19285970e322e1c0aa8b8d0b222eac5d6865d0b362ec439781ab0af215746c68ba9076e0cec0cd8031011e10b430c87f50ff21c3c38a87690f46085c1e485f5091612340e18b75002603ca192cb97064a2e4419d839b063e066c24b8bad04822e7c15e82bf16ea2ec424cc0d91ad1125e1928b910ec22e1c19d839b063e05540cd85fb09322e7c11f8b6b011e125c5d882c516ea036414e8d95042e1da43b5870f0e261dd43b18686892f1d845c38325172212645cf823f16d6023c2fd81c906760e6c18f8155171a066c341829f1b2a) (ReplayFast.packedGroup 6 0xfa61f486b89c8b1f540024e438a4e1522720c68b170d17861e18d1a8bb317642f085769c7f03347094e3d8bd21b1a709c1471c2538ee31784369c73350c24e86e101d638de2ca83d09a7304fc69c4e35827e059a1f2c3e509992e5e2968431172e123a719c599079938c603c810b066538be20d879687a7010c2cc83d29c5b0f6421b4e2b89ee38a62f286c69b3f017c0e3455b8ab6367a713c7490a91389614d86889c4712e426481388bbf177c2bb4e21899604ea70ece1d0925387e6e88e1d8b9e1f742a44e1b86e6051c6f84e1987ba11e270bc4ed08e6154a70ac6d50dcd357e6af88009c270dec6f04e1180860f42707c46f1be538362f286c09017202c2494e0b89da153a704c1bb0d5e16ea703c5e90bbe0f42401c803023d381602b80829c07020c00980ec9c031eec3a7476d81ca1db26ffc7ff082937f63b4811e9bf7107431d844c9bf31f643f6417d829a05f26fbc039010537d600c80ec8f7f1efc247465d8cba1d526f9c3dd089d379e6df8ddb0dc9356e1ec84389ab3164c3624ba789de15325cbc7b30f8520662728586902b05d40a6838e902716641e848119a6602c414447f38a62038c69e83c30fe51fee3fd83208fa71c5c3e9480d8b1e0f42405c7690241201629984e50a99200e35a8492886f106c21b48018a5637ba3ffc4c70d8d1fde02383d08fe71da46e847e987ba103a08bc039007a127a02dc11700b613323f3cd590be51f962978ba6893714fc24d47e38a5e2e5a0a5c54502951e7e1658de6834b16240d243218af60c823b0c1950ec1085e0ee8d5a82d314fc0b441b3832a06ca0dbc195036d06d60ca81b4832f065c10b421b832e086a1e3c3b7078d125623f8494887314ec21c449388fe124a247c47f091d05b629f816c82cb14fc0b2416b8a7e05aa37ac53d0de910fe29d843e887b14ec21e44378a7610da21dc53b08751e563cf87948f031e7c3c047cd8fc61f323a2c7e30e891c8e40287228fa3204c3e8448d902612323abc8130ead1f6640987f68f67200c3d9471b901a1c6a3e5c80d10151df6406877c8f4f20543d3477b902a1dea3cbc8190f951e3640c878c8ee720643b943db8f2e0f6a3ebc79710011f563cb87f28f4b1e5c3d247338fb21cca392c7d90e491e2e3ff878a8ab720442ad465d90221972398c8110e61156e3f2855a8fa71fa42ad47d18fce156a283c7d70a0d1f3e3e985068f9b1f5428347cb8f9e141a3d3c7d10a0d12ce3e684b28e371f2c25943db8f4e0f6a002c71b000906e62d18195037137c608281678a7e059a6f7c4dd0a9314e42a444fb8a7e13ea6eac4f71ba905560ce81548427065c109423f833a08fa6aac19f1aa926862cd89a09ad306846b44645833e19120d6c19b03590f361dd83cc87a70eec1e94689890e1a2206ec48901b907160ce81c4838f06740e345518a8215422a7c5410a9d15362a0854c838706740e141c1833a07020dfc19d037d128e24184a2893f120c24f4421877e10821e7c3bb079d0f461dd83d0889f150c22745538a82154a1f2c3bd07c908860cf822088a3150c228444d8a861132229c54308a511562a1845485430684150429f83420a7a69ac1a11a690d06086834082f715140bd41758a8a05d20bbc54502ed05e62a281789b630e2c6d84713833a1c4a6b9c6c30d8236fc3538d7282fb15140be4ded87be13326f5c4f30bc61afa6f4c0370101379e16282cd190d37961c5811505e91e8e18480ff0ed90f5630c83d50f45378e08681389b33366435c4baf975e047a6f0c53f01f6059a6efc52f01c62ec26eec0df026d376e36986d10aed1eae40687aa892311fc0718bb11a9e12426ebc06b062a375a6e0c6251b8137665d88dcf9b9e0e9a3a3c79f0e8d375e29780e3023e2eb45d84dcd8a6a37326e0c6210aed2ab629a8d84860b0c146e0478f955a1e3a3a8c37b0d9a05143a88d389bab1aac3634dd38d9a0dd409e4dd188fe12426e7c61d0f3137362a081870a9d0fee1ec83fa9ad713a46b5472f8a5e1cba6e5c4f70d85372636385ad09991c5e00287d90e2d371e07d81228943120c29b84a09a7314fc1c08d388f8b14fc1be8d388f6b1f8c3e2412990321ed208fc1290952047a6e2c5351b1f15040c08d8e89ff141427f815a9ad7120c6b54dc388fe1354073868f0a5e124a6e0c27b06ca0e9a6dfc6a90ba21afa6dec4cd0d7e178c1f24dbb831e2daa6dcc0e10ed935ae34b8d6a9a7b135c69e4db7996a10ac5dd4db583620b8a6d9cbad024536c62a28115029a05f26d7c145069e03840ad4dad81d2008a6d5c6930aed0bce073852f0d1e1cba178c2f109960bca6d4c0fb0ed9369e0868da589d604da6d1c50f0a220d0a5b5c54516d536862a08d8e9b3b11140654b7d8a2214245be4d998b9e20226cbc14705be0cac3c2c7851b2b20543c74d9188fe0f0c247478390321e0a6c7c4f10a9d361e1ec87c990321f2425944a189d612826c2c54108e613b42a64d81855e30fa3cec79f0f39207640e87bb90061eea69ec0e30245161e2a085868d471a8c1818d3c827b0a5c09e4d798d561b0a6b9c5db1ae215da5c3c355170d35c631086d30dc134fe2a283871a7d1cae241872a8ea71e7c3a94d6798c231c41618c409ac31d3416f8787901a1e1a6afc7df0e73203439c4d538d521a9c2bb4b878daa1b923a4cb870e91352e1358ce09a87))) (q (ReplayFast.packedGroup 6 0x3d26272853309393d1e31f84548a43148437344f989f21332457c6330c5e22ba7a2c3bb077a13d420a4f43852217941064e3f9c7e1ef2662c29107690cde19b852291d7134c3f248d39d96091a3acc52f0eb1233666c8be504a63312465c4571cca232c22d84651199232e469845f1195231646287070e0223aa462c8c50df22322732c3bb077a399267cccf91e7b1bf479e4f4189ee12141de86ab021a133279fc10917213cf643085769e770d3c0a2815a9e730394070888481eb03d40b3475981ce04fc3ac4c8b86a2322a79bc3bb1d9933e642a857699df13cc71e4c8b81ce14bc2b84c83990633bc64582af1a1133be15482a71931320e6418cef057633e279ac28b03593cce38186f711cd0c6618c8eaa8fd311bc3f443298a66127a193c3290a0a0c9a2efc5d70bbd1f8e26b87e29e6316a4305857695ef010c2ca832295eb1bf44be4af395ee2bcc37c8af49deb3bd47978ad70dee2b52797c6f90dfa2b6a796c5150dcd085e0d0819f068d06560ca82169e5701640404e9b9d36171a794c04306452d1e1cc8b469e4f16bc0e04f258e022a8a6f0c1471bc13c8e3ae872500d93c8603887250eb93c7e28a86e49e3b103419d4f1b881a021278cc6f9147d3c5e48e891f0df22462537c5fb032d29962a28a5114de0e0c1bc8a6494df1514537837715ed3c565238a430df22912789cac1158e1be45624f118b6a070277acadf15ba1c0c56c4a5980be06fa528cef50a8a296455e836f14a129662a2836106c62962780c5af1e013c3e02c81c29e1b01640df4f0b80b23c262d781c29e0f145428486ea9e0b013c0364b479e0a2d1a584c4d916113c162a08f038a8a0632780c1c3002e15da77fc1bd05ed2ad650887011429294e2a28ab514a60dec5634efd8a8a0e4a77dc93d12861c044a44ef980a23bba77bc5b503853bd62a2836d06d60d7c5354ef38a86190a778c05304e23bba524ca7b150a0dec5244eef8b4a06da776c5550ab20902775c6f912b93ba630785b50c8d3b6e2a1854108f1390e2688e42949b1c045264b598faa1d9a141c09104a63b6c1414b538b6a08fa5a8c5430a8a027402f80ce85bb0b745ac8b5103c62d2a5a6c4f70d8d2d2615e82c119350b7616e8b5303ce2d2216ec1df03da2d3216dc2dd09620b6a5c4c1e303d22e22056c031078e1cb40564ee7805234ca772c06500be113a771cd650c313b860178d329dbf35dc1e8803d041d3b762018d769db739bc0cb4ed98aaa156430c4ed780e21e943934c199dae30641638c7c9daf0ac41578c049ce70c047394ed589e2061409b4ed38d060a82768c0371d61036e06d82e705413b3e23e844c9d9b13a429b8697093935662c58d589d97088404b824c9d9300f42c7840707a12e66147863e97072e640e681e517052e665cc81cf19553b1e29b83229d8b16542cc83a08e231c4405a4ec3816a092a760c1d103ae31ea10ac6690429236e0b7809b0189118647188cf08c2236a70ec4d11c393afe35b8bbe81eb134407a4ebd869e1f9275dc1850b0d3ae65b785ec9d6f18740ab4eb5828a1f92748c7c70f020b4a6cfc0ff19fb13747484ced803203ca35acd9f19fa1ad46764d9f8d6e1acc67842f389aa0bca280c03f01e505862da8d9e82af055c280816089fb14dc312869b0dc110ee21d84fd0a913ace0218eb1812602d2757c09701693ab633e84450cf10b860228049093d06660ca819905c13aae27181229d5313942998ea3893a3a8c6a14ea79a821b9a752c14d03113a8e02380ec8a1f143c28883449d4300fc021849e9d3f376c3734e9d812603226afcd5f1a793a6e3ea875e9d330e1c0a68342899312f426484149d2f15b434e47c99d2e1f2415a82b118813a5e5f98c5d058e30f274ac4d10a561d2c066861d0b9e1f6c0ac8dd108521522749c25b0de9153e6e180e7069e0a5c2a747f18e4a1fc2748c0e10a5636ce6d98dae9d1f111423c4e8d806e02d2745c41b0875386e4de86f713811bae31486e68d471a8c3758e1a9d131b541a14e87829e0a82530c0ff14c13a1629e853b1365361e29d8d869b731eac35983f49b3313546cc84929b5314bc07f8db8901304fc6f048078c520e82351c1050d451e2621085228dd71bac3c447c997ee0abc5f846a386e61a8a044c105011237c23bfc4930a9f1dfc16744a5897a153a24ac62904990fb655b86f915790fa62938da8824b11fc1f487bd0f8e173c3e483c9101204941f686b887d703ec0448de087d311fc252849507d6049439a83c90f92203c1f443eb87d60fc43e488070d711026296849287ff10241ff84cc9d0716b42d584cc9d03149c2494e7f8b361a7273ecddb16df16345b74e7b852e25aa73cc0ff024539de1e18dd094c303ec5304e7588e215423dac21f0aed1dfe3da877e9ce703fc3c2c29706ea1a946e9878505bd39c61428e6f9af61dda736c3dd08de105a735c3551cad394e0708e529cd318b433c4e6781f6384c3a686b50e7234f207ac7491c8503c607a800b01e1399627985e3081d398e2d781c69cc313bc6bc4e5f883639763cb873c8eb3059c3ac84929cb710943cb4e59813a008a72bc385075d2dbe2c583a0865717a423e412782422dbc09382ab065539560728e538602048a728c301052e048c16f8e4f8f061cd2726c0591bd1392e01e83229c930efc2914e4785220eba0b2c0bb02c9) (q (ReplayFast.packedGroup 6 0x1b344dd40d386c2106c298813f0a7e1e5c28387a70e7a1d4c3ca87b702ba2ec47408b37065a38b401680a901a602e605c82130e2e1dba64dc9bb0df626e2642c1171025308e29981171ec12ffe2c586c08d0f1a1c3b042cb8b5e08fa162c2cb17ee31c41628c6085970b2c5fa82bf17fd0b2e15e82cb18cd306e47e8c03928201ac4cb4b19884e0fbc1e34b1188020f322a9c4f10aa52c3e5888b19161e1c0c37b8b12902b043427a8f82859b20541ca42b98022002404242af85720b3460d82c9055e308a15ccc03190a326c15c8c7e990b0ac41658c849807300c60382b31815306e1668c1b056e30d2166c2cd058e0ad467d473399b232440e58cae8183024410980c10e661dba73dceb31da2104273cc36f093538661838e789bfb015c74e4da1830a3682597cdfd0c252cb65948e1908f92cae73d897a965313cc277847c962f256c140894e96232c4458b86ff0e122cb258bcb290e022cba587cb19162e1be45874b198df61c143838b2a96232c645884135800e004c07981349e673ccc4714fc988b62d227e3c19b033a08127e2c09d04412a8e5548aa715461bf45554aa995522a9437b8aa095531be43818aa89f87083c103881d80b2071a281c50310393f0601d8fbf8b2206b27dec489090603ca733c683053d36ae29b84fd1b561b8271fc04f004e01c232dc57b0b460fcc32d85c89a17370c07387c70e8e055a678c4d70a5e399c71f8f92991b32346428cfb057633c2646cc8d19360aa46854c8d854e0abc6464fa583363e9479a4ca585fe06c414b8ca49f7700f42cc86970645392635486a70aee1c5472446058c1218141a24fb98022070a62cc03b1e69315604680ae9877014c12c81b6903b30ec61f81ed1885140e28181e303be3192281cc5903ce31521f2c2a307c90b8e35282e2887f038424d40d781ae03b20b5c16b02d212bc25885030a0a10fc40e86f498570cd43224c05984a30ac1648c049f6f14dc34b8b869d7b051475e4f5f81c60faa740c14706c205a2458c8b11ca7043435588849c9b0bf41d3443d8bc6375221dc74f08761eec253843c94a713447404a51829e394a247c4d1091d184e2698e4c826b13d409a43fd94a2294a172c6131ebd0a96172833507fa0a941104dbd9b7e36f2092c4e1024938e629b8e388fe7135c3f9480b89ae202a7dac5d50d7d3ece27486971af11ffe25c87fe9f633ec4380870913893ec64c886fd13193ebe2da82509f5b115c5a443e986020fa27d5c0e516913ea62f186c09f4f1aa43634fa5801e15da7d1c5df041d3e862ea86c69ebb0a6c7ae4f9f8bca083a7cec489090e0a8258ccb190dfa2c527cdc017003a0ef4062844e9c93176c36044c980fe13d42648138890b12147244f99825e08327cbc10d1f15394e14c8e52997301ec6a8448f8a4e123a64ec5e7081d10ee3a780cd0f761f6c21d43e981ca0fa25d5cbab193a073c65c4f9587c21332710c4bb1c413e4e071849289cf003400f80ec8947350c25184e71aed3e4654886f9152d1f5e1e188d68ecf1f5c3b34813893e204c6a14e258d2638927c7c1d51df13e360d0819f067d3a2e0228f5287ef0f6422c83f69b6b04141be8db49adf116c05d8e8a8c3302bc6b786189f170e4c17a4f8980be0312255c3c3095638b27c2cea1016938b622c8e2c8e5f1354347813f01ce0d4439744ab89563e127c3c30312c53e1626a852d091d3e0e3578dec9f03045c09c46e988e220122cac4ed0dd10f466bb859507a1108630984209eff346c2168bc49be3334c1138cbe8e57139439545958b2a091a6b0c4e51d423d82374c46d0a9918ce34d86250dd1022607d80891be20ac46b0445d88ba02ec319416d88ba02ec0b68e010c6512ae3dd87c2886f106c0948797095610da7bec0411ea53dee68582c71919306660c8c8719d20ad461241c5854607122f5c5630ad217aa7bcc20502aa083a7a3c569077a15bc1df8f469eef024c7bac05701893dce14583b49ee3100c2008729041d0f3e1e783cd1aee00f42c7820e8f9f106c1ec871b8e361f3a7b7cec507993db602281ac9ed710342f94f69812603127b3c0d90e753d9635786ad1a813d8e0df81c100c60a8a7b0c4e50e56204c1944f5f814608826a2c19b033e09122ecc20f0bb235127aec1a10532362a667ccd30562333a6a2c20f040a16bc6a2480d88022032287c2290a1d3d6e2cb81ac9eb30a3c1da4f5780ae0202088c2f105f2044439d4f298b323ca225bc4b70a453d5610e83449ea7166c0d64f518e9637827a7c28f075d386620a8e190825114602c808487bb114422a83dd08f93a5e2af8e969e9b11944cd46338c663a2a780c00700120312748ce01087139de1de84850999102674884089ca7041c06e48858342067417b48838e760bda43dc057006e02123dfc47f0a5a1e9a252c883110a008a03bc87b10f2008a03ac7bf07e9000603a800100ed04d6085807b026905e60bc817b0a221292726c52d1ced38760ce8f0094cb03fc7294a5394ca294a5c4c1e717112d262938e1c87b70b145a443b987720f6a10ac1f91c9906962d482148327064c0d24e1f89a2149c70f4d2f821234ba194c4e506513aee2788eba9e9714d45d34ed5821a3b52697c17f1a7d34366838bbf085a340264fc6f911d1322664f8d0d057e0b246444d0d9a0e34bc1618c96993f343464f82bb1a5d) (ReplayFast.packedGroup 6 0x3d7a71ec4dd14c9379e76686970a6e3b146f34153803a00840a984849c23374c0a2834f0f261d143b94dff8a5603840a2834f175d365e352810506ce0d2c36682971b2d0fae09f83ea85b71dcc39e861d0f061e343cc82db064e093c1d34de18a5215226e6c4ef1b99366e6cd86e09b6b117c72147f1809e0fc403887f10b9936ce5618ad50e022b726cac58f1c2135be2d181db00a6098c4bc4d5d8b4217243f5833d04ca0652037c04f005616041f7806f163134fe275849c99f71c840394ce98b4625e264dc99913061c044cf4c7f8852264a555cf25155531f62798dfe98ef13cc3558e3c98e71c4c3604c1b80be0322601cc030c25126e29780e306c20d3424d4c0581c63742601c7bd025238b25d5c52f1f2512f60c18d3f097a2d6a5c8c0110169056629780e302b12df62f489b496b7060c2c34b2f9e921cac023853309ca2cbc2a64b598a7a14bc23f81451bbe1b3472e4b418a6e148a59ac4f10a6a153434b8ecd1ad603ac597c80d0d81292e0668e3493771aa43538d4093730cfc1a2814f1da526de1bc86370d9a1bd24dac4f3082d26b622286429347268c1bb8379149d268e525838315190bc60d0819d05e11d8619e82331aba15643b04997999232cc1318be89313262463b81dd175526260d181e9175525e60db8b590b8d25a6314839092af11947214941862a038c0358b2e812b025405a4931890e1cea3d2c09f01911c9e2e2899a80df1e94393806e815b0fc405649178a6a15322f6c4e11c310e362f785ed0d560e3221fc4d701f604fc073843f07d60afc3ac45ab89d214dc2d548fd83b22dda428c1e503b231d2427ccb1039a324a3cfcc050f3e3dea426c2c918f9206e1598c8c856f0adc15682c318fd0ade64382b719d1036606c8d35070a1cea0a8c02302a23d523b9c52f16691bae27b8e3c8aa705c406544818b063b82148c6ab05e9034e4dd81791372034c01689890dee1be44db89b506aa1b5413bc5350dd505e609389b5005a262406989bb10a221340bc88fd1a5e24c437e89b7122e268c4ab827712d21a9469c874d0e9e1e1c3dd81af1282179471582911c92188433c862d0c7635bc4d64277805a262406989bb024e26d437e89b706aa0e147a742758e3e0d0401c80f2835f0bfc6da4179909e05e44b4830101fe00b44c480d313761a9409389b509ba1b5448b8a650e6a03343c18d3912620e1c0a68343052a255c1bf82de82f31aac016898901a60e140bc8931022a0be40d789171b6202dc0a68127136a26ec1aa86d51cd60d1413c87130422255c36384f3132e268c23288010fb61dcc13a86f304ed05e60938163005a2624069838502360d540c483b0824f00b44c480d310a2213427789170e7e061447e80f101c214d41aa86d5170e1b9c34886231a821aa436385df0baa206a069c02d1312034c0bc8127136e25e44dd848109ee043435585411cc2061476a8da10aa62d341a084990a160ffc2c68e8305ee07f42f7497981a625e4016898911fa2d041ad83891262245c1a7843f0a62268a5a0c8fd12ae00b44c489bb06f2245c078834f01c20d64616484b83061cfa40dc9411806021c1888b70824f034c0168989024e24c429fc3890edd049e4ab817901a6049c4bc416781e604e2093c02d131226ec3668377028e2de44cb86ab10a221341ac8629051e3c1c1d0816711fa03ec2708de10e961d346ca8739024e019c6018f430376179438a86c70cf219f427783d78c7611d20b3c02d13120e8434a89bb0d9a051c29f8b79132e1aac428884d021a3aec27b8b4d136a16f42e8891709b2376c1a7852b0dce142c4d184cd08ca0f5c2a487db0fba1f7c066861d0f56059c0ae83f5095a10943d3476f86b23d3a0bcc9b9103626d44bc8179126200b44c48ebb11fa26ec1bd8f511372206c4da89790c3a00b44c48ebb11fa268c48b85311b5d05e6069897902f2206c4da4179805a262448b834f028a0e240c1817913762df405b853d0d9a1bdc6d08e0b0aa226dc47e80f1132e115c73a80e1134626b4298841b07b210e43db87a706b22d02069c02d13121dbc06989b910363aec4da481b8df226ea069c979122e0d3c3b7884b12620424016898902fe25a414b8b9113761ff436683750d4a374c6ca881b0dea255c31889b701a6213e01683591311034e016898919d23314069484b92d225e41b98105028e245c0b3874b1b2a374c4dd476f92d223f44bc89171ce626ea069c2ff128100b601689b50e0226ea016c9bb0a6a034c49886ff0df626dc4dc802d18e5034e4dd8dc50dfe26dc06989a28ea701940e145ab8dca1b0436185ab1bb5120637e89b481a7245c29a8629072225e40a280d3135a11c47a58c9a87231b541ab86e681a7106c55689970a7618a448b853111fa138429a80f101c20d44186815b175e034c39e8741183604a43cb87cb0e720a3471686cb024618b437084b10cf21a2c2de85e50d7226e2069c35101c212b405c8b4106ae25e205cc0e1061a36ca016c399122e2ab44cb853510a2212c427884d02c6061c278854d1346115c23889ad06a200b431486eb07421b2c36a86d3137625e41b786fb01a626e45ad8715072217446ea402d922e0d444d1841b155a265c1ec8531027e212c427835712f20d843a980d3095a120471a874b0e9e18746ca87bb02ba2ec41968e2d087200b405480b88ea7)))) (q (q (ReplayFast.packedGroup 6 0x210c39f834b830620ca0a9c849108e14d41dd8ecd02c6150418f81530d9620a409382b58836051c29d87bf0e96384c4304077877601dc3eb8833028e0ad425284fb10d23b344aa886b01ee2cdc1a5874b0c3a1dcc43244fb894a0ad42a08f411071129642487d710660ad44238541028e0c7c27d84a50d9615c629a8152894b106c0a3853b0e961efc252834d0a62034c1dd832901be15c441742b5856a21523ebc2b500ee212441487d711ce1b342a28f41116614ec443814511ae106c2988dd305fa1e4c3c284ad0f991f5e0c0873e862b3b3444642b5862a0ad43808894856b1f5c18f8361028e1c0438484af11c2003c2b980210ac603d472181050fba22dc2e788e91e821aac7158dcb0e7606b4452868b0616294c5aa82b516951f5e03b870110dd166623184af9196215a18ac54500ee1c0438488e111d2222c43788cb1e82390c45b87db0fba0d743c6861d095d01de2cc8a1f0a8a01dc07b84a901fe048c18a88b30ffa278c27988dd119e14bc3eb8490862b166450f81230ae615d42b1856f0ad233e438088e11bbe18743ee8e43119623a203bc077094a01dc2cc8a1f13d2137429580b882430eec76688de80ef15cc2ba85630ade15a44248599143e33e426b80770ffa13cc091834d028a1f8c6ef80e30a5e3d4434587410c3a124418a87390fba1b0409087df0bca238c6da88d08fbf227444d83ef1c85048e4438701111501de26b848b0ae615d42b1856f0ad2166450f8cf9001e008400e801713ce225c4438077060e232c72187df0e723ce40914897869a05143f18f510d160c1c18a8e0d112d279e44489e712d9287e08d89e509de1ff4417883901fe0c1c7a880d293d711cc73245998b3227ac470849b111528761dd8ecd10ae034c46580f49437116c6f049eb912a166608d83990e0216646e688908b33046c1cc8dcd0e02221c2cc89e891c30eec76688e093d30eec76688dc894b0eec0078021003a005c76684a493cf0c1c7a849e58776003c01080ed06512556355895493c31b544f049e389d21aac73b49e18a8a053424249cb86aa1b541dd800f0ae600842b186e501da0ca434e49558a8213bc73b494d9e6e003c66a486784023f0241ac13f1d2a34e23fec6ab0a8a045473b47cf8a36145426647ab8a12142c74146b5847e0be2290c5f90b06185c6b28ee68a23144429043f98daa0fe2359ce7d0dcd0fe66d186e687db1bcc4e24303875e0ed4175c1711ee904ee1c3838902760bac0c1817f06060fb44b686fd15650fb61f68a27157a27aa1f6c3ed0dfa279a1f6ce630dfa288a175c3ed02760bac1fc854f9cba2b52175c54f07da04ec1758ad71e5e2b7a175cecd0d2e0bac3608d9b1d9238822a7c13b070e0e241fc896d15722b745688e1114450fe61fc895e895f0d3c09e80e709fd0fe637e895907db257c09d895b0e7e1bdc4ae413b870e04ec4a642cf943628741e18a1e827704ec75d813b0306206470b838916b614d473a84cf1296257c48488f301a625444a98e8512aa03fc36686a5028a11fc29787ce82770e1c1c4813b02fe0b3c181c9e5156d0b3e09d817f070e0e244a682cf13d232ac7148cc0859f0eac0bf8389059e278443389cb19fa278a167c389129613741d580ff059e289c43a86a519fa287c6f38e54859f39cc4af413b870e20d41f68a25021220d41c3838915622b6456b8a21155e153c56784eb0a6e0c0c6e98297069e1e143c884a9095e1df43d582cf0d161acc6a1849d0ffa0f0409d86b500ce101c1fc8ac8859f0c0c6ee82ce956304241c383891dd62acc5138adf0606153c14b8c5b15a61ff46d24a25906a0e1c1c4835b13ca28944f4c9e913d528965128ab3157a289a4f2caaf13ca2b62512cab10df239440708a249ca303fc26e86a51ca127a637c89e89bcf0d6c39a8783100533f679b8cfc906b0e1c4a688351211278e4f58e1113c520d64af8389106e20d44a58f7b1c22034a67ec4e91bcd2af607f8abd060233f2731c6fd1ce62ae272ec6f90e062b72714c0ff0a8e0c0467e83ec957703c418080e117e90fb61f68aba99ab00840794cc195662ac637c8ab09957289c37c8a2493cb27947398a2097c32dec0ea8c7488730814731820e86331cf43a081290e7210e4257831880b7016c08b8080971b134c75e47af8d561eba597c6ab1c51200e07f829717191ebe2778e2887f7038c29784df0f5e0fec35b86b3023e1da47c947af8f521ebc2e783c9100526d634b8b2e898f0c340728dc687cb13bc6c284730bc62dd429986c1098e0f922ccc52f01c60dbc73c83a31cb905866608cd5049e094c655816117c10f9620789b50b32392a1cdc39b07c901d626983c308b20f6403a4da9860e36a27ddc13f0fc5105e27b8b750bc6131c360840f1f76105a6a8c40d08f91e3e35286cd1ba61e3c37a4d35821a0bdc1c28498989b1a0c69a4c39989a079c61c4d3b8d52174436346c9899634ec03f86c91aa1366e29b84831d9a1a5c6b586c105d60eec2c7804709ce131435486a701ae15dc6ed8d9a9b3f0c046cf4d8198b636046304fcd8e760bd2701c0391c053f2e1aa838507613dee29b84e90d2e35ca2a7c68f0606153a7afc0e716913d561868bf49c4f14ac09f8e270f8936e61838f548f7336e43dc4f5581fe3d466ef8f25975a34f276ac85116fd3a066518bdb04c632ea72ec13f09ae) (q (ReplayFast.packedGroup 6 0x2c423dfc25f050d06d612d81b48e23075c388479f802219123b3c1f51e1d06d60e982d70b4a06d2388c5a3187518e612d8f8e89e33ca459644b787e22c2a25ac1f91e15121e0b8871088db12d425b44618ece18e219ccd771d161272198c55d0abe18fa04dc017003a031203cc171075a0e4c36a846102e20eb419c809b030e154c0c6847105260e5417783930982152c22085430a46236c1988079041608dc373446182e20eb41ca8171075a026c0c3855306720634238829309e2152c2218d9d0a86043470488851cee13341c984871a820e42223c4d31b210ce60b883ad06710f6e1f78c7e856f150c25f84470a45026e1d68171013619d419c409f8f3e027c1ed8c07058630d210cc219056e323219cc1790319026e04d83570fad0cde00980190189086640d8460825718fc1288218813f1e7c1ed82bb057e302a04dc3ad0526080c2a98171030e0634278809b0272130c02e88db018a027c3df409b875a05c478085530256026c04f8fbd0f7d04ae1d68171030e04ac3eb818d09e2154c062806100263c042a180f31f7a351c2998e83067215342a1844108da0cdc05a87e68faf0eb40b883928f7f06342a185350a461b541c9478f83260ad468f41978c0209940cb43398d560e520cbcef91afa065a19bc339066d0fee0fc83fa8ddf1bbc672865919cd1bbe326865319c51b5e0498445183518ce2bd85a1064237e42e445f5825e2e446fb45eb8cde3a3a060c26b018110fe297843e8bb3009c78242eb813a0baa03ac52d00e916661ba878e8aeb0bf46cb457389ae30122b8c4e51845158e2c08b188aa3135c5d544af877e12ba252c6d7094910867a3802c8147028c21045299f46176227dc02d1b790226180808885e30bc46c544378a7610da276c4eb1c710f3e7b883ce895f3e6c01644a58d5a389224fc5331ac111ee29b863288b71aa42d78b4c88770e7c2fa43fb80b23bda15ac5831a6505a6129809114dd054e2c18ee6824f2aa455340c7818e313c12a8c46818f096c1278c5280ef02ec1b58168805b00b415a885500ee031c01685350d62049c42140c7818e01dc067815282f314d42a8891709e2061a0a9c1530059049e75d89ca818f215c43086f7005b00b4419886102f214d4063884310b205e46d089e5024e20bc0bc885900ee21244238da11052038c26b80fb0a5e04fc23f853b08360fec3a58d391c6a20e4730868b1f261ef4377879687f7173c720849280ef01dc41d40c790b205e4063802d0a823d041b3c3991b99031e0638838854304fc0b440cf8a6a25a2063c859018e21dc1dd8ecd191622a2063c84901760e6406380170ad2007401680cf109215bc323839501de222a063c84901760d9c1cc80170ad2007401680cf10b221241dd800f0ade008476680f30c8e0e540778bcf01ce2382016c0c710aa0a8442c84ef0ffa0fec0c0843b13ca20e40168829105e215c423830701fe27ac3f9884488770a8403b86ff117214d44f043fb8e7e2162150c85902f213bc5ad884282f32154063c0c710b105ae2798414818f01dc4248847107614a422d80c710ae0fec0b5814d1a5e0e1c4148def0fba173c1dd857300423b3436a835502f20d0c79c82a10c262de4422416b908e212422d8861106620dc05d8637070610ec0b543fb90c21c04421434b86b638d218ac0e31c31059607d813f02c903be31b837f17dd031e2b785730aea15a42b18f3c80ef031c03b8858818f031c07785470ade15cc2ba85690ac633e464f40ef818e0c5403b884906963aec23d886d11120eec007802113ca14d407788df11d233c444981830aa2382c22b85eb11a2038c5fc8bfb07e20fea23dc6f710c10d2e79980c7818e215415ac6f910c1031e18a8ebb1052031c15a8315108e0d2c0078021103203bc41780d30776038c5fc83c310890ad62a0831f1092058c4f285710d9620a415a888111b233c446a42b5856a034a231c00f01eb007405a40c78776003c1de801709da031c23980f488bf0eec00780210a6e03b424f4315908601dc18a43738786124218ac8590df621820a3c843028e054e38386fb11cd051e46288e481eb020420840c787760ef42768473193901de4308077108620dc06380f51065031e0a98855018e20a41bc81470dfa03ec50e40f5818e15a42b78647109218dc1bc80f50a8a20a40078021022a0e244f1882f01a603bc0718c3681eb054c42a80c71052212441c86a5136e207c3f0882f1092166440040c788be031c0bf894d1e7d031e0a9856f0ae615d42b48563062a118c18a80c706e6054c252856f0ae615d42b48563020a33e447180f502410c56063837302a612943248315020a287442a431590e22254708831488c733e44494461991a118442682b688c3323415f82b686e70dcc1ba889488bf01dc06388c910fe0eec7668e111179031e03b884309ee054c18f88490ade00742b48017095e20e47a086ab0ffa38ac06382210c8e1efc23d84fb08c2117c231899a8f7f01fc2f48f4489f72d9c59d8b4f115e09ac4ad44af863e15cc01084fb095e20e227dc4fb107213dc0078569002e04343558b791af202140e18d35027113ee0a9831f0ade15cc2ba85690ac613ec67c896c89f715cc0108569002e043435581c3110512be08686ab1f990c561dd831481eb12bc07a44a5828e0514438415380ee210c75d815300ee) (ReplayFast.packedGroup 6 0x1e6e07f8315060e15cc6af873708523ada3cccaed01ce122c078830706d90dae1cc8dbb06d50db61ab8c2486d7039c5788da9062a1a2c39b85cf1646184c7d48b1e86cf0db41b18ab684ff37ac7068a5480c309fc0308367138a0dac1b689d112da1f6c34589e686d729e452b436780c20d9c40d406184fe206c6e289c501ce01844ad835106da14bc4be88ff028a1b3479d84d7061a1e62030c27f10363714073848b01e2271429a84ef0a821b54030896d12b622cc47f427f903609fc37f836706cb257c1a88a8906d624e213fc81b154e09fc37f8dc506ca14bc07383511302240c79d835f061a373a1b2cdc501ce122c078853509de150436a836512e201860a686ab022a0e2c6d88061099a2d141ce8b3e86cb0d941a88e4d0f361ce418a8902954f1bfc4af481b954e27143808aa713791e6605c873d0c3a12c43c688170f32206c37a48b3861a0d44071836d0d4a0c5407f87350e6e1ce43c188170c3a1e6c17184ff1d2639321b5c36b116612a2553c6ff0e122702552c011038d2a563a982f694f30dbc1a88a7894130da472646eb8bd21b24375449b8936282a500ca0911362802546c9dd14ea1fcc5394a8992e2322c49c4a8786d20d8c4b04a7b827e226a24dca7709362c1253ccc8b14f212a23a9c4cd05461d4a53cc8b312d929565828a0b163e375c55244c7827e135c1a884c6862b135c18a47f381fe0c1c3f94a4b86ae201a16dc297028a0bf41a882da82db05b44d84a038fb2185a263c4c7175a1dca3b4c18b140515ce2978d3d0ed215ca524cbdb1a9632ea517c037057202d2037cb931a0e3404681806f17bd287e50f8c60944b091c7be8248943f0e9462b4a03891603c44f549fd93e627f45018a1d828a226a4fcc2fd13d9276624580f10732062c4f589d901ce0bf45fa49eb81c63d524f3c93513c70d4425449e18cbe336a254c13f0ee612a43f249d1991624d2140c2811285272e6598659196926de64589ec88bb061c705416588ba38040b249a38396324a4bcc41d0c291e9600c80b48d6b3abc12344d989b2389a25fc0071721128e1ac8f5887bb0f7423c43b387120eba0b3c2f702ce004c0e1413d8f1a04f21cdcd3b052338ac6d8838b0d69059e27b8d3b1c56070c787800702cd05ee22a802c829304541c486ab05f20a445c0814902f60ecc6b48c7286730bb4177839a856f0b8419c8f530945018603084bf0a460adc3d2495580763d6a434c0411f7d0abe0d0819b055d207e434881f13a1253638a83a09263093c1298bd491c3238455548e791ce1c1c3808ade91cf2b6437d8ad6890b00b42a1848491cb3e4454a48e18e0e1bec55246258c4a3b346a980471bd638da46fcccd04be2f6246ec6d5068d1fc601587f091b70ef41df844d005923666a986c68a5b0d5470a434b81f615443de83af019a0d2a223c52d088d235e1cb83ae91ab19ec2d4867c8d2714dc36886930dc9056609f80fb1e4a05623a4c749054123462e98dda855723441558c1491a3333c155c8d1057a0aaa468cc17054e304a155c2ab19a1233e12c8ca081e7120c5a0401f801a007c07948cb89ee34ec38a8e491b9522f6009800701e512ee6a986c285eb043409c84bb05e91dae6b9896c8cd3180c334876a822f045c4bf48b795ea2602459c4f70d1635e242cc00919d903b6097803901d91e2637e8a208ac3158442c8c1c8ac30aa41558c0886530f0c2328e1e822f1be44c040d7900a14cc27284830a82045c041859508060ca443280d70f110ea61d48c3918910ea61d48c65039a310a1d4c1d103b630fa162cc6116ee07c463542bf928a252437e89428577251437b8948856722cc159838507520a2c156c2ad057622f4162800b1da50aee15680d9189a15847b688b6856722cc1d4828b008b0ab402288b709320b1a022c045055b0acc1568c5d11960aec15f8c3d1d16317a156c2a9055a0a9c1558c7118823a2c5fb42b398c2316c6c082b105662fd47458c669197316c62e82bd17e5232637e896c917b0b147a982c69173159c6bf42c7858e318462082c117ed0b1e45c8c3f058e2fd245cc2bb057a2fc245bcd67116e0b2415f8c3e916f319c15d8c44808b01141628d6900163d4a022c0451ece15840d642c399fe323c45b82c30582346424c8c2c916f33fc64782a919e522ce1ac83b0915f268c524457f8afe29e453d8375150922a637e8a848aff15fc1bc8371151115fe543837f1519042e0858cb88ab715fc2ad4685853e399c3428dca85e704fc17948a58bbe1b0244ecf490fee1caa44dc351112f039c44ac773111b353c309405780ae111444543c78b0200c41e3488b813a0322442c57d03d234ca441c6910d1121de5608a55159e2abc6458a2090e321c45608ad50e0a2b5a438c87115861c1c56d48718e061c24562486f84a605a473782868433027c7b3821889531cf42548a4a8fc31f845bf486b83760be2434c0e701c227e2432c0091be92186086839b05f51a66274849d0d321afa40fc0e5145d163e40f8d78893b163c2c6849c90b30b046404437828a14c421b873d1b5d21361898eaa9093002c042484782e22f7a41dc0530b4609644bc481f8b1a1b1a40dc32d04aa0e9a3f0c7e1196520063638b4d09de062a3fec26304d632da3f3cb8b03ba33723f0c1e918e91f7e24489308fb713dc6bc44c38982130c17a47d78b1e))) (q (ReplayFast.packedGroup 6 0x85e34b821685bf376c13b42db8d2e1f6a150cecd07763dea002c00501a50a4627485370d2e1aac362849d1ca63b341dd8d6b094a0d5c6a687f70baa350213fc4591ab5087619f8e87068904260028109136a034a02dc48300b5085e2998d8509de227424e86c08363060440c4109800a042438089e901a6214c37f8f7b13790426002821701a61a5c76683bb1b36270408487090fb606c2084c52b1d9a0eec6b580df0d2e14dc2748399130221747d88bb106ba35c46df86250e7a04246d54217800a04f406941b18d2e14dc27488b50ed504f634b85370daa0d5c3724137889e00b2002c13d026e2ab400281b1126e267453d89a8836304dc09e81b11b8a001409b8aad042e27d44ff8a1d140d085e26b80050a5e26744bf8373135106c609e80cf026d04f6002813d0dfe270a0c5c53b1c5d04de09b87010279059e21689a8827b00144e34137800a26fa09ac21f043a15dc01186af1dfd018609f814514d100160308005031606c409a8137027e0dbc1a88c8b09521a2c3ed8aad12ce226c4b24137955a04dc3ed868b019e249c75e84d3125504de55680cf124e05147088a5d1136296a09ac1b10316001403081370e0204d41b7813f09160e641a88c8b09521dcc345873d0fb603343c6881715c238d415086cd09620cb437a826b10ed04de0d88061000a062c16d81358e0204d409b87db0d161aac5ba839902ce2934086813d052a3e2a0b3c6ab09ee17947cb86c50d063d9c0c6871e826f04d43808a671c22297a09ac48b042e072409a86ab16ea1f6c3458137052a1c0409ec52f14e2039c1a8830b09a61dfa09bc4f71a7604343558166826b085c38081c909ee14bc24583991122223c09e8a5f01ce0d44465862114961a2c13f8b4d09961304262829109a629c40c68137026a3a2c0e283a885231a941a880e70a5e124c3f287bd0f8e141440b879d0dea0c54504427f94be122c1cc85e314e2134c24987c70f3a0c1443b4217842e1aac7158a4c842f0e640c68701027a297c17e839518c506c60c5800506c9062e03080050732062c6e6829104fe06c4380834c836306c413f82910732373410b427f852206c409f83991b9a126c13f89f68523131c0d8c3991b9a06c414883991b9a1da20d8c3991b9a27740d882df093506c653589dd1b72298a0c5c061000a06c40c582db85b61a2c52542db86de278a0c5c3991b9a122c0788399031627ac148c70113b5085e38089b6836306c43558b75042e04fc2638a00842f06c43558b750522085a0d8c2db0362151c4ec429189160e642f28e0d01e2039c34582910d5620045fa83a306ae2fda148c29105b7131c64589ee852327746d48a62842f27745278a75128229ca0d8ca7714c60f94546413d86d20dbc52f41098d9604f2002c061000a06c416d8dc5021213dc2a2848b042e1aac3ed8b751c561a2c71987010a5e0d444d289991286039c26983c306161dfc5ab82951529085e1cc8a870d0a0e3c3808b2b12d60bf467541b185b6042427b8d3b03621aac14841b1829a371427b8d3b042e07041ab870112b225ac4a182fd03620d44653421789ee34ec36a85e51c5638343148357051a1b2410b86790cfa11d431d894d0e02215216dcdc506ce2704268895f13020d7c75e82db0d161f6c4b843679b8a042427b83670d560e6a1b3c35101ce25c417e897112be13dc69d8367129207040d88357194d0d9e4e085e51c5638343458b4913561b24232899e861b06c465440058a8a018400284ef155a3d2c29a8471061a033c1b386ab022a0dac345836d11ee287447d436d93e22e344fd4367920623d470888f6861b01840028f4b08e213bc29a8aad0a8a033c18686ab022a1ebc1b5868b0aa21f1c3a38ddf06ce25d44a0893a86d700b46df86bf0bb619c4370851b1bb6005427d4367932625dc6eb893e861b0184556830d06ce36e43f9897486cf135c297896506e62582186c9671b7225da171c5e30fd101564468156800b018402a82e30e020014186834d8d562dd44fe431584f239a2186c00505c627cc70889ec860f0d346ec42e3800a27dc505814504ff0d34268827f028a3ea4500427f8d161f92002c0050e02001413f82df86a2135c07182e30d1615443f187c70b9e05141e487dd16020b7c50d830d0bc613cc581811f00ce39b2171c6ab01c638346f582df05c60ca44cf42e3953a375c58e42df96020ca457d427f89ae14bc1a8827f028a36e424887e315da0f0c3458fa915d109fe0718ae30f362c02002c0e304fe0d44002868b0aa21f8c3e381450f3a1e041e48367061a0b4c08f83a70346019c0f082e2800b001424580f10c521aac26b80e30a5e0e646f58e0d05be0c1c5ac84910846063c5fe430795f2250454542e384f23e7c54542df95fa2c6c6eb8a98800b0d4426b852f000a2bac570814516b2124444d841b07822b9c57785e309e61fa2002cdb9000a2bf213fcb05028a0d346dc87e315e21a2c355827e80ab01841b580550e020e646dd89f906a2039c245819981e20db202ac06106d61c041cc8dbb00c20dac1a8879912d6001626b80e30a7a14bc23f8da901fe0c5418386a506d21fcc2b987350e6e0f2425983b70b0a0f143c188170c3a0b7c171819902b613fc34080550b4e050c0a086f5000a1f4c31a83b88f332bac4598aca86d7240c1cc8dbb06a20dac073879912e2) (q (ReplayFast.packedGroup 6 0x2712211c3f1084506d65d28b9316fe06d45c744d589aa2e840f58d0489ab07bc0f68b9289972e145d1816916d9131e1e18b9c89832f7c683886f197d095646f825504a62fb221dccc91a5221bc5f44025849a010c21d8c7b004a2e2c0f28cd288c3074c643443b850e10ea220c44116f607bc64a444183c607845d0443b804a10ec5bd81eb190d10ee01281e103be2e4a058cbe103c2072c5bf4025849a02c4012804317150e7e0b88f8886a30ed450f8a32850f0934021c0370d6900960588247049a025c0128e8d1749009626280b1048e093404b80b5004a00dc0218b7b17461e3c2fc81ab8b0606aa12fc25b04be2f5a12bc38f094a2e745b6819304be1d5c3bb8285074a2e4a0bdc3bd02f504762c18ee302a502c6058811d18f6337c67086ef0a41047626280b10cf2019c1078a1281630934058811d18f6095c66f425d884e336212bcce119b6193c290411d898a0934058867b123502c6058811c82ab16942308ef8816301441c78247016231ec67080290f1e1d5419e8ef11dde2f6c1378cd7090e315a058c2570cc2095c0aa825d17da326412c8287005202c43c7425d8c721d8c19e87570eea054c3df8bd284af34b464b863900521c3c3c7415582aa324464c85810bf218e4501876282ab091c014878f0eaa1d5c19e87770c72055468b848718dd05561cf8257050904760aa811d194632d465b8651099504761c78247012e097463d8c971932194408e425d871e025c12e8cd3016a00fc1608c1684bb1314260844117be10ec15282a917b905561a88247012e131c63d8c97193231d4328805f02aa321c06283a507662b0c12e8c8f090e3102263c351098e337c670864d0a41131e48d84c58cc2195c69643518c920d4426284c70997328c63a8cb5196e2f5c0a980b10f7d10ee5f28bdb17da2f8c0c980b10875131e2d781c3000e1ad2262c2470596328c63a8cb5196e054c3ab8777087632b46258487812e121a1a8c067040a17742f385d30c920e3c123809706a20e461c8811d98f6324464c8c8717a600ac3df804f0ef21c8c036811d1a62301a1c8c6490982064c3af871d0b1219240338247098a0e442fb86170882337a1c8c097033e3b2c1c880cf0a1a11d405a8455000e003c01f8e23087215dc6d8829b1cd6061c3e444c597da14845f544c18052347c6808cd90b060e94408444183261d5c3bb858900521efc40883a51a110d462ee85e50ba6091c04b8b5100be055474e80c5088211c41a8856d0c2212ce28883a101e61a721a8c19f1d960e2c1a883af0aee231444344b18cde26b2255c26109530b640d944a580b207f42354317947a0c5c516449f880235da24ec6711aa111ee33a8d5088d700dc78d446980563b5c1cd40b3806210b41d3872d0165119e23384691e9902b62bd842d0159119e4d3846b1325111648489150c6e247a20cc39904f62c5a1f7c4450c810a064de828113150e5623389a4817724a44a780bb130d0dce48a80bb12110d9e2168d1c8303120c0c04361828a22521aec93d00d6260a18cc41906310d46356829b1bc90c3e357886a860f31bc1328c50800b0dcc0024069831a369a002c0050df601a2169cb8b19b60fbc66c41b1821a1b5424184eb094a11ec196857680d301a44e041a39c6e09320ccccff108e3182084c4ab0f7238b2076c52f01a502e6238817880d301a405c839501a502e600281090e0a0d44034800501da02e406984d50d1e3ad449340b99b8a02e2076c0b91b8a033c49a40b98172001403480d30d1e135475e89808173001403480d301ce0d44187819880d3001437d80050e0a01a455689c480d3001403481b1027e0c3c1a8849d09ca127c4d585310172267c4c085870dd2137c1b089b306ce037c07480ed1e760c1c39e874104f203341ae877d0f962cdc36584b109da1a2c16986b9034616f45c4820f12910d9e272853306cd127e00281b1093a26043518970836306c449c449d800a1c1400286fb019e27120d8c1b100d10c663da834480d30014382800500d21bec4e240b982122712034c005061e1394299854d08ae1ba46c28005019e12741a88531093e138c25481450212216c42f899f1366106c0708daf01722ebc39e87410e860c6425684b101f203f403481290efa1f2c3d9818b1c5a1b2c36785fd09fa227434582d30d7215f42df83f10fa6023421844a9800a1bec4c0449f8212240a24ec1091355126e7018570892313942998ea1016a219424f44238c9618ca1f2c0370be90f1e1878f8682932dac0a443c58d56163a1dcc1dd0cb50ea60148884874f10b41e343a38d4e220a1cdc02b0ac50e563978004871f010c40643738e0e00121b7cfc70a510db634b85aa86d70274181436983ba35721afc06713110c5629984e5049a091c04b8f84830334dc7c241098df6001203bc0df1e7500160028315100a115c40c810906d225744e38aad0dd226a403b818106bd0da64e186ff138d0d9e6428de286cb03a45284077821224dc4ce89b1027e0f6405d807708363a421afc10906be0384480435f862a1ba45568109135226c44ae899d0a6218dc71687b70c3a2ec4067897e86bb03340c584ad166d0d3631d821f12f10cb62a186af1f2909fe20d827e862b042418a8701138d0c5608489be86170ef41df817a860b342465f826b17bd0bf634b8d6b0a6e35c436a86250dc1) (ReplayFast.packedGroup 6 0xe8434b86490d6216fc31a82488b931c0451c45bf839215ec1168cbb1a921fe438685cd0b8e0f9c2d183d3194633640fa83f117150bae2d58cdd07421a5c12386110b6a18f46518ec105d516ae2d485e50c22193a056c0ad1715169e677846f005a354a056c08d0159161e0e78b8a8993196466e449f9efa0e82248c04103ee02d40498e8086a317f412342eb8c92337c1268c7b1e52160c66c81930ebe1c743ea861f0c2e109c2ac8cdb0cd633742e483e708e909ee5a98057194607745c541978c4200941d081970a520bac29a86e70c1609ec34a84ef06a2222446c435185d609ec7a585350dce00943058aad08e2127a13dc1970a52246c1758197155a0d4413d8ebb010e1354483435185d6065c33e8471155a14d437386d1074200941a8859b0b0e3aec264824909221a72264cebb0a6a1b9c36883a10b362ab436a8645034e21947b0869c86a3091c1268ee9012e3a3410442eb832e14a41d080250992222432882eb1426193c30885b503c63d4c01d84d485d713240cb85290742194434b8695148618840128a470e02169c1d785bf05d609245218a470e02169c511804106a217442ed85b50b550bae1d783511482222430782511aa6288c2da8b4d041a275c07882eb01ca2f3412c8c108ca3065c2948f1509931324328864e8cb72ad4506464f944a0e8231ac67d09ff184431e84fe899318841d08f17004a1a5c0cb867d08ae1a2c3278cc501a6391c2df86510492010407a8635144204ec5a4818901be232c394863b0991194601281971e2e1884307864b105e2532327cf17004a065c09186330c6b19f431a864b8c7a19f427fc4ff08e918d6310894d0c2218ec123824908ea010463b85da8c672884513870114311306294843b0d6e1302312c131025a1332310c19b033e091a2d3ca3314621bf451a454f8b5221a47df8249001e1842091c12310fd065e01281971de62dbc2d483a10a2222e431f82510c1a182c123824901e61b9c02085351ea607dc2a7869c832f2dbc01285a90742065c2d3882f144a18460cf860f1299169e2f88aad1e2d065e5b780250b5217942d3819f105e065c78b45a7848e09240fb80411d62169a2fec24d0bee025c05a8007006e391c1c284388b1f163c05a45f7848e183c469454f8a9e16ac51145f58b52094213dc90f121209ec48345db816a2a942d545d1876637540c445bf848e183c4698385063516ae020822d016a024c12944c98cd6132423a45a784a624222c7c0370409161e48e83e9923e1bec4874121824221b41f48892830b33e40c24303860608320f1c1e30396075c64a41e398ea078c659458591ce3c4a2c0c5b10d8d10664a284191319158e6588427195d153e33086670a520cac692454d8cc2199c692454b8b220c92294c6610cca34a2282c60f1e223ee472b822089ff13cc69d44c79a1e34542168bc0893f191c23a84ef1a7511ce2da876684a7094c5ec824f17ad094e12988ce874f2db41298b848637081c2da8fc2862f10b466c4185918223a438088e2816700ec7954025804a02cc66f8ce10c9a246a045c42d0856336424f8cda804b0094059808b19be19ec33c85e5093e33642e8819b030a2ef4124842d11020e844a68e8b1f7e087c155800b1ad10616012808b0cf21794434408b811602cc012867b0cf2127c66c84c719be334c1da84ff177a10b45078a3d0636274c0c28f191471022e26380250cf2164433d80b319c2337c6698317074e11cc6bb85f119b216bc2168ca3177a28bc5c581d901150e9e26380b319a60c5c33c867b19be009427f8bbd074e10b42008cd8862f0c5c50743a79aee0e9c66c44ff898e19e44348024898f009433c85910166337c670819b0392174c2f3820103ee35dc5c58ca319b2022c5de842d147a220478c8a39032f14d474f408b808208b405a8cbb0116065a1d3c42d147a28b43838a38873f04ec0b882548167131405986791235027604e839e874b2f2c12d8bba85cb02747c440b3804a219c059425f98662ed42168c2e83d728cc2948a4483a7097c65b825917d902ce2b180251b1a074c1f385630a0a13141d380b303d6241a165c9a513521be44d541d3804a35dc0e985630b22141426283b50a9e0b9433d82cb08ea13bc2a5854d120e244c48882b703d6131c06942e58bde25142d783a485971414124856303a60ebc2e884ff05963c9c0e1838500ca0b9422a454f9aee16442f885af09ff241c1d2c4ff03d616121b6c94712921be44a141d383a6158c01285050b22066c1d283bb06da1ca21d2c54f16d22e8c5c98b9d074a10b44c2454f8b0e0e94686893f04f6254a0e9c4c51236158c012850503a619ea1eac91d121e1c1c48c43a796d22e8c5d28b9d074e17e4216858107a9074e0e983e70802153c059cbbf1a0e02cc6804587927a26140f58d0c83a716446bb85f10b5e074c2c281eb074a24f22c2cca71a1a075449f41d396d22e8c5bf8b93173a074c1d2842d151d158e26285630bca246a2b8cb69174610b45ce456d9aee11f44d3899b137a11945e28d25085a346a2b1c4c5123600942c8819b0cf6174c78b84710a6a00b474f454f874a243a2a6cd0d1225150e2a78ada8a771c546a986c7097216ea294c6fb148d14160128041045a02d40498255121107be0f781d5196513fe5bf84fd83a62e4a27dc1eb194d13b64de89c30df2))))) (q (q (q (ReplayFast.packedGroup 6 0x1be459346338de62b722e4c6f5019116766208c4b039a3182215c28f019107760ee89ca884718cc6d98005158e1bf4560441398d2197c63643258d9e09741928a3a819303241494325800a2c320e7c6a7039e28ea064c0c904460c9477d41cf84ba073c7628e4a864b00541928005032e2612192c197147e172451641cf884636dc19281cf192e10ac5dc4325974610ac5b4426d994232fc0ec8b8481933bec00a824b07420ae400a824b0742166c136819b064a19b433783d50b3a06b420980070012003c6c180c91bf6186631e894c87ab0f542a1c00508d7263c4c886f91315077663581dd16ed0c960ed830704db005412583a103b609b415cc03b1ea509b632481230cda19bc4cb826d196a2eec6508b7f196215ec013808f0bf610ac30c426d83ba09b20edc633000a253a00ac2270e0e3b441d0868b0cb6076c053801515460acc34b83ad01a6099c38f8156802b1c1c32d823503b60c94370826712b607441d086950842150c39782b9002a11aa370c6f50cb5150e78e870e864b1bd413385430dc20cc419281d08e0f076c11a865b0f06029c1d0868b0dde2a8c34b80d30f32055c38389ad0d9d055e5098aa101ce14bc26881571a9e124a3ccc65b0742076c11a86ef15461a543c186bd128a1c1c4d686430676112c73d47838dde1dfe15983ad04ce2a1454186fd1501196e0ed8292857300dc05a83a10d2a026415c85d5129a376c30a43698cb600145498a910dfa2a5a0edc227046a0a3c0ed866d03a23bea0edc28f0efe1e0c33a864907421a5c7948369006e0f9405a81db01321b4c30a47838efe19dc2f18a2f0dde3bea3bfc5fd0b091466031838c87ff11f41ff851907b91b8637087428efb116c3abc6c709e6021a0cbc1d10dde11ec76481970e591d1e3a389ca8e871d0c3ab476b98da1934637476996be19345b147579a52193469546e18d4e3dac3704747932e1964665826317d51d0e32986591a591cd601b84508e5f1cb432f8c97196a0734683472d909e340a383c28b0e0e1c7e4548a808e1f16a4321863f066218346f9833a8e1311f42ea8b2c8e0f1bd418b442388462e7a382c95d0e06256237ac3ad05651bbe3778ed5194d1bbe37781cf10a2321a377cb7b039a2e4a370c6e10c9a325c65a81cf17451b8665b8c99039e2e92367c6cf1a4a196469146cf8cbe198c69446a78d4e349c3268d248d4f195432f8d2c8bb7017c445459d8b3a012414681ac86a31ffc5be41d186a2074468281cd1929108e64981cf196109be6968cb504de3452056c0ad19610fc635b8d6e8427084c5d24369884e108c1b48d1f1a4214845ce4369884e064c2c4875f0e3a0c842ed8d2907e20da22edc2eb1a9233320cbc1971a3e065c2ed426784ce1a9a356c3fb0cda192a2bec57b0afa325a136cb6d04c62e12133c26717ae09845ec426784da099c65046a797c632b41318cc28d0f2dd4465808683a307441a8468596de2342340ccc904d2344a190cba3174a0c845d04423992e326464a8b7b08463242325c64b192a2dec0f88c868c97192c0f281e71741194653e8a850e022a020edc3a10d2a0c2c09181db115a22ac38088a68c9734140f48b928c6b34ac664826b17d10b3e28a851b042a3c347878059010a04342058f8283b70b3c4a641d183b60744643461791c223922fec123060f0c5c03c830684bb065c692825d1791176e2148bc88b7716842394427884e1f822c1c45508e9109e21381d103ba2dea1b4cd2d1a52325c6658ba3196a15f41b44491915e0b0a239c57d03d23a6c1d44213970a084c5b64435970a2e941358b6c884f32545d081cf19650c1e1838c4a862f109c18b8cb704c23332213ccc31a2e099465643e590f611bc6fe4351996631d40f38ca6862f09bc1348ca085d717e430b83210b0632520b5c16b08e90b3e6a985bb07be0f8423a425d8852347a0cbcf7f0856109c5e140c18e2616bc7878beb1746013c21a80c08247048c65b8ca104d62f5a091c1230ffa09945f64123999a09c45ec40ad9a4e09c45f34025832e009405685350dce0e84167859b0c42048c66f86d104ba337417585950c850bae32c8a3b146e35dc66c83c307e210b45208b8b177a206427283e519090976798801d110209740458bbc859f009405685350dce1b542fb425d801e02d2091c0ad0a6a1b9c36a83a1032e337c3108025155a097466e867d08e200b42fb859b1aee376c66c859f0b6a328c1678123056d0b3e66f82eb17790ade020822d016a32ec04985fb0d0e2f6a12ec025032e02b429a86e70da2337c310866b16de3cc466d83bb04ba220213dc4e5056d09460f281cd17163c3c65140ad815a3c5c358819719be009413d8cdd0cb20e8434b80d3059e2d342d88251048e09242df864e859f275c07880e5182d09ee05680251e2e16a412882470a9e02b401285a904a2091c12481971e2e17a41d0869707a6336424882ce815b3c5c0cb8cdf004a0e84056827b1efa36345de8cd905d710b4489427b849a118c17540ad9e2e0e8434886970d2a02b432486b1032e337c31080250bca0d4466e867d0b7e2ef4124860f0c96169c2bb8d75062e2202091ccd303b607c46518473171502b678b819719be009409183a10b56337433e82eb0bb6196c3278f7d1ea6363413d8bbd007633640568bda8bb700940cb8f1702460bac66f85ab19ba) (q (ReplayFast.packedGroup 6 0xc920c9c071005e0054625818f046a329c63a820b015f04bc1608c10805f0054145819302c601c400a81dd0d9e1d0c2588223044e1b3c0e4802f1a522f2464b85a30afa3b843af87d51a0e1adc15c85ca805f088c11386cf039219645f48bc7192a0234240802f0eba35b43928203174202bc216847d08063472101c2b91c7d07ae0f580051629064e0388203032610aa101c015051601c40ee874708f107760b18196839f171c3f687d90c3d064e36785eb0e8501e603c8c6a82a70fc45cd411d84e233a2038c071002a064c0a9828d023a07741f781cf032d077600a8071051a32d4129841c823b0054038819302a607fc63a820316fe32d40e4824b194217ec0ee85eb039e0474759856283bb00540388cb503260a340ee82538c9a32da0c9c28b0029054e00a807102a5058e146801482a7080c5bf8bd7009e07fc63a8029196a072415a828d0eba1c940cb81cf0772312a038c01503fe054c125828d0bea01c400a82031746054c5e4828d051607fc1258163032631b403c826f04c1064e129819304dd058e02881c917d6098c2d48641086631b405fc08d031e063408d8163017e1762131c19717d634b4138826192b21bf44af4153802a080c0388ba303fe325c0148d07051a0a2c1138ccb02a62fac63680791a2a0e74130894e832701e46364153992e07243b0826319121d5443886970f1e17a41e94071802a080c0ff828d051610ac32681930496101c028807105860fbc64c83ef1a120a2c0e481530eb61e2c6378079031e345c08d8b0f073a0b64358831c87df16a41f742c383fe0a3412585f50d4d01c6125864d002a07242098071031e063408d8163058632645e98bb90b52190404685d9086602fe05f87310e410b0e08d8015039200a40a9875d0e4a0b0a038cc4102a61d743928029057201c2209c65f0392324c25784130236063a0c9c42b0c9a197c00a828b051a080c0ff81c9044e064c225805108c217ac64c8d0902a631bc3aa8079067a0c5c2548d1688c3014432f81ff0392331c6818c9302a61d5419e841300f212ac688444b973e17ac5d241938cbe00540e4819300a211841c7844b098a32445e98c7900561d8439083b8898b014401481530eba1c941dc44af80523c8c0a9444b839231445e8844b188111e64a78005121111866638be71926112e3b0875502a5064e5bd8b6d170a2e7c3b0838f0eaa064c5ce442b802a0a2c1468196835707246378bb7188217e40d58480883b0a2c0cb44078bea2e921f8c07916ed0ee60c7811b058701cc15cc3e708f9094e5118005158507762fe8db2832f246c0b5c0051319055e2a689e119bd049e1298e80802b005409383a105720a1a0a0ccdf194633746698bdb197615ec1f84127802a065c161840702d6049c1338aa11142227c01283a10d2e07743458a9f0d52039c5a689df01e21f8c6088b73186230cc0ab8b490286050402883b9004e3912093c12704cf14a42648cde82d7101c161801504ce19f4327816b0256003c27f416b87421a5c33e824d012e02d4794800f0c2218f42d9816a88233ab42a941959b260652203c2c3032e005433c84068587065c00a82670586101c2d481dd8c420e8434886950c9e183c0ee8610880f07b44a2415787421a5c3458157153d0b0e00a819704ce0b0c2a782470c1e101c3358621076a0ebc2fb8387031212bc4654407804a001444c85aa8587099c0cb80150cf6115c01283a10d2e1a2c0698f5f128507b626281ed19bd093e5c2824f050a1dd41198eb10995099e0cb836c83af099c63d41d58fce075c0ea8ba083db193467041df994613ec5bf419783be065c1618b7f002a328c65381ed10ce32ca161c015032e13ec651419783be00540cb81d884db3a2c1d041d983b2075427e41d99716076466941df802a09b46518c7503be329a136c01504ce118463d4267839a072c669425f8162161c63d41dd99f2228a0cbc03b02573d4c1d040c9875a0b1200ac12b01920e842cd8c59032e10ac064847902560e846c682230b36066c288801503ba2a8c1598691165a1c241d681ad0d763e9400786d3083a0c6430a81110bd615fc13384c714fd077613681970856032423c812b074236341118e8b0b3600540ee86910d2e1c240698fa50da6107430a85eb0586099c203825f159a1bf4565425f81ce097a203c789144d0b0e1d68c4b11fa31820eec1dd075a1c1418b85eb04cd07763b5854b03b909b609583a10192166c62c812b1b1a03240cb842b128a11e411183a10b3609b427686910e123e944ad86d3083a18542f58267075a312c1318bd08257101c0cb842b08fa0054161840d08161d0c0e8812b0b022a8a161c4070192065c215847d0742005437a86ef15461a4434a8b2905861d0c36386a902550b0e125819f0baa1aec67c821f022215fc1614407832e10ac23e8407081a07444a244078dde25120e7ccb50cbe32c20cbc42b019200541d085c9032e166c11181cf0c86363412e89a70d9e152c387833b0d7a112c62c8410839f1a9c18b895a832f00541d0842b032e04ac2d885a90d9e07442038a9b0d2e1b1c12e84f31c65065e00a85c908561a9c20383a10d2e034c353842b002a25141d086950d2e1a4446d86a70496067c345851103a21cb40cb81cf164213442338ebd0baa0c6457f44079546074437785f3080e097432dcb251642) (ReplayFast.packedGroup 6 0x55202bc015005e00040288043023a17a41d783b5194e328c1238c75040a00dc1b5808b015e0622028c11d0d62000465a802f194619840128005002a0724028824d1776015c6598141851215ec0b14057800201445dd802f049a047465a8ca30cc2009400280150bca17a402b8b0c80a3000465a802f194619840128005002a07240ab8051040e08b4768814082ab07240aa411d800232d40178ca30cc200940028015039204741268bbb008632cc2bd8ca70d6e0a240b1c7790eee1c343ec85cd0b8e0f9c02b8ed8808732d46518bbb049a1984012800503920a243bb87d9008636dc216805719621004657411d823a000465a802f194619840128005002a07240ab816300df08b4037814082c707740abc1b300a105561168141994632845eb81271ce205a208ec001005e0094002811d1966329c35b898e823b00bc00a811d04020a1a08ec02f002a08340008cb5005e328c3308025000a00540e48051049a2eec58785e705121ddc3ec804300af10b46bb8cae80a30054017820500823ac40008cb5005e328c330801503922f5c437822d1941010e30d85570c3d000e76386e6800300bc000824900a20054017862102820004124800300ae093401d82010d82166c08e80430ad9022e09d808b03a5010e00a802f0c42050400082490006015c126803b04020ebc1b580430d82166c08e8857076a33bc03f86a9031218440e9813a823b0ed42e883af004a19f433c84570c1e169c04581891c56354c41b883910aa20cc26c8844811705fc1c3879f0105015e0a0802f002a000c000824d1e8608342f4856c800700bc00082490006014632481ed0bea099a001c00309d9010e0e48cdf19a633745ed80430d6e15ec029811d19c1010e12481c919be334c66e8bdb0b461adc2bd80530b8e1fac19e81b905aa0b5c6688c2b066a00643f74003805e000412480030cf219f400a804300ae0832021c003005e19f4000824d002a07241068edd0086094c038825900a101c65f48beb17be2f9435b816680a325744ac86f912bd010e0e48cdf19a633745de8cd90b461adc2bd842d039d000e276802f0002000c0a0824d002a0ed41d78171016e179c1ad8201004a35dc038804304b60144335825d059501460128005002a072433d81eb1a5a348422b842d00a1010e4a9895d12b22544491853108ca136c02140718bce09346bb820119be2e2c5de8cd901160f6c028c9a9134a24b426d852b00871d242a44003802a179c0178001049a08040128005039235dc00182890ef21d946b1804303a609643358beb16da2f941cd8be68087000400a802f049a179c6bb8025000a1884021866b0616080434285790369010e12e89528007337c5c58bdb00a20654335847519c210cc13881548003050401780150002010c100800300df024c1814003805e005400080430402099c1168025000a07240014043800200bc0c980148003050400a8043005e0814020820d1e860ebc1da8025000a07241168e0700de00040ab406f82820054021802f040a01041068e07045a17a47a18025000a072405a847d0126058c0938070808701bc0178025000a00540e4804304ce082c017801500de064e021820680e30a243bc87750eca08cc2658051036e080c2ac8ccb05062faa037c02f002a08340378141005e00940028015039201c402083b5075e08b4120838f000302d423e809307ce049c09d8189023600040c9866119962fac3b08496832709845c540018326098414287790e460002130c051197633645ed802b0ec233ea120c02f02ae01c4020806f045a02d40498209824e256a037c02f002a01bc01280050366081c0e48649041506ce01780430029065666f8cdb19b20b4c234406f8c9200bc0128005002a07240378209045a01040ca406f802a179c6ca8649028200bc01280050c4207241d085111e0e0814020822d016a03d40c983b5075e024c04c868500a2049c079813b134221640c4811b1c4601bc335858280df058c03782890ef21d940d9420b845a3b4400140438402010a0a0c20b028200bc00a824104ce0cac0ab42418282065a105c141161d07ae1d28d9303d506d632481c9074214443428f0701e626840da80510c72080c69641eb96d218e45e54141805e050400a820b048207aa127c005131623e406980e316910906126824f1c1a166c33c82490c1e009400286210482210c6a9424196ea0902127c24f0cf9094e5e38bc917663afc2bd883a849f093401280051dba26144c78d0d0d6e34a41b38bc683d700bc10581ea8483092433c860f0cfa0094002862108ea210c30c420b805e00542f28543004905562fc815484073bb40db41b3836e06cc2aa855905ae090467b416399be2e2c5ed8cbb19b633643b087a107350506324802f004a001400a81c902c60774116820300063ab46fe4003824e050414287790eea1d94119820b0ec22fac5f48a6f0b46000c0db420b99921c445ec4203808219240128005032b3ac40208193024e080c0ca843a8407337c15b85a319b907ae106801483bb00bc103801482c7058c0208eb1002a00bc11685e50bba174c0938041014e0094002862101ea376c3738537158a342c55f4193849e2e2a0b1c02f050e01c600a8205005f0054145819300e200bc4e58163196600541d08ca718961adc0c781eb169a1a5c3648e3308fa))) (q (ReplayFast.packedGroup 6 0x183c2c880391c39021601f866b000216d40ce80851dd23c2477280170a1a1aca042c02910d2091a01fc0290cf200fc0008029049a07dc09580071e1101e60fb840d00761142037c391094a2e2c5bd8257174900fe037822d012e084400080290cf219ec25280a708ae16bc0128005033a2dbc03c85e50bce051c1d085111e0e1acc05a868b0a161434292853708ea00fc04282e51ef2110c2c2808b031e121c6f182f5099e0a54341831915e605140ae873d0c3a1e343ee83270a920de4589408b822a05dc09982ef09f1021622a8e23049d01e6014867900e700540004039931626441d08691007101be0148679048e0196020800103ee2e4478440398df2263a014c001005201947d780390516000401c81fb0e8600a4111822700de06ac636406f80ca000401c81fb0742063c587869702aa22f47184065851a00e2028c005131d00e6000802900a23ebc01c40578b5e3c2403285188073014401c8b5d16be000403985af1e123c9c03280630109014601c80010052088c02882270d5a16d41fd8ee90c1e2d4c3378bc903862e8c2198b9917d63b94026806300ae147c05f817480a30a3c01c8d2d0c9200040148223192e2d745af822700a234a433b85a1023a2e8c03780591e1e08ac2dc85b700ae045403c87530012102c11080870c4a2daa02bc18d18d900e6000802900723ebc01c805700e71d0c00080290526059c11180730c963c3c2db84ed1baa1d5a039c74302ce000401482231e1a192a02bc00100523c9c784801100c6019425a87130b5e00e4149805700e619343b48b61010b2dbc1c64073800200a41498f271e12018c03287130446059c03980850d560ffc28983dc810b16bc75c407388a6010c64c81e51a11015e5d28b3116da2ccc3268057071a2e6c2af83850441015e1398632807300040148223051e00e435685b50c2e070c00b8610807300e40338029044e0a3c028822302a500e60148227051e0144000819d00de00e4172823f0bb615742b285670ad23f145b5818f1baa0e840d8869c80730a3c014822700a21924000822300723c3c02b4039851e00a4113805100de19dc00082230aca16e42db81bd00e601e40048039044236c40c682c680f30214040840b021a1f3c3738f070a163e0a039c28f0052089c02886490446015e5b48b7b174a01cc02b875e80e700a4113828f00a2088c325848080df0004014822314b23c340df8b33174a2cc45b680631ec6022c1398b9b059a063c27b864b0c2d0146000819d0b5e1c4c33a8f090616001c5b786b31d8e0974489802f800a2612014c0010052092c0f9806f00a20004014824b00e600bc3a18d2900f22e8c0f98293011e059a03ccb5d16be07cc7868f0f007601640598815010901ce0008029049607cc037828f00a20004014824b199601cc6948b5d16be07cc33b807917463bec047c1f11a0d01e602c80b30076055c042407383e619b433a80af1a59014600080510052092c0f9806f8b6a070c003812a80a30004014824b03e600bc3a1805100de0a4c0b38067000200a412581f3052601cc0f8874312b6342465f8269019233fa039c7431a5600a4000824b03e60a4c4ad80c90d0101be0008029049607cc0178051051e01bc05b80671df6076c03981f11a1232fc13482c503320632039cd2b00f21a02037cefb03b618d40f8830480a30004014824b03e6014403782930ece157462c406f80a200bc3a1802916d22e14047806f170a0c843fa8233028229ba037c43512b501460008029049607cc028803b0ece15740d64051851e01440a081da80a310d40ed402f800200a412581f31e12001c7df4029805e000411a8c9700a207240fd81f9051a0a2c6948d0717460ea435b80290eba1d7c39287d500de030436b8beb0572013c039811b031e31b2060cd290d9e34941f985cc80df34a469687430b7501460008163005e332c0608235192e01446948743052601bc0b34051846a014400040c1846a325c00080c10cda16d41fd866f1a52070c5d18d25009a0ea401481e907e63c82060c28f0c9208d464b8b5d16be000469680c11a5219dc2d0811d1746085439a81579e1e3c34086840b0545030633a80af81823492037c1e71a0d00be000802f0b6a01bc1458156805f08d4000806f051600bc10a87351e1e3c3427a810d0b7216dc3e786e70a1202ba017c06f005e0a3c3a1864b02cf0a2c4a2406f805e0004037816702d21b5c367819682d3059c000806f07f600bc0b483a1161e1a5c2784169800216d40b44193897e071a0b4c63f0c862c3c30687ff089d059e146806f0002058e2da8157897e070a0aacdd508b6071a0a0cb8502822e92037c02f00de1d0c0cb406f851a00bc33b806f07ca08d40a9c64b1df50506134815280df00bc33b8279000208d403782150e6a3c3c7868037059e04342058f070dce02be28582a280df1d0c00084bf00de070c2cf808b015e34ac64c811d88e607a43588616815f02bc5f48bd303d21482057c26b18f2332423986b71be1022e325865080df084c5d2877100af1c7417540519e12001c0088ec28087256c4d78637138900be00081fb002b12fc7844001802a07240178025000a000465a8ca30cc204743588051008632cc103805702822eea02bc207194619840e4806e808700bc00a8001196a328c3308025000a010c02b80411d62) (q (ReplayFast.packedGroup 6 0x5201cc0390002162c01480150c120124032805306d60c2c1d783b5033e127403785e90bae354c38a86c31b9612e42298189132a02b409d405380723b24000858b005200543048065009208c424e808f00a6236c0cf8d5306d6018c27985d50e31018e2f785ad08a62654031894480a72a8c32d805300c610a4399406580720194000801504521274047807880cb0f5401c8015000218240cf858b0ce2236c6a985e5000218240cf868680a72ef45dd81cb177100e602482050052012401c82be809300041148014808702440494015802a00040218237007602140398597033618a40248f5b0c460ebc36087ff0d161b6c36e86910a7612142b483bf005a05ec0b98cf91d9e238c63b807f024225b2024c01510ce010e014808500e6000400a85970336014c03286c10ffe083479a8691001e01240368c7d0c0e11f422689951a46349c329804280cb014c03985e9002a07fc0148d7708fa3b3404789bd01a6266c4d384670bc1014e029802900ca0afa042c073000200542cb819b010a18a436086910c4614ec2b4818480e307540388ca2810b01cc0298029011617a4042408b802a219c0148094810b01e4045847d01090256029806506d1024e670865319b9024632b86651a5501c60ea807080e700a4037407183de2dfa032c1d903bd014e00a8035846e000200ac053048a00540e48001005201c41028207075e019409d8f771d92127401a808b12b501be039806e811f0214045c6550cce3382042ccdb0cae349a038c029002a014c122808500e10196093831700ca031c1cf8f7704090216049858e80db22942ef853a80a701b40458084806b048c2028cb11926331c6938be71a36340c2d286011de2014c04883b7006a16243b18d7b0fa21234154821b0cfe034467a831f0e75022e1458014810b17f421140799f6226f2036c28d002b005401482be804b164c5ff4015802a01e4122803900520ed41d7802500da0e7c32b8f77041101e60e8801500521bbc2ce83ad00f2009423d872d0caa0fb203cccff195a0734647407389da1bf438189c680df386c4df401580520da400a802900dd01c6093842280df01b47d8828080db075c6514065994632ec1328ce080c7336c4d18cb08083078c6518ec119b900e612f80b11945005600a8029060e108a014c629000100560918423002a1942012ccb7193207346844015800219cc0e84003881a021a000c029002a09341248003004a00047d781ed02d600e402081f70d820ebc345869701a601364de84d10fca3af409f897d070e24d2020c0290006000400a82491f5e07b44a2824d0256001c01d8f09006100e60148003000200541248faf03da13b200ac001007216d400a8003005200947d78247008207dc133816b076a3bcc19888b90c7e183430584b30ba201e201cc039005207b40018001009a08b41da83af006e256c030c255149101360308001007200a400a83af076a00dc185824703da000c012819d07421a5c34580d3009a26f4268894d1d7a087c4be4061805207b400184ec809b0e8404b85650ace3a341b74039805207b4001816b004900560008163093e005201bc05f02e23da2018c4d519ba334c0f88b8a802b0054039802903da000c00083b509da25142e88f0d0057110463d8b8b03d2337200ac003005207b4012800511822a4c12380970002067400a864b0a060b7402c80371bd204b40118131091207146ea8b0e802b00a40f68003004a001454980010b5e106463d825119a5000e031806f000200540148061049206a4032867d00063b7c2378ee880070004001802900c601bc1d7806103ea01941da841103921924012800500720a243bb86e300562da45b68b9d0ae200c462a402b80520094002806f0392018c00081f500ca000c1d78015076a10440308649049200e414487790e4616d40158071038e0044026864500da0e1c08d818880e300ac01483b5076617440c4811b00da013c0388bb2805700ac0138bc280c3018c02080b50132007400c806f03520254001802900020ed404283b303120ebc176838500ca17441168015082207d40e485b50c9200940ce83a11e0e376c34580f301a6140409c84cf0116130403087e48117337c66e8cd30d6e16fa042c0630082000400a80798b6a2e440e3406f800200542da8003005201bc282824880df00040b1801480cb018c00080150b6a000c01481f70a0a00a4124806500c7000400a8003005209342fb85b5075e0e140c94015800200a433c867b002a01e4001859103ee16bc1da8f091e4e018c1d9818900de17c43ed8e8b066501be136810a807f25ac4e08d391265005601482470006000400a83b5075e027433c85dd0bce0724123824d012e19ec1c785af0c9201ba00ac0290cf2000400a824c80732e2c5ed8cd319b2337435b87f0800700a4000803f000616d401280051086022a001c001005200e433e803f04921b5c0428247008207d40e485b5004a00140ce83a101ea166c05a8ddb000612fc37381c70a6e2164047894d18ee0f5a047c2470c92161474b89a1119a0aac323843b09820e9c23784b6810b000401f80290b6a009400280850492070c00b808b8c2211aa042c00102c600fa01cc03f010a17942ee8029000207dc123860f0b6a06740a38577005200940028038810b00fc0148025000a00040428249049a) (ReplayFast.packedGroup 6 0x2662a3834f06b2000204ac63d0c762532049cd770345024631388d2811f0e1c3b7408b9e223c9c33c402b88b200aa042c53304f5020e36c834c80ff005c13b40798da20e8a03ac19f026901ce146820c80e3005c16f406d8d523722035ca59037e044c0be40618bd20d4202cc9c506fe256a02ac387075d01462328982809313445844035833e39640a5402b8786134c1ec8108802f0d6401a8005132200ac00b873f030e2cd400b80350056012402883490076034c01b813f112d014639f8187000a0d245368b07166a04fc069877311d61cf434580cd0fb634e45724049805614d401a801708ba2cd429a85950a7a00140768357130a00ec069803d130e04fc23f80e70d9a397c79d402b802e00d46e280491b3637141a4802f01a600ac1ab803d06c200da024c017006a14d42ca8aad1b8a3d2c22b80050092065c47c89870c5e0d5c01e86cd086d01260178035923e243c01a86ff032d00d648f80171e9611c455689130092243c4768037122a371410b803b01a600d4485857506ae00f2024c0171e9611c455685351226243c01b804901a61a5c6b5813d113a037c01e869906c61a7c355890b1006393c2f64049922a03942228c02806b37543ed85bd0d1601d200bc359002e014402c401786b2005a015c48b000a207a00bc53500b200141a48991130a1bdc2988197155a00ac069881909ca1ba44c380351b8a012401d813f06ae00f400b86cd0d46258c02a80df02b61cf4066818b095a38d202ac4e51bc500d600289850a6223e40708357007a05143668daf0e7a1d040c58739095a2132015c6f70d4214f41a4802b1b8a0bcc01d402b800a26140cb8aad006e122c26f8531107a21041a488f901c600d40158d99024a10242e085c501fa03e43f18055028602ac32e8ee080bb11640c587b10861016648e835907d1013627180e106260faa024c12f1909010e48686a31215010634586971d7a034a01ec973000a243201dc929000a241201bc983000a244201ac8f90626263a018c05d023100ae4c7868f01a5005e00b8928805318c45b2401786f625ca00ac99d00d62402000c001002a00ac00b81f9005218a4149402980560a3c00a802b002e07e4012806e802f00a4031802b051e00540158017006a00c4389808e806b0a2c0154031806a00ae0008629002a00ac00b8001006200dc11f85690456017c784803b161d00de4aa803680630054015801700be3c2401e802b000200c43148368807b00a400a80170056017c000823f14b23c242db80730d820ecc36386db0dba355c062402b802a005c000802b007a18a40fa8037161d00f6000862900562c3c0208015002e017c7b4803d07663de2020c02b161e005c00a8001007a09146aa805f1cd610e201ec029000200540fb802b009200f2015c029005500de1d7836b076a00dc122402b802a005c031805f075e0ed404e803702e209140fb81550311009678785b700b23c240aa8756802f00043148015002e00940fc83fb06160164784822b000208dc114803b15463bd403c863503ce0c12012c015002e0164000802500563c3c78485b50c5200f602184ec805700043148017002a01c40fe804309da009600a801700b200040128f0f04563c242b4803a804b00043148017002a07f4360868b0d2e0004012804301a6018c02683ae804b01640fe81550d8207d40ce86030b6a0c6c38a8c77001e020a00bc0010c5201bc000862900c6000401e823d0002005401e8025002e0184121802b00822512030cedb165a2ca457b84831f663d8a012c03d0002090c012828b041d00960008025046200540ce85af03f617a41d783b508fa00e403080850c0601b2030c13b0cd2018201ec001007a005400b807f011608dc047c64b057d022e020808a80ff000400a803d002e06743158623165a2ca41dd88d8802f162c78480170c4601fa01ec28b0002005401e86c10d2e1a2c1d780d3011e0104026408f8d821a5c1e78b2c807b00940ce85af03f607dc2f483af048a1824152847d007200f201dc19d004a00ec6a9877c811700c44a2408586160054000858b0b5e0674311806c80f301e464c407f833a16bc2f784f300c901e65e9826b18f101ce0188aa280e3000400a80498b6a0122029cd6b161d0126301863e807b354c38a804880771c54360401580a601cc01e80290002005430186690c7e16c4038820d040e1b1c5a6803b09e63812038c001002a19a4029803d00e6081c01486030c7e16c4677822f024e11f4020895a80db15dc6a986911b960622032c7150975014e01e828b00a50136026891a80830104333866319b901266ed86891a81010666d86651a4500f601482bf000201042cb806d007a0122020c06d007a00a402082be80a700a4031403d802a00a4000860300a618fc2d8864308920f844d6806d00ca0a4c11b8b4d0dea00f421382b30d821b1c36d86dd08da05bc7528490807b021c7ab84f3007a103a029c001005201b4029823703a208a43bf405380da00a4000805306d101b60008669002901960008015034a00a455180650082165c024406595460694029c23703a101260208071007606b201cc3bd077e04da00ac001002a08bc0248039040e00e402480410072012402180291546000400a819f0c12228c012805280c701e47d8898b0dfe2702029c53b0d8100e60008039045e)))) (q (q (ReplayFast.packedGroup 6 0x3c5c03780551cd625a429b80d3006a26fc6e187bd019a00fa021c043120901c61ac80710a6a1b943688b870742027c11b8218813f0d6403885350dca1b445c38ebb074218ac31483b5075e00340c1839700f63d94092809f100a026c06a409f80e20d6429a86e50d962e1c75d83a10c52034c078809f0e52090c06480ed01ce11fc06f834f028a3cec0718b43185e2ed439e8e5b135101c61ac83a10c5201ba016cd3b08e200b4038411183420b9c3ef806d024900c628e87cf08aa0cdc018410786b2235a022c51b0a2a3a0c6ed40398c520e8433d803911aa19f44a685e50c1e289200fc045003e0aba032c4f70daa0d641d78f8d016626e434a821f0452354c032852d07f21b1c3d581071da504264938ebd1209015e1d781110516015c3ef84c280230044084409192be0ddc4c040738a8218a403f8aad001a02441d0851b0da21a7427289e50dd20ce4038849b0ba601ca053c9d5014e27ca092cddb1d4d048e2758d8d05c23d4c69f4121939a00bc4f6411d875e08a410e41199232044e053897a8217247c01a89c080670d7c01940f5853e399c11d40e98bae3e9a06acea90e5603546a340dd81d20372008c0f512460dfc008410992e224e41be895e80ab0d4c02a40bf861202fa07ec6a909e63e82044c08912d903e615983b481eb0e0400840f39352270c0b6895c81df188c6a08d531f69037e4c080df12fd02462af81a90121038e1a7868f1869037e37b897c816b1a8435c4059890613a429b86971d9a35ac349845f0dca0e8475184e7008e350428a8e3701aa0162042c91b0dfa246200dcaad0c52021418a400d8036003405a8d4481a303441b8837f1455034650b8375144d02de05b891a8127011c04940c9923e247437b891a818f18ac114869d05360cfa062c9c3126e25744d881651351030e49c895f135627140b289b2818323fc37b8902816f09f448440b386a62e1c28783a08163285450986fd1421026e1ef83e108ed0266482890b1212247c48a837301dd006626b84928023252c1c18924801300740088009003201da044c27d1295020e270899c80f7026c21040779f1a054202fc4991ad2012409c400f8c52289410f88cb001e3d4c060402589ee2de435587db021a2cbc09c802505ee35a4024c013109101166e589bb074101067b98044806b034c268852b0a8e00d40208049027e039c037828f14961a2c24980b30f7a03343e28e6b016d01260178076808300d40698041027e039c03d807d0106017c4d58e950091020e07384d114961dbc345835b14a62d243ac85cf08ae04143ee841712ce255c4b2405f8dfa039c02f8835134d01f627b83850d5639ac0868dd5078a1dbc14582f90b5e3c242f788bd021501ee1aa8547000200bc0c48fcb094601ec02f807d1205010601a80d309a200bc419883101ce01044968a4b0c520a3c3458e6b14a624943e385cf07921f7471e88ef1196020c50d892e808300bc020407d820a10fc180837d02b2357c2b98429159901ee09f80e709a21bf44b683810d4a20d40448a0480ef24dc37c8938809325c43e2895e808324d437e8938806b026408b80d30162026401a898101ce01044b0883512ed01065bc897500ee25da01ac927005f010404e8005005e00d409e8972806b151c1ea402f813a151c1ea8035013a010401e807b018a034c00280e7108620fc01784f514961a2c34a8fc9130e0b8c024800b064501ee017809d0a8e326c03b80d2805f0274017407781ce0ca2024c4f70bc639b403e807b0046030c20f8e0e8083027400280410092230c37c88c6809300d40028041013a22c414b834f028a14ac46386fd0d9a374c2cc88bf0f221e4c3ca86290f821d1402480771ad501260028827032206740d0852b0a7222ec00f847f09a2039c5298dd10a0e3034610815f0d1a10942ff85a50ab5010601a80410a8e027406283d50a6e1a5c7668d710776232a020c547013a0f5404e80c50c52051401a852b0a72001402085e3087a034c4c8896308fe1b342cc8dd30c5a1e4c33b87cd130a11bc20d89868083027401a80050092034c4c8803701ce01044b18dd30f221f043098984808301043ed40c58a8e027403140c18d6a093205fc3710619027604e803502fe128a05bc96f0df225c2059ceeb12bd029e1a78000813b00d469780b080b31aa46f6403580b2151c01a83d480b3016401a809d014e02cc2a38005031e258c421883f05fa2aea059c005007a367c4b140a7800a00d447c409d80b2151c01a818f16d6027426e86ab000a00f40208e0d1bd624f41ae83111bfd027600288f880b3151c0318035813a00d4053814d070e0d5436a83450ede0d542a380591f6e01ba02cc5470002038429580d301e2017c07f83010eda357c34582c9074208a41178c011812199c02c40a7814e00d404e852b0a8e0d64314800107420d3c345898112c21be407f830112fe1db434b80d2814f027401a88b71b3e017e4648970806b14fc1c48547016205341aa86d51b620d0c1a2829900de029c08a83890d563ecc1d982f901e21c4c11f8223044e017c01286c70aba15a401a84f3079a012a058c54706b20004057c34f116d02b60788b70814f0a2c1d9409d813a0e1c0a683550daa0d147c680a7120620a447f86f9120204f4314828f043e292c069894d0d16039c7d688d4814f1bf4481409d91ee) (q (ReplayFast.packedGroup 6 0x1a5c36d8009001f1504587400d821a13ac29b8483094234fc049800b9e3e3e0a004c4eb0906043419680a30d5e15ac2b48f83099a148c40983e3014236b2001c10d0a6e000a003c5150a6e1b9a001c4eb01d63e02000c35900060a3c3148009011e000400e856f08c6088412440018016000c14783590012001c2f283b30c5219e40e484a3001a3d3c0b8803907421a5c0bf80f101a6212c000808f1cce04ec34a86490d620e6404a800f014e1c2c412870d08ea0f9c2d385cd0c1e058407282a7183d003e1ac8003051e18a4003800b0bca19e42518009001a02547a781710072115c1d0869702fe03c4069884b00020ecc0478e6702761a543458e4316921f742e7848f078211d407e85a718fa183c40e82ab057a0ac44988cbc8017001c001828f0c520d641d08009011e0ecc04584a3001a3d3c0b8803908ae1a5c0bf80d31096399c09d868b023202747d589cf024232944e440098012001c1ac80030c520e8434a84a3051e0034007800b0311003e0038003051e39ac35583590c520e8434b80251c563a2c42c8d31092900260038359000618a41d08695051e0034004800b8a6a13bc0168ba68013001c1ac80030c520e8434b828f001a3d3c251818909ee0e5c004805b10aa00d44174009801a003a001c01b000e000c425835900123ecc00880070d56000c1c4811505f20524145884b06b21b540a68db1002a1b9c1a2823f16a614342ed80fd0b723b3a004c00706b2007c02c8011003e006c14580030a8a001c1ac86d5070e053474c806b07623e3405989b91f3a0054769821f0446004c0058021021e253404080fd00da11f400486bd006602c40178942803f0d64001817f01f1006e001800706b20ed402a818302fe0164008c043009900262338999072a26f2001c01f1d760d64003805901a603c439f853509de150403d8009000600443558e61078a1b1c345869100ae0eb4088804b01d20aac02080d511fe09f447940118006002400f8ebb06b2001c02c80d301e213bc07a839701ce00446168c1d054e309a001c01f00f63aec1ac800700b203c429a8ba709de1cfc36a8b870a5a1a4434a86230006007c29a852d0c46001c5c386950d221a2c36a800900f63aec1ac805901a603c439f84ef023a0eb4006812500b6354c07e803f0d8e0cec2d7852f01ce0aac02080890f460bfc6078c2904b623ca004c01f00f63aec1ac800700b2034c07884ef0e7e14d42a0800900361aac73083c50d8e1a2c348805702220eb4155803101d2012e0068124806302dc020401b8012007c03d8ebb06b2001c02c80f109de14d41cb810701ea0a2c03c801b0d2a00c40e0812510c621e443e8875017e21ca018c3970d5203f4363833b0b5a012c01886e7046e306464185610de60344514404b872e032c04c4009803e01ec75d8359000e01640788535174e13bc39f86d5170e14b434886950c460194001c6ab1cd60e14363828b047a08dc00a80090fae000c025814f05e1019600f85350a5a001c5c386950d221a2c36a807b1d760d6402c80d301e213bc39f811d075a0034092805b007e010405b82aa807f13bc2a080db1f3a01b200fc359003e062407c401f86b2007c01f8043800202bc08c403f803e0d6408c8043123d007e003807b06b23edc03e806506b601bc01f801e80b71a4436a805a807f1a2c01a80d3000e042c4ac893312d61a94082803f0eb21d342698787133206bc375894280df001c7db804c80b703a46a087150a22087c1a38249048e3b4c0d387a4809b021408540438dfa246a020c921120e0d2c478401b87421b9411b86d10431005611483ad0689001e00a808300360a3c00380c905160a3c1ac80df12ba271c4a3834f06f20c4402083ad19fd00561ac806f002a060c07c401580de3aec00d828f000e032406f809f009a0dec048400780360a2c147806f0a6a3aec2a0807106b212f4296807b00e6020c0038043070a031c7c684e51eca016c49b895d138e03144a383830b2a00541888b948087006c03785350a5a08a436a828b00e20d640214007810601cc00d806f0a6a14b411486230c560a3c25e807b0daa0a2c75d80710d160d640608f8d00120cfc4dc8f65052a1a0c7ae80c71a82001c40280d70136351c07b82e901c20c4c755873707921dec40782d1057602d42f98b830b861c9a05ac4e509c616541e580c3082a16f405a40c18dea006a041c01b00de0a3c75d80c1120101ce00d828f0191010e4dc83ad0559006e0378ebb00e21a2c1ac83b5075e060c0218083019a03b4071801b00e60e5a066c35900de0ed40c18043019a020c076893706b20ebc1ad88090e96187406f8daf0a6226a2076c0cd00de3aec4804083819a010c1ac83af06b601bc1da81830a6a3aec7358969120224dc53088090e9a1ce409f80f312de16540418a6481c7034c06ac34b09ae0422066c04306b20ebc03783b5030603541cb806f01c601fc36886d30c5201c402180d506b20ebc75d80cc81c701bc75d8359076a060c1d7835b009a010a06ac359075e0ed40c185351d7625a41ad804d8182013404fc9350dee24e2021c91d013e0d641d7806f1d7601c4064862900fe1b4c3688043019b01cc469801b1cfd010e037809f06b20ed40c18042813f01bc29a8969019101be04f828f00dd027e1ac809f1e2e00040668359022503361a78116813f) (ReplayFast.packedGroup 5 0xfe08d8001002e00fc4c7890f0dee007c556898500fe033c365803d069e038402188050dd2115c4c384370c6e11e2021c0311ede03c4617404180022104002882c807f1bfc01c801e800f135c003400f83421a0c0074039800a005c01a84ef105614d400986910d2a34ec00840358df6001448e401389de005c00683a11b7e1b44009401180260044373403386ba23e2017c98b005e243a018c0d313060f0c4c240238a8a008a016c051131500966ea87db01fa1634348801c8037139400b8d6b0d2e3b3434980210742011c00d8e36804704547c14021802e3b1434d8f48803f00040cb40098012011200ec0090249006e00480ee802b002417e401380123702008c0091bb5003e0048576801b005c5d4400b8a6a1652004c001105e0014421400781fe3952001c0090006120c275810d1f060004003854106ae3c1c58740098002000c24184eb021a3e0c19685450726032c1fe8b39168e02ea003c0030d5e13ac34b8fb4800713ac08685670016001c006800f000e000429b800b02460024357856b0ad2000c08684eb09061b541b28011066a0a4c3148f070496133469b8d8880231b54357856900ee0f8c2668f070525003e003800b09d604342b38357001b3d9c02f84a0800f00242758483021a0cb4357856b0ad2000c006886105f615142898517037a032c06e8023000e08e411280a4800f002c0048001021a1abc00682930c52120c275832d000e2182006c0010d5e15a42b3855d00060434275848305ee0a8c28b8efd01ba0d5c03a88dc801700243578567021a06ec18782f700160eb406c8da680170024086800d0ace1abc0dd82f700160a340348f6705222c3a006c0090ace043418786af03760bdc005828d07163d9c029400b80120a3408684eb09060cb42758477122d002600486af021a13ac29b848300160a8c2da81bb0b5e048c16e800d0d8a005c1b6400d802e1a5c36f86791545002e0048017021a1abc2b382f905ee0cbc7b38da707563c0c00486af021a0be42b382f7065e3d9c0064009801214dc7968003090613ac08686af099a0f8c004856b0ad21594005824d048e025c01183651d95002e24184eb021a1abc15185670a6e048c17b800b001e3d9c36a8180801f0434006c48309d63e0c00185371025002e275810d09060a8c35782f7061e00242b3856504920cd414e4009800213ac241810d000614dc31480090246090c0dd800d0d2e003c7c18e8310263e6440c8b0e8013000c08684eb0a6e120c0048231002234fc00583d0802300243148003021a13ac29b84830d2e1b6c0078d371f0634c4409400f8002003a004c6290002000c29b8245001a))) (q (ReplayFast.packedGroup 4 0x5c2a0800711f2002434886950016258c0868dd5001a00740188f6f1d0616a40148478801b14d400b8024801700243458001002214d400f86ff000e23e46c7803b121e000c41f801b01a63d2c22b81051a720e043a787590f76129c26980370016261c71d898480130004008801f0dfe001c47c890f000620fc00d80d3001a1f6c36a89631c2200f2003c0010022007c37f8003107e006c06984ef002e046c26b8013121e03c4003803d1ce63af44b1868b0d56045400683a10d7e3564004400789de243c0728535002e1b540a6800d0dce1a2c34a85510f8e1e041e4800712c60e2c7448605068a0a54007822901d2046c49e8311023e0b4401981e1167a008a009c11b000600046e64011807200044c2883d107e192400186b1002e151c0208f4b155a004c67e870b08ae11c44c1868b01a600c44108823130e134c2238b9708fe1cc43de87c302521eb413f8e2d07ee013c04686f10c6e009c24680bd0202361a001c017000214d4021801f006a2ab401f88f9107e263c6c7890f007605e405c8457130e00ac01086930022000c4b183c7020a1e140678972805700044c2841b13060f6409f853109be1a8441e853d0082034c018847f00561bb438d87a70f2e017408081030f521ec405480ab0e2e0fd43fd842e8087000437f86f7131d) (q (ReplayFast.packedGroup 3 0xc4c88005123d000e0018007000a1c0448c40078012034c00380010006262c03183d5005e0634487803b01ce002c4b188351309002e27b843d06822cbc02482748013001c0008003107e018c1ea801505b625cc4b1802f121e1d4401d40078002000c41f806307aa0a8400088f90006018c1ea80d301ca001c70686c1127a178c1888087006602b2003c00100061a2c017800111f2034c003834912523eec4874007800223e406980e50006262c29384dd00c60f54403868b00321f1c1e48007125203ec6e38fab10160c4422b8067127a01840168984800f0004017800380060004008801f0dfe20fc00d853509de) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22806 : (runProg 6 (evenMask 217) (s22806,get4 s22806 0) p22806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h72 h78 h86 h87 h90 h92 h102 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22806 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,(R Z5028 u127 127),Z1031,Z1031⟩,⟨Z1875,Z7190,Z1875,Z1875⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z188 u72 72),(R (R Z4160 u78 78) u102 102),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1219,(R Z5335 u87 87),Z1219,Z1219⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7436,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u43 Z525 43),(R (R Z4748 u8 8) u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1416 26),(R (R Z5731 u102 102) u127 127),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2301 45),(R Z7734 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u64 Z3274 64)⟩,⟨⟨Z810,(R (R (R Z4858 u8 8) u72 72) u127 127),Z810,Z810⟩,⟨Z1591,Z6800,Z1591,Z1591⟩,(R u49 Z2528 49),Z3570⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3887,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1094 u87 87),(R (R Z5110 u78 78) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1939 u102 102),Z7244,(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u126 Z2762 126)⟩,⟨⟨(R u65 Z237 65),Z4299,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1304 u90 90),Z5408,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2204,Z7492,Z2204,Z2204⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z587 u16 16),(R (R Z4768 u8 8) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1468,(R Z5828 u102 102),Z1468,Z1468⟩,⟨(R u109 Z2327 109),Z7779,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4876 u8 8) u72 72) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1636,Z6851,Z1636,Z1636⟩,(R u49 Z2576 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4011 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1139 86),(R Z5179 u78 78),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2026,(R Z7298 u16 16),Z2026,Z2026⟩,(R Z2836 u87 87)⟩,⟨⟨(R Z323 u8 8),Z4576,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1321 26),(R Z5546 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2233 107),(R Z7592 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u45 Z625 45),(R (R Z4793 u8 8) u72 72),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1514,Z6197,Z1514,Z1514⟩,(R u109 (R u107 Z2409 107) 109),Z3454⟩,⟨⟨(R Z984 u87 87),(R (R (R Z4897 u8 8) u72 72) u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1731,Z7001,Z1731,Z1731⟩,Z2642,Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4048 u8 8) u72 72) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1159,Z5255,Z1159,Z1159⟩,⟨Z2055,(R (R Z7353 u16 16) u92 92),Z2055,Z2055⟩,(R u64 Z2855 64)⟩,⟨⟨(R u26 Z471 26),(R Z4692 u127 127),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1384,Z5658,Z1384,Z1384⟩,⟨(R u43 Z2251 43),Z7657,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R Z697 u16 16),(R (R Z4838 u8 8) u72 72),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1575,Z6590,Z1575,Z1575⟩,(R u113 Z2508 113),Z3498⟩,⟨⟨Z1001,(R Z4967 u87 87),Z1001,Z1001⟩,⟨(R u107 Z1827 107),(R Z7132 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2670,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R (R Z5035 u102 102) u127 127),Z1038,Z1038⟩,⟨Z1880,Z7194,Z1880,Z1880⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z193 u72 72),(R Z4176 u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5362 u127 127),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7449 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2942⟩,⟨⟨(R u107 Z545 107),(R (R (R (R Z4754 u8 8) u72 72) u78 78) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1421,Z5755,Z1421,Z1421⟩,⟨(R u109 Z2313 109),(R Z7738 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3284 64)⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4862 u8 8) u72 72),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1604,(R Z6819 u92 92),Z1604,Z1604⟩,(R u49 Z2532 49),Z3578⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3976 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1125 86),(R (R Z5137 u78 78) u127 127),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1956,(R Z7254 u92 92),Z1956,Z1956⟩,(R u126 (R u86 Z2775 86) 126)⟩,⟨⟨Z256,(R Z4400 u87 87),Z256,Z256⟩,⟨(R u26 Z1309 26),(R Z5414 u127 127),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2214 43),(R Z7523 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z591 u16 16),(R (R Z4774 u8 8) u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1488,Z5863,Z1488,Z1488⟩,⟨(R u45 Z2331 45),Z7787,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3372⟩,⟨⟨(R u86 Z922 86),(R (R (R Z4880 u8 8) u72 72) u102 102),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1653,Z6863,Z1653,Z1653⟩,(R u113 Z2602 113),Z3653⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4024 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1145 86),(R Z5194 u87 87),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2038,(R (R Z7310 u16 16) u92 92),Z2038,Z2038⟩,Z2840⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4588 u127 127),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1325 26),(R Z5554 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2239 107),Z7600,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4798 u8 8) u72 72) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1519,Z6304,Z1519,Z1519⟩,(R Z2457 u16 16),Z3460⟩,⟨⟨Z989,(R Z4905 u78 78),Z989,Z989⟩,⟨Z1756,Z7005,Z1756,Z1756⟩,Z2651,Z3716⟩⟩,⟨⟨⟨Z156,Z4076,Z156,Z156⟩,⟨Z1163,Z5265,Z1163,Z1163⟩,⟨Z2063,(R Z7364 u16 16),Z2063,Z2063⟩,Z2867⟩,⟨⟨Z489,(R Z4720 u127 127),Z489,Z489⟩,⟨Z1400,(R Z5679 u127 127),Z1400,Z1400⟩,⟨(R u107 Z2271 107),(R Z7688 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z748 u16 16),(R (R Z4843 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1579,Z6722,Z1579,Z1579⟩,(R u113 Z2513 113),Z3517⟩,⟨⟨Z1005,(R Z4976 u87 87),Z1005,Z1005⟩,⟨Z1840,Z7140,Z1840,Z1840⟩,Z2674,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R Z5083 u78 78),Z1042,Z1042⟩,⟨Z1885,Z7206,Z1885,Z1885⟩,(R u113 Z2725 113)⟩,⟨⟨(R u1 Z206 1),Z4236,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1245,Z5377,Z1245,Z1245⟩,⟨Z2177,Z7454,Z2177,Z2177⟩,(R u126 Z2973 126)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1427 26),Z5780,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2317 109),Z7770,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3319⟩,⟨⟨Z830,(R (R (R Z4867 u8 8) u72 72) u127 127),Z830,Z830⟩,⟨(R Z1621 u127 127),Z6833,(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u113 Z2552 113),Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3982 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1131 86),(R Z5152 u78 78),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1965,Z7260,Z1965,Z1965⟩,Z2796⟩,⟨⟨(R Z272 u22 22),Z4474,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u26 Z1313 26),(R Z5529 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2224 43),Z7533,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3052⟩,⟨⟨Z609,(R (R Z4778 u8 8) u72 72),Z609,Z609⟩,⟨Z1495,Z5994,Z1495,Z1495⟩,(R u45 Z2338 45),Z3382⟩,⟨⟨Z941,(R (R Z4886 u8 8) u72 72),Z941,Z941⟩,⟨(R (R Z1674 u92 92) u128 128),Z6872,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u113 Z2612 113),Z3671⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4028 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1150,(R Z5224 u87 87),Z1150,Z1150⟩,⟨Z2046,(R Z7323 u16 16),Z2046,Z2046⟩,Z2844⟩,⟨⟨Z406,Z4608,Z406,Z406⟩,⟨(R u26 Z1331 26),(R Z5573 u87 87),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨(R u43 Z2243 43),Z7634,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4817 u8 8) u72 72) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1531 26),(R Z6456 u92 92),(R u26 Z1531 26),(R u26 Z1531 26)⟩,(R Z2485 u128 128),Z3465⟩,⟨⟨Z993,(R Z4911 u78 78),Z993,Z993⟩,⟨(R Z1780 u102 102),(R Z7059 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2659,Z3735⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4124 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1167,Z5280,Z1167,Z1167⟩,⟨Z2083,(R Z7368 u16 16),Z2083,Z2083⟩,Z2878⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4735 u8 8) u72 72),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1407 u92 92),(R Z5701 u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2275 107),(R Z7695 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u64 Z3216 64)⟩,⟨⟨Z758,(R (R (R Z4848 u8 8) u72 72) u127 127),Z758,Z758⟩,⟨Z1583,(R Z6754 u92 92),Z1583,Z1583⟩,(R u113 Z2517 113),Z3525⟩,⟨⟨Z1009,(R Z5004 u102 102),Z1009,Z1009⟩,⟨Z1853,(R Z7173 u16 16),Z1853,Z1853⟩,Z2678,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1067 u22 22),(R (R Z5105 u78 78) u87 87),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1889,(R Z7238 u92 92),Z1889,Z1889⟩,(R Z2757 u22 22)⟩,⟨⟨(R u65 Z227 65),Z4276,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,(R Z5392 u102 102),Z1292,Z1292⟩,⟨Z2200,Z7458,Z2200,Z2200⟩,Z2986⟩,⟨⟨Z559,(R (R (R Z4763 u8 8) u72 72) u78 78),Z559,Z559⟩,⟨Z1432,(R Z5787 u127 127),Z1432,Z1432⟩,⟨(R u109 Z2322 109),Z7774,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4871 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,(R Z6843 u92 92),Z1625,Z1625⟩,(R u113 Z2556 113),Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4004 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1135 86),(R (R Z5167 u78 78) u102 102),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2018,(R Z7293 u16 16),Z2018,Z2018⟩,Z2810⟩,⟨⟨Z318,(R Z4552 u127 127),Z318,Z318⟩,⟨(R u26 Z1317 26),(R Z5538 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2228 107),Z7552,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3076⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4783 u8 8) u72 72) u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1507,Z6140,Z1507,Z1507⟩,(R u45 (R u43 Z2383 43) 45),Z3434⟩,⟨⟨Z960,(R (R Z4891 u8 8) u72 72),Z960,Z960⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6937,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2617 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4040 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R (R Z5234 u87 87) u127 127),Z1154,Z1154⟩,⟨Z2050,(R Z7338 u16 16),Z2050,Z2050⟩,(R u64 Z2851 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z4648 u102 102) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1365,(R (R Z5580 u87 87) u127 127),Z1365,Z1365⟩,⟨(R u43 Z2247 43),Z7653,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4821 u8 8) u72 72) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u126 (R u86 Z1560 86) 126),(R Z6552 u92 92),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,(R u49 Z2495 49),Z3491⟩,⟨⟨Z997,Z4925,Z997,Z997⟩,⟨(R u43 Z1789 43),Z7098,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2664,Z3756⟩⟩,⟨⟨⟨Z175,(R Z4142 u78 78),Z175,Z175⟩,⟨Z1201,(R Z5328 u87 87),Z1201,Z1201⟩,⟨(R (R Z2099 u72 72) u102 102),Z7414,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u43 Z516 43),(R (R Z4741 u8 8) u72 72),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1411 u92 92),Z5720,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2294,Z7702,Z2294,Z2294⟩,(R u64 Z3270 64)⟩,⟨⟨Z774,(R (R Z4853 u8 8) u72 72),Z774,Z774⟩,⟨Z1587,(R Z6773 u16 16),Z1587,Z1587⟩,Z2522,Z3547⟩,⟨⟨Z1021,Z5015,Z1021,Z1021⟩,⟨Z1861,(R Z7181 u16 16),Z1861,Z1861⟩,(R u49 Z2682 49),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1034,(R Z5031 u102 102),Z1034,Z1034⟩,⟨Z1876,Z7191,Z1876,Z1876⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z189 u72 72),(R Z4166 u78 78),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5336 u87 87),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7441,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4750 u8 8) u72 72) u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u26 Z1417 26),(R Z5737 u127 127),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2310 45),(R Z7735 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 Z3281 64)⟩,⟨⟨Z813,(R (R Z4859 u8 8) u72 72),Z813,Z813⟩,⟨Z1592,Z6801,Z1592,Z1592⟩,(R u49 Z2529 49),Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3888,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1122 86),(R (R Z5111 u78 78) u87 87),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1949,Z7246,Z1949,Z1949⟩,(R u126 (R u86 Z2769 86) 126)⟩,⟨⟨(R u65 Z239 65),Z4300,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1305 u90 90),Z5409,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2206,Z7503,Z2206,Z2206⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4770 u8 8) u72 72) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1471,(R (R Z5831 u102 102) u127 127),Z1471,Z1471⟩,⟨(R u109 Z2328 109),Z7782,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3353⟩,⟨⟨Z883,(R (R (R Z4877 u8 8) u72 72) u102 102),Z883,Z883⟩,⟨(R u64 Z1638 64),Z6852,(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u49 Z2579 49),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4012 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1140 86),(R Z5183 u78 78),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2029,(R Z7302 u16 16),Z2029,Z2029⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨Z341,Z4578,Z341,Z341⟩,⟨(R u26 Z1322 26),(R Z5547 u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2234 107),Z7597,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u45 Z627 45),(R (R Z4794 u8 8) u72 72),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1515,Z6199,Z1515,Z1515⟩,(R u109 (R u107 Z2419 107) 109),Z3455⟩,⟨⟨(R Z985 u87 87),(R (R Z4898 u8 8) u72 72),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1742,Z7002,Z1742,Z1742⟩,Z2646,Z3712⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4050 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,(R Z5257 u127 127),Z1160,Z1160⟩,⟨Z2057,(R (R Z7354 u16 16) u92 92),Z2057,Z2057⟩,(R u64 Z2857 64)⟩,⟨⟨Z472,Z4696,Z472,Z472⟩,⟨Z1385,(R Z5662 u127 127),Z1385,Z1385⟩,⟨(R u43 Z2252 43),Z7678,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨Z724,(R (R Z4839 u8 8) u72 72),Z724,Z724⟩,⟨Z1576,Z6592,Z1576,Z1576⟩,(R u113 Z2509 113),Z3500⟩,⟨⟨Z1002,(R Z4973 u87 87),Z1002,Z1002⟩,⟨(R u107 Z1830 107),Z7137,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2671,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1039 u92 92),(R Z5050 u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1881,Z7200,Z1881,Z1881⟩,(R u113 Z2718 113)⟩,⟨⟨Z194,(R (R Z4188 u78 78) u127 127),Z194,Z194⟩,⟨(R u86 Z1238 86),Z5368,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2155,(R Z7450 u92 92),Z2155,Z2155⟩,Z2946⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4756 u8 8) u72 72) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1424 26),Z5758,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2314 109),(R Z7739 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R Z3290 u62 62) 64)⟩,⟨⟨(R Z826 u78 78),(R (R Z4863 u8 8) u72 72),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1610,Z6820,Z1610,Z1610⟩,(R u113 Z2549 113),Z3585⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1126 86),(R (R Z5147 u78 78) u127 127),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1959,(R Z7255 u92 92),Z1959,Z1959⟩,(R u126 (R u86 Z2778 86) 126)⟩,⟨⟨Z265,(R Z4402 u87 87),Z265,Z265⟩,⟨(R u26 Z1310 26),(R Z5416 u127 127),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2216 43),(R Z7526 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z592,(R (R Z4775 u8 8) u72 72),Z592,Z592⟩,⟨Z1489,(R Z5865 u127 127),Z1489,Z1489⟩,⟨(R u45 Z2333 45),Z7788,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3373⟩,⟨⟨(R u86 Z928 86),(R (R (R (R Z4882 u8 8) u72 72) u102 102) u127 127),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1654,Z6869,Z1654,Z1654⟩,(R u113 Z2603 113),Z3654⟩⟩,⟨⟨⟨Z87,(R (R Z4025 u8 8) u72 72),Z87,Z87⟩,⟨(R u86 Z1146 86),Z5197,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2041,(R Z7311 u16 16),Z2041,Z2041⟩,Z2841⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4592 u102 102),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1326 26),(R (R Z5561 u87 87) u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2240 107),Z7601,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3105⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4814 u8 8) u72 72) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1520 26),(R Z6312 u92 92),(R u26 Z1520 26),(R u26 Z1520 26)⟩,Z2476,Z3462⟩,⟨⟨Z990,(R (R Z4907 u78 78) u87 87),Z990,Z990⟩,⟨Z1772,Z7006,Z1772,Z1772⟩,Z2652,Z3719⟩⟩,⟨⟨⟨Z161,Z4100,Z161,Z161⟩,⟨Z1164,(R Z5267 u127 127),Z1164,Z1164⟩,⟨Z2066,(R Z7365 u16 16),Z2066,Z2066⟩,Z2872⟩,⟨⟨Z500,(R Z4728 u127 127),Z500,Z500⟩,⟨Z1401,(R Z5682 u102 102),Z1401,Z1401⟩,⟨(R u107 Z2272 107),(R Z7689 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z4844 u8 8) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1580,Z6725,Z1580,Z1580⟩,(R u113 Z2514 113),Z3519⟩,⟨⟨Z1006,(R (R Z4978 u87 87) u127 127),Z1006,Z1006⟩,⟨Z1841,Z7141,Z1841,Z1841⟩,Z2675,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1063 u22 22),(R Z5084 u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1886,Z7227,Z1886,Z1886⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z221 65),Z4240,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5378,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2178,Z7455,Z2178,Z2178⟩,(R u126 Z2978 126)⟩,⟨⟨(R u107 Z556 107),(R (R (R (R Z4760 u8 8) u72 72) u78 78) u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1429 26),(R Z5782 u127 127),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2319 109),Z7771,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4868 u8 8) u72 72) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6839 u92 92),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u113 Z2553 113),Z3595⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3984 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1132 86),(R Z5153 u78 78),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1996,Z7261,Z1996,Z1996⟩,Z2797⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z4496,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R u26 Z1314 26),(R (R Z5531 u87 87) u127 127),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2225 43),Z7534,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 Z3063 64)⟩,⟨⟨(R Z612 u92 92),(R (R Z4779 u8 8) u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1497,Z5996,Z1497,Z1497⟩,(R u109 Z2356 109),Z3388⟩,⟨⟨Z957,(R (R (R Z4888 u8 8) u72 72) u127 127),Z957,Z957⟩,⟨(R (R Z1676 u92 92) u128 128),Z6892,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u113 Z2613 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4030 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1151,(R Z5225 u87 87),Z1151,Z1151⟩,⟨Z2047,(R Z7329 u16 16),Z2047,Z2047⟩,(R u64 Z2845 64)⟩,⟨⟨(R u1 Z408 1),(R Z4624 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1333 26),(R (R Z5576 u87 87) u127 127),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2244 43),(R Z7643 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z665 u78 78),(R (R (R (R Z4818 u8 8) u72 72) u87 87) u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u86 Z1547 86),Z6476,(R u86 Z1547 86),(R u86 Z1547 86)⟩,(R Z2486 u128 128),Z3467⟩,⟨⟨Z994,(R (R Z4913 u78 78) u102 102),Z994,Z994⟩,⟨Z1781,Z7073,Z1781,Z1781⟩,Z2661,Z3737⟩⟩,⟨⟨⟨Z165,(R Z4126 u78 78),Z165,Z165⟩,⟨Z1168,(R Z5284 u127 127),Z1168,Z1168⟩,⟨Z2092,Z7398,Z2092,Z2092⟩,Z2879⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z4737 u8 8) u72 72) u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1408 u92 92),Z5712,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2276 107),Z7697,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 Z3220 64)⟩,⟨⟨Z764,(R (R Z4849 u8 8) u72 72),Z764,Z764⟩,⟨Z1584,Z6755,Z1584,Z1584⟩,(R u113 Z2518 113),Z3536⟩,⟨⟨Z1016,Z5007,Z1016,Z1016⟩,⟨Z1856,(R Z7177 u16 16),Z1856,Z1856⟩,Z2679,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1068,(R (R Z5106 u78 78) u87 87),Z1068,Z1068⟩,⟨(R u45 Z1892 45),Z7239,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2758 u22 22) u62 62)⟩,⟨⟨(R u65 Z231 65),Z4280,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1293,(R Z5393 u102 102),Z1293,Z1293⟩,⟨Z2201,Z7459,Z2201,Z2201⟩,(R u126 Z2989 126)⟩,⟨⟨Z565,(R (R (R Z4764 u8 8) u72 72) u78 78),Z565,Z565⟩,⟨Z1433,(R Z5791 u102 102),Z1433,Z1433⟩,⟨(R u109 Z2323 109),Z7776,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4872 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1630,Z6848,Z1630,Z1630⟩,(R u113 Z2557 113),Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4008 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1136 86),(R (R Z5168 u78 78) u102 102),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2020,(R Z7295 u16 16),Z2020,Z2020⟩,Z2816⟩,⟨⟨Z320,Z4566,Z320,Z320⟩,⟨(R u26 Z1318 26),(R Z5539 u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2229 107),Z7569,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3080⟩,⟨⟨(R Z616 u92 92),(R (R Z4788 u8 8) u72 72),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1509,Z6148,Z1509,Z1509⟩,(R u45 (R u43 Z2393 43) 45),Z3439⟩,⟨⟨Z971,(R (R (R Z4893 u8 8) u72 72) u127 127),Z971,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6950,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2626,Z3684⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4045 u8 8) u72 72) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,Z5249,Z1155,Z1155⟩,⟨Z2051,(R (R Z7343 u16 16) u92 92),Z2051,Z2051⟩,Z2852⟩,⟨⟨(R u65 Z446 65),Z4656,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R Z5581 u87 87),Z1381,Z1381⟩,⟨(R u43 Z2248 43),Z7654,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4822 u8 8) u72 72) u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1572,Z6569,Z1572,Z1572⟩,(R u49 Z2505 49),Z3493⟩,⟨⟨Z998,Z4932,Z998,Z998⟩,⟨Z1807,Z7109,Z1807,Z1807⟩,Z2665,Z3758⟩⟩,⟨⟨⟨Z176,(R Z4144 u78 78),Z176,Z176⟩,⟨Z1206,(R Z5329 u87 87),Z1206,Z1206⟩,⟨(R Z2100 u72 72),Z7425,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u43 Z519 43),(R (R Z4742 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1412,(R Z5724 u127 127),Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z7703,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u64 Z3271 64)⟩,⟨⟨Z775,(R (R Z4854 u8 8) u72 72),Z775,Z775⟩,⟨Z1588,Z6784,Z1588,Z1588⟩,(R u49 Z2523 49),Z3564⟩,⟨⟨Z1022,(R Z5021 u102 102),Z1022,Z1022⟩,⟨Z1862,(R Z7183 u16 16),Z1862,Z1862⟩,(R u49 Z2688 49),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1036 u92 92),(R Z5032 u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1877,(R Z7192 u92 92),Z1877,Z1877⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z190 u72 72),(R Z4168 u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1223 u22 22),(R (R Z5339 u87 87) u127 127),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7442,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1418,(R Z5746 u127 127),Z1418,Z1418⟩,⟨(R u45 Z2311 45),(R Z7736 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u64 Z3282 64)⟩,⟨⟨Z822,(R (R (R Z4860 u8 8) u72 72) u102 102),Z822,Z822⟩,⟨Z1599,Z6809,Z1599,Z1599⟩,(R u49 Z2530 49),Z3574⟩⟩,⟨⟨⟨Z35,Z3889,Z35,Z35⟩,⟨(R u86 Z1123 86),(R (R Z5112 u78 78) u87 87),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1950,(R Z7248 u92 92),Z1950,Z1950⟩,(R u126 Z2771 126)⟩,⟨⟨Z244,(R Z4312 u127 127),Z244,Z244⟩,⟨Z1306,(R Z5411 u127 127),Z1306,Z1306⟩,⟨(R u43 Z2211 43),(R Z7512 u92 92),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z589,(R (R Z4772 u8 8) u72 72),Z589,Z589⟩,⟨Z1477,(R Z5832 u102 102),Z1477,Z1477⟩,⟨Z2329,Z7783,Z2329,Z2329⟩,Z3357⟩,⟨⟨(R Z906 u22 22),(R (R (R Z4878 u8 8) u72 72) u102 102),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u64 Z1643 64),Z6853,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u49 Z2588 49),Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4016 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1142 86),(R Z5187 u78 78),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2032,(R Z7305 u16 16),Z2032,Z2032⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4580,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1323 26),(R Z5548 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2236 107),Z7598,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u45 Z628 45),(R (R Z4795 u8 8) u72 72),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1516,Z6202,Z1516,Z1516⟩,(R u109 (R u107 Z2421 107) 109),Z3456⟩,⟨⟨Z986,(R (R (R Z4900 u8 8) u72 72) u127 127),Z986,Z986⟩,⟨Z1749,Z7003,Z1749,Z1749⟩,Z2648,Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4052 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,Z5258,Z1161,Z1161⟩,⟨Z2060,(R (R Z7357 u16 16) u92 92),Z2060,Z2060⟩,(R u64 Z2858 64)⟩,⟨⟨(R u26 Z475 26),Z4700,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1397,(R Z5664 u102 102),Z1397,Z1397⟩,⟨(R u107 Z2269 107),Z7679,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z4840 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1577,Z6642,Z1577,Z1577⟩,(R u113 Z2511 113),Z3501⟩,⟨⟨Z1003,(R Z4974 u87 87),Z1003,Z1003⟩,⟨Z1833,Z7138,Z1833,Z1833⟩,Z2672,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u92 92),(R Z5078 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1882,Z7204,Z1882,Z1882⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z195 1),Z4232,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1240 86),(R Z5372 u127 127),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2175,(R Z7451 u92 92),Z2175,Z2175⟩,(R u26 Z2956 26)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4757 u8 8) u72 72) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1425 26),(R Z5764 u102 102),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2315 109),(R Z7764 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3317⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4864 u8 8) u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R Z1619 u87 87),Z6823,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2550 113),Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3979 u8 8) u72 72) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1127 86),(R (R Z5149 u78 78) u102 102),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1962,Z7257,Z1962,Z1962⟩,Z2787⟩,⟨⟨(R Z269 u8 8),(R (R Z4418 u87 87) u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u26 Z1311 26),(R Z5522 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2218 43),Z7531,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z596,(R (R (R Z4776 u8 8) u72 72) u102 102),Z596,Z596⟩,⟨Z1490,(R Z5867 u127 127),Z1490,Z1490⟩,⟨(R u45 Z2334 45),Z7791,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3375⟩,⟨⟨(R Z933 u90 90),(R (R Z4883 u8 8) u72 72),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1659,Z6870,Z1659,Z1659⟩,(R u113 Z2604 113),Z3656⟩⟩,⟨⟨⟨Z88,(R (R Z4026 u8 8) u72 72),Z88,Z88⟩,⟨(R u86 Z1147 86),Z5203,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2043,(R Z7315 u16 16),Z2043,Z2043⟩,(R u64 Z2842 64)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4596,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1327 26),(R (R (R Z5565 u87 87) u102 102) u127 127),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2241 107),Z7602,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4815 u8 8) u72 72) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1522,Z6332,Z1522,Z1522⟩,(R Z2482 u128 128),Z3463⟩,⟨⟨Z991,(R Z4909 u78 78),Z991,Z991⟩,⟨(R Z1778 u102 102),Z7044,(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2653,Z3724⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4108,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1165,(R Z5269 u102 102),Z1165,Z1165⟩,⟨Z2080,(R Z7366 u16 16),Z2080,Z2080⟩,Z2873⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (R Z4733 u8 8) u72 72) u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1403,(R (R Z5686 u102 102) u127 127),Z1403,Z1403⟩,⟨(R u107 Z2273 107),(R Z7692 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 Z3213 64)⟩,⟨⟨Z750,(R (R Z4845 u8 8) u72 72),Z750,Z750⟩,⟨Z1581,Z6739,Z1581,Z1581⟩,(R u113 Z2515 113),Z3521⟩,⟨⟨Z1007,Z4997,Z1007,Z1007⟩,⟨Z1847,Z7142,Z1847,Z1847⟩,Z2676,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1064 u22 22),(R (R Z5087 u78 78) u127 127),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1887,(R Z7228 u92 92),Z1887,Z1887⟩,Z2731⟩,⟨⟨(R u65 Z225 65),(R Z4252 u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,Z5379,Z1254,Z1254⟩,⟨Z2179,Z7456,Z2179,Z2179⟩,(R u126 Z2983 126)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4761 u8 8) u72 72) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1430,Z5783,Z1430,Z1430⟩,⟨(R u109 Z2320 109),Z7772,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4869 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6840 u92 92),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u113 Z2554 113),Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3994 u8 8) u72 72) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1133 86),(R (R Z5156 u78 78) u127 127),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2006,Z7263,Z2006,Z2006⟩,Z2801⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4510 u127 127),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u26 Z1315 26),(R Z5532 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2226 107),Z7535,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 Z3065 64)⟩,⟨⟨Z613,(R (R Z4780 u8 8) u72 72),Z613,Z613⟩,⟨Z1503,Z6006,Z1503,Z1503⟩,(R u126 (R u109 Z2358 109) 126),Z3432⟩,⟨⟨Z958,(R (R Z4889 u8 8) u72 72),Z958,Z958⟩,⟨(R (R Z1677 u92 92) u128 128),Z6908,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R u113 Z2614 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4032 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1152,(R Z5230 u87 87),Z1152,Z1152⟩,⟨Z2048,(R (R Z7333 u16 16) u92 92),Z2048,Z2048⟩,(R u64 Z2848 64)⟩,⟨⟨(R u65 Z434 65),(R Z4628 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R Z5577 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2245 43),(R Z7647 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z688,(R (R (R Z4819 u8 8) u72 72) u87 87),Z688,Z688⟩,⟨(R u126 Z1549 126),(R Z6496 u92 92),(R u126 Z1549 126),(R u126 Z1549 126)⟩,(R u49 Z2490 49),Z3488⟩,⟨⟨Z995,(R Z4916 u78 78),Z995,Z995⟩,⟨(R Z1782 u102 102),(R Z7085 u92 92),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2662,Z3739⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4134 u78 78) u87 87),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1169,(R (R Z5291 u102 102) u127 127),Z1169,Z1169⟩,⟨(R (R Z2097 u72 72) u102 102),Z7402,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,Z2885⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4739 u8 8) u72 72),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1409 u92 92),Z5714,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2277 107),Z7699,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3237⟩,⟨⟨Z772,(R (R Z4850 u8 8) u72 72),Z772,Z772⟩,⟨Z1585,Z6758,Z1585,Z1585⟩,(R u113 Z2520 113),Z3545⟩,⟨⟨Z1018,Z5009,Z1018,Z1018⟩,⟨Z1858,(R (R Z7178 u16 16) u92 92),Z1858,Z1858⟩,Z2680,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1076 86),(R (R (R Z5107 u78 78) u87 87) u102 102),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨(R u109 Z1930 109),Z7240,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2759 u22 22) u62 62)⟩,⟨⟨(R u65 Z232 65),Z4296,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1301 u90 90),(R (R Z5396 u102 102) u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2202,Z7474,Z2202,Z2202⟩,(R Z2996 u90 90)⟩,⟨⟨Z579,(R (R (R Z4765 u8 8) u72 72) u78 78),Z579,Z579⟩,⟨Z1438,(R (R Z5795 u102 102) u127 127),Z1438,Z1438⟩,⟨(R u109 Z2325 109),Z7777,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4873 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1632 64),Z6849,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u113 Z2558 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4009 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1137 86),(R (R Z5169 u78 78) u102 102),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2021,(R Z7296 u16 16),Z2021,Z2021⟩,Z2819⟩,⟨⟨(R Z321 u8 8),Z4568,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u26 Z1319 26),(R (R Z5541 u87 87) u127 127),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2230 107),(R Z7578 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3092⟩,⟨⟨(R Z617 u92 92),(R (R Z4789 u8 8) u72 72),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1510,Z6186,Z1510,Z1510⟩,(R u45 (R u43 Z2394 43) 45),Z3451⟩,⟨⟨Z982,(R (R Z4894 u8 8) u72 72),Z982,Z982⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6973,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2628,Z3707⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4046 u8 8) u72 72) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1157,(R Z5250 u102 102),Z1157,Z1157⟩,⟨Z2052,(R Z7344 u16 16),Z2052,Z2052⟩,Z2853⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨Z1382,(R (R Z5583 u87 87) u127 127),Z1382,Z1382⟩,⟨(R u43 Z2249 43),Z7655,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4823 u8 8) u72 72) u87 87),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1573,Z6586,Z1573,Z1573⟩,(R u113 Z2506 113),Z3495⟩,⟨⟨Z999,(R Z4936 u127 127),Z999,Z999⟩,⟨(R u107 Z1815 107),Z7119,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2667,Z3759⟩⟩,⟨⟨⟨Z182,(R Z4146 u78 78),Z182,Z182⟩,⟨Z1208,(R Z5330 u87 87),Z1208,Z1208⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z7434 u92 92),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u43 Z521 43),(R (R Z4745 u8 8) u72 72),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u26 Z1414 26),(R Z5727 u102 102),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 Z2299 45),Z7725,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3272 64)⟩,⟨⟨Z776,(R (R Z4855 u8 8) u72 72),Z776,Z776⟩,⟨Z1589,Z6787,Z1589,Z1589⟩,(R u49 Z2526 49),Z3566⟩,⟨⟨Z1025,Z5024,Z1025,Z1025⟩,⟨Z1866,(R Z7184 u16 16),Z1866,Z1866⟩,(R u49 Z2692 49),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u92 92),(R Z5033 u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1879,Z7193,Z1879,Z1879⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z192 u72 72),(R Z4172 u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5352,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7444 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4752 u8 8) u72 72) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1419,(R Z5753 u102 102),Z1419,Z1419⟩,⟨(R u45 Z2312 45),(R Z7737 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3283 64)⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4861 u8 8) u72 72),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1601,Z6812,Z1601,Z1601⟩,(R u49 Z2531 49),Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3935,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1124 86),(R (R (R Z5114 u78 78) u87 87) u127 127),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1955,(R Z7249 u92 92),Z1955,Z1955⟩,(R u86 Z2773 86)⟩,⟨⟨Z247,(R Z4382 u87 87),Z247,Z247⟩,⟨(R u26 Z1308 26),Z5412,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2212 43),(R Z7522 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z590 u16 16),(R (R Z4773 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1487,(R (R Z5834 u102 102) u127 127),Z1487,Z1487⟩,⟨(R u45 Z2330 45),Z7784,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3359⟩,⟨⟨(R u86 Z921 86),(R (R (R Z4879 u8 8) u72 72) u102 102),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R Z1646 u16 16),Z6857,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u49 Z2591 49),Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4020 u8 8) u72 72) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1143 86),(R (R Z5189 u78 78) u127 127),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2035,(R Z7307 u16 16),Z2035,Z2035⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R Z348 u72 72),(R Z4586 u127 127),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1324 26),(R (R Z5550 u87 87) u127 127),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2238 107),Z7599,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u45 Z634 45),(R (R Z4796 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1517,(R Z6264 u16 16),Z1517,Z1517⟩,Z2435,Z3458⟩,⟨⟨(R Z988 u87 87),(R (R (R Z4902 u8 8) u72 72) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1754,Z7004,Z1754,Z1754⟩,Z2650,Z3715⟩⟩,⟨⟨⟨Z141,(R Z4066 u87 87),Z141,Z141⟩,⟨Z1162,Z5263,Z1162,Z1162⟩,⟨Z2061,(R (R Z7360 u16 16) u92 92),Z2061,Z2061⟩,(R u64 Z2860 64)⟩,⟨⟨(R u26 Z478 26),(R Z4708 u127 127),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1398,Z5675,Z1398,Z1398⟩,⟨(R u107 Z2270 107),Z7682,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4841 u8 8) u72 72) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1578,Z6664,Z1578,Z1578⟩,(R u113 Z2512 113),Z3506⟩,⟨⟨Z1004,(R Z4975 u87 87),Z1004,Z1004⟩,⟨Z1837,Z7139,Z1837,Z1837⟩,Z2673,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u92 92),(R (R Z5080 u78 78) u102 102),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1884,(R Z7205 u92 92),Z1884,Z1884⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z200 1),Z4234,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1242 86),(R Z5374 u102 102),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2176,Z7453,Z2176,Z2176⟩,(R u26 Z2962 26)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4758 u8 8) u72 72) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1426 26),Z5779,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2316 109),Z7769,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3318⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4865 u8 8) u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6830,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2551 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1128 86),(R Z5151 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1964,Z7258,Z1964,Z1964⟩,Z2795⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4420 u87 87) u127 127),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u26 Z1312 26),(R Z5527 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2223 43),Z7532,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z602,(R (R Z4777 u8 8) u72 72),Z602,Z602⟩,⟨Z1493,(R Z5870 u127 127),Z1493,Z1493⟩,⟨(R u45 Z2336 45),Z7792,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3378⟩,⟨⟨Z936,(R (R Z4885 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1673 u92 92) u128 128),Z6871,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R u113 Z2605 113),Z3660⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4027 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1149,(R Z5207 u127 127),Z1149,Z1149⟩,⟨Z2044,(R Z7317 u16 16),Z2044,Z2044⟩,Z2843⟩,⟨⟨(R Z352 u87 87),Z4604,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1330 26),(R Z5572 u87 87),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2242,(R Z7633 u92 92),Z2242,Z2242⟩,(R u45 Z3124 45)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4816 u8 8) u72 72) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u26 Z1525 26),Z6428,(R u26 Z1525 26),(R u26 Z1525 26)⟩,(R Z2484 u128 128),Z3464⟩,⟨⟨Z992,(R Z4910 u78 78),Z992,Z992⟩,⟨(R Z1779 u102 102),Z7045,(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2654,Z3733⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4120 u127 127),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1166,(R Z5276 u127 127),Z1166,Z1166⟩,⟨Z2081,(R Z7367 u16 16),Z2081,Z2081⟩,Z2876⟩,⟨⟨(R Z507 u78 78),(R (R Z4734 u8 8) u72 72),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1404,Z5688,Z1404,Z1404⟩,⟨(R u107 Z2274 107),(R Z7694 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u64 Z3215 64)⟩,⟨⟨Z752,(R (R Z4846 u8 8) u72 72),Z752,Z752⟩,⟨Z1582,Z6742,Z1582,Z1582⟩,(R u113 Z2516 113),Z3524⟩,⟨⟨Z1008,(R Z5001 u127 127),Z1008,Z1008⟩,⟨Z1850,Z7149,Z1850,Z1850⟩,Z2677,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1065 u22 22),(R (R Z5104 u78 78) u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1888,Z7229,Z1888,Z1888⟩,(R (R Z2756 u22 22) u62 62)⟩,⟨⟨(R u65 Z226 65),Z4268,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1255 26),(R Z5381 u127 127),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2197,Z7457,Z2197,Z2197⟩,(R u126 Z2984 126)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1431,(R Z5785 u127 127),Z1431,Z1431⟩,⟨(R u109 Z2321 109),Z7773,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4870 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z6842 u92 92),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u113 Z2555 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3996 u8 8) u72 72) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1134 86),(R Z5161 u78 78),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2017,Z7269,Z2017,Z2017⟩,Z2807⟩,⟨⟨Z300,(R Z4512 u127 127),Z300,Z300⟩,⟨(R u26 Z1316 26),(R Z5537 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2227 107),Z7536,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z614 u92 92),(R (R Z4781 u8 8) u72 72),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1506,Z6008,Z1506,Z1506⟩,(R u126 (R u109 Z2361 109) 126),Z3433⟩,⟨⟨Z959,(R (R Z4890 u8 8) u72 72),Z959,Z959⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6923 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2616 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4036 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1153,(R Z5231 u87 87),Z1153,Z1153⟩,⟨Z2049,(R Z7334 u16 16),Z2049,Z2049⟩,(R u64 Z2849 64)⟩,⟨⟨(R u65 Z437 65),(R Z4632 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1362,(R Z5578 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2246 43),Z7652,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4820 u8 8) u72 72) u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u126 (R u86 Z1554 86) 126),(R Z6542 u92 92),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,(R u49 Z2491 49),Z3489⟩,⟨⟨Z996,(R Z4917 u78 78),Z996,Z996⟩,⟨Z1784,Z7086,Z1784,Z1784⟩,Z2663,Z3741⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4136 u78 78) u87 87),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1171,(R Z5306 u127 127),Z1171,Z1171⟩,⟨(R (R Z2098 u72 72) u102 102),Z7405,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,(R Z2887 u128 128)⟩,⟨⟨Z512,(R (R Z4740 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1410 u92 92),(R Z5716 u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2278 107),Z7701,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u64 Z3269 64)⟩,⟨⟨Z773,(R (R (R Z4851 u8 8) u72 72) u102 102),Z773,Z773⟩,⟨Z1586,(R Z6770 u16 16),Z1586,Z1586⟩,(R u113 Z2521 113),Z3546⟩,⟨⟨Z1019,(R Z5011 u127 127),Z1019,Z1019⟩,⟨Z1859,(R Z7179 u16 16),Z1859,Z1859⟩,Z2681,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1077 86),(R (R Z5109 u78 78) u87 87),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨(R u109 Z1931 109),Z7243,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2760 u22 22) u62 62)⟩,⟨⟨(R u65 Z233 65),Z4297,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1302 u90 90),Z5404,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2203,Z7484,Z2203,Z2203⟩,Z2999⟩,⟨⟨(R Z586 u16 16),(R (R (R (R Z4767 u8 8) u72 72) u78 78) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1466,(R Z5810 u127 127),Z1466,Z1466⟩,⟨(R u109 Z2326 109),Z7778,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4875 u8 8) u72 72) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1634 64),Z6850,(R u64 Z1634 64),(R u64 Z1634 64)⟩,Z2575,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4010 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1138 86),(R (R (R Z5171 u78 78) u102 102) u127 127),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2022,(R (R Z7297 u16 16) u92 92),Z2022,Z2022⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨(R Z322 u8 8),Z4574,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u26 Z1320 26),(R Z5545 u87 87),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2232 107),(R Z7588 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4791 u8 8) u72 72) u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1513,(R Z6194 u92 92),Z1513,Z1513⟩,(R u45 (R u43 Z2395 43) 45),Z3452⟩,⟨⟨(R Z983 u87 87),(R (R Z4895 u8 8) u72 72),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6992 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2636,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4047 u8 8) u72 72) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z5253,Z1158,Z1158⟩,⟨Z2054,(R Z7351 u16 16),Z2054,Z2054⟩,(R u64 Z2854 64)⟩,⟨⟨Z459,Z4680,Z459,Z459⟩,⟨Z1383,(R (R Z5585 u87 87) u127 127),Z1383,Z1383⟩,⟨(R u43 Z2250 43),Z7656,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u126 Z3202 126)⟩,⟨⟨Z696,(R (R (R (R Z4825 u8 8) u72 72) u87 87) u127 127),Z696,Z696⟩,⟨Z1574,Z6588,Z1574,Z1574⟩,(R u113 Z2507 113),Z3496⟩,⟨⟨Z1000,Z4948,Z1000,Z1000⟩,⟨(R u107 Z1818 107),(R Z7128 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2669,Z3760⟩⟩,⟨⟨⟨Z187,(R Z4152 u78 78),Z187,Z187⟩,⟨Z1210,(R (R Z5332 u87 87) u102 102),Z1210,Z1210⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7435,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2893⟩,⟨⟨(R u43 Z522 43),(R (R Z4747 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1415 26),(R Z5728 u102 102),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2300 45),(R Z7733 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3273 64)⟩,⟨⟨Z809,(R (R Z4856 u8 8) u72 72),Z809,Z809⟩,⟨Z1590,Z6797,Z1590,Z1590⟩,(R u49 Z2527 49),Z3569⟩,⟨⟨Z1028,Z5026,Z1028,Z1028⟩,⟨Z1869,(R Z7186 u16 16),Z1869,Z1869⟩,(R u49 Z2693 49),Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22806 ok22806)
