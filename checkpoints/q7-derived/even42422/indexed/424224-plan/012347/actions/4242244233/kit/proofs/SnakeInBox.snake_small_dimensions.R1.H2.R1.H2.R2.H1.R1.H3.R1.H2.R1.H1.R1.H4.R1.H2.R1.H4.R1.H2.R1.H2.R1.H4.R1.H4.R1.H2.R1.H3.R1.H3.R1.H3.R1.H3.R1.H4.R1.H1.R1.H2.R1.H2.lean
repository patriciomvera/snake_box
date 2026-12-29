import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s31643 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17557085609150) (lf 8390126299830352) (lf 3589)) (node (lf 12817) (lf 27432945228) (lf 12817) (lf 12817)) (node (lf 33738815155) (lf 8950047768608812) (lf 33738815155) (lf 33738815155)) (node (lf 38427) (lf 10189288777740) (lf 38427) (lf 38427))) (node (node (lf 18145167282692) (lf 197939) (lf 18145167282692) (lf 18145167282692)) (node (lf 31587130027) (lf 7190000759236624) (lf 31587130027) (lf 31587130027)) (node (lf 34275686071) (lf 8949636525487156) (lf 34275686071) (lf 34275686071)) (node (lf 60132005) (lf 12251141530638) (lf 60132005) (lf 60132005))) (node (node (lf 21378702983) (lf 211313) (lf 21378702983) (lf 21378702983)) (node (lf 5444222897855681550) (lf 7189589516114968) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8177095005538440) (lf 7473268886903872) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32138698415) (lf 6696735035905060) (lf 32138698415) (lf 32138698415))) (node (node (lf 28628560531) (lf 13426107645976) (lf 28628560531) (lf 28628560531)) (node (lf 92725) (lf 7190002638284830) (lf 92725) (lf 92725)) (node (lf 54894285) (lf 31972697660) (lf 54894285) (lf 54894285)) (node (lf 66973415) (lf 8390121199556650) (lf 66973415) (lf 66973415)))) (node (node (node (lf 99975) (lf 34560669888) (lf 99975) (lf 99975)) (node (lf 10280715586651140) (lf 17483252431956) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 16021045) (lf 7190004785768494) (lf 16021045) (lf 16021045)) (node (lf 48719) (lf 11426239368204) (lf 48719) (lf 48719))) (node (node (lf 52769417) (lf 220475) (lf 52769417) (lf 52769417)) (node (lf 14641550885) (lf 7260781820802064) (lf 14641550885) (lf 14641550885)) (node (lf 17070641) (lf 8880642170330164) (lf 17070641) (lf 17070641)) (node (lf 53863) (lf 8385170444404756) (lf 53863) (lf 53863))) (node (node (lf 7259959083474566) (lf 212349) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25681546895) (lf 7260508016634904) (lf 25681546895) (lf 25681546895)) (node (lf 10891856397) (lf 8951426721556558) (lf 10891856397) (lf 10891856397)) (node (lf 33872489) (lf 13078728570916) (lf 33872489) (lf 33872489))) (node (node (lf 41759383) (lf 14182426123294) (lf 41759383) (lf 41759383)) (node (lf 64318131) (lf 8879264827995166) (lf 64318131) (lf 64318131)) (node (lf 109141) (lf 9776435043336) (lf 109141) (lf 109141)) (node (lf 33355323) (lf 8386960908909616) (lf 33355323) (lf 33355323)))) (node (node (node (lf 37032581) (lf 200975) (lf 37032581) (lf 37032581)) (node (lf 48057991) (lf 6132957760207888) (lf 48057991) (lf 48057991)) (node (lf 8740697647) (lf 7260785847333934) (lf 8740697647) (lf 8740697647)) (node (lf 120549) (lf 8315625259687948) (lf 120549) (lf 120549))) (node (node (lf 72205) (lf 211277) (lf 72205) (lf 72205)) (node (lf 31856089771) (lf 8950868644239376) (lf 31856089771) (lf 31856089771)) (node (lf 11406619796866052) (lf 14183103503414) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 62772907) (lf 8315626333429780) (lf 62772907) (lf 62772907))) (node (node (lf 10884489737) (lf 11222518873104) (lf 10884489737) (lf 10884489737)) (node (lf 17064493) (lf 14045656684568) (lf 17064493) (lf 17064493)) (node (lf 31864494733) (lf 14522663851022) (lf 31864494733) (lf 31864494733)) (node (lf 64349875) (lf 9023439096567844) (lf 64349875) (lf 64349875))) (node (node (lf 30235) (lf 13218341486644) (lf 30235) (lf 30235)) (node (lf 50163379) (lf 8881051534403614) (lf 50163379) (lf 50163379)) (node (lf 45591) (lf 8315212405953544) (lf 45591) (lf 45591)) (node (lf 6849983639570143324) (lf 8316592432643122) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 37556871) (lf 207141) (lf 37556871) (lf 37556871)) (node (lf 61164169) (lf 13767018567696) (lf 61164169) (lf 61164169)) (node (lf 17062194735) (lf 8880641365023790) (lf 17062194735) (lf 17062194735)) (node (lf 30724709) (lf 8319473550413836) (lf 30724709) (lf 30724709))) (node (node (lf 14041896524426) (lf 214359) (lf 14041896524426) (lf 14041896524426)) (node (lf 6589011471) (lf 8877339877325848) (lf 6589011471) (lf 6589011471)) (node (lf 60658375) (lf 17344200505402) (lf 60658375) (lf 60658375)) (node (lf 34019318445) (lf 7331838297147412) (lf 34019318445) (lf 34019318445))) (node (node (lf 14317311564936) (lf 26894737424) (lf 14317311564936) (lf 14317311564936)) (node (lf 7933291059) (lf 7259821627168798) (lf 7933291059) (lf 7933291059)) (node (lf 28105870991) (lf 15971283161130) (lf 28105870991) (lf 28105870991)) (node (lf 34021427893) (lf 9019316733239338) (lf 34021427893) (lf 34021427893))) (node (node (lf 81439) (lf 17343529416762) (lf 81439) (lf 81439)) (node (lf 25817606296) (lf 6556823253969964) (lf 25817606296) (lf 25817606296)) (node (lf 126615) (lf 7331424369671176) (lf 126615) (lf 126615)) (node (lf 6886012574028577854) (lf 16386402865212) (lf 6886012574028577854) (lf 6886012574028577854))))) (node (node (node (node (lf 34311) (lf 17347443265) (lf 9023586199198828) (lf 34311)) (node (lf 18979) (lf 34143815294) (lf 18979) (lf 18979)) (node (lf 33737762475) (lf 17344196835372) (lf 33737762475) (lf 33737762475)) (node (lf 128723) (lf 5992632050796556) (lf 128723) (lf 128723))) (node (node (lf 40178311) (lf 211253) (lf 40178311) (lf 40178311)) (node (lf 6556273527833738) (lf 8949219376785424) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 25683648159) (lf 7472305203609652) (lf 25683648159) (lf 25683648159)) (node (lf 29150759) (lf 15962004813838) (lf 29150759) (lf 29150759))) (node (node (lf 27824824975) (lf 219505) (lf 27824824975) (lf 27824824975)) (node (lf 32124526251) (lf 6556683130660888) (lf 32124526251) (lf 32124526251)) (node (lf 104011) (lf 8951424842508352) (lf 104011) (lf 104011)) (node (lf 16455422287022) (lf 8385584908751908) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 28635902613) (lf 14182424550424) (lf 28635902613) (lf 28635902613)) (node (lf 7126927893) (lf 8949221255833630) (lf 7126927893) (lf 7126927893)) (node (lf 54894225) (lf 5005819820644360) (lf 54894225) (lf 54894225)) (node (lf 33876585) (lf 12255704933424) (lf 33876585) (lf 33876585)))) (node (node (node (lf 83603) (lf 203659) (lf 83603) (lf 83603)) (node (lf 60119717) (lf 6132545443344400) (lf 60119717) (lf 60119717)) (node (lf 32799291) (lf 8949223403317294) (lf 32799291) (lf 32799291)) (node (lf 67219664) (lf 11701117277196) (lf 67219664) (lf 67219664))) (node (node (lf 11278859) (lf 209815) (lf 11278859) (lf 11278859)) (node (lf 8200149541) (lf 13769702932496) (lf 8200149541) (lf 8200149541)) (node (lf 67470015) (lf 8954172010985524) (lf 67470015) (lf 67470015)) (node (lf 31333140680) (lf 7329776712829972) (lf 31333140680) (lf 31333140680))) (node (node (lf 6581132813) (lf 219517) (lf 6581132813) (lf 6581132813)) (node (lf 6697148857535630) (lf 6768201681630232) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 5984585725245949964) (lf 14311926571016) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 28615217) (lf 16239836559396) (lf 28615217) (lf 28615217))) (node (node (lf 48049811) (lf 17480961031198) (lf 48049811) (lf 48049811)) (node (lf 47532693) (lf 7261196016713758) (lf 47532693) (lf 47532693)) (node (lf 6128138514200037396) (lf 5992631513925640) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66451187) (lf 8388197859500080) (lf 66451187) (lf 66451187)))) (node (node (node (lf 39131781) (lf 211229) (lf 39131781) (lf 39131781)) (node (lf 46485157) (lf 6766276462525456) (lf 46485157) (lf 46485157)) (node (lf 8740695583) (lf 13769710796846) (lf 8740695583) (lf 8740695583)) (node (lf 120551) (lf 12250873095180) (lf 120551) (lf 120551))) (node (node (lf 20208141) (lf 210255) (lf 20208141) (lf 20208141)) (node (lf 23801973389) (lf 8951418400057360) (lf 23801973389) (lf 23801973389)) (node (lf 28641168005) (lf 8881054755629110) (lf 28641168005) (lf 28641168005)) (node (lf 121453) (lf 7330601346556948) (lf 121453) (lf 121453))) (node (node (lf 23794622093) (lf 13423689620496) (lf 23794622093) (lf 23794622093)) (node (lf 46489261) (lf 17481630546968) (lf 46489261) (lf 46489261)) (node (lf 16245767640204) (lf 28358768660) (lf 16245767640204) (lf 16245767640204)) (node (lf 125557) (lf 12254362756134) (lf 125557) (lf 125557))) (node (node (lf 49102491) (lf 17480966798388) (lf 49102491) (lf 49102491)) (node (lf 64847543) (lf 6415536008748076) (lf 64847543) (lf 64847543)) (node (lf 36375) (lf 7330462296989704) (lf 36375) (lf 36375)) (node (lf 6849983638762731580) (lf 16380765699132) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 39657095) (lf 202023) (lf 39657095) (lf 39657095)) (node (lf 119433) (lf 8948669620967440) (lf 119433) (lf 119433)) (node (lf 5733016363415919646) (lf 8954171205679150) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 28625445) (lf 9023435875342348) (lf 28625445) (lf 28625445))) (node (node (lf 6316368399) (lf 207763) (lf 6316368399) (lf 6316368399)) (node (lf 14911036967) (lf 6767239608948760) (lf 14911036967) (lf 14911036967)) (node (lf 60657287) (lf 8951011720338490) (lf 60657287) (lf 60657287)) (node (lf 17349179185324) (lf 8177087867297812) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 39660179) (lf 14182422453264) (lf 39660179) (lf 39660179)) (node (lf 25146780339) (lf 6345165384997918) (lf 25146780339) (lf 25146780339)) (node (lf 32132402831) (lf 17620550615082) (lf 32132402831) (lf 32132402831)) (node (lf 17350255036596) (lf 13491852310570) (lf 17350255036596) (lf 17350255036596))) (node (node (lf 25677346455) (lf 26893960768) (lf 25677346455) (lf 25677346455)) (node (lf 8202774059) (lf 8878991829134380) (lf 8202774059) (lf 8202774059)) (node (lf 23374361) (lf 8317823746088968) (lf 23374361) (lf 23374361)) (node (lf 34560931575) (lf 17623895038012) (lf 34560931575) (lf 34560931575))))) (node (node (node (node (lf 69253) (lf 66173) (lf 69253) (lf 69253)) (node (lf 84643) (lf 17344739735628) (lf 84643) (lf 84643)) (node (lf 17205419660442) (lf 8880503657633836) (lf 17205419660442) (lf 17205419660442)) (node (lf 128667) (lf 6696319497816076) (lf 128667) (lf 128667))) (node (node (lf 38081157) (lf 220469) (lf 38081157) (lf 38081157)) (node (lf 8245948290253962) (lf 7190138198191120) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 6768549873409182) (lf 14183102979124) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 61197991) (lf 8386956345506830) (lf 61197991) (lf 61197991))) (node (node (lf 27829018251) (lf 211321) (lf 27829018251) (lf 27829018251)) (node (lf 25682075279) (lf 7260370577680408) (lf 25682075279) (lf 25682075279)) (node (lf 53843595) (lf 17344741046348) (lf 53843595) (lf 53843595)) (node (lf 33873517) (lf 7330466055086116) (lf 33873517) (lf 33873517))) (node (node (lf 14592728181394) (lf 17476664491032) (lf 14592728181394) (lf 14592728181394)) (node (lf 15719492133) (lf 7190140077239326) (lf 15719492133) (lf 15719492133)) (node (lf 54891153) (lf 9638996088840) (lf 54891153) (lf 54891153)) (node (lf 25854391406680) (lf 15966568216624) (lf 25854391406680) (lf 25854391406680)))) (node (node (node (lf 3412485) (lf 220075) (lf 3412485) (lf 3412485)) (node (lf 13838868007) (lf 6765864145661968) (lf 13838868007) (lf 13838868007)) (node (lf 32801341) (lf 7190142224722990) (lf 32801341) (lf 32801341)) (node (lf 67219664) (lf 8315212942824460) (lf 67219664) (lf 67219664))) (node (node (lf 40704651) (lf 217409) (lf 40704651) (lf 40704651)) (node (lf 14645748269) (lf 8879675265810448) (lf 14645748269) (lf 14645748269)) (node (lf 35395) (lf 8949636793922614) (lf 35395) (lf 35395)) (node (lf 29152811) (lf 6204151675507732) (lf 29152811) (lf 29152811))) (node (node (lf 12853775) (lf 213375) (lf 12853775) (lf 12853775)) (node (lf 8386960926002318) (lf 8879264022688792) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 28105348805) (lf 14519710525452) (lf 28105348805) (lf 28105348805)) (node (lf 33858097) (lf 8316590553594916) (lf 33858097) (lf 33858097))) (node (node (lf 78361) (lf 12392877287470) (lf 78361) (lf 78361)) (node (lf 16791892478100) (lf 14045658257438) (lf 16791892478100) (lf 16791892478100)) (node (lf 14872050501780) (lf 6907425195051016) (lf 14872050501780) (lf 14872050501780)) (node (lf 66975467) (lf 8601228238968880) (lf 66975467) (lf 66975467)))) (node (node (node (lf 51718789) (lf 218397) (lf 51718789) (lf 51718789)) (node (lf 85641) (lf 7469963909544976) (lf 85641) (lf 85641)) (node (lf 17062723103) (lf 8879679292342318) (lf 17062723103) (lf 17062723103)) (node (lf 124651) (lf 15961736378380) (lf 124651) (lf 124651))) (node (node (lf 27560057483) (lf 211285) (lf 27560057483) (lf 27560057483)) (node (lf 12117892221068) (lf 6344065068055576) (lf 12117892221068) (lf 12117892221068)) (node (lf 7473132551373956) (lf 7190831030108218) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 16805829165) (lf 13488899520532) (lf 16805829165) (lf 16805829165))) (node (node (lf 28097979023) (lf 12803737941008) (lf 28097979023) (lf 28097979023)) (node (lf 46489233) (lf 8951007156935704) (lf 46489233) (lf 46489233)) (node (lf 14919441935) (lf 28362962980) (lf 14919441935) (lf 14919441935)) (node (lf 32827957) (lf 16789862905894) (lf 32827957) (lf 32827957))) (node (node (lf 13845) (lf 14594749278262) (lf 13845) (lf 13845)) (node (lf 48065177) (lf 7259960945171500) (lf 48065177) (lf 48065177)) (node (lf 111303) (lf 12250336224264) (lf 111303) (lf 111303)) (node (lf 34560404205) (lf 16244131530812) (lf 34560404205) (lf 34560404205)))) (node (node (node (lf 52252295) (lf 203051) (lf 52252295) (lf 52252295)) (node (lf 7931188747) (lf 13767287004176) (lf 7931188747) (lf 7931188747)) (node (lf 25954184879) (lf 7260511774731316) (lf 25954184879) (lf 25954184879)) (node (lf 62247653) (lf 11289068849166) (lf 62247653) (lf 62247653))) (node (node (lf 10615537167) (lf 202083) (lf 10615537167) (lf 10615537167)) (node (lf 14910510631) (lf 7470927055968280) (lf 14910510631) (lf 14910510631)) (node (lf 28104298121) (lf 14183106124864) (lf 28104298121) (lf 28104298121)) (node (lf 33349199) (lf 9023436949084180) (lf 33349199) (lf 33349199))) (node (node (lf 47003283) (lf 17343518406672) (lf 47003283) (lf 47003283)) (node (lf 32664022707) (lf 13767290674206) (lf 32664022707) (lf 32664022707)) (node (lf 16383207115918) (lf 23912544306) (lf 16383207115918) (lf 16383207115918)) (node (lf 17350251358388) (lf 16378081343530) (lf 17350251358388) (lf 17350251358388))) (node (node (lf 25543128206) (lf 14182024780864) (lf 25543128206) (lf 25543128206)) (node (lf 5658706694147429402) (lf 7260785578898476) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 56994457) (lf 5780013988191244) (lf 56994457) (lf 56994457)) (node (lf 34560929471) (lf 8319480261300286) (lf 34560929471) (lf 34560929471))))) (node (node (node (node (lf 99973) (lf 67501821) (lf 99973) (lf 99973)) (node (lf 84517) (lf 17482447125582) (lf 84517) (lf 84517)) (node (lf 8740173357) (lf 8954170937243692) (lf 8740173357) (lf 8740173357)) (node (lf 47701) (lf 8314800625960972) (lf 47701) (lf 47701))) (node (node (lf 52761221) (lf 210235) (lf 52761221) (lf 52761221)) (node (lf 6588487181) (lf 8949356815739920) (lf 6588487181) (lf 6588487181)) (node (lf 98881) (lf 7473129837336628) (lf 98881) (lf 98881)) (node (lf 64868007) (lf 6203739358644244) (lf 64868007) (lf 64868007))) (node (node (lf 6132957785691270) (lf 221561) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32123999911) (lf 6556820569615384) (lf 32123999911) (lf 32123999911)) (node (lf 10891859469) (lf 17488622451836) (lf 10891859469) (lf 10891859469)) (node (lf 29151825) (lf 12254094320676) (lf 29151825) (lf 29151825))) (node (node (lf 14429715) (lf 13216058474526) (lf 14429715) (lf 14429715)) (node (lf 10844766129644564) (lf 6768202486936606) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 109267) (lf 8172413332232200) (lf 109267) (lf 109267)) (node (lf 33356411) (lf 17615841949744) (lf 33356411) (lf 33356411)))) (node (node (node (lf 9705989) (lf 206089) (lf 9705989) (lf 9705989)) (node (lf 10351222038742022) (lf 7469551592681488) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 32799277) (lf 8949360842271790) (lf 32799277) (lf 32799277)) (node (lf 58987) (lf 12113434140684) (lf 58987) (lf 58987))) (node (node (lf 44899979) (lf 200005) (lf 44899979) (lf 44899979)) (node (lf 14641547789) (lf 17344189495312) (lf 14641547789) (lf 14641547789)) (node (lf 102083) (lf 7472305472045110) (lf 102083) (lf 102083)) (node (lf 62248651) (lf 9018901463585812) (lf 62248651) (lf 62248651))) (node (node (lf 12853773) (lf 221567) (lf 12853773) (lf 12853773)) (node (lf 12869165) (lf 7261195211407384) (lf 12869165) (lf 12869165)) (node (lf 27567950477) (lf 28356671500) (lf 27567950477) (lf 27567950477)) (node (lf 124531) (lf 8319476771639332) (lf 124531) (lf 124531))) (node (node (lf 56963733) (lf 26894752814) (lf 56963733) (lf 56963733)) (node (lf 10915272581735462) (lf 17481632119838) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 45651) (lf 7329775102217224) (lf 45651) (lf 45651)) (node (lf 8954181570909370) (lf 16241715607602) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 3936775) (lf 198949) (lf 3936775) (lf 3936775)) (node (lf 46484105) (lf 6345026066995216) (lf 46484105) (lf 46484105)) (node (lf 8471207455) (lf 7473129032030254) (lf 8471207455) (lf 8471207455)) (node (lf 124579) (lf 17611010111500) (lf 124579) (lf 124579))) (node (node (lf 27560057477) (lf 218453) (lf 27560057477) (lf 27560057477)) (node (lf 16241060825228) (lf 13765141609496) (lf 16241060825228) (lf 16241060825228)) (node (lf 101959) (lf 8950049647657018) (lf 101959) (lf 101959)) (node (lf 31871310509) (lf 16375128553492) (lf 31871310509) (lf 31871310509))) (node (node (lf 28097979017) (lf 13213484482576) (lf 28097979017) (lf 28097979017)) (node (lf 25950509713) (lf 6133921711937566) (lf 25950509713) (lf 25950509713)) (node (lf 6020685853485730830) (lf 14523744937002) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 6705727163172169780) (lf 6697148158074922) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 31253) (lf 13426116558906) (lf 31253) (lf 31253)) (node (lf 98997) (lf 6767792049121324) (lf 98997) (lf 98997)) (node (lf 126675) (lf 15961199507464) (lf 126675) (lf 126675)) (node (lf 34022746348) (lf 16245742149692) (lf 34022746348) (lf 34022746348)))) (node (node (node (lf 9290325648739332) (lf 216367) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 5372024290913567754) (lf 6415944567515152) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 34276212399) (lf 6768205439726644) (lf 34276212399) (lf 34276212399)) (node (lf 62245573) (lf 11701385712654) (lf 62245573) (lf 62245573))) (node (node (lf 4866635143709463558) (lf 199021) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 8468057615) (lf 6415533324393496) (lf 8468057615) (lf 8468057615)) (node (lf 29178038921) (lf 7262025213843520) (lf 29178038921) (lf 29178038921)) (node (lf 34288293583) (lf 9018628733160484) (lf 34288293583) (lf 34288293583))) (node (node (lf 22295061) (lf 13421544225816) (lf 22295061) (lf 22295061)) (node (lf 8527424343074466) (lf 6415946446563358) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 10892384785) (lf 31193878588) (lf 10892384785) (lf 10892384785)) (node (lf 60983) (lf 8386960103603242) (lf 60983) (lf 60983))) (node (node (lf 15889) (lf 17343120734272) (lf 15889) (lf 15889)) (node (lf 5660817756472759322) (lf 7190829151060012) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 47691) (lf 6694807669316620) (lf 47691) (lf 47691)) (node (lf 17626477227246) (lf 9023443391535172) (lf 17626477227246) (lf 17626477227246)))))) (node (node (node (node (node (lf 5637) (lf 131713) (lf 9023582441102416) (lf 5637)) (node (lf 33305) (lf 27701380686) (lf 33305) (lf 33305)) (node (lf 25684694683) (lf 14045661927468) (lf 25684694683) (lf 25684694683)) (node (lf 63003) (lf 8384069859026956) (lf 63003) (lf 63003))) (node (node (lf 20573393543) (lf 199987) (lf 20573393543) (lf 20573393543)) (node (lf 25144153739) (lf 7260369503938576) (lf 25144153739) (lf 25144153739)) (node (lf 25684696735) (lf 13769712369716) (lf 25684696735) (lf 25684696735)) (node (lf 118375) (lf 13075775780878) (lf 118375) (lf 118375))) (node (node (lf 23526186631) (lf 213361) (lf 23526186631) (lf 23526186631)) (node (lf 23802500775) (lf 8878439388961816) (lf 23802500775) (lf 23802500775)) (node (lf 8177644761352328) (lf 8880643780942912) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 34288279215) (lf 7330053738222628) (lf 34288279215) (lf 34288279215))) (node (node (lf 28635900563) (lf 26894741528) (lf 28635900563) (lf 28635900563)) (node (lf 8201201189) (lf 7260371382986782) (lf 8201201189) (lf 8201201189)) (node (lf 28105874065) (lf 31999188028) (lf 28105874065) (lf 28105874065)) (node (lf 66973367) (lf 8601227433662506) (lf 66973367) (lf 66973367)))) (node (node (node (lf 75403) (lf 199555) (lf 75403) (lf 75403)) (node (lf 5263726381305709572) (lf 17488621141116) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 16793237045) (lf 7260373530470446) (lf 16793237045) (lf 16793237045)) (node (lf 65119) (lf 8385306809617420) (lf 65119) (lf 65119))) (node (node (lf 7047339141565572) (lf 198973) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8199099917) (lf 7471888054907920) (lf 8199099917) (lf 8199099917)) (node (lf 33849905) (lf 8951010915032116) (lf 33849905) (lf 33849905)) (node (lf 53861) (lf 8596276678510612) (lf 53861) (lf 53861))) (node (node (lf 74257) (lf 213919) (lf 74257) (lf 74257)) (node (lf 32128196263) (lf 7471614250740760) (lf 32128196263) (lf 32128196263)) (node (lf 14649952781) (lf 8954175500646478) (lf 14649952781) (lf 14649952781)) (node (lf 28627537) (lf 13491047004196) (lf 28627537) (lf 28627537))) (node (node (lf 40185479) (lf 14594742986782) (lf 40185479) (lf 40185479)) (node (lf 24340417173) (lf 8949633572697118) (lf 24340417173) (lf 24340417173)) (node (lf 15727897109) (lf 7328125834763272) (lf 15727897109) (lf 15727897109)) (node (lf 32302651) (lf 8598067143015472) (lf 32302651) (lf 32302651)))) (node (node (node (lf 39129733) (lf 203023) (lf 39129733) (lf 39129733)) (node (lf 60649127) (lf 6344063994313744) (lf 60649127) (lf 60649127)) (node (lf 8740697631) (lf 7471892081439790) (lf 8740697631) (lf 8740697631)) (node (lf 124645) (lf 8385994004389900) (lf 124645) (lf 124645))) (node (node (lf 11805197) (lf 212301) (lf 11805197) (lf 11805197)) (node (lf 23264578189) (lf 7473262444452880) (lf 23264578189) (lf 23264578189)) (node (lf 5840189336935760900) (lf 17344199456822) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65918635) (lf 8385995078131732) (lf 65918635) (lf 65918635))) (node (node (lf 21258769) (lf 10877022256144) (lf 21258769) (lf 21258769)) (node (lf 12868113) (lf 14183095639064) (lf 12868113) (lf 12868113)) (node (lf 31863442061) (lf 14521860114452) (lf 31863442061) (lf 31863442061)) (node (lf 64874163) (lf 9023576535522340) (lf 64874163) (lf 64874163))) (node (node (lf 15482395) (lf 14182431890484) (lf 15482395) (lf 15482395)) (node (lf 48064167) (lf 8951420279105566) (lf 48064167) (lf 48064167)) (node (lf 42567) (lf 6274931126460424) (lf 42567) (lf 42567)) (node (lf 6849983639570143292) (lf 8386961177345074) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 39654023) (lf 208165) (lf 39654023) (lf 39654023)) (node (lf 90761) (lf 7189451003418640) (lf 90761) (lf 90761)) (node (lf 17062194719) (lf 8951010109725742) (lf 17062194719) (lf 17062194719)) (node (lf 27576901) (lf 8389842295115788) (lf 27576901) (lf 27576901))) (node (node (lf 14041895736452) (lf 210267) (lf 14041895736452) (lf 14041895736452)) (node (lf 14911036971) (lf 8947708622027800) (lf 14911036971) (lf 14911036971)) (node (lf 52792967) (lf 17481639459898) (lf 52792967) (lf 52792967)) (node (lf 17349179197644) (lf 8387369467676692) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 14317311563912) (lf 14038120564240) (lf 14317311563912) (lf 14317311563912)) (node (lf 15449483827) (lf 7470927861274654) (lf 15449483827) (lf 15449483827)) (node (lf 32132931215) (lf 16246161070122) (lf 32132931215) (lf 32132931215)) (node (lf 34021419701) (lf 12254899627050) (lf 34021419701) (lf 34021419701))) (node (node (lf 16530959) (lf 17479754382394) (lf 16530959) (lf 16530959)) (node (lf 95803) (lf 6767929488075820) (lf 95803) (lf 95803)) (node (lf 16934037458070) (lf 8386955540200456) (lf 16934037458070) (lf 16934037458070)) (node (lf 6886012574026480702) (lf 16798721298492) (lf 6886012574026480702) (lf 6886012574026480702))))) (node (node (node (node (lf 9739) (lf 66175) (lf 9023998516062316) (lf 9739)) (node (lf 20003) (lf 34143831678) (lf 20003) (lf 20003)) (node (lf 13081846043802) (lf 17481635789868) (lf 13081846043802) (lf 13081846043802)) (node (lf 108187) (lf 6203738284902412) (lf 108187) (lf 108187))) (node (node (lf 27017941639) (lf 212277) (lf 27017941639) (lf 27017941639)) (node (lf 8245948290520738) (lf 6556819495873552) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 34275684015) (lf 8879680097648692) (lf 34275684015) (lf 34275684015)) (node (lf 62771943) (lf 16236883769358) (lf 62771943) (lf 62771943))) (node (node (lf 27829019279) (lf 199029) (lf 27829019279) (lf 27829019279)) (node (lf 25682075303) (lf 6767789364766744) (lf 25682075303) (lf 25682075303)) (node (lf 20748875) (lf 8954173621598272) (lf 20748875) (lf 20748875)) (node (lf 17486886575278) (lf 9018903611069476) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 28635900549) (lf 14590446446616) (lf 28635900549) (lf 28635900549)) (node (lf 15717393957) (lf 6556821374921758) (lf 15717393957) (lf 15717393957)) (node (lf 54893257) (lf 5779876012365832) (lf 54893257) (lf 54893257)) (node (lf 13238135866576984) (lf 13080339183664) (lf 13238135866576984) (lf 13238135866576984)))) (node (node (node (lf 99987) (lf 205711) (lf 99987) (lf 99987)) (node (lf 8034429470852228) (lf 6343651677450256) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 17070645) (lf 6556823522405422) (lf 17070645) (lf 17070645)) (node (lf 110800) (lf 6696731814679564) (lf 110800) (lf 110800))) (node (node (lf 11279883) (lf 211265) (lf 11279883) (lf 11279883)) (node (lf 6588484109) (lf 7190825392963600) (lf 6588484109) (lf 6588484109)) (node (lf 34544647857) (lf 6768205708162102) (lf 34544647857) (lf 34544647857)) (node (lf 120427) (lf 8385307883359252) (lf 120427) (lf 120427))) (node (node (lf 4464137) (lf 221565) (lf 4464137) (lf 4464137)) (node (lf 8386960926004390) (lf 13768899720216) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 5984586550283113484) (lf 14527762571272) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 33870417) (lf 16377276037156) (lf 33870417) (lf 33870417))) (node (node (lf 41758343) (lf 14041901471788) (lf 41758343) (lf 41758343)) (node (lf 64318117) (lf 7472302250819614) (lf 64318117) (lf 64318117)) (node (lf 6128983214411523092) (lf 6203737748031496) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66451179) (lf 8319478382252080) (lf 66451179) (lf 66451179)))) (node (node (node (lf 43326085) (lf 212253) (lf 43326085) (lf 43326085)) (node (lf 85669) (lf 13765139512336) (lf 85669) (lf 85669)) (node (lf 17062723127) (lf 7190829419495470) (lf 17062723127) (lf 17062723127)) (node (lf 124647) (lf 13075507345420) (lf 124647) (lf 124647))) (node (node (lf 4830535838627795972) (lf 213327) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31856089765) (lf 8954167179147280) (lf 31856089765) (lf 31856089765)) (node (lf 30791801541) (lf 8951423500331062) (lf 30791801541) (lf 30791801541)) (node (lf 32823885) (lf 8597238751192084) (lf 32823885) (lf 32823885))) (node (node (lf 28089589389) (lf 12391421077520) (lf 28089589389) (lf 28089589389)) (node (lf 25950510765) (lf 7473126079240216) (lf 25950510765) (lf 25950510765)) (node (lf 16245364197516) (lf 14522669618212) (lf 16245364197516) (lf 16245364197516)) (node (lf 30729813) (lf 15965226039334) (lf 30729813) (lf 30729813))) (node (node (lf 49100435) (lf 13218609922102) (lf 49100435) (lf 49100435)) (node (lf 8668436843023510) (lf 6556273498151980) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 60951) (lf 8315624722817032) (lf 60951) (lf 60951)) (node (lf 34560407285) (lf 16793084132412) (lf 34560407285) (lf 34560407285)))) (node (node (node (lf 43851399) (lf 207143) (lf 43851399) (lf 43851399)) (node (lf 15966584522888) (lf 6345163505949712) (lf 15966584522888) (lf 15966584522888)) (node (lf 25954186927) (lf 6556824327711796) (lf 25954186927) (lf 25954186927)) (node (lf 30722629) (lf 6695220254615566) (lf 30722629) (lf 30722629))) (node (node (lf 10611335695) (lf 220075) (lf 10611335695) (lf 10611335695)) (node (lf 8468585999) (lf 13767020664856) (lf 8468585999) (lf 8468585999)) (node (lf 8106588688450694) (lf 8881055292500026) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8882779749193900) (lf 8388194101403668) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 40708755) (lf 17336668014096) (lf 40708755) (lf 40708755)) (node (lf 25146254995) (lf 6415534129699870) (lf 25146254995) (lf 25146254995)) (node (lf 16383207118022) (lf 28366108720) (lf 16383207118022) (lf 16383207118022)) (node (lf 17350255028404) (lf 14316489177130) (lf 17350255028404) (lf 17350255028404))) (node (node (lf 25677346447) (lf 26893911616) (lf 25677346447) (lf 25677346447)) (node (lf 8202769947) (lf 6768204365984812) (lf 8202769947) (lf 8202769947)) (node (lf 45593) (lf 8388192490790920) (lf 45593) (lf 45593)) (node (lf 34560931567) (lf 17624163474492) (lf 34560931567) (lf 34560931567))))) (node (node (node (node (lf 71301) (lf 33880641) (lf 71301) (lf 71301)) (node (lf 85667) (lf 17482178690124) (lf 85667) (lf 85667)) (node (lf 17205014647962) (lf 8950872402335788) (lf 17205014647962) (lf 17205014647962)) (node (lf 33609585818) (lf 6907425731921932) (lf 33609585818) (lf 33609585818))) (node (node (lf 27015844485) (lf 210231) (lf 27015844485) (lf 27015844485)) (node (lf 88621) (lf 7260506942893072) (lf 88621) (lf 88621)) (node (lf 8950050334534830) (lf 14595419842612) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 64872167) (lf 8599299530203150) (lf 64872167) (lf 64872167))) (node (node (lf 23529856647) (lf 213369) (lf 23529856647) (lf 23529856647)) (node (lf 32128197295) (lf 7471476811786264) (lf 32128197295) (lf 32128197295)) (node (lf 54367883) (lf 17482180000844) (lf 54367883) (lf 54367883)) (node (lf 29153873) (lf 8315628480913444) (lf 29153873) (lf 29153873))) (node (node (lf 14592727393412) (lf 17480959458328) (lf 14592727393412) (lf 14592727393412)) (node (lf 15719492117) (lf 7471615056047134) (lf 15719492117) (lf 15719492117)) (node (lf 14390073069712) (lf 6694669693491208) (lf 14390073069712) (lf 14390073069712)) (node (lf 25855734108248) (lf 16241447172144) (lf 25855734108248) (lf 25855734108248)))) (node (node (node (lf 9703941) (lf 198921) (lf 9703941) (lf 9703941)) (node (lf 10347922430116870) (lf 13764334202896) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 16017965) (lf 7260510969424942) (lf 16017965) (lf 16017965)) (node (lf 52837) (lf 8385581687526412) (lf 52837) (lf 52837))) (node (node (lf 44898955) (lf 220481) (lf 44898955) (lf 44898955)) (node (lf 14642600461) (lf 8950044010512400) (lf 14642600461) (lf 14642600461)) (node (lf 36419) (lf 13769712894006) (lf 36419) (lf 36419)) (node (lf 28087851) (lf 11702191019028) (lf 28087851) (lf 28087851))) (node (node (lf 21242383) (lf 215423) (lf 21242383) (lf 21242383)) (node (lf 8386960790473870) (lf 8949632767390744) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 31864494795) (lf 14521858017292) (lf 31864494795) (lf 31864494795)) (node (lf 12956659814027344) (lf 9020690317477924) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 6564361) (lf 13424502794286) (lf 6564361) (lf 6564361)) (node (lf 93751) (lf 14183097211934) (lf 93751) (lf 93751)) (node (lf 16796599297172) (lf 7329637663262728) (lf 16796599297172) (lf 16796599297172)) (node (lf 66975419) (lf 13080607619122) (lf 66975419) (lf 66975419)))) (node (node (node (lf 51726981) (lf 220445) (lf 51726981) (lf 51726981)) (node (lf 119463) (lf 8877338803584016) (lf 119463) (lf 119463)) (node (lf 8471211567) (lf 8950048037044270) (lf 8471211567) (lf 8471211567)) (node (lf 120515) (lf 16236615333900) (lf 120515) (lf 120515))) (node (node (lf 23257750149) (lf 212309) (lf 23257750149) (lf 23257750149)) (node (lf 16241464267940) (lf 6414433812757528) (lf 16241464267940) (lf 16241464267940)) (node (lf 8036082504795268) (lf 7261199774810170) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 6561611424266754092) (lf 14313536387092) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 23794621065) (lf 13425300239376) (lf 23794621065) (lf 23794621065)) (node (lf 25950510737) (lf 8881050729097240) (lf 25950510737) (lf 25950510737)) (node (lf 6020685853485732934) (lf 16246159497252) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 30722613) (lf 17614499772454) (lf 30722613) (lf 30722613))) (node (node (lf 31259) (lf 17479217511478) (lf 31259) (lf 31259)) (node (lf 98999) (lf 7471067179277356) (lf 98999) (lf 98999)) (node (lf 126681) (lf 7330599735944200) (lf 126681) (lf 126681)) (node (lf 17626208790764) (lf 16381571008572) (lf 17626208790764) (lf 17626208790764)))) (node (node (node (lf 6977933276680327) (lf 207147) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5370334616419582986) (lf 7471063421180944) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25954184863) (lf 7471618008837172) (lf 25954184863) (lf 25954184863)) (node (lf 64344805) (lf 8314800894396430) (lf 64344805) (lf 64344805))) (node (node (lf 4865508142411944966) (lf 204131) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8468059663) (lf 8878301950007320) (lf 8468059663) (lf 8468059663)) (node (lf 31327621829) (lf 14595422988352) (lf 31327621829) (lf 31327621829)) (node (lf 33349167) (lf 9023574388038676) (lf 33349167) (lf 33349167))) (node (node (lf 7400970914441363) (lf 17476662393872) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32662972051) (lf 7189590321421342) (lf 32662972051) (lf 32662972051)) (node (lf 16383071587470) (lf 28366633010) (lf 16383071587470) (lf 16383071587470)) (node (lf 126583) (lf 16790399776810) (lf 126583) (lf 126583))) (node (node (lf 25543126158) (lf 14182435036224) (lf 25543126158) (lf 25543126158)) (node (lf 5660817894048293930) (lf 8879266707043372) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 111305) (lf 5991120222297100) (lf 111305) (lf 111305)) (node (lf 34560925375) (lf 8389849006002238) (lf 34560925375) (lf 34560925375))))) (node (node (node (node (lf 71303) (lf 34560932545) (lf 71303) (lf 71303)) (node (lf 10277415978025988) (lf 17345794844707) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 17070651) (lf 6556686083450926) (lf 17070651) (lf 17070651)) (node (lf 32815693) (lf 8385169370662924) (lf 32815693) (lf 32815693))) (node (node (lf 40182409) (lf 212283) (lf 40182409) (lf 40182409)) (node (lf 14642600491) (lf 6768200607888400) (lf 14642600491) (lf 14642600491)) (node (lf 8740698673) (lf 8880504731375668) (lf 8740698673) (lf 8740698673)) (node (lf 60657319) (lf 6274108103346196) (lf 60657319) (lf 60657319))) (node (node (lf 7258857692533894) (lf 199555) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25681548943) (lf 6767926803721240) (lf 25681548943) (lf 25681548943)) (node (lf 14649955909) (lf 8881057708419148) (lf 14649955909) (lf 14649955909)) (node (lf 29151793) (lf 7330603494040612) (lf 29151793) (lf 29151793))) (node (node (lf 14433815) (lf 13426109218846) (lf 14433815) (lf 14433815)) (node (lf 10844766129637396) (lf 13768901293086) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 108227) (lf 8313150821636104) (lf 108227) (lf 108227)) (node (lf 32831035) (lf 6909217270168624) (lf 32831035) (lf 32831035)))) (node (node (node (lf 9710085) (lf 208137) (lf 9710085) (lf 9710085)) (node (lf 5299825684776764422) (lf 8876926486720528) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 5696917197384345644) (lf 6768204634420270) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 54851) (lf 6697144131543052) (lf 54851) (lf 54851))) (node (node (lf 53288587) (lf 202053) (lf 53288587) (lf 53288587)) (node (lf 14645746189) (lf 17481628449808) (lf 14645746189) (lf 14645746189)) (node (lf 104131) (lf 8879680366084150) (lf 104131) (lf 104131)) (node (lf 62248619) (lf 12114507882516) (lf 62248619) (lf 62248619))) (node (node (lf 21242381) (lf 11221713563664) (lf 21242381) (lf 21242381)) (node (lf 8737021457) (lf 7472301445513240) (lf 8737021457) (lf 8737021457)) (node (lf 31863445133) (lf 16246153205772) (lf 31863445133) (lf 31863445133)) (node (lf 30729779) (lf 9023164218658852) (lf 30729779) (lf 30729779))) (node (node (lf 14863981684872) (lf 14042169907246) (lf 14863981684872) (lf 14863981684872)) (node (lf 10915272581735446) (lf 7473126884546590) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 48729) (lf 6204150064894984) (lf 48729) (lf 48729)) (node (lf 129661) (lf 16379155085362) (lf 129661) (lf 129661)))) (node (node (node (lf 10228231) (lf 199973) (lf 10228231) (lf 10228231)) (node (lf 61170341) (lf 6415394811697168) (lf 61170341) (lf 61170341)) (node (lf 17062196783) (lf 8880503926069294) (lf 17062196783) (lf 17062196783)) (node (lf 100003) (lf 8316587332369420) (lf 100003) (lf 100003))) (node (node (lf 11839114384516) (lf 221525) (lf 11839114384516) (lf 11839114384516)) (node (lf 16241464264844) (lf 7188490004479000) (lf 16241464264844) (lf 16241464264844)) (node (lf 27041351) (lf 14045665597498) (lf 27041351) (lf 27041351)) (node (lf 34019330765) (lf 16787446986772) (lf 34019330765) (lf 34019330765))) (node (node (lf 12114126772360) (lf 13426105548816) (lf 12114126772360) (lf 12114126772360)) (node (lf 50684561) (lf 6767240414255134) (lf 50684561) (lf 50684561)) (node (lf 32132931275) (lf 28364535850) (lf 32132931275) (lf 32132931275)) (node (lf 34021435093) (lf 7330466860392490) (lf 34021435093) (lf 34021435093))) (node (node (lf 31245) (lf 26892387898) (lf 31245) (lf 31245)) (node (lf 50686617) (lf 13768099653676) (lf 50686617) (lf 50686617)) (node (lf 108183) (lf 16236078462984) (lf 108183) (lf 108183)) (node (lf 34426185964) (lf 16383181627452) (lf 34426185964) (lf 34426185964)))) (node (node (node (lf 18144091704324) (lf 198961) (lf 18144091704324) (lf 18144091704324)) (node (lf 5372024291182003210) (lf 6556682056919056) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 34276212383) (lf 13768907060276) (lf 34276212383) (lf 34276212383)) (node (lf 62245541) (lf 8315213211259918) (lf 62245541) (lf 62245541))) (node (node (lf 21378702987) (lf 203117) (lf 21378702987) (lf 21378702987)) (node (lf 14914706983) (lf 6556270813797400) (lf 14914706983) (lf 14914706983)) (node (lf 31325522569) (lf 7473131447949376) (lf 31325522569) (lf 31325522569)) (node (lf 34288293551) (lf 6204153822991396) (lf 34288293551) (lf 34288293551))) (node (node (lf 11422413333) (lf 12391423174680) (lf 11422413333) (lf 11422413333)) (node (lf 8527149196461202) (lf 6556683935967262) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 21274129) (lf 31703737916) (lf 21274129) (lf 21274129)) (node (lf 33353271) (lf 9020691122784298) (lf 33353271) (lf 33353271))) (node (node (lf 33311) (lf 17343530989632) (lf 33311) (lf 33311)) (node (lf 5660817893911712794) (lf 7261197895761964) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 63069) (lf 8313288797461516) (lf 63069) (lf 63069)) (node (lf 17626477227198) (lf 9023580830489668) (lf 17626477227198) (lf 17626477227198)))))) (node (node (node (node (node (lf 5639) (lf 33881725) (lf 8390129521055848) (lf 5639)) (node (lf 33297) (lf 28506687060) (lf 33297) (lf 33297)) (node (lf 33738815147) (lf 14183100881964) (lf 33738815147) (lf 33738815147)) (node (lf 6237280849675981850) (lf 8595176093132812) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 38081159) (lf 202035) (lf 38081159) (lf 38081159)) (node (lf 31590275755) (lf 7471475738044432) (lf 31590275755) (lf 31590275755)) (node (lf 34275686063) (lf 7190830224801844) (lf 34275686063) (lf 34275686063)) (node (lf 29151847) (lf 13488094214158) (lf 29151847) (lf 29151847))) (node (node (lf 27821153927) (lf 216433) (lf 27821153927) (lf 27821153927)) (node (lf 25682075307) (lf 8948808133663768) (lf 25682075307) (lf 25682075307)) (node (lf 8177645701663880) (lf 8951012525644864) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17486886587598) (lf 8174478674646052) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 24333593221) (lf 14040690628632) (lf 24333593221) (lf 24333593221)) (node (lf 8201201173) (lf 7471477617092638) (lf 8201201173) (lf 8201201173)) (node (lf 54894281) (lf 32804497468) (lf 54894281) (lf 54894281)) (node (lf 64868023) (lf 9023439901874218) (lf 64868023) (lf 64868023)))) (node (node (node (lf 83595) (lf 199939) (lf 83595) (lf 83595)) (node (lf 47536805) (lf 5569595485728784) (lf 47536805) (lf 47536805)) (node (lf 16021037) (lf 7471479764576302) (lf 16021037) (lf 16021037)) (node (lf 48671) (lf 6204150601765900) (lf 48671) (lf 48671))) (node (node (lf 71179) (lf 203069) (lf 71179) (lf 71179)) (node (lf 14645746219) (lf 8879262948946960) (lf 14645746219) (lf 14645746219)) (node (lf 11267803901884464) (lf 8881054487193652) (lf 11267803901884464) (lf 11267803901884464)) (node (lf 61198025) (lf 9018489146722324) (lf 61198025) (lf 61198025))) (node (node (lf 2285640201) (lf 215421) (lf 2285640201) (lf 2285640201)) (node (lf 32123997839) (lf 8878989144779800) (lf 32123997839) (lf 32123997839)) (node (lf 5984586550283113540) (lf 8954176305952852) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 28627505) (lf 14315683870756) (lf 28627505) (lf 28627505))) (node (node (lf 48050839) (lf 17339227109406) (lf 48050839) (lf 48050839)) (node (lf 32930883237) (lf 13769706602526) (lf 32930883237) (lf 32930883237)) (node (lf 15725791765) (lf 10188751906824) (lf 15725791765) (lf 15725791765)) (node (lf 32298555) (lf 8177091625394224) (lf 32298555) (lf 32298555)))) (node (node (node (lf 43324037) (lf 206095) (lf 43324037) (lf 43324037)) (node (lf 60640903) (lf 6414432739015696) (lf 60640903) (lf 60640903)) (node (lf 17062723131) (lf 8879266975478830) (lf 17062723131) (lf 17062723131)) (node (lf 117443) (lf 8597100238495756) (lf 117443) (lf 117443))) (node (node (lf 20193805) (lf 216397) (lf 20193805) (lf 20193805)) (node (lf 31855040165) (lf 8951006083193872) (lf 31855040165) (lf 31855040165)) (node (lf 28642218693) (lf 17481638411318) (lf 28642218693) (lf 28642218693)) (node (lf 61707947) (lf 8597101312237588) (lf 61707947) (lf 61707947))) (node (node (lf 4902734445166467080) (lf 13421542128656) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 17064465) (lf 14595412502552) (lf 17064465) (lf 17064465)) (node (lf 16245767640260) (lf 14522665423892) (lf 16245767640260) (lf 16245767640260)) (node (lf 65922739) (lf 11704606938150) (lf 65922739) (lf 65922739))) (node (node (lf 41760403) (lf 17341510121524) (lf 41760403) (lf 41760403)) (node (lf 48064151) (lf 8954169058195486) (lf 48064151) (lf 48064151)) (node (lf 61011) (lf 12112897269768) (lf 61011) (lf 61011)) (node (lf 6849983639570135100) (lf 13494536666172) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 43848327) (lf 197927) (lf 43848327) (lf 43848327)) (node (lf 119473) (lf 7259819748120592) (lf 119473) (lf 119473)) (node (lf 17062190623) (lf 8881053681887278) (lf 17062190623) (lf 17062190623)) (node (lf 27576869) (lf 8390117173024780) (lf 27576869) (lf 27576869))) (node (node (lf 14041896524420) (lf 212315) (lf 14041896524420) (lf 14041896524420)) (node (lf 8468586023) (lf 6133920906631192) (lf 8468586023) (lf 8468586023)) (node (lf 60661447) (lf 7473130642643002) (lf 60661447) (lf 60661447)) (node (lf 17349179197612) (lf 8598475701782548) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 75283) (lf 14044983498768) (lf 75283) (lf 75283)) (node (lf 15450532403) (lf 8878302755313694) (lf 15450532403) (lf 15450532403)) (node (lf 27836386959) (lf 16383600024618) (lf 27836386959) (lf 27836386959)) (node (lf 32943483573) (lf 8315766725174314) (lf 32943483573) (lf 32943483573))) (node (node (lf 5155429569463331854) (lf 17480968371258) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471737907) (lf 13768368090156) (lf 8471737907) (lf 8471737907)) (node (lf 111193) (lf 7331836686534664) (lf 111193) (lf 111193)) (node (lf 6886012573489609790) (lf 16386939738172) (lf 6886012573489609790) (lf 6886012573489609790))))) (node (node (node (node (lf 34315) (lf 33881665) (lf 9023998784497774) (lf 34315)) (node (lf 22051) (lf 14595952257100) (lf 22051) (lf 22051)) (node (lf 17205419664554) (lf 7262022529488940) (lf 17205419664554) (lf 17205419664554)) (node (lf 128715) (lf 6274107029604364) (lf 128715) (lf 128715))) (node (node (lf 52761223) (lf 214325) (lf 52761223) (lf 52761223)) (node (lf 8245123388097674) (lf 6767925729979408) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34275683999) (lf 8950048842350644) (lf 34275683999) (lf 34275683999)) (node (lf 64869095) (lf 16374323247118) (lf 64869095) (lf 64869095))) (node (node (lf 23529856651) (lf 205173) (lf 23529856651) (lf 23529856651)) (node (lf 23802498703) (lf 13768094410776) (lf 23802498703) (lf 23802498703)) (node (lf 54368971) (lf 14183645092940) (lf 54368971) (lf 54368971)) (node (lf 17486885526702) (lf 12116655366180) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 12389946041476) (lf 14594741413912) (lf 12389946041476) (lf 12389946041476)) (node (lf 15717393941) (lf 6767927609027614) (lf 15717393941) (lf 15717393941)) (node (lf 28105347729) (lf 5990982246471688) (lf 28105347729) (lf 28105347729)) (node (lf 25855734114408) (lf 13492657616944) (lf 25855734114408) (lf 25855734114408)))) (node (node (node (lf 6836920372497540) (lf 206083) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 85543) (lf 6414020422152208) (lf 85543) (lf 85543)) (node (lf 16794286645) (lf 6767929756511278) (lf 16794286645) (lf 16794286645)) (node (lf 131288) (lf 7330050516997132) (lf 131288) (lf 131288))) (node (node (lf 19682827) (lf 213313) (lf 19682827) (lf 19682827)) (node (lf 14642600485) (lf 7261194137665552) (lf 14642600485) (lf 14642600485)) (node (lf 67470001) (lf 7471893155181622) (lf 67470001) (lf 67470001)) (node (lf 29153899) (lf 8596414117465108) (lf 29153899) (lf 29153899))) (node (node (lf 6581132809) (lf 210303) (lf 6581132809) (lf 6581132809)) (node (lf 8385998717799566) (lf 7260782894543896) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 5984586549879670796) (lf 14311929716744) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 33870385) (lf 16789594470436) (lf 33870385) (lf 33870385))) (node (node (lf 48053911) (lf 14044990838828) (lf 48053911) (lf 48053911)) (node (lf 64318101) (lf 8879677144858654) (lf 64318101) (lf 64318101)) (node (lf 32939281045) (lf 6274106492733448) (lf 32939281045) (lf 32939281045)) (node (lf 66451131) (lf 8389847126954032) (lf 66451131) (lf 66451131)))) (node (node (node (lf 51714693) (lf 215325) (lf 51714693) (lf 51714693)) (node (lf 90791) (lf 7188488930737168) (lf 90791) (lf 90791)) (node (lf 8740691487) (lf 7261198164197422) (lf 8740691487) (lf 8740691487)) (node (lf 118467) (lf 13487825778700) (lf 118467) (lf 118467))) (node (node (lf 23257750155) (lf 216399) (lf 23257750155) (lf 23257750155)) (node (lf 31856089741) (lf 6062590089247768) (lf 31856089741) (lf 31856089741)) (node (lf 28642216581) (lf 8954172279420982) (lf 28642216581) (lf 28642216581)) (node (lf 32823853) (lf 9019451219403796) (lf 32823853) (lf 32823853))) (node (node (lf 23794622089) (lf 12526289710096) (lf 23794622089) (lf 23794622089)) (node (lf 23802501777) (lf 8880500973279256) (lf 23802501777) (lf 23802501777)) (node (lf 16245767637132) (lf 14523474927652) (lf 16245767637132) (lf 16245767637132)) (node (lf 30729781) (lf 16240104994854) (lf 30729781) (lf 30729781))) (node (node (lf 49100427) (lf 26894756918) (lf 49100427) (lf 49100427)) (node (lf 50687669) (lf 13767294344236) (lf 50687669) (lf 50687669)) (node (lf 6165082517612825622) (lf 8385993467518984) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34560407277) (lf 17617720998972) (lf 34560407277) (lf 34560407277)))) (node (node (node (lf 52240007) (lf 197931) (lf 52240007) (lf 52240007)) (node (lf 87595) (lf 6556269740055568) (lf 87595) (lf 87595)) (node (lf 25954186911) (lf 6767930561817652) (lf 25954186911) (lf 25954186911)) (node (lf 30722597) (lf 8384070127462414) (lf 30722597) (lf 30722597))) (node (node (lf 10615529999) (lf 197987) (lf 10615529999) (lf 10615529999)) (node (lf 8468059687) (lf 7189452077160472) (lf 8468059687) (lf 8468059687)) (node (lf 28104298181) (lf 8954172816291898) (lf 28104298181) (lf 28104298181)) (node (lf 17349177612460) (lf 8599300335509524) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 47000211) (lf 17339223439376) (lf 47000211) (lf 47000211)) (node (lf 32664021683) (lf 6556271619103774) (lf 32664021683) (lf 32664021683)) (node (lf 14321487285390) (lf 16246162642992) (lf 14321487285390) (lf 14321487285390)) (node (lf 16868812368052) (lf 15965762910250) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 21381065870) (lf 26894762048) (lf 21381065870) (lf 21381065870)) (node (lf 16524801579) (lf 13768904963116) (lf 16524801579) (lf 16524801579)) (node (lf 111317) (lf 8599298724896776) (lf 111317) (lf 111317)) (node (lf 34560931519) (lf 17624968783932) (lf 34560931519) (lf 34560931519))))) (node (node (node (node (lf 75397) (lf 33880641) (lf 75397) (lf 75397)) (node (lf 87715) (lf 14596229081166) (lf 87715) (lf 87715)) (node (lf 8809174868251802) (lf 8880641096588332) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 24422989) (lf 7329638200133644) (lf 24422989) (lf 24422989))) (node (node (lf 40178309) (lf 213303) (lf 40178309) (lf 40178309)) (node (lf 6588487205) (lf 7471613176998928) (lf 6588487205) (lf 6588487205)) (node (lf 8950050334534814) (lf 17344198932532) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 62770887) (lf 9023436143777806) (lf 62770887) (lf 62770887))) (node (node (lf 27824823943) (lf 214393) (lf 27824823943) (lf 27824823943)) (node (lf 32124526223) (lf 8878851705825304) (lf 32124526223) (lf 32124526223)) (node (lf 8247326714725514) (lf 17345009481806) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29153841) (lf 8597103459721252) (lf 29153841) (lf 29153841))) (node (node (lf 14592728181380) (lf 12391424747550) (lf 14592728181380) (lf 14592728181380)) (node (lf 15717386773) (lf 8878989950086174) (lf 15717386773) (lf 15717386773)) (node (lf 43603) (lf 6905775927597064) (lf 43603) (lf 43603)) (node (lf 25855733583960) (lf 16378886649904) (lf 25855733583960) (lf 25855733583960)))) (node (node (node (lf 18092549) (lf 200969) (lf 18092549) (lf 18092549)) (node (lf 10351222040579618) (lf 7188076613873680) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 16793233965) (lf 7471617203530798) (lf 16793233965) (lf 16793233965)) (node (lf 54887) (lf 9018900389843980) (lf 54887) (lf 54887))) (node (node (lf 53287563) (lf 222127) (lf 53287563) (lf 53287563)) (node (lf 8199096845) (lf 14183093541904) (lf 8199096845) (lf 8199096845)) (node (lf 38467) (lf 7190830493237302) (lf 38467) (lf 38467)) (node (lf 62773995) (lf 8385582761268244) (lf 62773995) (lf 62773995))) (node (node (lf 4463113) (lf 217471) (lf 4463113) (lf 4463113)) (node (lf 90673) (lf 13769705029656) (lf 90673) (lf 90673)) (node (lf 28105348749) (lf 14522663326732) (lf 28105348749) (lf 28105348749)) (node (lf 12956659814027312) (lf 8317827504185380) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 40185493) (lf 12805219316782) (lf 40185493) (lf 40185493)) (node (lf 8470160935) (lf 14595414075422) (lf 8470160935) (lf 8470160935)) (node (lf 8599858840176788) (lf 8314800089090056) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65922747) (lf 14317562918962) (lf 65922747) (lf 65922747)))) (node (node (node (lf 6907426824589445) (lf 217375) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 61165193) (lf 8947707548285968) (lf 61165193) (lf 61165193)) (node (lf 8471211551) (lf 17344197359662) (lf 8471211551) (lf 8471211551)) (node (lf 120483) (lf 16374054811660) (lf 120483) (lf 120483))) (node (node (lf 27552717445) (lf 214357) (lf 27552717445) (lf 27552717445)) (node (lf 8315629705185420) (lf 6555171302161432) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 8036632260609156) (lf 7472306008916026) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 34019333837) (lf 15962810120212) (lf 34019333837) (lf 34019333837))) (node (node (lf 28089588361) (lf 13213483681296) (lf 28089588361) (lf 28089588361)) (node (lf 50684589) (lf 8951419473799192) (lf 50684589) (lf 50684589)) (node (lf 6020121941324106766) (lf 14522670142502) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 30714421) (lf 8317827772620838) (lf 30714421) (lf 30714421))) (node (node (lf 16004621) (lf 17480967322678) (lf 16004621) (lf 16004621)) (node (lf 50687641) (lf 8878442073316396) (lf 50687641) (lf 50687641)) (node (lf 111255) (lf 8597237140579336) (lf 111255) (lf 111255)) (node (lf 34426189044) (lf 17618526308412) (lf 34426189044) (lf 34426189044)))) (node (node (node (lf 70153) (lf 208171) (lf 70153) (lf 70153)) (node (lf 5372024291182269986) (lf 8878438315219984) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34276212407) (lf 8878992902876212) (lf 34276212407) (lf 34276212407)) (node (lf 61196997) (lf 11426507803662) (lf 61196997) (lf 61196997))) (node (node (lf 4866635141830415366) (lf 207203) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 14914706987) (lf 8948670694709272) (lf 14914706987) (lf 14914706987)) (node (lf 28104297097) (lf 17344202078272) (lf 28104297097) (lf 28104297097)) (node (lf 29138479) (lf 9023986704902164) (lf 29138479) (lf 29138479))) (node (node (lf 76309) (lf 17474107508240) (lf 76309) (lf 76309)) (node (lf 32664020627) (lf 7471065300229150) (lf 32664020627) (lf 32664020627)) (node (lf 107089) (lf 23915690034) (lf 107089) (lf 107089)) (node (lf 61043) (lf 17615036643370) (lf 61043) (lf 61043))) (node (node (lf 13078081645710) (lf 14594341644352) (lf 13078081645710) (lf 13078081645710)) (node (lf 5660817894048293914) (lf 8949635451745324) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 111257) (lf 6202226456402956) (lf 111257) (lf 111257)) (node (lf 34291441343) (lf 8390123883911230) (lf 34291441343) (lf 34291441343))))) (node (node (node (node (lf 75399) (lf 67501761) (lf 75399) (lf 75399)) (node (lf 10280715588487714) (lf 17345794844739) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 16794286651) (lf 6767792317556782) (lf 16794286651) (lf 16794286651)) (node (lf 47693) (lf 8596275604768780) (lf 47693) (lf 47693))) (node (node (lf 27017945737) (lf 215355) (lf 27017945737) (lf 27017945737)) (node (lf 8199099941) (lf 13768897623056) (lf 8199099941) (lf 8199099941)) (node (lf 17071677) (lf 8950873476077620) (lf 17071677) (lf 17071677)) (node (lf 8671741968485542) (lf 11289874155540) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7259957204161670) (lf 201607) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32128196267) (lf 13768362847256) (lf 32128196267) (lf 32128196267)) (node (lf 14649955853) (lf 8951426453121100) (lf 14649955853) (lf 14649955853)) (node (lf 33873457) (lf 8597240898675748) (lf 33873457) (lf 33873457))) (node (node (lf 14429703) (lf 26894744606) (lf 14429703) (lf 14429703)) (node (lf 47539877) (lf 7190414955148318) (lf 47539877) (lf 47539877)) (node (lf 124627) (lf 8383519566338056) (lf 124627) (lf 124627)) (node (lf 33355379) (lf 8175854674803760) (lf 33355379) (lf 33355379)))) (node (node (node (lf 18098693) (lf 198925) (lf 18098693) (lf 18098693)) (node (lf 48062119) (lf 8947295231422480) (lf 48062119) (lf 48062119)) (node (lf 97855) (lf 13768905487406) (lf 97855) (lf 97855)) (node (lf 6381115388755739682) (lf 7330462833860620) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 44906123) (lf 206149) (lf 44906123) (lf 44906123)) (node (lf 5408123594653059084) (lf 7473125005498384) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 100933) (lf 8950049110786102) (lf 100933) (lf 100933)) (node (lf 65920747) (lf 6697145205284884) (lf 65920747) (lf 65920747))) (node (node (lf 12853769) (lf 10464705392656) (lf 12853769) (lf 12853769)) (node (lf 17064495) (lf 8879676339552280) (lf 17064495) (lf 17064495)) (node (lf 31864494789) (lf 16374054823436) (lf 31864494789) (lf 31864494789)) (node (lf 64875251) (lf 8390120394250276) (lf 64875251) (lf 64875251))) (node (node (lf 79387) (lf 17478143769646) (lf 79387) (lf 79387)) (node (lf 10915271640894486) (lf 8880501778585630) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 45639) (lf 11700580406280) (lf 45639) (lf 45639)) (node (lf 17346914877) (lf 16791473518642) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 10231303) (lf 202021) (lf 10231303) (lf 10231303)) (node (lf 84617) (lf 6556132301101072) (lf 84617) (lf 84617)) (node (lf 17062196767) (lf 8950872670771246) (lf 17062196767) (lf 17062196767)) (node (lf 8530729332999330) (lf 8386956077071372) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 14038137640068) (lf 210263) (lf 14038137640068) (lf 14038137640068)) (node (lf 89647) (lf 7258858749180952) (lf 89647) (lf 89647)) (node (lf 20745735) (lf 14183104551994) (lf 20745735) (lf 20745735)) (node (lf 34019330733) (lf 17612083853332) (lf 34019330733) (lf 34019330733))) (node (node (lf 14313150027912) (lf 26886348816) (lf 14313150027912) (lf 14313150027912)) (node (lf 13217941772432) (lf 13767022237726) (lf 13217941772432) (lf 13217941772432)) (node (lf 28105873039) (lf 14526160865322) (lf 28105873039) (lf 28105873039)) (node (lf 34021435061) (lf 8315629286219818) (lf 34021435061) (lf 34021435061))) (node (node (lf 16001549) (lf 26894758970) (lf 16001549) (lf 16001549)) (node (lf 92825) (lf 7190004517333036) (lf 92825) (lf 92825)) (node (lf 126663) (lf 16373517940744) (lf 126663) (lf 126663)) (node (lf 130687) (lf 16795500060732) (lf 130687) (lf 130687)))) (node (node (node (lf 18145165446148) (lf 201009) (lf 18145165446148) (lf 18145165446148)) (node (lf 25144679083) (lf 6767788291024912) (lf 25144679083) (lf 25144679083)) (node (lf 25684700847) (lf 7471892886746164) (lf 25684700847) (lf 25684700847)) (node (lf 64342725) (lf 12113702576142) (lf 64342725) (lf 64342725))) (node (node (lf 23526186635) (lf 209261) (lf 23526186635) (lf 23526186635)) (node (lf 14910508559) (lf 6767377047903256) (lf 14910508559) (lf 14910508559)) (node (lf 8177645701663940) (lf 8880506341988416) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 34288291535) (lf 6274522567693348) (lf 34288291535) (lf 34288291535))) (node (node (lf 22309397) (lf 13425302336536) (lf 22309397) (lf 22309397)) (node (lf 8527424074368146) (lf 6767790170073118) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 21273105) (lf 31730751548) (lf 21273105) (lf 21273105)) (node (lf 66973427) (lf 8317828309491754) (lf 66973427) (lf 66973427))) (node (node (lf 8139281) (lf 17480559688768) (lf 8139281) (lf 8139281)) (node (lf 25684698795) (lf 7472304129867820) (lf 25684698795) (lf 25684698795)) (node (lf 47643) (lf 8383657542163468) (lf 47643) (lf 47643)) (node (lf 17626477223102) (lf 8319482677219408) (lf 17626477223102) (lf 17626477223102)))))) (node (node (node (node (node (lf 9735) (lf 33881725) (lf 8601373730987116) (lf 9735)) (node (lf 19799807111184) (lf 33875396220) (lf 19799807111184) (lf 19799807111184)) (node (lf 25145726619) (lf 14595417745452) (lf 25145726619) (lf 25145726619)) (node (lf 108235) (lf 9017388561344524) (lf 108235) (lf 108235))) (node (node (lf 27015844487) (lf 205107) (lf 27015844487) (lf 27015844487)) (node (lf 25144678027) (lf 8878850632083472) (lf 25144678027) (lf 25144678027)) (node (lf 34275686047) (lf 7261198969503796) (lf 34275686047) (lf 34275686047)) (node (lf 27577895) (lf 14312731080718) (lf 27577895) (lf 27577895))) (node (node (lf 23529857679) (lf 218023) (lf 23529857679) (lf 23529857679)) (node (lf 23802500751) (lf 6415945641256984) (lf 23802500751) (lf 23802500751)) (node (lf 8177645701662856) (lf 8881056097806400) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 17486886587566) (lf 8315216164049956) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 28628560517) (lf 14044985595928) (lf 28628560517) (lf 28628560517)) (node (lf 15719492147) (lf 8878852511131678) (lf 15719492147) (lf 15719492147)) (node (lf 28105872017) (lf 34393335356) (lf 28105872017) (lf 28105872017)) (node (lf 17487962426550) (lf 9023577340828714) (lf 17487962426550) (lf 17487962426550)))) (node (node (node (lf 99979) (lf 201607) (lf 99979) (lf 99979)) (node (lf 45435525) (lf 6062176698642448) (lf 45435525) (lf 45435525)) (node (lf 16793237037) (lf 8878854658615342) (lf 16793237037) (lf 16793237037)) (node (lf 67482321) (lf 6274519346467852) (lf 67482321) (lf 67482321))) (node (node (lf 3938827) (lf 197951) (lf 3938827) (lf 3938827)) (node (lf 14641550861) (lf 8949631693648912) (lf 14641550861) (lf 14641550861)) (node (lf 50691761) (lf 8951423231895604) (lf 50691761) (lf 50691761)) (node (lf 61197001) (lf 11427313110036) (lf 61197001) (lf 61197001))) (node (node (lf 4464141) (lf 217469) (lf 4464141) (lf 4464141)) (node (lf 32128196239) (lf 8949357889481752) (lf 32128196239) (lf 32128196239)) (node (lf 5984022775292528652) (lf 14522662278152) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 33872433) (lf 15964957603876) (lf 33872433) (lf 33872433))) (node (node (lf 41758355) (lf 17343522076702) (lf 41758355) (lf 41758355)) (node (lf 32930883221) (lf 7190827272011806) (lf 32930883221) (lf 32930883221)) (node (lf 6128983214411523140) (lf 7328538151626760) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66976507) (lf 8317829114798128) (lf 66976507) (lf 66976507)))) (node (node (node (lf 51712645) (lf 218385) (lf 51712645) (lf 51712645)) (node (lf 8104935922943110) (lf 6555170228419600) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740695599) (lf 8949635720180782) (lf 8740695599) (lf 8740695599)) (node (lf 117411) (lf 9019312706707468) (lf 117411) (lf 117411))) (node (node (lf 10346570253) (lf 218445) (lf 10346570253) (lf 10346570253)) (node (lf 31855040141) (lf 8881049655355408) (lf 31855040141) (lf 31855040141)) (node (lf 30791799493) (lf 7473130105772086) (lf 30791799493) (lf 30791799493)) (node (lf 8812479994762410) (lf 12251946837012) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 19499129481) (lf 11839094937616) (lf 19499129481) (lf 19499129481)) (node (lf 10700453750265872) (lf 17344191592472) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 14321218848908) (lf 14523739169812) (lf 14321218848908) (lf 14321218848908)) (node (lf 8813030826419378) (lf 12116923801638) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 41760395) (lf 17478949076020) (lf 41760395) (lf 41760395)) (node (lf 64843443) (lf 6345167264046124) (lf 64843443) (lf 64843443)) (node (lf 60999) (lf 6697143594672136) (lf 60999) (lf 60999)) (node (lf 6849983639568037948) (lf 16243326221372) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 52236935) (lf 200999) (lf 52236935) (lf 52236935)) (node (lf 61170313) (lf 8878300876265488) (lf 61170313) (lf 61170313)) (node (lf 5733016363415923758) (lf 8951422426589230) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 28625477) (lf 8601223407130636) (lf 28625477) (lf 28625477))) (node (node (lf 73231) (lf 218459) (lf 73231) (lf 73231)) (node (lf 6589009423) (lf 6415395885439000) (lf 6589009423) (lf 6589009423)) (node (lf 54365831) (lf 8950874281383994) (lf 54365831) (lf 54365831)) (node (lf 16317982808236) (lf 9020688169994260) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 13380115) (lf 14175560042000) (lf 13380115) (lf 13380115)) (node (lf 5516420955041973266) (lf 8948671500015646) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 32132404879) (lf 16795916888106) (lf 32132404879) (lf 32132404879)) (node (lf 17350255036628) (lf 13079533877290) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 21381328527) (lf 26893910051) (lf 21381328527) (lf 21381328527)) (node (lf 8471737899) (lf 7190141956287532) (lf 8471737899) (lf 8471737899)) (node (lf 45653) (lf 8177086256685064) (lf 45653) (lf 45653)) (node (lf 6885977045520137278) (lf 16799258171452) (lf 6885977045520137278) (lf 6885977045520137278))))) (node (node (node (node (lf 4650039322884967428) (lf 33881665) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 26147) (lf 14595960645708) (lf 26147) (lf 26147)) (node (lf 17205419664538) (lf 7473128763594796) (lf 17205419664538) (lf 17205419664538)) (node (lf 104091) (lf 11288800413708) (lf 104091) (lf 104091))) (node (node (lf 20573393541) (lf 219445) (lf 20573393541) (lf 20573393541)) (node (lf 8245948021818506) (lf 13768360750096) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 34275679903) (lf 14045664024628) (lf 34275679903) (lf 34275679903)) (node (lf 61198023) (lf 16786641680398) (lf 61198023) (lf 61198023))) (node (node (lf 27824823947) (lf 203659) (lf 27824823947) (lf 27824823947)) (node (lf 32124526247) (lf 7190001832978456) (lf 32124526247) (lf 32124526247)) (node (lf 61709003) (lf 14595961956428) (lf 61709003) (lf 61709003)) (node (lf 29153897) (lf 6697147352768548) (lf 29153897) (lf 29153897))) (node (node (lf 14588969297028) (lf 17343520503832) (lf 14588969297028) (lf 14588969297028)) (node (lf 8201194005) (lf 13768364420126) (lf 8201194005) (lf 8201194005)) (node (lf 54893201) (lf 6202088480577544) (lf 54893201) (lf 54893201)) (node (lf 25855734114392) (lf 14317294483504) (lf 25855734114392) (lf 25855734114392)))) (node (node (node (lf 68101) (lf 209815) (lf 68101) (lf 68101)) (node (lf 7394315783) (lf 6554757911556112) (lf 7394315783) (lf 7394315783)) (node (lf 17070637) (lf 13768368614446) (lf 17070637) (lf 17070637)) (node (lf 131280) (lf 8174475453420556) (lf 131280) (lf 131280))) (node (node (lf 37558923) (lf 215361) (lf 37558923) (lf 37558923)) (node (lf 8200149517) (lf 7472300371771408) (lf 8200149517) (lf 8200149517)) (node (lf 34410429616) (lf 8879268049220662) (lf 34410429616) (lf 34410429616)) (node (lf 28628523) (lf 9018626585676820) (lf 28628523) (lf 28628523))) (node (node (lf 10876100105) (lf 211867) (lf 10876100105) (lf 10876100105)) (node (lf 8386960926004366) (lf 7471889128649752) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 5984586550283110412) (lf 14518905216012) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 27566641) (lf 17614231336996) (lf 27566641) (lf 27566641))) (node (node (lf 48049799) (lf 12392902453294) (lf 48049799) (lf 48049799)) (node (lf 32930876053) (lf 8950045889560606) (lf 32930876053) (lf 32930876053)) (node (lf 16796599297220) (lf 11288263542792) (lf 16796599297220) (lf 16796599297220)) (node (lf 66975475) (lf 8390122004863024) (lf 66975475) (lf 66975475)))) (node (node (node (lf 43330181) (lf 217373) (lf 43330181) (lf 43330181)) (node (lf 61170343) (lf 7258857675439120) (lf 61170343) (lf 61170343)) (node (lf 17062723119) (lf 7472304398303278) (lf 17062723119) (lf 17062723119)) (node (lf 118435) (lf 14312462645260) (lf 118435) (lf 118435))) (node (node (lf 27552717451) (lf 218447) (lf 27552717451) (lf 27552717451)) (node (lf 31855037069) (lf 6132958833949720) (lf 31855037069) (lf 31855037069)) (node (lf 8036632798268098) (lf 13769713942586) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 28613165) (lf 13076581087252) (lf 28613165) (lf 28613165))) (node (node (lf 28089589385) (lf 13424763366416) (lf 28089589385) (lf 28089589385)) (node (lf 50684591) (lf 8950869717981208) (lf 50684591) (lf 50684591)) (node (lf 106063) (lf 14523743364132) (lf 106063) (lf 106063)) (node (lf 32827989) (lf 16377544472614) (lf 32827989) (lf 32827989))) (node (node (lf 12803069781130) (lf 14182432414774) (lf 12803069781130) (lf 12803069781130)) (node (lf 93877) (lf 7189592200469548) (lf 93877) (lf 93877)) (node (lf 111315) (lf 8597099701624840) (lf 111315) (lf 111315)) (node (lf 34023009005) (lf 15969252575292) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 43855495) (lf 199979) (lf 43855495) (lf 43855495)) (node (lf 7931189803) (lf 6767375974161424) (lf 7931189803) (lf 7931189803)) (node (lf 34276212411) (lf 13768370187316) (lf 34276212411) (lf 34276212411)) (node (lf 26511909) (lf 5992632319232014) (lf 26511909) (lf 26511909))) (node (node (lf 10611334663) (lf 200035) (lf 10611334663) (lf 10611334663)) (node (lf 6319525391) (lf 7259820821862424) (lf 6319525391) (lf 6319525391)) (node (lf 31325523653) (lf 14045667170368) (lf 31325523653) (lf 31325523653)) (node (lf 122479) (lf 9023162071175188) (lf 122479) (lf 122479))) (node (node (lf 47001235) (lf 17336668030480) (lf 47001235) (lf 47001235)) (node (lf 25146779283) (lf 6767377853209630) (lf 25146779283) (lf 25146779283)) (node (lf 16383207117966) (lf 16383601597488) (lf 16383207117966) (lf 16383207117966)) (node (lf 8883330578753716) (lf 16240641865770) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 25543128214) (lf 14044996081728) (lf 25543128214) (lf 25543128214)) (node (lf 8471209515) (lf 7190416834196524) (lf 8471209515) (lf 8471209515)) (node (lf 56994505) (lf 9021511193108488) (lf 56994505) (lf 56994505)) (node (lf 34560929519) (lf 8317830993846334) (lf 34560929519) (lf 34560929519))))) (node (node (node (node (lf 83589) (lf 66113) (lf 83589) (lf 83589)) (node (lf 91811) (lf 17345008171086) (lf 91811) (lf 91811)) (node (lf 8740173365) (lf 8881053413451820) (lf 8740173365) (lf 8740173365)) (node (lf 32815701) (lf 8174063136557068) (lf 32815701) (lf 32815701))) (node (node (lf 27017941637) (lf 214327) (lf 27017941637) (lf 27017941637)) (node (lf 8200149547) (lf 8878988071037968) (lf 8200149547) (lf 8200149547)) (node (lf 8950050333482142) (lf 17481637887028) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 62770855) (lf 5992633124538388) (lf 62770855) (lf 62770855))) (node (node (lf 27829026447) (lf 215971) (lf 27829026447) (lf 27829026447)) (node (lf 23533014671) (lf 8949220450527256) (lf 23533014671) (lf 23533014671)) (node (lf 105037) (lf 17483253742676) (lf 105037) (lf 105037)) (node (lf 33873513) (lf 9019315927932964) (lf 33873513) (lf 33873513))) (node (node (lf 14430743) (lf 13425303909406) (lf 14430743) (lf 14430743)) (node (lf 10840916898629652) (lf 8949358694788126) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 42563) (lf 7327988395808776) (lf 42563) (lf 42563)) (node (lf 128635) (lf 16791205083184) (lf 128635) (lf 128635)))) (node (node (node (lf 5511685) (lf 201993) (lf 5511685) (lf 5511685)) (node (lf 10351220965000198) (lf 7258445358575632) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 32799285) (lf 8878992097569838) (lf 32799285) (lf 32799285)) (node (lf 58983) (lf 6274931663331340) (lf 58983) (lf 58983))) (node (node (lf 40705675) (lf 198981) (lf 40705675) (lf 40705675)) (node (lf 14645746213) (lf 14595410405392) (lf 14645746213) (lf 14645746213)) (node (lf 101059) (lf 7261199237939254) (lf 101059) (lf 101059)) (node (lf 65919723) (lf 8596688995374100) (lf 65919723) (lf 65919723))) (node (node (lf 10876099081) (lf 219519) (lf 10876099081) (lf 10876099081)) (node (lf 6589012497) (lf 7190826466705432) (lf 6589012497) (lf 6589012497)) (node (lf 31863445189) (lf 14523468636172) (lf 31863445189) (lf 31863445189)) (node (lf 12956659814015024) (lf 8388196248887332) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 40184457) (lf 13426113413166) (lf 40184457) (lf 40184457)) (node (lf 10911423350197270) (lf 17344193165342) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 16796195850388) (lf 8596275067897864) (lf 16796195850388) (lf 16796195850388)) (node (lf 65918651) (lf 15966836652082) (lf 65918651) (lf 65918651)))) (node (node (node (lf 69127) (lf 203041) (lf 69127) (lf 69127)) (node (lf 90789) (lf 6133919832889360) (lf 90789) (lf 90789)) (node (lf 17062196791) (lf 17481636314158) (lf 17062196791) (lf 17062196791)) (node (lf 124611) (lf 16786373244940) (lf 124611) (lf 124611))) (node (node (lf 27560059533) (lf 217429) (lf 27560059533) (lf 27560059533)) (node (lf 16241464267916) (lf 6766277536267288) (lf 16241464267916) (lf 16241464267916)) (node (lf 8036632797480068) (lf 8879680902955066) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 34019333805) (lf 16237689075732) (lf 34019333805) (lf 34019333805))) (node (node (lf 28097979021) (lf 13216054804496) (lf 28097979021) (lf 28097979021)) (node (lf 46488209) (lf 8954168252889112) (lf 46488209) (lf 46488209)) (node (lf 6020685853485732878) (lf 14523476500522) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16807930421) (lf 12117460672554) (lf 16807930421) (lf 16807930421))) (node (node (lf 10765) (lf 13219146793018) (lf 10765) (lf 10765)) (node (lf 93849) (lf 8948810818018348) (lf 93849) (lf 93849)) (node (lf 108231) (lf 14311925774344) (lf 108231) (lf 108231)) (node (lf 34426189036) (lf 15970863194172) (lf 34426189036) (lf 34426189036)))) (node (node (node (lf 9290325648739332) (lf 216365) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 5372023466279846922) (lf 8948807059921936) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25954180767) (lf 8949361647578164) (lf 25954180767) (lf 25954180767)) (node (lf 64346853) (lf 6204150870201358) (lf 64346853) (lf 64346853))) (node (node (lf 4866635143709728262) (lf 209251) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 14910510607) (lf 6345164579691544) (lf 14910510607) (lf 14910510607)) (node (lf 31329718981) (lf 17481641032768) (lf 31329718981) (lf 31329718981)) (node (lf 17074789935) (lf 11429460593700) (lf 17074789935) (lf 17074789935))) (node (node (lf 13906453) (lf 17480957361168) (lf 13906453) (lf 13906453)) (node (lf 6556824359486610) (lf 8878440194268190) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 21274189) (lf 25523158076) (lf 21274189) (lf 21274189)) (node (lf 65143) (lf 8316591358901290) (lf 65143) (lf 65143))) (node (node (lf 15897) (lf 14594751899712) (lf 15897) (lf 15897)) (node (lf 5660817894048289818) (lf 13769710272556) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56988313) (lf 9776971914252) (lf 56988313) (lf 56988313)) (node (lf 34290392767) (lf 9023580025183294) (lf 34290392767) (lf 34290392767))))) (node (node (node (node (lf 83591) (lf 67500737) (lf 83591) (lf 83591)) (node (lf 10280714512909316) (lf 17345813477460) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8202775085) (lf 13768100177966) (lf 8202775085) (lf 8202775085)) (node (lf 64093) (lf 9018488072980492) (lf 64093) (lf 64093))) (node (node (lf 52765321) (lf 219451) (lf 52765321) (lf 52765321)) (node (lf 6051088909) (lf 7190413076100112) (lf 6051088909) (lf 6051088909)) (node (lf 17071665) (lf 7473267276291124) (lf 17071665) (lf 17071665)) (node (lf 119401) (lf 7329639273875476) (lf 119401) (lf 119401))) (node (node (lf 7259959083474570) (lf 211325) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32123999887) (lf 7190139271932952) (lf 32123999887) (lf 32123999887)) (node (lf 14651005509) (lf 8881057976854606) (lf 14651005509) (lf 14651005509)) (node (lf 29139505) (lf 9019453366887460) (lf 29139505) (lf 29139505))) (node (node (lf 40185491) (lf 14044987168798) (lf 40185491) (lf 40185491)) (node (lf 47539861) (lf 7471889933956126) (lf 47539861) (lf 47539861)) (node (lf 108179) (lf 6202225919532040) (lf 108179) (lf 108179)) (node (lf 33355371) (lf 8316592164207664) (lf 33355371) (lf 33355371)))) (node (node (node (lf 18106885) (lf 197903) (lf 18106885) (lf 18106885)) (node (lf 45960839) (lf 6062589015505936) (lf 45960839) (lf 45960839)) (node (lf 8740697655) (lf 7190417102631982) (lf 8740697655) (lf 8740697655)) (node (lf 118501) (lf 8174887770284044) (lf 118501) (lf 118501))) (node (node (lf 53302923) (lf 209221) (lf 53302923) (lf 53302923)) (node (lf 23801976461) (lf 8880499899537424) (lf 23801976461) (lf 23801976461)) (node (lf 11406618723124228) (lf 14045664548918) (lf 11406618723124228) (lf 11406618723124228)) (node (lf 62772939) (lf 7330463907602452) (lf 62772939) (lf 62772939))) (node (node (lf 21242377) (lf 13420736819216) (lf 21242377) (lf 21242377)) (node (lf 12869137) (lf 8950045084254232) (lf 12869137) (lf 12869137)) (node (lf 28105345677) (lf 14519711049742) (lf 28105345677) (lf 28105345677)) (node (lf 65923827) (lf 8601226628356132) (lf 65923827) (lf 65923827))) (node (node (lf 15899) (lf 12806024623156) (lf 15899) (lf 15899)) (node (lf 10915272581729302) (lf 7473264323501086) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 61017) (lf 7330049980126216) (lf 61017) (lf 61017)) (node (lf 16807942717) (lf 17616110385202) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 10235399) (lf 204069) (lf 10235399) (lf 10235399)) (node (lf 119461) (lf 6767238535206928) (lf 119461) (lf 119461)) (node (lf 8470158879) (lf 7473266470984750) (lf 8470158879) (lf 8470158879)) (node (lf 28627557) (lf 8317824282959884) (lf 28627557) (lf 28627557))) (node (node (lf 7189451020506244) (lf 213335) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 6589011495) (lf 7469964983286808) (lf 6589011495) (lf 6589011495)) (node (lf 54366919) (lf 14595421415482) (lf 54366919) (lf 54366919)) (node (lf 31869737645) (lf 8386957150813204) (lf 31869737645) (lf 31869737645))) (node (node (lf 7330463521249416) (lf 26881328656) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 91699) (lf 7189452882466846) (lf 91699) (lf 91699)) (node (lf 32132931271) (lf 14527771484202) (lf 32132931271) (lf 32132931271)) (node (lf 34021427925) (lf 8597104265027626) (lf 34021427925) (lf 34021427925))) (node (node (lf 9998691924977676) (lf 14594750326842) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 98969) (lf 8878854390179884) (lf 98969) (lf 98969)) (node (lf 102039) (lf 16785836374024) (lf 102039) (lf 102039)) (node (lf 6886012574028586078) (lf 16248963387452) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 18145167282694) (lf 203057) (lf 18145167282694) (lf 18145167282694)) (node (lf 23533541003) (lf 13768092313616) (lf 23533541003) (lf 23533541003)) (node (lf 25684700831) (lf 8879267780785204) (lf 25684700831) (lf 25684700831)) (node (lf 64342693) (lf 8315625528123406) (lf 64342693) (lf 64342693))) (node (node (lf 27821153931) (lf 205711) (lf 27821153931) (lf 27821153931)) (node (lf 14914706959) (lf 13767289101336) (lf 14914706959) (lf 14914706959)) (node (lf 7614145052117128) (lf 8950875086690368) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 34288291503) (lf 11704338502692) (lf 34288291503) (lf 34288291503))) (node (node (lf 24333593235) (lf 13216056901656) (lf 24333593235) (lf 24333593235)) (node (lf 8527424342803602) (lf 13768095983646) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 28105874121) (lf 31703744060) (lf 28105874121) (lf 28105874121)) (node (lf 64874167) (lf 8319477576945706) (lf 64874167) (lf 64874167))) (node (node (lf 17055257) (lf 17480969944128) (lf 17055257) (lf 17055257)) (node (lf 25684698779) (lf 8879679023906860) (lf 25684698779) (lf 25684698779)) (node (lf 63051) (lf 6202638773266444) (lf 63051) (lf 63051)) (node (lf 17626476174526) (lf 8389851421921360) (lf 17626476174526) (lf 17626476174526)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41390ce48584ae6e4842200485ce1749b466f58172360a11d1b1c9321f040131259b7212f9bce343910641390ce485910206584ae6e480126f687561b1978d004c4966dc910641390ce10584be6f38d0e11b80ba6d181720049216443905647984ae6e484223308e7631e8d56847c6c6146521710585ba11a846e1da80ba6f086366d1510312b9b9285c852612b9b921089bae1579b2e025845644087566f651031499bae12b9b921589bd214b9b7e35d84221579b2e0258456059851e1f1a17e6f28196335849612f873a1d49b722809ba66d384168478e760b386ce440904648588723ac617f0258a86071617b3618c2585dcb422d29bca85bc96e26bca8626b61532588cd62d2898529bca6e30961433f9892584ccc1a2a446471919bc1809c0da2f1535725b89ad47ec0e22f14cbf3f98e0d1b2c5ba12b9b9210885d21739bd66d18172386419747e8cbe06587c61c084221b28cfe115802a027a10a6d3a1766e946cb12f9bce47e8cbe06584226f686ca6e99bae4d587266dfa0266d346cb12f9bce33084966dc8d0e47e8cbe065870212b84221b286c21c69b4e027845633d8d026f49bca258a0266dfa0ba357846a837cc7a433923a47760271c0a0260278cbe06587c6108851e059a16e29160db108a0d947eccbe06584228539b7e47e9ba66eb93571f187021f39bc21e086f21bb8e820b69bda1c99b4d47ee14e6df8cbe06591ef1f49bad417d05e47e507b48d90c932fc4161259b71065c4ae6e484be6f3935606586c7162a0dd065d35685084be6f384966dc8d0e854a1326e99b7e84da12e1b190de41390ce11b80120659bd232f91ed065c4966dc84be6f38d0e85493566dfa12e437904e433846e0028002436904685084ae6e4859e6eb9b2e41ea17a09c819585ed0f6215818a1a3535784c9ba64d5809e6d3a1771c29bad4d5c4be6f3870212b9b92108a0e1434d0524344a4710884563409bca33d9bd212b9b926cb8a9a291935547be16a35790eb43a8c7a41791ed850c5261c084ae6e48422850845685cccf66f485626eb616f14984ae6e4842200981661159b2e33d85666f4615312ba152125a0b9854c5ba12b9b92108849612f9b7217485ce6f59b463608172146858a6f3a0de6e4614b25c80da2b48d2a27561331c0842284c9b4e027a1521158c8670982da1c0a14985acd5e13a61671e09bc1854e1326d382da027870212b9b92108a14e6dfa15212584be84d9b7282e9bce1d9a12e3439c2643790e23258ca232b8e723a08f6a41390526f690ce4788cc211b824200480ae6d18c7a0168d620e69bd6208864e858ce5a3838fe66f7615f371a15b35ba15735c8c2584bc52612ba12e6e46153853a1326d382da1c084221bb876684ddb7e14984ae84d9b91853c58a6f484ae8539b91852c7ae0c6613312b9b9284c9b7e852858a6f4a14f12f8e4a6f3614b8538cfe852614f1088702115809684f61470ee9bad850c0966cb84ae6e4855e6eb613384c87668508702851a14b6f687266eb61471088cfe3a0845600a86f5850c4ae6e484be6f3a0de167a13f6eba13b0ee9b2d84cc4da12b9b9284c852684dc49612f9b7282e9bce343846a433904e437a12f84b84ea6cb8d5e1679bd184cc70213684ae6e4842212584be6dca0ba6f38d0e11a90ce41390de84b9b2e025845633d9bd2357853613a612f0548532139612b433a12748e90dd83ac5da6df85ba17d85f283a612325b80a634089a5847cb422d29bca846c96e0298d0226a611748d90d9844cd76373610f433923a44151774879175842ce821be610702581b5840d1f683fd21e42e60fb334807611160f7362817e14753574d5a0e3838845583cce366f560ef17385d283adb466f58172839cd8214660e333da0df3929bd1836c6ee1bc802a3218455376cbda3154dd33748c82376424310680ba177846d08fc23e00d8241835ce821d28ed9834db666eb871e6d360cf02d8d0e11b60cb258807e25f60c705f8c25830d22a48b915d82fc52e1f4979582edb726e485be6df60b72f98b2231560b32cc8bda2f160af2c08a1a2b660ab059857e06d49ef18ca0a5277c9ee2778bc5829cd8238460a33618519827cd7a382609b209a0973db8f6a32e609381883ea283c38e0164a032838ba22804d7f25b8b5a33e89ad35ecd7e35e8c25823d246469608b46a922e4264a4f2858a4d467ca262b95063418919d821c9be2868afe2b660833d6a07f13e882181ecb0a81dc9be2b8607326f8b0a2b6606f3d98ff981acb1631460673d68fb1386cd821484e173868c92385481b0e088421fa48172068c2220560630d3838a0fa605f192848d816cce6354605736b8dba32e60530e483dd813c87e812c6c21dd60472ee8ba6810c142281603f1b0882e1cc603b2f58f1d80dce323899fbd80cc1360dd602f6f59bd238a9b9180ac16205a8c25809ccaa320809e115602310685ea1f384e9709c2da1bd5b63104843d6cadb6201c80666ca5b6370980626d8601f02481b9) (ReplayFast.packedGroup 6 0x360863e05c85221f19bae24d88ce3ee8e0d35fc00e35f9b65330db726e4842e0039b6641286ee1bd8c863288e826f68d7e0039b6633687c643684124159b7e1fe9bc26eb89361c8843a42d90ba48e921e43e914a1a3904e21d9bd23dd8dca1638cc1415d0da43284ea1398c6a002846d414c7c61fe9bc224d88760ee8f76372858e6cb504f1f1800e6d9841285a9b7e1fe9bc26eb89363df8875412c2da3555047193a14139dc00e6d9852614a851e6df4d7f1549bad355db4e0ec9bad32fc41214a84e531dc5226df476b0039b6610487661e1846a6dc47471d0878a0b786f51b3cbde2f146cb1048435113c4a66f341970288d7d01bc702109800e6d99bae83487061c89ba66f687863a09c25003c496003401b13b801a31e401735a8dc9004c39a0e58059003c4ae6e49bae2509bae44080126df9b7212ba0ba12f9bce343806e441904643d9b921a38e363929bd66f4800e1679b2e00582521139b461939bc1003c4be6f384ae6e491020049b7e6dca0ba343806e441904638d9bd63929bd235a8cf6451800e1ce81965ec8dca1e986ca836406f003873a0049b7e1088d5e6f48cf601b8456025809e355406f0049b7e3589bd63579bd231d800e6dc84be6f38d0e12ba0ba106859e6eb9b2e05480161139bc21939b4602e824243391e241382ca0b6904a01b444f113800e1ce9b7212f9bce343874600484ae82e9b7e10684221f3a12e84d83ba43787666d3904e0b69c264338cae11b80ae01640176cb800e1ce801212ba0ba065910e6e4400f6dc9ba60049b7e10684ae82e84be6f38d0e00590de41390ce11a876a6f082426d19b9232f91ee112844e114801212ba0ba6df841a6dc84be6f38d0e6e98016437904e433846e02b800e4389052442874606584224d99bae01687d21b3983639c8e760e59bda2098f5a3b44cbf00590e2414910a00484ae82e910206592165e38cbe1f19055485db720049b7e10684ae82e84be6f38d0e00590de41390ce11a876a6f082426d19b9247bc64e83c40176dc84be6f38d0e00484ae82e9b7e440819647b841a13a84e631c800a005846e84386cd441c41a43290da11b800a13b4cc309c9b2d01bc01e01b9b4d1d1ccc21d19ba64418046009801212ba0ba6dc9b7e106842212f873a6f384563438c8611a87661bd4cc31d19ba6441814a009801212ba0ba6df841a4408422433904e43784ee3579bd233d873a1154747052801212ba0ba6df841a4408746433904e43791ee1394747330874600484ae82ea099441db72441801212ba0ba4859ba64a390de41390ce1d1a09b6dc9b7e1069b9211a82421da9b466f084be193936383c9bcd4a3c0126df841a47ba12d485ccc26eb844a011801212ba0ba6dc9b7e106842269591e211a82421d99b461bb86f605d816e3da8c25478c44a0049b7e1068422433904e43791e1330d1066dc47476eb92161d1844a011801212ba0ba6df841a1088cc2478e12e1f187ce85986ed330d2166dc84be6f38d0e00484ae82e81961d1844a4d880466df841a6e4842243790e2413905243391e211a82421d99b461bb86f605b8c963288e723da8e822089bda3308c7a358a1626f552176dc84be6f38d0e1d1844a114814a013801212ba0ba6df841a44081961089ba66eb87d260d84e60e6a09a43790e22098c9641390523d690ce442846e00386ce39d8ed26f647476dc8746441cd0e12f9bcd1d1c14a0049b7e106910212ba0ba1d187c613990de41390ce065978e6dc82426d1815e1d48d5784f9b4d1d1c4ae004a0ba1d19b4644084ae6e482620b094ad1d1c0126df9102065978e12b9b920579b2e6eba0be6e987460ee9b4d32fd102065978e0049b7e12b9b921ce9bae82f9ba5291c62e035851a324848d1b2cf7644081961f188766eb42cf0e5881d0afcd1632f401344084ae6e4842212584be6dc9bce1058d0e00487c61b28d5636082ce1619bae6cb82be148863a18f9bc26d1893602e825211b84ff432923643d868d0afc2ce1618d5636082be1259b7213f817244142cf3558d820af80121f184be6f39102108851e009816629142bf6eb80121ce9ba61f29bc21d49b4e0b3844a1f184be6f384966dc8d0e105910212b9b921088516147921618d814a05990ce6d182be6cb904e02e82524a3806e838d04a00751e73a09bd9004c012355c4be6f384ae83c9b91004c0126e9873a12f9bce1259b723438416440819612b9b9236091e66d180ba173846e43290464518d5618e9bc28389bae24d88763928f766f4a0ef33d8dc9838db4606584ae6e4858613e9b2e0af825253d4d57355858644151e7360873a1259b7206584ae6e4842205c863e1468e1a16187fa6cb9bc2172910f0b1827253551076cb819612b9b926d182be09485ce5354d57440819612b9b92108a0ee5e34013004905612f9bce12b9b92108a14e355809683850571259b7210581961d587526f69b4e39d82ce1b34d576cb9bce4408a46027a1466d340131259b7212f9bce3439106)) (q (ReplayFast.packedGroup 6 0x113c7da6f4800e6d9904a26b9bda33680be1f1841211190ba487914a1139b7e1fe9bae6f08f7e24e8875113d0b248d90da1f69bd20039b6602f87c60068412357a16a13c85ba11381566f09b4625382921ae44eb1f69bd20039b6641289ae6f68cda02f87c6006841220387fe6eb9b7e6f08c76357844e11184ea84590b11f6c00e6d9904a26b9bda33680be1f1801a104880224d839a20383921ff9bae6df9bc231d853a1138cc211190b248d90da1f684e66f581520559b2e6d1859a0a4862a06d802208c4cc30039b66017807e01c9bca6cb8a8616681c526bc42e1d08e821bd480341280be1f1801a10b800e6d9841235b8e8a2048f5a20086f66eb9b7e6f087021cf874214e9b4e6f68076336844642c90c248d91d2436917a26b859a6cb8cc211384e526bc00e6d99bda3368dca3748cf228ba0ca6f2493769589361d189ad348d1d245e4d0b0039b6615a9bad330c14a054814e6df9b461608d7632fc60e1464937006893616689ad31dc42e0039b661c0872247986f531cd07a42c4c6f1da800e6d989df3329b6126bdb2e0ed9bad24ddbae69589368558dcd24dd04a10b8c861bd873e17d48cf3218ca237347d7071874729d8c25113c5da1269b7102fdbae113842e02f86ee0b685f70ec9b4d02fc7866dc87826f0876602f844e006842e0039b666eb87466f6a10a01182da6d3a0d201d85f61dac4ca6f345f70039b661048cca343844617d923642c47471e09bc202f844e00687a66eb800e6d9872224e98f25ec87ce6df857e1bac3b66cb4643024831917dc00e6d9841243290da11a81f216e85f66df8e1a6f545c70d887c102fc01a10b800e6d980be6df853a6eb40bf6eb800e6d9856a15b9b2e6f4816635d80bd113c73e35544371839bd66d18d1202e847507cc5da1f384ea1398c6a0028475038cd5e36940bf15f851d02bc9c6016406f2588b4a260401b6e480be1e1801a1f1806e16e844e6df80ae190800e6d98c9634b8d226f59bce332843502bc7c6695802200e80e203780d607c9b463a18e821b68bc602b9bd9113db9202f801a01b86326f58e36113406f1e1842e01b81f2233443710b800e6d9841214a85c635884ea438921e42e843a10f870201d9c266d341f31f1878610b800e6d9802200d803a03586f66d187021d09bae6f6843642c90b642e923648e921e43690fa45281f26df85c20558cbd07cc00e6d985521fe9bc21758936413868e6f482460949b2e16381b501bc7c61e1842e6958c961ba8e863a086da1239bda00880e203780d62f19b4602b9b7e1fe880e01b9bc20fa85d60f196d102bc00e6d98cda10485c214a815613990e248790ba10e872a6d383720c6401b02f87866e4842e0039b6610487461da87d626b8e761489b7e2778c9639c8e821239bda00e80ae03584a633686ee6d19bce1c087b2055843a6eb90b248d90da41f91da32f801a1f39bd66f0892238483c22a781f1277c42e1e186fe00e88cf233848d26bc42e3248ca2123803a1bf47d702f89ae11f87d526bdb9202f88cf34b8d224d847d76e480be1e1874612987d66df86431909bad191c88621f96f1006cd623428019190c00e6d9852a1e1842e10d90b248d90da19181566d1a05e1909bd66f087db358a0211f5dbce6e480be18ca0f11dac7861d1842e00d804605286ee1bf873e3259b4e6eb848e10d90b248d90da1919b7e059a139191c00e6d9855210484ee32f8d621f386466f5474710b85ba1d18036011848e32586fd1d1c5ba10b8746123803a03586fe6d18ca21708c751d1c5ba3248d2e1489bd61719b7d02fdb9210b9b7202f85ba173a0ba17485ca6d19bd66f0817236087fa14840bf6e480be48d90b26eb84370039b6610485521da9bda1d08e8210d9bd2334843a10fa0d201f9bca33e8b5a3b6443710b8e821d187420039b661049a5633b87d610d843e8348cde3329c266f29bce1e3896e0288b5a27789a91f5ccee0039b66017807e01d80726f29b4e6cb896e2d689ad1dac412336872210e40bf6dc9b921af842e0039b6610490ca436876a33087021cf87426d39bae6f685522338d7e6df90561f687ce1f59bc239380be3dd8f7a6f78c6e6f58d12358910531bc9522d1cfe641040bf0039b66104807610d90be47f921a3369a5a6948c6e13b8c6a31c8d6611a846e3ac80be3bc8b461dd8c0a44a92464724c6f0039b663368412002815211b9b2e31b8d0e3ac9bce2d28ce26f2809a85d4e4f0039b666e485521049bd2357a02e13b8e4e0559bde6d189524114d7f35f8d8235da02d35fdbae84e800e6d984126e4855201d843642f91fe48690ba48791f642d923a43e8cda059851e148858e6f48f7e80b863a18f9bc26d1893602e868e11b824631a8c6e3698eb228b8b4a06e809a6f248cf0039b661049b921549b4e01d843642e921e4529bda4369b721f1904e4159bd26df8d764148ce2135476b45390da432842e0039b6610487661da87821198d0631a8d126f0800a02e9bd66d18d7e13b9b7e) (ReplayFast.packedGroup 6 0x2f7914587dc3420f74fcb3118fc980ecef280e618f2fba18d440c42e440615301ea15113ac41a13a401b10a8019330c42a33060d733fa0d5842c42e84249ef34b89ed828c42a8284e1b10a8e19115c422115499f25b899d26ac96e26a4e8f2ce8e8d0b9cb3e0b9448f109848d144c42a1444b6f2cc8b6d2d8cb322d84b6b2cc8b6928ac97628a49a325b89a1269c96e26949d725c89d5148c42a148451710a8515147c42a147451b10a85191bec42e1be46ff10b86fd1bdc42e1bd46ef10b86ed1bcc42e1bc5c2710b9c2586dcbe686d60bb23aa0b983dc42a83d606b2f9a06987cc33e0dd61ef2f98c5987ac9c22f161e72868a91878c20e877c39224183e1876dbc23c761d73e88a99874c32e1df613f2cc8ebe84f4e733c08e71873cf4e20050133ab9011872cde25fda1c72c28c55870d252463d1d646350132ca8c3e21b901186fd1b249450133e282fa40461bb6f78f2107dc1f60808059817cbd630fa05d86dcb1631561b32ef8a0986bcef23c761ab2869a572c08a89490ceee4028f3230f886e3a8a1363e251a73bb900a3cc8bce3a78f1e4899246469924269560c38308949869cd7e25261a324483e5867cc463bb8fc1866cf563d48cb9865cc223ec50a745a90a5864c40a101944d863c34204e8375496cf26488925e311925a3f051373d08c4622b8ef63f04e7739d9135862cf4222b978d861d03285961833bc8f254a3cbe24a34803246880185fc182295617706a805985cc22e81d4b532ca8b512d7cb5e451898e373505b35a9ba5007c01e47490594a3cec64a3616b2fb813a0b182c205781c6026809227f8bbe0dd51b347591b1859cbea31661630368239464d25e46446d33d686d1855c08206d505710a9055574d5d210094be853e0b65fb61472ca8bce0be8eaa30c8b55451cb32451614334f8f19342cb32342520b483920984fc98e2d7613b2438d3543cd26a48390f184dcf1e836e0da490612f4119159847cbd630f8b2a0bc8e9e2d5a10f6f78f1d817cb2a0bca05d83cc3920fa60eb2868c25839ceb632e602330ba021836d24648960d342891d649460233cc8eee2ca8bce3a7a021832cf363a8a0bf2118f8982ecf0640dd0366d9609b2caa05f3a78b552d9cb323b18b65812c2060b04877240887580bcac608f60232d591a646c9246475922649892523c58fbe3878f816f7e08e489410704781060165bdb3aa8f1d6f5c77644ac7ea44a9bd349191356f3cf324135bcb02081bd449d25e4494df737d9ba56f0d05248851bb49791ba2e65ba73be8f0232e5b7f1af8775459d16a4595b7349a919b48391996d9cf4e3fd5b473a88f1d6cbcef28125a5b2f39a5730f8b2a3a78f8a0ec8b55694d03e316578f1b088194d9c90e814536340c8c594a3cb320c48b65486cb3a309521780a805947fc8da81451ef2c78c55479c77644bd22e44b51e33d68fa935fcd7e49651db23d8ff630883dd46ac0920c68046071517b3d9890e400514b2cc8b65451c98a2d74b072c18a1a2a3510f3388dc9442cb322d7510735a86e9440c2da1bb50fb37d8dfe32e50df3cd883a3e250db1b09f651b4c6d220750cb23990bf0d683dd42ec38e07d83d9425ce76469505735d8519414d25e4964d5f2188d5d413cc463bd88c63f0504b26f8a09411d24649050134928f7a2d54f7f1b087313ded22e46a4eb323f835a8144e77491926139ccd163fc4e4f491909535fd25e4554d5f4048d573cc8f8934dc3428144d330e383dd10fc07e10f4d0b2628b61289ca2681c4cc305986328394cbf03d8c7743292364194c6f34d8d322f149373608e0d21dcf66200cf063fd47fb02481c51f6c75a3b4478705981b51dac09280a81b51bacce237341cb05e8c25070c1c200981c907cc42e07c45f733e8ed113ccd6a16c44eb35885ee05584ed10ec23210dc0d22f141f30b6874e842414b05585de13b40bf0088319006c17232f400f6eb814a1e19b721e09bc202f86d21d9801a10b800e6d9841210e9b4e834807607c9b7e13c84361498d0a15ba0ea6cb9bd20598d7614686121839bd66d18d1202e8476432923642c844110dc1f26df800e8349b4e6eb9b6610484ea42c923643285f683a978e184843517dc57e84e44f30039b66332876913ac00e6d99b4e01d8c6d07cc00e6d99b4e01d9bae104853a07c923642c8c6d07cd0ca43681f110ec14a6eb80be1b486de10e86e9113ccd26d8443b0248dda0c9414b0039b661f69bd2052856e6eb414b6eb86ea1f69bd20039b6641289ae6f68cda02f87c60068412113857e6eb9b7e31d8f7e357843a11190b242e923648790da47d84f2369814a0558a2e6d1829206e809217d443b1f69bd2006844e15f9b7e357904a26b9bda6eb8c760039b6633680be1f1841200184f2438921e42e8439113c7da6f4904a26b9bda10b800e6d9844e01d9b4e1cf9c263a29bae31d8f7e3ec97bd113d04a26b9bda10b800e6d99a5613a844e1c0872a1bd9b4e3a280920c9831a0dc8c2680a8b5e29c81c5))) (q (q (ReplayFast.packedGroup 6 0x14c852e70763b73258ed98ecc09e8ebccfe11563ab40599898e9d0165dc63a304f8a018e7c0a24d5639b08582c1872d01687263973478d1a2f1639338286598e3d0165c451af30a8a5646b8b558e2c53a1549ec18e1ccf616784558e0ceee3bc95318dfcbce8deceaa30aa2a18dde1be35561db3cca1da3f059973bb8ef2665599b2f398ea6668eaa3bba2a18dbe2a28db8eaa58a63733bb8ef2593636f3a7a2a18dac81e82888158d9c7be1ec83218d8c58e415635f235a07d8d6c6aa16d634b8d299498d5cbce3a78c2e8a8511f46c911d3dfc8463df63533aa8ea25a9634f3a798e984de136832634b5a9999269299d6479c32e3bc913622b86c247992658d1d00a5aa634340296658cfd62a100a33b543a0b664a61cb87691350cae1ca27e43230ca802a0c863373a78f1d416cf4e237905a478414700981458c1e3065af63333798fc98cbc172016631f0468059291c17229160ef35da0ed8b0cf4222d8fc189bc6da32e622b471a039889c16614661cb0239355853c97630960bf25e8a8d600cbc20fa57ff22da26d1b4c3921b457fb02584555fdceee3c74d4b3528d4e32e505b3eb8cee40d905a3fe57f33cda0bd5fbcf6620757c71928e11574d15243154bf52f900685995d137ecdfa37c8cb95ecccf22694f233bc8f215adc38e08783d952fd7ee5748bea5fe97b24d8980288a97f23768aea2c2a1ca5fd8a161eb94be5f18b7a88996b552fe22a5fc95d25fea0b652f818a3768b0a5fd8bea5ec93626008c3a2ba87ae5f196b6498926646191c6293a2ae8b057b3853a22a37497fe5fc8d9657497fa8c783125ec886e52f81c20629ca58accde23cc90528ac8fc6073887a0f9632b09a83bd8c7d7ee5748bea5fea31e4d8980288a97f230e8b6225e8dda2baa0b62c294be5fd818a29387ae46097c641496b58c7d7ee88aa31e5ec97fe21b97f282d94be0708dd20628d9672963272758bc58c6ced67f657fb5fea31a5748bea4d898023bb8bce8c797b23aaa10e851631b5ffa22a5fc97fa8c682ea8c797b22f3886e3ab8c2a2d58f7a4928d963e46323463926d6f7cb4e6f78f158c7c7ba574631b5ff97fa57487ba5ec8ed68c5ceae0bea31321b9db58c3cce6816a30b3258ed18c1c18a3659cd18c0c7ea450d14249562ff39f8ed18bec15e06d62f73d990018b0e2c257462f326f8ad58bbc1120d183758b0cf1e3bca2c18bacbfe29562e718fa0a58b8ca1645f62df2e98bc20dd62db02689a18b5c09a8b4ccfa26a62cf26a8cf22a462cb0faa2c7086822601662c31eb97c58afc1361a882b58aec6e23a3620f3bda20d8adcd024d562b341491923cc8de23ef8b8e2ac57d735a8dcd5add5d23788ef644d8fca5f5887a2318d365ad62af25e8e9244261cf40ca1cd8aac91a0f762978a58fc98a9d19a49a8fc98a8e10e2d5629f02689a58a6e1be3e06297073887a0f8624389092698a4caa66dc8fbd8a3c15e06f628b2f98c558a1cf0624690018a0c0c2051627f4088f32898ceee898627b243a27189dc03a0c662733d98ff542ad19a42a626f3798fc589acf323ef62672e58f1d898cde23ef625f2a2809a26a625b02481b5895ca1e2a262532ff8fbd893c50e208624b2f68c51891cbd64904f6f3db8019890d19a2ab623f3cc8eee3ef48132048c2588ecb2a2828a0226c897a46fa08e2d36237011831988ccce68168c963b34acf35e8ace28a622f02389a1477ccee3724a270d791dd07fc1fe289622b86d97ed875d146262a1d5889db722a951af46291ad888d1266cb621f302926d886cbda4d850634189211885c34e01662133bba20f3cc8fc1882cc1e2b962070f6839224962033658e6d87fccfa26961fb07382b93b8ca1a2b54ed73b88c863b54c7b0d382e5007c01e31e4b672f68b65491d03249160fb40c8875838ccea269602330f8f362148f89497c0a63408455491cf066d9523b3d38ff148dca162a9522f02889a548acde62308fc9487ca66309520f021808e2d851eb0338bc5477c35201651d72928aa646491812d7cb322d751d3405a02110fccde10f4d5f30f8d5d291c42a291414b105814945ac41283e4467105846511bc41611b4477105847511ac41611a44ef10684ed139c41a13944f710684f525fc96225f49832588981261c962261444710484452aacc422aa4b572ca8b552d3cb2a2d34fc33118fc10f2cc4a0f24fc73118fc53efcc463ef4fcf3118fcd2accc422ac4aa73108aa52abcc422ab44431048441450d16a450512345a9121302d1d6302508f475908d428d1d6428506f487906d472d23a47251cf48ea0e145cd23a45c50b748e90b5462d20e46250ef48390ed2e6d22e2e651c748b9229446d22e44651c349191c1461d2464615117491911545fd25e47151334979131454d15245f508b474908941cd1d241c514f48d914d41fd23641f4c7b47a8c79472d1de31e4c0b4738c09471d1c630251c34728c092e6d1c22e651bf46f8b9911cc41611c478b1d08e820b7878a1bd5147) (ReplayFast.packedGroup 6 0x7d5d636dd836675841f707d8a0f76083e60f8835628342076e98ffd07ec1fa0818059048c122042805986cc0968e161433cd8f897f6c15e08e4df73fd8df63fe5d8b3068a89761c3920f8420b273820a2b65d830e2834e0f75d7f401895d6f3c70e1dd5b2f574897d31ec38a31e5a4314a9f1168fc8da0f859970d391fd637cf1e8368f915aac4fa16b56a73708fad447ceaa85182fa21086c244756478628e7644d53170e28c25490ca162ab51e313e8815476c3961bd4f133a286f5395c35688547331ef87b21e98f121cc91e24908eaa30c82fa85198de468912669091da4c59a523d38c5e87b8ba639590363fc88f23eb8cee35a8eda3258e122c4963a56c9b2e0fc945d4c5cf121e987b21ef873247892423aa8c320be98de8d98ed677a931640896494c5cf121e987b21ef873247892423aa8c320be98de3b59a42476a14646891264c5a3de59853173c487a61ef873247892423aaa36630c82fa6379bcd490d64659792423a4a35240f8e565aaa18a6f49262665524359192425a9903e87b9689490c8420e08f3644a95be490926263296aa8d19135490dbd2411a18a80896aa40191d944ac6c222a912a6cb51e31cc8f128d987be1ec87a64789d7e59195be4c5931a3bc91fe23683922ea8bbe0d5834e0f89a523b5a3525a9886e76d83ae72b815e016808202698ca21b8c3e5aaa3464908d5668f924a28191c68505d7f47887323c487be1e98bce3aa8c320be98de75f91da3d988de5698ff63bc8ba68a89a5240895c175fc7a61ef87323c49a433aa8c320be98de2f3a3728a8a1ee69058df2f3900640ea3728a851e31cc8f121ef87b21e991e2401895240e903e8dc8ed68d498de2f38c320bea36d637d6465aa96a6231886e7e551e31cc87be478968a2f98c622c898dd478c7be3c48732478a3661ec82fa75f8be66948c623b58b2277a83f2408947575fcf120be8c322f387be1cc91e21e999268dc9a428a85a4b2c48c5d690d0165a45a3f2f39689478ce92478a351637c3f251c58cb40e91d93c8cef28724e573d38fa91cccf128d987b20bb87323958f22401895240e903e3b598ca6928ea28c458cb1e982ee8d987be1eca2468d299920e483e2632840256358cb084820e68f98ca385a3e93c8ce561cc8f120bba3663c884023178c5a2ea91fe63795462109db9637d1da2c4999a38598de7799a2f6908dea633599b23b820e0f958df3859de65e1cde637898bd476cc5a2e98baa4764f2339587324058c5a2e98baa476a1ee68b4e571cc8f120bb8bd68d987b20fb976a2f99a523b597824908ea2408978640e9de91cccf120bb8bd68d987b21e98eaa851a08e48998de1cc83ee6668f2280e84023908e5a38b8e5675fa1ee5255d7f8d987b21ad9d8275f9d8a7618d6a33b8b222c48eda8e98c9625788f2384599b0fba1ee5c758df851a08e4898c323aa82ee401903a40fa03a3b5a31266647333c482ee8d987b21e998de3aa8ee63bc8eee1cc9dea3b59a5287b8baa4769989637cf122f582ee30c8eaa1e9a2a21cce14646d91223aaa1ee3168ba62ea91da47fa3aa40599c61b088421cc51a72f98b222824fc33118c425624f134698bce3f0a3661ef87b21e98f123b58c32637962a5838e9e4088ef28a883b27f658df1ec87a60bc98de63aa34e6f3d02277a58df3bc993e10098dd64fd02284758df64a950e416cbe62c88c613c4cfc26948baa87b91a61ef87b21e9905a637961a6948baa2e9a1ee31787b264f84020bc8c322f38b2a86ca1ba64b9bce2d58f1231198f653f838244d8f422c78b12498991e6488a164705bcf46890526f361bb2f3a182405992d86cd222414992e6f3d8f6665d01644d594f2f3a1ba2d5593f47683ee5bf505b30c8bce3d691e247f8fae3a48cee3b68cb232b905a64f960e63b82f23bb90168a8593f5868ef230c8bce0bca2a20fba38d649c8de3d98ff62e98c59639cb1e31756273cd8d963e351a71ec87be589a3c664f4fc38d987be1ec87a64018952256903a40f91a66399626652994e6658c3e2f58f323f098fa21488ae44d9f16498926641191c63e38e4a3c94fc31ec903a8d9903e469994e65287a663987be5898bd666589524018fc249991c63c98d3e6499bce2f983ee100970a54291fe2c8a1b16f3c13e64fc4025424fc33cc9bce3f0a27e5c288c264f8392612994308b83e1469d03e40e90061ef87b21e991a658398ea63b8eee84751a740f903a25490061ef87b23bca3e28f991a61ec87be3bca3e263f962a0bc83ee100970e54383920f8820e084984e38599428fac8c237a9dbd8f9d0063bca3e22f3913649991c63c78e9e8cf63e358ba11e65463df5709b2f0cd9b2d8f6ca2a3095b2f22a9b2d8f5cc0a49463d33bca3558f3cf62400511f44787318f2cbaa31663c782d992584dcea284d63bb8eea3ca8f19eae15a9c498f2c52a155855271463c714e853e71c63bb8ee9e1a705854677d63bb8ee9c121579dfd8f0c52a15685527b763bf14e85427c963bb)) (q (ReplayFast.packedGroup 6 0x803caee8e3540394d896e32b8c8a500a00e3b38ed22f6a5462d8629b40ea165749d2624118d55075c1d67495a5725b8976695600f25ba5661cc54038a6a536954903a94fa55e955a562500896e803a532502a5672f6910994ccc8a25b8cae3b38ed22f68b620c4a531803ccae3228b423b3a00d94fc97632989723268b1294f8ad9803cd963268ca638294165018e9e378a00d958e556503655f25b89762c78a89956c3ee4c7655725b89722f98b2204f89fd954ccae322a3fa639905a3b3940e5008d965028e9e408a015953c96e32b8c8a2f88b6244283123b4654b86f8f858a6cc8a329a5363728dc625b89768a6a44e06ba5432c78a8d8a6e29a25b8bea2d887318a6e5363298c8a371896e32ba54240ea29a2f6910a47b8ed2951c312913629b0baa1b6312a29a503654300c8056859a3fa0c7629b50291d25055fff3a7a2997fedffa7d28e2a7ff653f0858e0e2b5653b3838ae594dda522f6873194cc3ee4c1644f0fb83f249f644b913a44994bc53a6c6652b10ca41a15ba445201c806309652742983bd948c8e2257651f3d68fad690da4278c651b2cd8972944cf0694465173d68c25944c34a2f1650f1608dcd942c8d6257629b30ba29a2d562032bea2011f9c4fa169874a20547e31f98c061f84f931a1a5093e1cf862fd8f91942cd9a39b649b05c8d82926650726a8a89940c03606d616f0268cf285b6363059a361833c42e10a8825105c41683364ff11f80e593ec42a1478ca601664f700b81c5119cc7211964f303da4ef41c90c193acc9237364e70fb934d938c3f255964b792d975d937c8ba65564db37898c1935d89a07594dd934c0b203d64cf09280b203b64cb31ca4ad931c8a2225888a5c564c323188ae5cc64bf0f181e592ec0b692a64b722a99b111cc0b611c64b309181b992bc0ba17ea4ab344846d929c3f25d764a336c8cb92e5c15e08d477351883ee524476f1dc8b961db401b35d858200657c735a8d2e2b197c5927c9ea848649b18f8519925d15241d64932fa91ed923cdee3f1648b3bb90163ef64873a086f58fac0820a3a3e9920cd6a3716213402a21191fc2d605b80595ffcf425ff5937035993591ed86644d988191dcbe2047830e0dd647371c9e1a15c9f2591bc516148816616d49f70238cea27d89a591acd7633d858a373646716180960715bc33bb9bc1918c612146645f33c8cfa3ed645b78a856a722645733f87563b6645300a81b977ecd828895c4f36d8fad706dc1a77e9ec615a9c4d77ec53a14f9c91706ddfa78c8546706644f9139e4a14f9c9d913c54614e9c29912ded6716856a781641b912a41a7148542707641b153a419912dca6794853e7b76447911854615a9e0d911dc6214e9c31910c54e7ec643f0a482ae2b6643b00980460c764370138032071643352e818a5f7642f00f80426e95e1f7ac9e1e14e9f1590ae42a90b9e621589e4190bc5521569f8d90ade1e7cf856e7c564272c08c51908c192061953d448ceaa448641f7929c9e1559f1d906c57277f64171f79c95904c02e06d503740d8ba6694512385182fa46d91221cd640f1848d82145640b0118325901e02a86e81b5653ceaa653640302483258ffcc3a06483bd8fecbda3164d1b3468f0d8fdcfba8dc63f33a896613dbc39220788163db83e1087c22a08780598fbc09a8fac15e06e63e705981b98f7c42610884d58f1c09e0298b618d7cc8e00b8cb20c68ed2452633f3458d528abcc8238459371238f0234b90015efd7be3668d965ee57bf64d8d9e5ef58eb10b842a205937d638cc368ab56232ff8aa526bc7322f68c5a40e9a521ef87b21e989ae58398ea63b8c3e1008dda53ca0b62c4a3c663849af8cf8c3e1cc8bda316903a25689524018dda1ef87b21e989ae10083f28dc962e5689d828e18e928d7a3de3778de2588822e0f8a3e30f98c1e2ef8ae58f7cf323ef9262411961a3e0a1b6365961d8d7d62e57b867e2308de67d08e162c2961926bc7322f68c5a40e87b226b951282d992d26bc7b21cc8bda8cf8ef231689521efa3de5158bd60fb9486760a3863a48f228d294f6379a35e26b94d58f7e33e1ec87323768c3e82d8b12648a3c72f6a2ae8f1633f1cc8bda69487be1eca33d8f1d4fe47b991d8abcf323658bda31690063768aea285a27e49891864118a4a8ab8f818e3ca163788a568c88fbd8dbcbda8d98e82709a36d26bc7322f68c5a256895269487be1ec87a676091fe0e489ae8e183560f88816207821a10a8a468bf8c8a33e8cfe339a38d8eace828e9ccee3b4635f1cc8bda316895a2549a521ef87b21e99d8247f83920d5a35e26b8816207842a141a3868bf8c7e322845233e8ce6123a38f0168b6202184d58e1cbda8d4d10a8d4914926bcbda26b635f13ea35e2058f6a1bd49af26ba3658dbced233e8b618d9d14a44282da8d4c0a20c6634f13e85a58d2d00a3cc9bc33c79bc23ef634700881b98c4cc6e1234d0b2f78d09885cd7228a61cb3248d5186ec0920268b6107ddd82) (ReplayFast.packedGroup 6 0x112a34d9dfcd0a1d69145963c8ca6246213364897a96350978849096826675b3238dc921ac86a9d6677b2138f8d10dc0da10d67774109059836c0c201650df2f38c2e3a7a1ae83690dd13dc5ee13d42e70e582e58b3e2ce2a3677319e868a53a62db29fa2d99dbcb1e376676b3a790dd9d9c89a615676324291e18cdcbce8cd675f33784459d6cd9a3e1675786e81b99d4ca4a9b18f819d3c992483a1ba8f180a9976d09e429918a495a5d99b6d0fa9b6674b1a2867a514609b30ba0999d1d042859674306b8a999cfcc2e437673b19e89499cdcb029628ee19cccb02315672f2c88dd99cacbea3154997265a565991cb1e99145f72d885f6452672746190469c8a6c63e1672330d8f8e2ff8a499c7d20a49362672e0a2659c6c2ea0dd67170ba8f299c4c88622498d5937c8c6937670f216a5d187ac3461b34f0b3c2a1e99c2cf06240a2f543ccef2637460343c86019b7c9be2c28be60ca89fa33ea6de3ec5bdf2f39bdd9c1cbe62c28c5185fc5a61688d9285f6703208a6ff3628a299becaf22936267471a265963e58e3e166f79b18a5996dc0ae96d66f33658d9e53366ef2f691499bacbe626f8b0a27f40af25c80ad9b9cafa19f90619b8cbda86ea6699aae19a9aa432b2c289be2f9832a41266df33c8ce227e66db3c1891640066d72be818e9b4cd9e29566cf2e191c19b2d2264618a499b1c97a3a4a5659b0cb1237666bf14a9e5d197c2ae0a5865d9aed0428fe4d533388d5103fca1603f66b702d8cbd9acce9e3e24ec311f84d53aecec23ae90f99abcebe45250ab2bb81e297743cb2bb81e20f290aa97766ab3eb8faa3ada05504fc13e28266a7285919245fa6a32e192359a7cc8e32c8ed18c2cc7e8c2669b8c097f19a5cc8a32b8ed19a4cc9a32b8f0e97247d310987d19a3cc8e3278d519a2cc8a3268d5194ecc9a25c8ca625da5398a8cbce8a862b705780c208c47f7029a2b5107ca1603f9261106c41a10787f59a1c09e1156683057823199fc2da1be667b3238caa37366771d7a673848a56599bdfce7d8855279f666b2f6a1ff452a1fe95c666736786860639c81998c17e14846cf27186cd997cd761474a5f108842a1684a532948bf2297592740e9925838c9e6838665b0b6873e1bd66570b6881d826cbce82666532ae8c25993cd76371664b271811a28166472c48a29990cc823288ed198fe61e8e9663b39f8f72320a2fd98bcf3298b66373208ca23b3660f987a60d98ccf063ff662f94ca21198ae0f60598c263d8851d989ce8297d662333b8cf22db661f3218ca2371661b35d8515115ccf6115661705981bd984c506208622b88a9249983ccee3b3660b7ba9ec21549e15981cf4e3eb660313e865597fc8de81b5b7f44b9b7d97ec5a606f639f33ca39d28dd0468238c362f38e9e2d38a3603f65f733f8ed18f3e4828f38dc528dca363e048f323c903597cc4de1fb4b5f2f78b5d97bd20e0dd65eb8368b7d458d20a45864c722488866586423931a4225d165e72168ea23e2612f252a12e3e1506337aa5de4188e6d978cafa37aa5de418a201977cdea490504b2f98b0a41265db3e3a2eb2fda2e9975cd4a8c7cbe62c289be27e8a0a023a31d974cea23658f85491c916491521346392116d9d0326d963933c5a0da3e04ae33158ba22b85f83789a3be7ae5eef3bc8eee65e5ecb7b28ea23a799117b2d9163aa9a0d73ddd16739853a73d47d3327842a32aa3911f2c7ca7bb9f821f49f8d1f2e5d27b787ca7b265d31f787ce7dc65cf1478c8211565cb25c8b362f165c73678e6d8f7cc8e3278d528f765c32cc8f4e80a61f32f8830287c42e71b582e593fcb9e2ed83750b9c33e0b95f370d180e57c6c9c693f5d7b75e893e24e9f1a7cb8b4a75d5d7b96f89427d19d7a2d29f3596fdd9e7e28b4a7e565bb27180e5908c88690865b728289fe6f6ccea4d54f2b2fb81420dd4f1b2f39bd9040d2626f487e903fcb2a30a91c1000c0fe00081012dfcf1a2df8f2996cceee96bcde27ffcfca6dc9241467cbce7ff4223088919d4d2d34a4d3805996ac3460458375968cc5a2e9a5a1969c90681463cb8f283e5968cf4e2478ff5967ceee3d08de28a4483320c8682252659b2f9a1c5965cbd60bda379964c3e62ea8c55868c35a868658f86f8b4d961cb12961a58b2e88c55961c2163818ae1837e0de11b65832c48c562e88baa2b68c1e0f66433327842610a8caa3828655908c87e222972d8d2e42290c56273bba34944acc3658943870e19129943cd7694364c3225a4c195fcef648a657b0d383d98efc52a8ef61832f5a181588d01a5886463360a461919c16691962ab0d6a2a91b4c8fe1b4443f104843d3a2ce863288c963848e8a40051d331191d195dc34247f65732f68b618eccbea694475f1d7a3b184fcbde84f56233d0888a8674fc737896223f146cf2cc86cd843ce9e8438b4d2b3cc2605d8acd475ca16475656f0e4a51595ac3920f6655320e9625951d03e8fe535b3658d9a4d66533498a38f4118f81)))) (q (q (q (ReplayFast.packedGroup 6 0x8aa97a234c8c163158bc62b0a161539c3821fb483ba1a952a21f883aa1b957a9549256459894a19e83f653994a2247a69a1ee9509a1be1b655b686b3dd8932101a74651c669b1019471542d50a3dd8ed63a89f958c0cf368c08f89211cf361b088469a667bb7f49e5e1509ee9988dba648e64cb059a105911c1a206c80598a7c8369ee4b6f9888b6e4528a862f7a29d78ecfe61938e15765ccea26a5d8f28f897d318cbea3185d371498dcd45ac56e45a472793284411c6c71a9119d8e1c88706765471b74d8726796871a78c47271c2872678e5d3774d9d3a1c39d45763e446763871676d64471ca871e1c49f79906e41a91185761529c11773c07e01d9dcda19ccda1ca8076110649701aa49603d68633328441a17c46e00284ed923cbee02b805a04589fd650c8ee6505b736dca48da16c8f640d685741491923788ab20f18fc5a14d2624119129418cd9619e9061a13c0c27f6684b2479041a11c29e0e283d996bc34608083d97dfcaee96b5e3f15080e1766c7821bb5d4b7df9d9a752870a78f5d9b1c787067665f7f7979dba1c49f7da10c04e00c81bd1d3c74e709683f00e804608e683b008803a0c9a5a98a9caee8a965b32bba5b1949e52646d68371bb91020b78375a0cc2d60e7682f3788ab1a0ad12a2858b2a8f5649793b843d84ac17214840cb032848d139e49625f446b139a12a11a6827808a33749291c68cd682305c8511a07cb3e2cc8325a06ca7a16b65ef2f8830e97b681706a82c5a04c0b2018824a03d680f331841625f917243367db009823991ce4729f658032b398019d3cbde9d3680b361851d2acd1924148ab1a01d03a8fe680302e85ce11b6473a00a47215485567296473a009c8215aa471a00c56e15c855a71c67dba00a7da705857691c67db158a7d9a00de2670c855e79467ff31ba3259fecf4e40c8fa91dfcef61df67f736185159fcc2d60c66583227a331881c34288197a1894c14241257ab26b87c12accab22ab8b8e89457a7084a5815e8c3420f9579f05584e55e6c2fa2199c015e5c40252b579382d9799362cd8a14656b30c4a6ed3c8e7f28ec97aa3c897a6376979e63897a22c297993c8e3b25ea8c2e3a78bce1ea97929fd96b295d8f225e567f740388c698b8d965e7a7f386d97999fbcde266c67eb00f804a08c65df1cc87c17c6c11a7c665a340ca5a1931caee9776423931a421954d02a95462bb3bfa2b996acbee96a657b0e2a579998cd8a99864072cca4058d7c0528d762b3403a2b1954cc369544d8f2878d8d9f9c90a8bd422327282219f6c566707486b3ab88692d6cb5a9f666871d7a6863ec4a9725d896e2a567e33cc8f8d821cb3e2ce86f53f1cfca2e38fc52bfe08618a8afd9f7cd9a3e367db4778a959f5cd263c348b322c99559f3d9a28329909853cb368535ec31519ec19decd2a38465c7558928e557637b2868add8bacdc23ec60432fba0418afcf36366a779825c47e7cd499b2668b61812c6869714aff2868afe8bc521b2428df53ffccba825921923acf0623a8ffd26ee2be92489b94f5ceaa851a08e4898b7d4f3c6a28124f3b1a881fb07e82b526ec9ba8af83f62aa8bea861a0b631599ee67799e62c48eee6788de23ce99662318fca498a08e85187ba64152172ed83464854f3b2f38eee1e8a37a64149bb8ba8aaa0fda2be9f38c4a861a0b63769eee67b99de4f393d66598aea2c488c60cd99e28a9a5b20df8c3a3788a162de8b8626d89ba0788fca498926647091c644b8f3e3cea1ae1df8ea6837634f1a6a34d9f4c8668ff67cf4a3a7cb82d99058a9cde28a992358dec2fa8de67c71a694bd9f0d90e21099a59efc84261d624f004a24e01667bb21294bd9edc2f22d5678737081ae9e1676700b80520c6605b0fb96694d5d14a2db8bde8484fa733c935539cce72354a05a3e9448312080e5224c8929d967b32e88ad9496ceee49642e70bf82e59ebcbee0c3a74d9eac42e1098795931c8a293167a72429b674d88ba66d967a3120a5b99e7c42e10a88159e6cec63ec4aab0fd8aaa82d99e96f7cb2267a4aab2aaa4926f76797488a1ad6f7caaa0fb83f63c5e1b659a4aab0fb83f62aa9bde59b99f63c599dd9c9cb1231566cb498a08e4119a593c5ce9e30b8f161eb99696f7e0b66f74f1704e8b222f38b2a2fa8c4a0cd8ef23c55bdf9b2a2ea0fd8d966f799659b2caaa0fda35782d99e58bac7ae8afc3ee0fda23b82d96692aac3f63768b226778dda2c48b222ba83ee0fd8c4a30da35688e8b722de99e20df8d9628587ba641886e974a72648f9252465917e46390aa2aaa2ea62481ce060a2bd88ec3f60fba3563768b2288e87ae9b28c3665999063658ef221b98dd9b2cdda2c48b222ba831295c897a30d99666788d96285a6ca86b63573768b2259a623b2f68e923a8914a59a83126415bdf3bc8bce3a78c3e63783b28d54f1788e8d3e3c59bde488897a46e89b227f679387c80599e3ccf233b91099e2c0920c763933cc8eee8e4678711286ae16d6783) (ReplayFast.packedGroup 6 0x6bf9af672992523028a1628c94ca2c29fb152cd4be58892626f487ae1ee94b686294b128dd242a328a3652f95d66058c46577980630e83f610296ba53097a6579980a5f68aee28596223d083825ede59e5b1e6ce49855e73bba8ca26e96ba34d957a5e9887a0739f7e60255df28d94be5779241575ca3652f92425759806577e49257755d7490a1866048a3652f83f65aea13a5f695d648f8f360e0886230f8a2e3658dd26bf9af645f840a28594c25e99809577c40a5304a37490a3b2604a8ca28d96ba632a57660597da575923e41491361ea97c9575cc3ea32a0228328e923a797b65ac980d28dd24228da29a6054a37490a3b260495d628d9809575e8da490a3b26048c3ea32a4922c498063768d966038e9e98b87aa23197c928dcf320df8c4a490a8ca89f92620fc94c2924980628d98e2603524349095de57555e308ba1dd490d24252fa0b686450f32f38e9e43c55df490840652f55db31c8415490d24266648132858eee3cc8c4688fa292498926a2e18811490cbe669495da579a0b62f99a52a3c4813470919a0de881249055db5768c3a2f99a5286d8dd25b198caa328d9685c95ea3cc8eee57881c2513818a2bea00e72f8b0a57755e33bb8f323658c3aa32a72e5e995e257791d20eba00d85cd8ca82d8402534a21e20e98e2607e59a53255db5b1a1b657698ca86d98262f99a52608a8ca607a27e88f981a3778de62c2a1723c8581f2f99a5286d9822498a08e817981e9cba8e18e3ce9e8e356c75b1959a82da8d55b1c4020fb947e5b1905a40e96cd5b1cbe6694947e5b2a72e5b1a21f0bc91d1666d5d6a3e83ee5ae98ca5e99816602999a604a27e498a08e817980e638a76e601599b632981631197a6602a8ca694903e2ea8bda6398eee47f999a60398065f68f222ca8c3228583823d0a21e8b068fb10094c198cc91a98c67ff2c48c618ebe3c68eb5e8f47ea7fd4c5c60ea084fcf2cf931539dcef63d0a18a39d8fcd1d3ce821d3497f01a897d177de8e73e85de7ab68f702889a1a3cc40253343730dc836a2f168ef44e912e1db68eb01380560e7a14da39ce929fe68e310094c5a37c3f220e68db0fc94c1653c2fa30c994da35c3f251350db21f90d9a34e8061cc68cf8fea5dda32d006a30902e52f68c7401a165a30e3fa1cc68bf17780ba090a8bb079908a43568b729fa0e1a2cc2ae29f81c1a2bcbe2442407b01a8d9ea03406f01e806da2ac62648e68a702397b1a28c1860649469a27ce3625260938b1a0919cee89e82d9a2548ce1ae48c91669ce689f1029581574ccde26095d210f689b8aa8c228a16897083a1a1a24ce562f14b9b3bd912e2e6877e26c845a34e61db3a78eee876688f2418d35a22cdc294766f70bc8b51870d0068fe616308381f686e920e0ad518b4d9890e3d98bc285883e1427e1c23e34bff42790a646292563e38f862ffa6f5204c1ce0f8480f20388119edcc329ed688730091ad9d3c3169d368832c08a8da1fd03e31766fb30e818a9be60d383483bda11c34242ea846041673f3cd8b2a3a78c0a494a73da1eca7e8fb68772b18e15a1cd0324128e1525fccc625f686f0e48f662438821a17cd1235885e2a1767df41ea1160908c6a0525b2b01a9b297a9dfd67ba85e27a95003247822e4008c1a3088ae62ef83e99dee3ba16894bd9a6e2c618d9d81994ceaa8a860f783d8d76072851d6e7c16206e570b6e7970998dc42e10a8829899c4c60dd62230d083d97cfc3f652247eb3cd8ea221686c23bc87ea2fea5e684d923e2e0a2211facef21fa9bd68999139196cfe6196570b5c2970d6e6dc8609a9b99722c17608e5b9f3a88eaa5e05717722826a6e748932249f3e5c588825b55f3f21f888e5b65f3b7ce9f423879f3d984c2560939b1d5c2ce9e5c25b3f3c18bc55cecd965ce489322188915ebc54e77d49d798d91dd033c9e203389d55e5db3e09a9be922ad8765b788aa61657932f18d7a9de55cb0d2834224852170cf92152adcd7a2ad8a2952bc3d69944f233c895ca5e497953c8d79252b8bea3168f225eb65f3073a2055ebc40a52f4f233c8903a5eb499f33c8a7a37497b226780a28fe8fa29bb63bf8efa03780d9fae3879fb18efdfb67f08e467f25e1b786a3c28ef9ead786de1a794853677f61bf3a7a02286fa099820c38e0f655932379035563c05a004a6112b4cad208f5587019847231c9b6155ec34295a556f37b81da8908fbd557cde22bd8f328809202551d19241492362e3cb8e3ef552b30f88729f7483b20e873255741031b0810244d484f3cd884e97c54a30e4958d51cc802308a2a920ec83a0fd94a120ec83a51c550b2f9936151cd592542952a2258c4640b8ef255b94720de839255196223d0926e86da59a55e958630e8a168a98b863025473542952a225902e55b840651ca1b6966834255e95860f681ce96c558f241a08120ed02e542a86e563883a551890e34da699a1bd032859a699a1acb028de61632b39001542c7ae9a64ac32fa835a3c1891a)) (q (ReplayFast.packedGroup 6 0x4e694b9608c9762cda515606cde24078fc9604c18e72f526f403926d5f9c2f270157d34cf8d964d356c33d9a14d52ec96e25da54150fc39268f54172fb896e25c814227f4f733d0a2610f4c3d23dca8c640590061f1943e4a7a1ee505544710092ed50fd016408931e51198ca9394f734b483d23dc97d200c8ca60158c9a52e96c238297e650f831e510903e3789de60ec9fd55f9d2d20f48f725f4896e00c805660456c352e92d20f48f725f496c21f198ca4a7a4e552ed2d20f48f725f496c252e98caa0183ee4d154bb2148f360e096c225b803201594ba95c87b20c654bb30f8c42510a27e52e926250790463e38d92100a55e20e57d3310a3b2953943e0e08c3e5f4944252e941e86d94095f4d8ca50093455b0c96e4c6a5665778e924c7a0223cd923e414a262a0193253dcc3d24b48b2a3dc8c325b08f363a797d20e08852808940648f930e414a2624c9903a81a93055f4d7ea5b0cf725b0931e95897cb10092e15b0c0322d080563dc831e0f487c64b48ca6326903e4a78e0a5b0943350c82f24c154337798de25054f730f48cae8ec8bea1f18ca61eaa29a3dca6920d0a8e94e6c1ae372529fa1697e523dc8f687d50df7b59eb61549e05107e3369da43d30f4a5560f497ca4b4939a0e0840a40b8be610790de5f4441f31092ee50c8f42588841e4b250df946a1864a790de4b8539b5f2939a4f9c40a20e539b5f2939a95393e55f4c40649f539b0f48bde0e097ca20d92d2310896e00c8ca60158c9a2d8910a3b1831a102a18650c8e0a4bb92ca3d096223788a1630e92626c091c10f4d7ca0f4939a5f4581395ca5661d68319577c96e00c805695ca5663b183194e6e18640ba54e4e654073cd8c4228595dd4e6c9722cd8bea944a186503939a43794090f4d7ca0f4981240b89ba4ce43d35f283d24109406505902e588926282390468fe940e69694090f4cca63268e0a9a292d225d8b366068c26505888a37888367e483d210193062fa87ae9a4581f1019325606d4162229622378927245988367f0981a85997d1606d02e3e69fca3928949604c40a4b0580b083a2214f9c4064f957d310193055f2d7ca40197cf5f492b685997cd5f2d80a5f298120d08bea972a1863b993f695393ee605ce9ea0958135f4980f5f392b55f2d7d25f292b5602d3365f483f24ad58073a793ed5fac2f286f57e73d3a8e95f8d01626e57db95c875e95957d395593d95f3c4024c057cb4b493fe3788f4292293da4988ca63268e0a0918c4200c804e0e094324f781ba285818a30e9a7a470543325b803225d804e81a8b164108a8e2a28dc206d464b192823950be52a906542b2149129501cf423cd94454f9c40a49f539f407902a51153133d693414b4d3124f9840a501a5564b453872f88b614d0c39285353134e793420fb93125f287b64e1539f5f6942e4e7900a50c539f5f293865f497da50b97ce4e78ef25f2938625ba11e50a97df95c875a95957db40fa1ee50157d31ed931150cd8ca50c57cf5f2879a4e157cb32b8c8a1c097ca50a97ce9518ed15f3c96e95957cb2d087315f0c8ee08e57bb6828dea62957b786ea2f95b3cd9630d8a162bb96ce2ab919646491864808a5609c8e6d5b3cd9630d824e098a2024848a555b2ca7e06e56c32f99a515aec15e8d19fd9579c326008a7d9575c952a30555f402a1d9534e36a1468ca21bd54cf3789545532da522ea91fd531c90e6d951634588e6d39ccf4e39c54c30bb8c3299454b70be8c323bba65152ccc1e2a252432478fc708397a139dd0524648de22bd8fc528dc62a1ae4a3328d924228c8e7652f840a39d94be0fd94b284e8d3655e8eb221e81ce82da1b6a3294c653494b63bd9f7e60754b382d947d39de57639d94b2575947d52ce1b695d8e765afa3b25b2a8ca09181c252ca59a40e96c249b96cd39dcc4a8eca1b6a3295d60fc94c65338c3a0df8e7640e94d260794bb3cc8eee2bb8a1689f8de25b1a29139de3b286d95d60fc94c69bc81c2374a8ca73483b67f44a3328d924239d8a3149bcf3230d8d962be8a16378955e55182723f0d1822954e775308fc286d95d6070a3b2374a8ca39d97ea5f997de8d28c3e3658f322be87aa72f97c22c28ef680397e139dc3f28eca1b6a32926e376a59a2ba94ba60898265af981a0d087aa378a2b25f3923e22b8e7680897ba3a496b152ed26e3768aea966838286da3b2374a8ca30e94ca60c982a3118f422858de25eda48949bc38286da3b2374a8ca96694ba30e94ca60c982a60b8c463d08a162ca87aa30297d249b9135532c18a365885272954bb86d982660687aa37897ce22b8e761ed97b93f0d5d652ea59a8eca1b63f0a72e53194d253398e25324fc30e0a3b286da8ca57594c653494ce5328fc220e8c3a3d08852a0a55df8f59129575e1b62c8905a256a169530d03a87b54b3374a8ca0fca3065b24a3328d924282d94be86d8bea10294c652e8c3a0e0a29e28c936252c94d128cd4ba53181c2a3294ce374a6f244a8f36) (ReplayFast.packedGroup 6 0x6b2c4a20a0406f52e852601d93726b08cca1ca84464308d2201b53731348281369cb322cf836e021831d192d0c2348a1510a0da4e01984323699aae1b290c241c82824dc9ac26ca9a821359ad21929ac96b4daae52e843216a97c66b2ce366b253736ab80661b290c241c84a66aa80b609e80f5390c5d292e42836af8e5e6b0828201986ca430907203d80b61299aa9369da4e01994ba13286921ab849a1b29ac26aa90c202d90723699abe39193726b1859a69a4da739080661b290c241c94ba3699ac63058c1230380f638782566b29a822b19e3a4cb823d390c0661b290c241c94ba6b48e426b18da71669a6a09a80f51b2d4ba1499b621b28cda33287026b38da66b05aff0ac8c5552edb4652e80661319a4d576c0b603d54bb6d18a327049a6a57684c669384ca52e9ac1576cb9e0ab8c5552edc066bf8cda6d186ba12694ba16e9aaa5768441704c56a6ad5c076d18b9e2568c596bfdafe6b38b322e78c5a3e889d56bfca326bf9ab5369cb3a2cc8da56d1db466ab54bb2cc87021c5872a6ac9a8a52ea0856d1dab61548a316cbcd6a3845b2b02c825a03d4c671738c652cdc0822cd8b3e057a0d96c0dafe6a9854a6a55aff15b853a6b15af72e78c2569ed0d642281e9696c52e729454f696854e712854a71c454f15d854e7ab5a5b7209eba1519f25695da56155856614c9e0d695da5670c852a7185a5714d855a7045a3f31f8c82383599b010804e08c57ef33b85b12b2cbae2b28c25417d90a0fd970113cce0e24d84f1369cce63b6480b4178da5201c80a2015373018826e03d536f0e497ed4a4c1ba96693711a2c68a4db867e4ad468b19e868a4a4464b05782962b180d6192521b3d9921922ac89222a47eb40987e964fc06aa03543319f9431507cc2e507446701f8465649c062933534f193934d43fc27e43f4f734058f71564d016898529f564929d044c11282555d301f95d12f4cbd29bd58333339d8d60bccd278f582b407a581609c58a83b582303a9b29607c296a1e580f0a3a2b545acbd29ed4cd71c7916901bccd601b57e7402a23d046c35e04657e394e81b95f4e53e06e57cb05fa6fd362c17e36256c369581b952ec7ae0c85447310a6a5510d0169675433076a5e1507cbce843540b2bea049500cbd66d153cf076a6e54f0d0229c353bf405a5b14eed02697953ab408a5d14e8c10a4f3411b046a7a1123c8a293740df12380de47e539f0d0a47607d539b020a2f94d4c2f258b4f6b3daa2b9119ccde6cb843d002d5d6249400700280061199b614d3cfe6a1d533f10a9d824c7a4fa14480420898a0d4cbcc262ed83dd4c7c42a009804e05c8a0d4c6e822144838e0f84bef2fb812e0dd50ff09e826a71e4c67098868e43fa0fe4349b62319a8014c3e76e86da5054c1c6929e0500338190012aace060d0891e08b90020fa8bba88248132c7a5910f4e8c626e41bb06e83d220483f60fc83ee4ad9302a318aa949fcca632293990f4c3d249f81ba94d83f24ff97e24ad43d30f48ca6326a7a64d8903238492fb2e992394b4ca1685f43d30f488124ec927f0fd81b9204d40206ec3d24b48032329805632681ba4d488124c193ca4c395de4ef831e49fa1ee4cf527f4d483d220492fa4c3903e49f530f20483d206e93524c193ca4be93c24c3a21e4ef530f0f488124b481ba4d493064f292fa2f5896e9598e9237896254c1d2fa632927f10193b1204c1ba3ac92d206e93524ee8baa0e498224cb931a63288da4d3927e204a1b64c19446887940949fd7ca4c74813408939e4c9927e4c38de22bd8c3e204539f4e793aa88793a14e7cef24088c3e64f9442507883a3788af2204534f25b94314c6d32e4c69352603532f4c681ba4d4a5564f694ba1eca5dd4c6d35206e839260896c24e789324b4896e00c8ca632b80563268c8a1f097de3b38e0a410831e4d3931a378a01a4cb9ff55b0c1ba0e496c14eec1ba4d981ba0e498229a48bca2f693ba47fa0524fd93ee4ff887a55753bb06ea6922f68be62f283926089352814940e21e89324d39026876931b10193194d4c1ba0d093ba5f48bea4d457d306ea13a4eec1ba0f497d24ec93ba82d840a4a957d30d08bea9728cae32698ca1ea8f0d46ecef20cb91b952ed1fe2ea896e4c494332da943225b910950cc75a2d84b6b25b8032015831a9a58b694d4ceb29a4534f60793fd4cbcb4a779517b4cb91794d1e27a4cbcbc24d941bb06e8d5f4cd840a4a2a0b64ce47db3a790263bba33635741bb06e93461f6934e4bce3b257747db06e934625ba56695c8cae3228f761f641bb06e92f24d341bb06e8b420f4932e4b480323298056326a3b240f95920c7a06a4d4933f382901650c52f30f4932e4b4902264993523cca6ca89f41bb2d080323298cae0138c8a4cf933a955928a06e818a4bc934e37197d23b38e9e73352f34cf92d20f4932e52e933a955928a062803201381ba2d08ca60158c9a8ec95924bc831e38297e552ecdde52e8de24d454bb40ea5fd4e6e55e))) (q (q (ReplayFast.packedGroup 6 0x339c02688d4c0b1dca2aa58d840254647731dc840228ec3f256b45eb3d38f660e1885a214838230f86463d78c223cb8c123398eae6ad82ea99fa3fa4018fd63f48fda87d85ea3a8a0ca6aa923e060865e44c87f21b08a3a0fc87ae5c64a3b1eb951923ddee677f8ed233b88f5197c4da19787de7e58ed297d8cee79088f716ca52a52f465f7de8ed297d9c1a5fb94bd17ae3fa4018be23159ab699f82ea2148382924a0b62c492564ee95be6ba9f666b89f7678c88f61fc84da17a88aa28e865e7244a3b136818214fa7c69de48f730f913e44c90a2302923e0ef8f8e28e88f556fc6c226e97194eee5f699c52570d2913b7a387953abcce63d3838621686467b2885230f8c2285990063f6a14287d925246ca1465d583f20f48839339c646308a1663f6a1f65be83f20f494f923dd0229f3485b0e18c3e1918f663cb885a63c8ea2408886e3e2925249291b2471a14666a88f65cc8bda3d98c22316a2aa3f6995687da03a59448f70fb96520fc83d254d485b2168f66632a29a5bd83ee584485b0e1a29a21b8c3e3d98f2e3a890223e2925246ca14621698caa01973d216cf660fba806597481b0d897a9178cdea7e14387308838633988f60e18ce60d08c2269a885a1918f4e3d999ae2108ce63ab8f5e3d88f2e98c86f265d86c27dd913a21e891e20685e2628513b3399a960e14ce70e18f4e1918ce68a683d23fac3f25584ce73d3a29a5d648eb33a8ce644243870e18eae40e88eaa01a5dd0e1cfea0e186463d3905f0fb97593fad8ca308a2aa1f043873ab885a1918f4e59e838663295c10e1cf4e3d996622108f2e40e88ea0e196493abcf4e3f58eae859a1ee5a34eaf1918f4e3d98eae66b98ca0fb97413abcfd68fe8ead263cc7e304a352442803a0b4898e8c94eaf3f583620c8885a21082ee1918f4e22187a6a334c6f10083ee52948873b59eca76d485b1918f4e645885a632970d216cf4e2168f4e191a29a645485b0fb9629191c85a1918f4e102a339191cc223ab86463fa8fda87d464744e8f66221885a1918c6e3f68feb8598ead31bcf6624c885a2189aee31b8eae30f83f610296f65b494860e0a5869249706501905d31bd13a3ab888621688622fa8f6631b8fea30883f6102a1663158fda7e4a1f65218dea2c4970544ee8c63abc8861b14c6f220888e6354647191a7125bd4887308a2aa21687ae0fd840656840df31b80dd216c85a308a2aa6a086c5178c5e2a3b485b221913a2168f2e30f83f64098ea24ee925249591b2459a14625284061029ab23ab95bd6acc66a3d78f4e8598bea3f69f963b58ed297d8cfa9e39e4290a95d27e250db0418375221c3f62218c22436a2aa6ac9abf101840a3abcdda5128b2256c488730890da8aa9ab244e8f4e3d983222218ed63ab488710195be221965d3abc85a3ab82fa76d5abb2f685f56adcbe217d5ab31eb90d96aacc3e0e0a0d280850db21e913a2168f663d78c221bc83f66aa90da1b1a1f6102948a82d971d6aac3f63d98c226aa9aaf5cda0b6102948d6aac87a0f783421b15a97308a1f544ed13a0fd8f4e10195c22fa840a31594a62c8976d3facfea3f59f996a2c406570513b3d98f4e308913a6a283de0d084065985a8b3d38f663f68406859966144ecf663d78c228aa86f23d3885644e86c26a58fda0f783426a25a978599a8b101964944ecc228aa8f4e101913a5929a830d0a16669acfda0f7513b3d88f4e3d98f2e21f978e7d9913a3f68fea247912e7dd876e178a16658145e317e85e2740a12a7b15a4f2c08a1a897a1e566fcb128e654bb36e8a314dcc79e2494da727aa22d2cde6b639046cb16d8a3116bcfe638544a316b8a310a0c3b60eb9a9101bc06e6a584a21d4806e6a584a20a09aae6ad86ca6b185621bec44a28c46cb2cd9a8a1be84a26ad806e6a58c163048b32167a16e6ae873a1d584ba12f88266b386ca2d2a29e66f4b372cc8731250ce4217484fd1bedab669a86fa0ee9a891bec4a201b87526a544a33058c122ce8b3e128882220987821bd44a31289a6a01b9a9612f82826ab806e6a5a1b26b18e4a6b046cb2cc8bae2e78a062828a7e1fd44a301b9a9612884ba69344a36ad81822ce8b3e1be9ab201b9a962cc84a21c3a4566b344a30a080ea6ad806e6a58b322eb8b9e12887321b287f6846925ea068a091b2c2826ab80ea2eb8b9e281894264144a301b84be6a5428301b84ae6a5406f01b9a8a369828101bd3726b0828201d806e6a08b366ab86ca42c907a28f84a12cdc4c60a04a3f343a80101bc06e0a094ba10c84c616885a62a0a3e901bcb366ae806e6b393720a08bae2e79abe27e8a3e02083ae69a4a3f10c94ba0a09aca1498b3a2cca2821ee84663b68a3e33b9ac52cdc28201d84c60a086ca2cd84a31289aa96b2c29a0a385a1111c08e3e9406f52e852601d93726b08cca1ca84460a0806e6ae9aca6aa84c62cdd3726b08d0e0a0808e42c907a52e84322cc9aaea009a822cd89aa27a8e5e6af4b373238cf22cd85a9) (ReplayFast.packedGroup 6 0x1ac8f8249291c650096854eee2465a050ab9cba76e8fe90063768b1241386463a88d9642a8e1e5898bd61ef968142acd963a88f322df92224149592686504f1e98646a01a76e9cb904e3659a25413e72ea01998a1efa72ea0196928fe86463a8900680e9226411886e3e14f8f2f6a30e23a95bd3cbcf323bd8336231904e4989266411912e3e09bce3e346b33788f3230d8d962859546460923e9d446479dba5469cb9a229cb8bda951a76ea018dda2c49ace67087026b49aca5f48b321ef93ba6b886b28d3864616985b614281a69b8970e3cb9a466bba48a49a919a68a976e42a98a96bbd78a0fb96ad691daee6918dea6345aef379a4d96b8c7be28ca5469db87024eea72e6b2a3fa2569ae246aa4716bad7ca3095ae39b8a4714eecdda2c48bda9cb8b32848a3c64eea5729598ca239f970d6b3c7c682da5469dba8063768aea2c49ace6705ad3323a69e56f5acf0e09a326889a2a5b1cc463d08c3a510cf7228596c65105acb2f6a63e9e395bd191ceb2236864607d5ac71c0a5dd5d0cbea5d04acb0368bae3098aca7225a5b10a842e235881563fe57229fa2490aec2ba218883663f42bb63c8852645408702480860ae420b0828a1a6b1586f61ba401695da5669685521559cad696e45a7cb5a577969e2a1579c39437d0de696853a6955a5b6969e496b1c02200d81c56b0db8a14e9b756acdd7614a9d656a5cba22e98d396a0cf5a2095a6b69a9eea1579c6969ac53214b9cb1696d0de14b9e21695ded614a9f1d64de60a64da6be7cc59378e2852e78b4ad725c89762b581b9630de1a630993614b85627835937789854a77d58c3786a3c215b9f8162dc6da977588b1b582cd621c1661475883012a4f503fcc4203f454f1539882621853269658876209ede1579c61620c5621598536714586f011802a07158671739e89618cb3230946e732c8efe01686e63a3585f00b80520c958570bea146822a7d1613cde67bc584b00e80220c95843949a14560fe2c628358032f888b11f5da561f557af144a82205e83d922cd25e8eb91091f5c8b21f585725eb47d7705854271242e300a82e21f557fb011802a06d57ef009a40933fccfe5fe570f339a7f28f64f0337f8f029f952fb4be8c595bbc39220856e3076a4c55b5c04691455e78fe8325572cc225a9519f4808e6d3d8cf32749a19d3c4c8163c488213d7cf5a8ba4f230e0a30120bd04231746b744d8852a14409fa0f95e5002c7ae027800a86187be3d78bea1eb813602789221eea8365e9800a861887a92486b620b987e61898961fa984120bc7ae027800a8618bea57289225e981361eea8361ad83760ba887a365970e3cd919e3c8882e3764f23627984a1fa986920bcb2260f98921fa985d1ade49262298a261398b661b98c220b86c22bb9f6a2c898a9027cbea02786b63169a5282d900626e96e11adc7ba02787ae1ef86b63d789b91adc8aa5b696de5b596ee1fa96d1027c6b61eb81362fa92920d0a1f65e887be0dd8c16308a0b68598c560a5a3de07d809e3d8904264d84d68e58d5291c85b63c84f634a486b682d81368f7939e85990061ee87ae924a1866158f62600a1664018bea04d83420dd87be1eb97ee22288ae616585761f98ba61896466104f6386192921ada0b604da3de4e787ba1eb8f62600d88e61c985244798cd3d8e16640197a20738bea04d87ba0d083765e987ae5fb93be611964661946b72fa86b63d897a11adc6b682d83d25b857ef1eb98563bd87be924987e4da92920ba87ba60d89ba8df96da4e798855c3c7ae6158bea04d83425c3837661d87ba0ba902e3bc98368df98869cb98795eacafa3658c015c3d7a6620970e61f98ca62397aa41698795ead00640f988a365a27e6388f3230d92628e398855d0c3420dd573f575a1f55c3e1b661e57072c08c5d22cda567899eba14f9c81145c51a36285160e68c2522ac89222a88b222988be5cc48b322c9719597cbb260055bf959922e9bb536f365902a3e15257243936d427c63e0308ac60a788a305c8239226c89a22788a25b8489b62b889a5dc4c7703b8c7692e4fdb14f85466a84fd331fa4e93d8c2a23154f5f40b90226284c033008c064278a55302c62e0ad4647977a3c686ea3590e1c3861918c0a0e18f5e3d39aba1cc42073d78f6243e82053b4c42610a86553abe2fa0089fd9302e8060c8498f008a275216c3ee0fc9455197c40252146478a6838517ae5ea80843871918c2217a838658583ee5bea2aa5ea438717a8f4e0e1885a21486463d78c223f68ed21978c0a3a49eca82d8eae959a3fa3768bda9db80a22698fd22c4898d3f6c5ea0e1885a21486463d78f4e3d9a67e3ab465f17a8f4e0e1885a21486463d78ed21978eae3f6913f8fe83213b4c7661f0465f17a838621688521918f5e3d38c223028eae0c8865e8fe4eaf6ae888623dc2fa0bb9675197c5ea33983220ba8f4e3d9838621688521918f5e3d890066aa81821978bda47ba0b64ee88f6148a80a1a685b69e38dc5)) (q (ReplayFast.packedGroup 6 0x36591864118a4a9b1936d664c91e1a8a1613c8cc3e3c8595b19ea12d07ec10607e594b0c38999476c816476882163ee83e81858cf574873562fce9256f589f0c0830e8b1570f2cca78e857501f0d090ba0e48f5a407a5ae309970e28a58732b681b961ad90280899513d2e15a372430b1018f490b9c2e655e8392080a0ce0c2578f080830b0d090ba5e981ba0c25787310a2e10c2c106016830a5d057835e0996222098715e0c88e21f988d5dfc40a515576b2b28bc5407c21255e4d7f227901e19e8d7d5c9c406517519f2bd8de239d919d35fcd7e252570b0fd94a53b8cb023b856eb10294795b8c40651d56cf08ba3795a7c40a10194795a2c392241a07d42fcb1e9d04aab24490bd0d3c89e22595f1021cb42571969e40a97a68788d965a88e165828aee37a867a4188e6e07392065a4a56a2aa8b220d39dd6021831d2d5e3762d54dbf36fa4a1589d15a252485f2178a313aecf4e7138fae3ea8daa3aea62150eccf22805437247900276081ba60f5003247900208b8bc20f9540b69a9f3148ed23a36b9ba54fbc90e0e488294f9ca6a3094bf73258bf543ece0606e90f9195c4da195530737e823d458e10260b508f24c88560ae4f4b1028cd93d1c406102947539ac8362189549336c3f65124bf73288e112d2cd9639a4aab4119186365936e2d2a72108ad6b608a80591f8cb9e83a476f2fa891a8aaa89a5e8a0b6305a14a94444632858aee30e8de631183825ff8f4267d428b50287320a284621f893e62faa7260fd876e92482fe2fa8e165e18aaa19e976a8818c560a8829672183b67ca4aab63398be5ba930697c93bd1dbe4920bf8bea40b93621db97a65ba97265e0867a2238862365a12e1ee97091dbcbea4d8a4920bf8aaa2fda13a1db867a92482fe40b81365d087ba0ba8cda65699d663e888e3658ea284b4cdb19e902e220894a455915a44991323939116411a552664943650e994a3bc801d2fdc67a40b97265e0977e22388623658aee37a91622524aab5baa13a00247e31eb94091dbc8362aa44630a2940a11893e5138caea51044630fd976a0cec1361a8834208397420f682b61ee838a900433368a8c55007c8360e0888e1b0a04e5e3872e80f876e1f883320ce8bf63d18f4a336846213883be01c801d039c2020394aab21899d50a2d40a1cc828a6848eee4058aaa627a35620e96ce0bf83f25d5908e8cc926a679919a96696e2680508f21e88b634d99a92aad40a2fa87320a29a122aa9756a238c5666a8aea0e096ce0bf8c3a5109a0296699e52aac7320a29a1240596890a2c28a86194090a2d40a1cca74650287326b397566839a2e84e99aa0e096263cd8aaa62793ee20e867e2b0997222996ce0bf8afa062942a688923e494924e0ba9132423920a5d087ee88080ea17b82895b3e1b667953ef3cd838230fa4925e982fe68093eb2bb942a2fbcdea68d4aab1cc940a6b3975684e99aa58983422fa9a0e68b93ee4fa8aaa490891e680883a5dd9d8231596ce65c8bee3b599127b298692fbc3420c28bee67956cf68aa89a0bf8dde5b35acf1cc9a2e5a2c9baa37540b6b3940a102968a82d88396d1e78628c540b1019acd484d40a484a6d56bbd0323175ae341e84156b3c73259d84028d58839510cf423119441691d3662ea91ed68ec90e0e48f66761936645e8baa2ed91ee2b35a37511923d68bd02e4089a0d68ac91a0d68f062c5a2aaa2683e63058c2285288023138bc5506d41a8195a278f985a5688c38230e88523659a1f97683bd5e1d78668b576b82d9769686c8ee08ba3c967dd26249a91c2466a6a1672caf2511598f21c9ca564cc1929b458b308388113e4d52a9c78f9162ad5d65e8586b1bb86c27de5777760a2c60f9570f32a80595a5c8ee2575627214883668351438af91422134d7f35fa57d4c1c89622798693c0cae606e4db33c093069d88dbe36ca26d551cdee5f9541b83585a54eec19e85d51e729f85b51edc4faa1b42ff47995465dd962668d941a1ed903a67d93ba5a58bea1eb834284e998e672887e1fa9932102883a42e9a1e863813a2c8830a0bfa5b54eed1e61ed903a5c347b71ed96964ee99f65899a3668ea24668647b747993ba67d9a3a40195465dd87ae95d998e67296461ed99314eed6264ee565f3d9965d479e1665a5970e31795465dda1665a591e662c95d68f2820e62a51e75899a3655197766329a3a403a1665a59a2250fa3ca47999c9688d5465dd98ca68e8de616e962668d900ea1d9a226728eb2236998e2309fed688d5465dd962668d98ca68e900e37985baa1da1665a588b67fb91e7239998e4799a1b1ec993162ac40220e5547551a8dd589d62662a84025a558ab8ec99f655193e55c3c40667d565f0e4890e89e965e81b562720e954782d9a1d4eec932101a7465a550ab42a93ba793857670b53bb15b857272850ab7309e7215a9fbd413c5b6168a78e9934f835f28805191c9ae42a904e3bb86463a88f329cba76e3768b122baa3fa40187be4ee8c36) (ReplayFast.packedGroup 6 0x287801e2d983162f68ec6442a0662d7830a47ba0b65ec4b5f0078a1e3b1a0663648f5a30b8eee2f6910a25e8b660c58b320e486d2303a15a5ec8b5e82d968a0d3840a966946a51b8c3a7054c2f007a21a102947a82d9691303c3923b24a1f1018c0e82d977e3038a1e82d8309287c406303a0b62878c2e35f96ea1028dda966946a517946e2ba915b30e91b935fe21a0074c2f40b8c0e82d8856287801e30b96ea3bb840a9668eb251a946e516889635f9f7e51481ce8774c0f1018c0d30bd0325974c0f30383f656c4c0f5868a1e2158c0e5e98dda2ba8c2e5a0968630e915a59591bb0e09441456e1e23ac95fe35f963930bc01e2f693625a44c0f1029465287c01e5778bda2cc8c2e81a8b1684f8d0a451898a8758ce6263a7663ad8fa22a2a1ba0168a1e0b48c0d30bc40a9db84065194c0f32e89c28e589f9245cbda44295be8488cea13543af0d2876e2469775007c01e1eb83f60eb89162afe0b60f849170c283af8fe801e2f68b3224c835a0eb90426b39b3d0ebc01e0d6a3fa37683ae2f68b3224c90428aa891a3c1a89a0e383e62f18abe036891608e4bef2bb8bed2b0c09a5b2441f30b841d040cf420404ab73038ab51dbc76e2b04cc731fa3b5260ccc626046d730b86d5455cbce557512b3d993ed445d0324be50f301989dd418c28e4e650471d2a6252f4cc322f4502b01a98313f8cbe26524f8f026a8b52e6cc462e64bff30d8bfd39ae79e8934cdb30da5d92fbd02a418482b2c7930d107d02610747fb30b90f1040c8ae04047eb2f591b91b5d0269da46c7055a8bd041c42a9a640df0bda651007e3fa401893200780de9cb89ba5db801e24ca3fa40180de26ea72e5c7810600783ae24ca3fa40180de26ea72e734887e1fa87ba5bf410700789328fe900603789ba9cb83e1037c01e0eb840a7cf83f6529948e21f87ea10194861ee8cd9007c3ae8fe8bda2cc89321b1a54e0d0a5ee007a76e9cb90ba87f90420c4830244092424239ad26b28f8e041805a4e7820221e8fe23f9800a03786d667087fa64a86c266147fb7a49d0217e9f751b5c2ea42ea72e9dba3fa40186d620a97ae1fea6762dfd42e28c482b9cba76e8fe90061ab82b6135818211498be6aa46d719e894a456904663d93aa66d401f0eb840a39a86c60d0a5ee8fe900624c90421ee86d654b92da4b592de552950e3bc943621fa77253a894a455915a44991323939116007a71655c46d71b189328fe90421ee83ae1028e6a0d0a5ee4018dda2ba8c3e1b5a1b6966882a545952254994f20e08d965018ea22dc8b8a637482b30f882a0e08f3621f87ea4a59502541943644a8bee535482b4a8953e53d94363658ea2763995a53646d71b187ba0eb840a547953a53f887e1fa46c710186d61b1a72e5a346d724ca3fa1b190429cb83ae101963a101886230f8dda2c481ba9cba76e8fe90062ba8bda3bc96560e08f3621f86d647196825a18a1644a940666a923e2dc915a511a89e3c946d721f915e492894a954867a4c2999258046c710296e21b183ae1028e6a8fe90063768aea24c8c3e4108406517945a49d887e519a1b6966a74e51a946e50d8a169d299aa58943af0eb87ae1b543e310195b10ebc9320eb83e220a8b7e9cb83d25db4b7f102970920ac3ae0f8a3fa401893220a89ba6a2482b10294a60fb94750ebc6d620aa6c210283e26af87ba9cb88620fd8c3e3768aea2d097625d996fe3658a163a893c2494924a463911a2958a4a0eb8192633482b1028c3e21883e21b59abe24ca3fa41083f64018dda2ba9cc27cf8ef2365882a4db98de48f92524928b7a464918e47194962dfa59a34f949e28592362928dde37a897a520a0469f95abf0fd8a23924a1b6525482b3a48ea25ac94851b5c3e20fd9abd0f8e3fa24c9c128fe8b3224c83e246290410f8e3fa3768bda9cc8b1e4108a223d983923ac86d64d9890e0f8a36e0d588a220a5df72f685b616981669d546d72cc918a3ac86d56adc0ae28258fb3a09ab544ee02a9d54677553867662340bf33998fa02f8239289cbda2cca6ee6ae899a3bf8e822899139763c87e22394d9734c3f65cd52830fd9281730c3f65265c8b0fd95a9718d50654086b25445c4f29f97dd70ed25e5f64a231e7890e0e48f662cc8a2283a86d663e5c333659501704e13a4105c070baa669431c91e081480b20290c53b2cf5a2cc8ec69e68a6e9594a232cc83923d98c262878a22243a6364d08bda7018e56016a0f2036a0b290b8eca26546d724183923d9934298d8906a2383922f68b323d99c123099c062888e568b283061b5518b0e491891b5c6d631e5c138db9c11705caee285981a8c88a49704cf66242881d701c3162665bcf2cca06a262a7ae2c5a1d680aa48d245c47a2458f061e5879e07ce3663a081f217d5acf246835a82da89a85283e568dc34a68bc9125dd5a232f883125ac90da1d08c79436c34242e90d93c0c97225d8f01680c34280c4df729e9fd1081c20637d59f78fe8839675d89e86859ab))))) (q (q (ReplayFast.packedGroup 6 0x635411f5e981ba92490263a78bce3bc87fa8a8841e0ba97420478b4e21a867a365987d2d3c87a22381f63659375215c7d2218800a215894b1ee94f1215d0263a78bce3bc9d8e21a841e19e94d91f4c406245885672287d25694857101885619e8949215c85657c4b4b3bc841e595494b5e9886210190263a78c322f38b2a2d2963257c96420e086d622091423109252573a73e46c94062848b4e252963d2d2d0263a78bce3bc886a107888e57d491751687d25174677021886207e84061028c3200286761eba70a37790263a78bce2138eb2567867a24595b64db925249395b246c920a2c88b4e2d28a2325e8d3e8e849173aca1b656c484f1e7945519dc862101800a19da13a213a49228789161ee867a5b44a1f1ee96f1245d0263a78bce1fe886a2238d965b9484f0028406218867684e87ba52146774098e9e2f3867668e959e569888e48c46775169452223a74a21a408710281fa002808619d884e287891607e800a288925246ca09a0ba87a2863992d288d0263a787a261a4a1f1e89511213c08607e84063a7840a30c8bce2ca947a11c960a59997a60e08f361b588825a8923e4948c4244c978645f91b2213a73a2848b4e57a894b2c781ae82f467721890263a78c322f3800a24c86025e089262fa894a3bc886a8a8841e19d82ea5d193c64f29d82436494b54c972e63b93a68819d825e3408724c90428598932410886207e8406102947a6398085245c7a25c4486b830a1ad215d5f61f4cef21074603101a372107966511cc406571400b0fd801e102860240b828a04d8ef2002840611c8ef286187d282d87ae66247d31eba38111cc472571950a56c447311ca0b658ea1ce5a444736b1a1ce51e400b180801e0a2a1463de924a40b81363bc93d635082fa2159122332840a1f4800a11ca4921eb972a4f0972111cc7ae522400b0d887023b58eaa24c886a0ce891676d836e6ef8002419800a41e867a11c9f2e1269ea1245ceb284ea776662486b0d88eaa40b9db60db9bbe019800241a90b66d8886a1eb952d1f4c7020078ed60a28eaa0be88560c89db5180c01e4068eee11fc1360a241fb007828904dcc320bea651007c3f6102847e07e81360078a1e4a386021f48382245a0b65408c3a376a59a2ba94425414917287801e4a381fa10296fe24597a653f4917287801e4a3840a11f81fa3768aea04d86021f483826478c3a51099211f4d4f682d98f5180d28e924a1b653f447f0078a1e4a381fa11fa0b68599032102951111fc1fa0078a1e4a3a16640c992d07ec3f607e901a2158a1e102847e82d86020e08102376a1b69668aea1eb838254896c6549460307e8eee40688562278a1e11fa0b69eb840a04d92a652392a25368342178cf2a0c085e111fc40a07e8eee4068856287889e11f86020e081021f487ae5c747d33768aea0d0a5ee99a87d29b087ae0e0997e5b199811f4d51e4b092ba67594e1180c47e10281365cd81fa3bb901a215889e3ee8136287834297ba66a0c0953a9b097d2180a89661e46033bb901a215889e3ee89321808fc621e89323ee8eee40688562278602083834242ea5ee4ed99b666e805a8a989b20444603249936a4e7447f07e8eee4068856227840a04d8a1e007a4923f8860211f83820408a220d0951e4ae9a2e538447f924953907ec3f604d8a1e0078bda10281fa82d8c0e82da7ae4a3a16640ca59a1eb92ee4b9954e0d089323ca95320c091021b0887e11f85e362783da0e380ae044805911fd58a53b892638585e107ec40a0078a1e2d781fa861977107eca1e007a16640c81fa5e9957507eca1e1eb8a1e0d08dda2c990ba06ea5ee99a83020ba801e85990329ce8c3a04d8c2e602820e3f1837a21e81fa4469412671998aa11805a80f8e921a8847e24541fb06e902e215915e426894a0ef866a06087d207e4c2f06e893224994124e74b5f1028b5d303d36252a4b5f0078a1e924a16640c957504dca1e1eb8135227c67a60a889e86946032f6896e06e96c24428fa290941370fd86020078a1e4a3840a04d8a63521a0b65bf4137287860240b840a2988a223bb8bda215813682da59a730948a5278c3a225a2a66068b7a499927247191663c78f262528e92392910a25e9c1504dc85628786021028a622888b5e5c7a6c23bb902e22597625d9a2a66068b922de926649c91c644b91663c7877e2528e92116866a04d89152d7c6021029495298c01e2f69362102860252aa0b65dc46030078f5a2878bda2cc93120d083923ac8d36a23957a84ea5ee3098dda21e81ce52b8176033a64628a8aca86d8a622f18b62442874e6a084da3b9840a55d94e219e982a3798601033cb323248caa3288f0e2f180da033a791287c4060078a1e3b18c2e2d783f61028dda2ba8c0e35f830a56a95b62c4838230e944256e4d7f0078a1e3b18c2e1028c0e3768aea2d78d7e82da59a51a945e456946d35fc01e2878ec63768c2e1028c0e2ba8b5e51997a65a096564569685303cbda45191ee5194b5f) (ReplayFast.packedGroup 5 0x10287ba53fa59a0278f2903fc01e0a28c32102840607e834e82d97a659596860e08f42588926203f96825889272459888a002961a406808620c9b450d3d4665178be6966a1b60e08c5651b84e251a41fb101840a007828a30c8eee4068fba021800a3ac81fa82d97a6878961a5a195fe385834e378982a19e889e498885e461844a1aba7867d09ade5a08f822bb92d107eceb20e48f5a3bb901a519945a966a1b6225946e51a981a7dfa2a649981ce2e4912e761a56a1dd8bb61af8f82209413b04e81fa021a18682d800a1ee992d0b9cf5a0b943e388ba8f65d041fb04e808607e867640c905a0f841fb007828a2f3813a021a0b61f4883607e90323d388026d9a5a221e902e101963a57f867a1b547d304e808682d86765318406595467704e81fb82d84065a4413b021813a07ea18610287d219d8406021a5a251247d3021a1ce0c2467719d8836102801e0a280861018bce514a74a516888240b86d7a39886919dc40a5c941fb002969e10281f911ce1b6671441f86d992d04ec086002840a04ea18607ec7ba544413b101840a021830a5319479047cbce3a78b55021c11e0218fba04e411f04781fa3d1811f021801e1f68289021c41e82d811e021800a1ee9929107c00a102808604787ba543411f047808607ec40682d968d047cf46021c3f607e840a021811e11c87ae21890263a78c32002867692492422878ef21fe941e8a8841e0ba973a25e8d922428d9636697025af869a1f99d7919dc862409800a19d948a4a292825218ef21fe841e5238d96366949a36c947d19dd0263a78bce84e86021b5924a471a1ae25246031ee94f511cc11e021886207e8406102800a11c884ea25889111cd02611c86025698ef21fe941e364897a3658d9a56d90be5664603247a1e2083a5922c88b4a58e4473409944a51689161ed87fa366944d047c11e04ec9329d1411f02181fa101840a51e8472878a896180408740981fa102800a021867604787d22fa876e0d288562d3a1be0ba87a20dd813a5bf4b4f1e896f5215c1fa102808619d811e1f4876e00287a252147d307e840a0218676047840600287d221588931e795a1215cf0621884064098e9e30c8bce0d6891a5e9a7aa06ea2aa51c83e607d8c16307a0b66b381ce2f18c4e21595fe5a08bee5a1485706a8a8e8848a911f4c406213411f21890263a78bce00287d2215811e2248a1e21a8ef2107867a5b6411f2fa886230c800a04790262d3a1be0ba9a012d3c7ba)) (q (ReplayFast.packedGroup 3 0x1ee8a61021c08604e801e2af408704e830a007cc46002801e03f828a2ca8c32021809e82d82e620d83823d0962222292626f491c210687ee25a8d66056962249c916649991c62228bce3bb901a3c9889e5fd88323518d4207e42e71ee98f5027c00a03f801e0a28086102809e16e8c322f38b2a4068c4618088360e08f42588888a496926249992723518d426f491c2471916610687ee25a8d6605697f620c81fb3a590ea13b409f18088363bb901a22787ba535408702180fe3bb901a0028d3655e887a073809e82d97a692482e66479f7e648409f007800a03f834255ea88e) (ReplayFast.packedGroup 0 0x1f68f9a4d002c13a021800a007840a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,35439779849),(1,1803342974052747787),(2,33310),(3,14317711826952),(4,6838640511356036),(5,17349448419500),(6,31856088719),(7,2347050256713058193582),(27,55399466),(30,1967268544432590345),(43,7085755747341444),(47,974563184882908608667791),(50,15829952974473),(51,82576929485806968466335647231972484),(55,4511720895965721),(56,6561611423455139883),(57,3572702457211719815),(64,2310315555570870810),(65,6837817086647940),(68,13629984676999),(70,27025808519),(71,2310320026773911572),(72,6836920374334601),(77,17210845749),(79,8177645701663889),(81,7047339142091398),(82,10492233063878159),(101,32936921749),(110,105667),(112,27425579149),(114,17208107947659),(117,2254254776045591608849),(124,4547242911020967576),(125,6838846670840452),(127,27835835019),(129,4620673727438872226),(130,7332597449693831),(135,3735817413582200452),(136,16386294111883),(138,1912738515754624294532),(143,14179607584911),(144,20217227660815),(160,55388173),(162,108628),(174,8879680917633588),(175,9058839049895598),(179,17205419664531),(184,2310119822702490229386),(191,28507678796),(200,28501422229),(202,8178470873831625),(204,17552511430303),(206,14592058929809),(220,16933228982933),(225,66975412),(235,4600509985552413316),(242,1425850945823847446),(244,25809986079),(248,7473132551356057),(261,20217631100425),(263,17482308975668),(269,16934037429895),(270,1163698193148064452124298),(271,39209687077),(272,20079522630148),(273,16315023723145),(275,20080728492548),(277,16310720350852),(280,4512337624331823),(281,10218657829),(282,941830685995842686474),(283,20217228447238),(284,17482310548538),(285,10351222040579590),(287,28487773237),(288,6979101507784839),(291,6768205724679711),(296,16241463466028),(313,18224103066116),(314,20493313791503),(316,4584082115216623756),(317,5372203513187933706),(319,10383794401466384),(324,12805221734026),(325,8812201611188395),(326,16103756617354),(327,16105367230090),(328,16105367754378),(339,16241463466029),(363,17693037657774),(369,25817606169),(375,3176526907431739439),(376,1007721459592372131540100),(378,8812900700219),(381,8883120926714004),(400,12389946041485),(401,55935633),(402,20150530116117),(405,8386960926002219),(406,2375007017424824913038),(407,6344063994313753),(418,13426113454129),(428,3841579226318806605),(429,4512343798347319),(433,3591766132924431),(434,16241461893164),(435,16933632420999),(436,17411174394527),(441,2310247085608601717892),(442,16317984118956),(443,12806297577106),(444,16655125670067),(445,16654588274322),(446,47532588),(447,16655125669522),(454,16791486146613),(457,2003120250418372100),(460,108737),(465,8812407777735821),(467,32931145365),(471,32928516757),(474,8810547236905101),(475,17548074106521),(476,13215385854016),(479,10915891057019926),(481,11842739051140),(482,64317079),(493,17548611246751),(498,8316592448919611),(501,8315629300946989),(504,17209048799898),(506,14537616327732761),(509,28507736741),(510,4512204079790135),(512,17626477194911),(513,14458252261035),(514,5282589130093533228),(515,14458251208363),(516,14113035854478),(517,25550480554),(518,24474839065),(522,8319207421321860),(523,34157469888),(526,28491950096),(529,605617924223379307260442),(534,12389944682527),(541,34426681015),(545,2328115573560241584148),(550,8950597801247295),(552,7259960828305030),(554,6768205737049151),(556,14872042625189),(563,32677140652),(570,31332872405),(572,34291942063),(573,7472301440264725),(589,17486885510315),(592,2001853407536357385),(607,22279223282185),(608,22279225379332),(609,11406619798702596),(611,24199113351),(613,32809265869),(614,14872049166469),(615,16314620021420),(616,14595962014340),(617,15695473642116),(618,15696547383940),(619,98868),(622,25807880223),(629,17350253717676),(631,20080191621636),(635,32132126375),(637,31326309001),(640,15970888681608),(643,6838846670838916),(648,14320666989125),(649,159988155904495676700947722610826),(650,16108059989642),(652,88108),(653,8422282870464655),(654,6766277536264209),(655,20217631886863),(657,12530075127439),(659,5984022775561750540),(660,11688643994617868),(663,23667754636),(667,8812407777757850),(677,31729223308),(681,11759150178276422),(682,24607800986),(683,11759150178276366),(684,7444458926201937422),(685,8423454733579402),(688,14388849351306),(690,8809791592407183),(691,8812545216427151),(692,8422763500478607),(693,62496963),(696,31998451342),(703,14252499100335),(705,14252497773196),(717,3908837794910724),(721,17694791139519),(724,11969020535539732),(726,1192300302709817137506956),(728,29046966420),(729,34013014676),(730,8881333812947096),(731,16799417837709),(735,16240926607500),(739,13449243308645447),(741,7258857692535430),(742,521768674109606529341637291542),(756,45656344601),(765,32677665966),(767,2632502609590208460812),(768,605617780109430599202316),(770,3176703176267339912),(792,67215513),(793,1154648567740374532),(795,17338552350745),(796,151333),(797,1024624332264245038084),(798,23932512403),(815,20274395483140),(816,16447085301389),(817,32944007348),(821,20080732949013),(822,2630971278991797024780),(825,24199113355),(831,16860476164749),(834,28642218644),(838,17487962428086),(840,207685),(844,25543126155),(845,25550470809),(850,8530729728574626),(852,31870799048),(853,6849983777411741756),(855,26222869534),(862,32139748506),(866,27291900075),(867,8812479994763946),(873,14596634151561),(879,4367838968524921506),(884,33885100204),(886,109264),(893,4619053666161186876),(894,4602202692574348450),(901,34154060974),(902,16448965138058),(912,20218437193225),(915,213789),(917,6836922120737924),(922,2309344500429298928772),(924,17626478006984),(925,14539958832102417),(930,8988741414250158),(931,17212950832818),(939,7259960962522765),(940,49114783),(942,2365785828814457495202),(944,8174892483678343),(948,16380783058595),(949,33887201460),(952,31998188230),(960,62490254),(962,8142461598002838),(964,3429327725530789010),(965,14113302413336),(966,25855734098485),(968,2310249035521357362),(970,27017948308),(971,1182883854808692582943),(974,1792492404809806188676),(978,8882778939152538),(983,17418830575277),(984,2310320029996973116),(986,32812922551),(987,6697905176271007),(988,51304504891),(990,215893),(991,5552840766824147476),(992,7402901781444267),(993,13378874294458428),(995,31327619725),(996,2310249454285904401),(1001,16315023723140),(1007,13449243308649582),(1008,7425738431041672204),(1010,13449243307596862),(1011,33607466643),(1012,31870261420),(1014,14521833117197),(1016,28642194053),(1018,8879675265810463),(1023,2162420404225456293018),(1024,34279874207),(1028,4512205959637557),(1031,612710046755684241661043332),(1034,22279761463817),(1037,34291942078),(1041,33887184549),(1042,31192879752),(1043,2328188371679147542668),(1044,211839),(1045,16309915047562),(1046,67211921),(1047,8879677144858649),(1048,23123008137),(1051,203529),(1052,207625),(1054,199463),(1055,199439),(1058,207631),(1059,17342319854141),(1061,8744173075476),(1063,16452051345033),(1064,219933),(1065,221981),(1066,8319476780027949),(1069,201509),(1070,21380014731),(1071,16245362612881),(1073,4620673727434933407),(1074,25952075418),(1076,203559),(1079,7330466882428973),(1083,217901),(1084,20080191621641),(1086,8988677133917858),(1087,14317310190089),(1088,12806297577109),(1089,16455825725612),(1091,17349179200172),(1093,66976494),(1094,215861),(1095,11424001589),(1097,211767),(1098,17548612031647),(1099,215863),(1100,211771),(1101,26268053304887),(1102,4511214117229502605),(1103,34407002261),(1104,1182846661761867471386),(1105,32805067465),(1106,32805857940),(1107,199487),(1108,208709),(1109,17078463038),(1112,10317556886820389),(1114,45664479769),(1116,201541),(1117,203589),(1118,34288006815),(1119,7444245549811274778),(1121,213837),(1122,17551705863839),(1123,219981),(1124,211791),(1126,217935),(1127,2310318856791941137),(1129,15969948344968),(1130,7190004537305741),(1131,548792224456107534854156),(1132,219989),(1135,7498148007314492438),(1136,7516303143849202714),(1137,215929),(1138,7083676930625537058),(1139,7081983121665035268),(1140,17078462996),(1141,1016519721563463126084),(1142,4512127327263090858),(1143,17350253728940),(1144,13081846046381),(1145,4258765695984163492),(1146,8670227165942407),(1147,56728209),(1150,8670227170405511),(1151,25953123990),(1155,29046936197),(1156,2309719622689511953),(1157,4510436548685929092),(1158,4620673727438085794),(1159,8812407778810522),(1162,13449243307568687),(1163,15695473642133),(1165,11759150178277958),(1166,1211282345517047767194274),(1168,17546996429457),(1169,34291936943),(1173,34274632863),(1175,26488166565),(1179,8744171510289),(1183,33876706961),(1187,34013014681),(1188,51207214),(1191,34291943105),(1212,34013021889),(1217,617697189192352748854124687),(1221,12805624387215),(1222,6697835918612127),(1223,25546276491),(1227,17207031053978),(1231,6697835649908356),(1232,33605645983),(1233,34426680991),(1234,2327141174671534258206),(1235,17693038444175),(1236,4582000870678620181),(1237,16796194261652),(1238,14044990863981),(1240,66976472),(1241,34274623126),(1244,8950050334534318),(1249,28639834772),(1255,3843905729190507153),(1256,27963236999),(1258,26130198591541),(1262,3699788614818142854),(1263,8737996962830),(1267,4511031954267665),(1273,8810552217646221),(1274,605618032310941012221466),(1280,13238136806599193),(1281,605617491527142007141914),(1282,4617890169050134573),(1285,27970078361),(1286,2337771995333992209066),(1290,26130613836347),(1291,16240656586797),(1292,4512200185372177),(1293,17546997218948),(1294,8354669894144648),(1295,25953123982),(1296,2291071081117939226),(1320,17411172293279),(1323,4511002735713009295),(1324,16245767637147),(1325,17213205045),(1326,34019330604),(1327,25814925356),(1328,8811953023513),(1329,34291938975),(1330,34007774879),(1331,7444458927812550221),(1332,460276575888292072804394122),(1337,11056284949313066),(1346,66976457),(1354,26130613859373),(1361,26267918573103),(1371,605636479969877387927057),(1374,25140474510),(1377,1840990801943611913),(1379,1182384384219665763208324),(1380,51304526927),(1391,16798209906888),(1394,17626196957851),(1396,11292399653),(1397,99007),(1398,18147180548612),(1399,34013021848),(1400,27832180383),(1401,17616384369796),(1425,8813154168373),(1431,17626465138335),(1442,17205013863071),(1445,17618136293023),(1449,17626208770733),(1450,8316386023398028),(1452,32805055129),(1453,27824827531),(1454,7262022815260301),(1456,61971139),(1457,4473923436836378),(1459,8388202045202079),(1461,27419025549),(1467,17205419660447),(1473,67215053),(1475,8882777329342618),(1477,4401715324812025873),(1487,25945781401),(1488,21380802696),(1498,1182864468749251662913679),(1501,3501490389229841540),(1508,2273262576593196889238),(1509,3175539957498389006),(1510,5216919218313740),(1511,10488934797694479),(1512,25543127694),(1513,54345361),(1514,1182846662792788582924),(1515,6556273527832214),(1516,16313948932740),(1517,7614484743003789),(1518,4582918419585228352),(1519,8880504743975476),(1520,1903498149665244517510),(1521,16455819415183),(1522,27702433451),(1523,34410954816),(1524,66684561),(1525,16455824414892),(1526,28639844517),(1527,55937205),(1528,34142510222),(1529,51304528494),(1530,8812892550681),(1531,28501420683),(1532,6849983638758520373),(1533,25855736473688),(1534,23124058253),(1535,26268053304879),(1536,14661452909209),(1537,7472512983427648),(1539,11978432912009),(1540,2180467728832252893713),(1541,8812901214779),(1543,28103220877),(1544,13491065852421),(1545,33885083301),(1547,12815647305127461),(1551,3501490389229839492),(1552,1660319464788862988),(1554,28501420679),(1555,4294123575326563882),(1557,5851504204314),(1559,28501427861),(1560,33610372250),(1561,3068292482136298511),(1563,7473129860442765),(1564,14320815146638),(1568,27425588877),(1569,16105367230093),(1570,17205419666067),(1575,1968079205579958332047),(1578,25945780878),(1580,14113040055953),(1581,8564396093171352),(1584,16241463478317),(1586,66945695),(1591,1182847580272982011964),(1592,14654327004749),(1593,67213969),(1594,13080902530100),(1598,4548263257005961876),(1599,17620828235917),(1609,18145167022601),(1612,11687544482993197),(1613,9019316742717485),(1615,3699591022661129),(1616,14250881662618),(1619,15864998453),(1635,8313149345257996),(1636,2355858487102379998865),(1637,25953123987),(1638,13423693340815),(1647,14248599954056),(1650,3811454284452924240913),(1661,34397530128),(1664,14864787777681),(1670,17620019797663),(1671,310076303416028466791327756),(1672,3843905110715216529),(1673,2180396942353668053636),(1674,17551571906207),(1677,3501244098625221252),(1680,3212766662235806251),(1681,17551030304401),(1682,67214993),(1684,66433217),(1685,8597103466047533),(1686,25953132195),(1690,9018900389847597),(1694,5316995104567464966),(1696,17411173078170),(1701,16386434642598),(1706,2310249035252639756),(1707,12803046143006),(1708,3176525659471366676),(1709,1097585026463819270525060),(1710,17349844756628),(1712,3176524833227033096),(1716,8881126447868067),(1720,26745981390345),(1722,8810551814739610),(1723,66976464),(1725,33611420826),(1727,29037503113),(1728,8318034482592301),(1738,18148522463748),(1739,16455824940206),(1745,17413589770796),(1753,66976446),(1756,6039335844072684591),(1759,14824937289707030),(1766,4293628933753561105),(1767,14039614823044),(1769,8989020060222626),(1776,4512343405943896),(1778,7189451020506249),(1779,1197068407468751426499218),(1780,213819),(1781,577218187818277337052182),(1782,16040145816196),(1783,8880849944901696),(1793,14664681457685),(1798,6274522591290413),(1801,16654588274325),(1804,3681280395320780816),(1806,28635650213),(1811,14665353882253),(1816,314952747069953455612269455376),(1853,4257390680574286350),(1865,6904026972940187708),(1869,16317982808109),(1874,9019453372170293),(1880,3176525669672703001),(1886,4402422453604756033),(1887,25953919105),(1888,49888915),(1889,25550470798),(1890,17280318675652),(1893,16040144767620),(1894,13150431831698),(1907,9020688169978373),(1917,4258906361933678736),(1918,16447354001037),(1927,3428939870628241453),(1961,4620071603609303087),(1968,2364359765720039447053),(1970,8881056112503360),(1979,17480564665920),(1990,13836142320775),(1997,6977933679333511),(1998,4295746325535816752),(2038,7259957204163206),(2046,4295746327951757392),(2047,605636407630808374082574),(2055,14038809516682),(2056,26130613856315),(2057,8670227165945479),(2058,33609554571),(2059,8423450695245967),(2061,16248989605436),(2062,25855733558809),(2064,15969948371097),(2065,17004902058137),(2068,25550470806),(2069,4566173758381447842),(2070,13769705029663),(2071,45666839065),(2072,25543124622),(2073,34021169339),(2074,67214025),(2075,17626474052795),(2076,27836125838),(2077,16383207117454),(2078,31998186126),(2080,21380013195),(2083,213845),(2084,917894696594267584400516),(2086,45666839060),(2087,8953285390736538),(2088,17271987721866),(2089,16454879108267),(2090,12186336434820),(2091,27836910734),(2092,33073499286),(2093,103057),(2094,34291942071),(2097,17208099812491),(2098,13378874288141877),(2103,539329297474673006363654),(2104,16039743163012),(2105,2337934901938287379618),(2106,17208109275802),(2109,8812407772764331),(2110,34291938999),(2111,203557),(2113,11841933744778),(2114,16861283575442),(2116,16317171194027),(2117,199467),(2118,28506688165),(2120,27432946341),(2121,201515),(2122,16105367754383),(2124,17280318675596),(2125,2310249176994182709),(2126,34274623129),(2127,34017225417),(2129,89172533),(2133,11839114384521),(2134,31871313050),(2137,131225),(2139,31865277069),(2142,16177315796634),(2144,25855730413081),(2145,66976409),(2149,34021169307),(2150,8918925657080994),(2152,24607800974),(2154,31729752772),(2157,105161),(2158,29046938245),(2160,109185),(2161,56729289),(2162,31602362568),(2163,34291936927),(2164,10915272581729305),(2167,25144671886),(2168,25144671889),(2170,16933632422535),(2171,131273),(2172,28628559496),(2173,25543128217),(2174,14313149501455),(2175,7614489052653700),(2176,6633810855835492369),(2177,4582425151189889678),(2179,13449243309407287),(2181,16314218419850),(2182,66976469),(2183,17078463001),(2184,21381067406),(2185,16103756617357),(2186,26199330942489),(2188,17350252669128),(2190,13214578671640),(2192,13483184410629134),(2193,17078446617),(2194,67218128),(2196,31192879769),(2197,16249392306884),(2198,11839786261130),(2201,14867203697812),(2202,13449243309436014),(2204,17626476149947),(2207,51304528463),(2208,7047339143139972),(2209,17557083483807),(2210,106697),(2211,7189451021032068),(2213,3526197834648003337231),(2216,4511724119042580),(2217,2310319543990651966),(2219,16454885153966),(2220,7445551224578154575),(2224,13449243307570735),(2225,3500961729889246852),(2227,3826384948061870212),(2228,16864778488452),(2229,16864778488461),(2230,14596633102989),(2231,33191962760),(2233,16454879106703),(2234,17419646114477),(2235,29031213191),(2236,16383207118025),(2237,17556546616507),(2238,11839114910340),(2239,17351061129396),(2242,33887211188),(2244,3898511326529268870),(2245,16787449358901),(2246,4620567072915646524),(2247,4186637457917813898),(2250,5119330265588572681),(2251,3500820990655270020),(2252,13449243307572271),(2255,16455281774766),(2256,4582211977324295192),(2260,8599858832289938),(2262,16243745966220),(2263,8881333809006232),(2264,31855302285),(2265,8599858832303768),(2267,8881123489834648),(2268,17479214624280),(2270,16383207119502),(2272,17479212527120),(2273,16796187963538),(2276,1182883855360608745560),(2279,16315023723157),(2281,17350255041204),(2282,17350253701299),(2284,66421401),(2286,12117487982637),(2287,16386971770940),(2289,29046950533),(2291,4602555018545043646),(2292,8812892548628),(2296,8388131031955086),(2298,27417975433),(2299,14045251968653),(2300,4546183178677152280),(2301,12527379213848),(2302,131285),(2303,9997661137810452),(2305,8810965062721677),(2307,16448965925035),(2308,11841665309322),(2309,3427665659994854924),(2311,3753198628265556013),(2312,8949636802314815),(2313,34416467661),(2315,17556679805063),(2316,8951012270366371),(2317,27431622797),(2318,28494080651),(2319,7297072978272909),(2320,4258721903255246349),(2321,3699789372880132742),(2322,7330053753970733),(2323,26212376607),(2325,32946890917),(2327,34426178245),(2328,16447756654218),(2329,27425327757),(2330,31863166629),(2331,4259643996797228708),(2332,16241461893165),(2334,1805847368189449441418286),(2335,3500503850672786564),(2336,17349448419532),(2337,16860746704530),(2340,53818001),(2341,2430750301360646),(2342,32123213455),(2343,14389802781321),(2345,8950045889560593),(2346,20218436406790),(2347,39489129999),(2348,14037734197265),(2349,2346201817042747686455),(2350,20218436406793),(2351,4866107376249082886),(2352,6768202503454263),(2353,22962928639502),(2354,11842744557709),(2356,18144093278724),(2357,1903479536090854473231),(2360,8950044010512415),(2363,150281),(2364,20136956529668),(2366,3356741605425482884),(2367,28360124552),(2368,11839114382980),(2370,17618139177135),(2371,16317171196587),(2372,8986886527348377),(2375,34426181819),(2376,17618138128559),(2379,1570500051329181030408),(2380,6904026835098589276),(2381,129729),(2385,66431681),(2386,12006683782993980),(2387,33878804121),(2389,52790929),(2390,17343520503839),(2393,64072388),(2394,25140472974),(2395,17414266386079),(2396,55937172),(2397,25953123993),(2398,41756302),(2399,26268053302831),(2402,106695),(2403,3609647075588865567),(2404,27967176334),(2405,4511719954344473),(2406,106185),(2408,34291932831),(2409,25144671894),(2410,27017947271),(2414,7083486392946823),(2415,4402422449830132796),(2416,17557479561867),(2417,1774153430327532486672),(2419,3357023152484193412),(2421,2236278699173792523402),(2423,28501960856),(2427,28628561029),(2429,17350255012005),(2430,1116363234379524927198340),(2432,4294124750164023974),(2433,34426714860),(2435,17350253717708),(2436,6202088480580111),(2437,7189454645172868),(2438,16311526185131),(2439,33886689996),(2442,4601073143009588365),(2444,17626474049183),(2446,8954181571671220),(2447,17350253713588),(2448,33887213236),(2449,16108462350986),(2450,15971962423431),(2451,17349177612459),(2453,8809174861949587),(2454,32528492181),(2455,16311525660298),(2456,27295046827),(2457,8315625251559953),(2458,14664681465988),(2459,4403828864796645421),(2462,31863167139),(2464,6132957785692806),(2465,8918850212022933),(2467,61182115),(2468,17483789331606),(2471,33887185059),(2474,2365748992359981996706),(2475,17416820206228),(2476,6849983639563840060),(2478,34157472448),(2480,55942801),(2486,2356471999337510821538),(2487,4566454887348279497),(2490,27835861128),(2491,64072340),(2494,22825489696785),(2496,2309561166894157608074),(2497,67215049),(2498,34288006839),(2502,14863981678613),(2503,195441),(2506,106649),(2507,55939729),(2508,56729293),(2509,62496461),(2513,34157461657),(2517,7614489037970058),(2518,17349179168931),(2519,10278585284708868),(2521,24201998485),(2523,55941777),(2526,6767516929038400),(2527,28642218677),(2530,14588969297037),(2531,31869743317),(2533,28329634738231),(2534,17419644021429),(2535,49903267),(2539,28641145477),(2540,14940098106510),(2542,4620001234596689965),(2543,3465320772823968302),(2544,3717734298396688445),(2546,13218336768052),(2549,17487962431158),(2551,26737793322511),(2552,6849983777409644604),(2553,17556546614959),(2554,11979107934351),(2555,4582425417591062586),(2556,12390349482628),(2557,17273598859435),(2558,66976500),(2559,34414080657),(2562,17273598334602),(2564,35437419017),(2565,7332460547608709),(2567,28367202948),(2568,12805221734031),(2571,14539958832373262),(2572,12803069782666),(2574,14595554095751),(2576,14044990873741),(2577,3771846210603000457),(2578,9059726754930335),(2579,7259957204163209),(2581,14539958832373279),(2583,10505161318356519),(2584,20080193718788),(2585,39222266389),(2586,31998188174),(2587,34274628767),(2588,4638618518221577352),(2589,17486880005263),(2591,66429121),(2592,14252499372172),(2593,548792224456107522533388),(2594,17626196965037),(2595,25144671897),(2596,1163698193149439382459524),(2597,24607800977),(2600,7188076605747213),(2601,16313948932745),(2602,4620675452405375663),(2603,32805062809),(2604,14388858017933),(2606,5315868105148994566),(2608,131265),(2609,78465),(2612,130753)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31643,get4 s31643 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31643 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e884617887ee59188691fbd96e966996507ecbea3158aea00287ae07e98f2641838286d96c664241fb2a781ba3788eee0d0a5ee2fa8c562ba800a1fb977621e8fca4988e4e217999e07ea0b654d485f0028382591996686d96c665a41fb0d0800a667a1b63ca99a20ba989e30e818a07e83d9213d64654645e3244a1a2760822e08981ba4f8a09104ec34297b800a4fe93fe17899ed040e3b200281025bea3b2002975e3bb813a180c1365d5413b002a3b204e9752966974904ed6de5d78de65d2a72e5248a9e076823e3859d19040c13a1bb81020a2a3b20028eee180a3b2002884e21797fe498a08e851886b64388639669905217c00a211484f2fa8c56002884e5ff8462498a08e851990a2c59905213ceee002813663c410304e86ee8ec87ae0404847669a59a667422b554a1b655541030d0a5ee2fa8c56002a206249a6921fb81cea1da1f67608d324e7837a08a823a04080c28bb82ea211990e65b964666948473798eee2ba800a2ac90922118f4222d84626f1884e55588572c59551213d56e2fca329211d95666788c286d93be66846ef8ec86ee1f6c7ae10246ef8ec800a2fa8c560d0a5ee1eb99b24ff93fa64698a60d0a206249997aa1d9d8222986c21bb822a7e18dea682413b2fa8c56859a3b20028f5a34d839255e934e101813a0a281ce21e8aea0028eee1f68de68cc9b06498926a30994ae823919a284a1462ab990d1f6c00a180c13660e413b34d8bea315957a073887a3ac83923d693422ba83428ec8b3297b986252b8a1205d80ce28aa6462c5813a3b998926788de6890a331101ceb255e83923d6934234d8bea31583428ec800a1028b3297b986252b81760338a2a2c599ed0d3c4060d3903e1a59696180a5221f6460340f8696942434f101800a585967e56b8eee528834e180883304d9675180c00a244835a4bf93022cc8bda3169776760a1ba8f1a35259a8fa23af8eb63c28cba14085b1101c00a10195ae40f95c65678de67f58e169c195b1101e53600295fa585967e3bb86025948f4222da2c2498a08e851967659aa59a9cba1b659c946259b81da10146033ac87c10c2ca321808309195c34297b9a35180c60219587a620c4837868822e06e88e276087aa0d686962f6a35e8e197768c2a10a86ea3c6168904e16d862e36f8efe1e5483300288329d195ad20cc00a0d688324fd93f2685991659e8eee68d813697b9a0d20ce746002965258580fe106d25246ca14610647d32be97aa687465718088321a58eb21ea95c257195a23bb8f3223e8ea21f4923e4148fbe377865520cc8fa0028eb25be975a5d78f323bb8ea21f4923e4148fbe3778692195c47a980460318087e61a587be1f686561fc877a1cc47f3598964a59196291dec8ee760a3863a4a3f63cc87d248f90523ef8dde1fc883244d877a584483389f96411fcc8ee650822e8f8477b591a27e595a59a596465723b9d825ab964e599962e30f83823cd86c28dc80fe84d873248f8b828e1912644c877a5a4a30a99087f2116a59a38286551fbc00a4eb939659193811f9c00a9ae9eca410a3191f4cc3e3554603180867b1efa745180c4fa18088d6205a36e1cc4603002967e58d8ef65858136106e6ba59d430b0c2841a1eaa74511cd9b20029a1603f925246ca1469ae9a11106c472002860258595a257b961258b962a43288b60e2867a106460311c87a6180467b3a4a3861cc4603002965259e95fa1f4967d11cc00a11c8eb218087aa5be46031ea8eb200296de5d7800a3ac844a5d6447311c8eb256844733ac95c2571959e112cc3e3a88d5648f905237997e50c2c30a18087be19e441f112995264098520e083421cc8c3e1918dda97b95122ba841e64e8d9650c818a33699460ef8b0a701444b0d08bea9a487328fe864611c959667698d219f88a6254844911cc34297b8dda3bc8c3e3a884721f983823cd80fe84d884648f8b762dc887a229917e5e89d8262e937a285822a63147e7553988e67394326748b0a67144733a88c3e86d84720e0884622998ad19ec30a19e47db56995c6568964656a467b19e86b71ad963257c960e59287d322d86d73a884191adc6d6584962a1ad961e86d96191b5d6468fc966257d88c2106467b5ab960a593966658b8c3e0e088a619dcea221146039d1834d040d85a61d810260e434f00296525859636591967d0c2c34e1ef830913bc6461cc43f786d97710c2c34e0c288da0e4943e47f99969e78f1214183f6138c64697743f70d583f6228444b2569f150fde5de2eaa7322daa7565c38e568f1a3590d3c3f60d38d3621ea6ba0029eee7b2840a1069a0e04d9915106cc3e3d8440b0029eee646813668444076dca4c50c2d5c256995c6568830a56743f7002971a5b7975a5d7830a5be434f002967a58595fa58d967e0c2cc3e3a888c2749a20d0bfce923a796b20a242e701980fa93b90f107ec37a0ef415b012a41104ec3422cc8be25da40ff30fa0c9027cf3254a400b0fd8009021cc3230e82fd) (ReplayFast.packedGroup 6 0x3679ca63e8a78e5f595be72aa59a378955915ecd728bc447326e800a86d840f0fc95510f8d04285986d50cedca607ecd9a36799f9040c0fe02f800a0408bea07e8c560a28aea15e833a5be974e0be8bce3aa81926158d9ea21433b02f80fe040857a07e8bea0a28c56149800a11c82465f48b222c4833a0f8881a3859fa6641840e0be90ae76c9176617986ea1185e26ee819225f8eee65344730a28526070841a30c800a11ca59a178a88e52d990a64398f219bc38220d45e32068e1672a44730028471106c00a106457b07e828a002a1b611cd4b6641441b061819255541fb2fa85260028b3270ea6ba106a4925f4a6c29cb974a0d081fa42ea5ee2068e16071a1fe0c0901e5eb841f7959caa14f9ee1106cbea9ae85268fe800a10681c210794925d381863679ca63e8a78e5f595be72aa59a3789751107c5260708bea9ae9c3a07e86ba91ca3ba9e3a111106cbea9ae8526002a1b69cc974a554868607e86ba2068e167ca41fba2381f9040c00a5858eee20c8102002a23a0028bda316852622c9616518813a06186867079c723c5966e3679ca63e8a78e943a36672b871670644078568dcd04ecbda5fea4063e5a385040c00a585967a30f8f323a8841a3e240ff03f81021ef8892040411f3688bfd03fc0fe58b9712002991a1cc800a646a5764e487aa63ba3b20d0938e97b813903fc0be047873204787be03f413b178841d03fc11e1918bda04e8526599947a69481865ab8ea203f9aaa49382ea43b8d9a1a1a6ee17d857a9908e821c491de7dc43f7300a3fd04ec11e1cc811e10183f604e87be1918bda10183f614995c64c9932251e943e66581868b1a38686ea6424778d9a72944078ec94ca57143f75e2a5765ab413b04786461498f7604ea57652a818636683f637481c2729413b3dd864614995c651e960a665866e8fea38699091de366895a7c9411f002967e002975e04784061bb813a1f644070028472047ceb2101a6ba10240bf02f83ee04741df2f898fa452411f02f811e94d81de1eb86d51dfe1b655443cb5558c3a20d955a96695510cdcb3244e41df002888a1b5810200283f22208ef623183362fa8c562ba837e312800a26e88564ac92aa5558c3a554a59a5568de24ef81de285a8560f2a2a63f292222de8b8626d926249997f6470912e3a98e9a3cfa0de1df46d700289ba0fc94611a5dbce0c08d09047c0be04788961ef811e1a5873219188591a5c11e28c83f21cc8bda19194761b5887a22e88ca231945e514945a1a584fa20586e28d990468e985a5225c0be04787be04788930fc84ee51e411f047800a222c9ba0fc94f9047c00a04090422228c3e8fe828a0be811d222c9ba3fa488326e95191b3c3f254645c70028fe9040c00a26ea4e102fc0be94d810200285c69f2800a0c245c702f81021718602002a0b65d245c71b3800a1718eb222097a682da76e67b800a6778c3a667838220d99e1220c00a52f83621718eb22f68b320d6800a2208f0a2228402555956654d8c3a0e088369669559222e13e5778dc23429146222a766839488b2628b168954883002840255446cf0a286ce21ae0b6217800a67b46cf21786cd20dcaee510481b3798de262647ef9fb99a51b3c00a1009565180c00a100949102fc10202f8601138cde6378984502fc0be1388732197c64619744e302f84e21cc864610094a5138c73202f8646891840252a40bf0d884e21b38a32206873202f99291b3c4e21b3873286d8646376a59a2ba8402718478b191a6ee8e18ce6263a57a5f09d811b3c4e2100873219194fd138c3621388a321e287ee1cc80bf239a59a82d835a34c83e63ac883608e80be1b38efe6ae47ef1e283621fb84029778646966952e591954a236839250f91fe6658f12034884713e88a11fbc4021fb478b100884668c878a1cc485f3bb94c1211c362977864655c47ef13b95951e2c8e67608eb20d8864620da38655294ea3a48bd63d08de66f0472f54b964655244e330f872e86d8a32100a2461388eb2432837a82da59a55395825628bd684d8b8a501472f100a2461cc864655d44e330f83621cb84e28e0954e2f5a1351cbcc3e236839250f91fe6658f1203484fa1cc83621918dda8e1a3822288e922f58b026378d9656042d30b4a3511accaee1ac4603040800a0d8a6ba0a283227b28ed60bc9db50c2c40253e41030408309178c8ee5dd434f37b8af20769ffd040ca32002834e8ec8102178975e180a3b200297320e08bea3158aea5d2a59a86d97525b1974d180c00a8ec8eee5be86022fa8a323158aea2d0800a8ec8f5a13e93324cd974a82da7ae966a1b652497525d38692050a1f21cb834648580129de9a821e2836a4d5472f00296fa5d28f2a0ba818a30e800a5d28f5a4cd87ee444909246083be293837a5749a821af872d1fbcde22ac8e76073887a7c68e69178ca3252881fa0a28a32528a3b21f68c322fa8c562baa3b200294b663c8382641a59a86d990e510990907ec34297ba3b2002813a)) (q (ReplayFast.packedGroup 6 0x22290264069595227d02255848977da9e4a1c49da5224c63e80b45c31619df916fc5c273c85be73a45c31709865222d5664029561034c236034a025221cbb23048ff1018c06203d42830a09a71034c0d208d4883845a85d21ac2867ec485f174a4a9216c612360885507ac0b209781e9215c57e88948330ab859a07047f39f790b210f47e70538a3e02e9a791f6d49219f96dd1f4d74a96399ed1eacac68b9478b361a1291dec77a93581d207895591ded4925d481da5b746ef14f9cb11b5cd7699881ca14846cf5d38d965d646b7998a179197e56629e8dd9180cc863288dc9178d31e99744730028c3a30f99f9102c9ba5d6440726e95ad0fdcc3282691b63de90a649283be301a6b10bbca163788aee0bb43e330f8d9606287d10c2c00a1b397190bbcc4647091964988b8e2a940ff0028a3a51840cf0029492062974d02fc0ce0d880be44f80fe02f80ce76e82f28fe800a047c73264440ff02f80ce0d8811d02fc10202f80fe40f813b002a7c903fc0be04080ce002903e0c240bf02f80ce040813a03f41930c6a7f2995413b0d8852640f82ee0c88ce6101819204ea76e46a41930d8832206482ae376419314983620c89c3a3398192149942e9189caa0fd9ca5064c3620c8800a06483e10fdc4ca38790a90f8e76e82d99dd0bbc2ee0f89d760fd828a102852676b855a159853674e979a759809633f8166819a5cd0fdc52670ea6ee74e8fa21569dad0f8d03e0bb83e221a82890f8c52670ea5720f8a8b237640ff033810203f80bd04ec526153a4729a18f5aa0240ff0bb836240f813a0c8828a03f83f675d84721029dad11cc526156856614d9d3a5e6a4ca75943f740f85261ae836204e828a0c882ee0fd840b3e886b50fdc5ba0d883220bb852676b83f649784b612484b27689daa753807a6d243f70d883220bb9dae0a29d3a1509d66183a1a2217840904ed03e0bb83621499c3a04e83e210180fe0fda471101cbda2cc8f9a3e8a78e959a3860b58a6e10143f740f85260d8813a1f0903e14986ba70e942e183a1a10f8e6ee3e886d5040c3e21f980ce040873202f86460d885268929c3a7978472339a25a72c857214f83f67f49eea9598d7647744731499c3a797a24a95c83f672c98fe07043f7061819215c8df654043e30338362040811f0bb913e76e410302f80ce41084ee4108732410810217882ea0f88dda2ba8402543950270c8c3e064811e0fd43e31498362040904217882ea0fb865e1de83e211c45e31499c3a2f6a6ee17da64239f91de90185e1040c1021cc86011adceaa76d46030d886ee040c52670e904219186020d882ee41086461499c3a3768102339a25a1e2852670e86b51e2c3621498ce6896a6424778b5a91c942e1a78d891dec6461499c3a239835a3ac9d8234c84728e18dd2070a642147942d1bbc3220bb800a22146d774e9dae15c9c011ade56629e85e1180cdd207085e3256a47111ccdda191852670e8bda9cc81021e28ce6896a64214791de50b43e32f68b6a8d7a36e70e8392236943e66591fe3db8816207a3860d5931e291a2fe01688ea48384d5040cbda95c8a7a74e9dae266855a15c854275d9c0282a9d6503fc3ee18040cf03f80be040a53603383e211c85e21cc852619181c237483f254395021accd9a0649ca5178c4722faa49286da73264a8f3254a923e41483f2564950511cc73211c852619181c237483f2178957e0648d9e72945e330f8f32366952a3cb923e41485e296687aa5649525178c7aa547447386da49211c83f255c44732fa8c562baa73286da4923cc952a48f83f2a1595690f8c7320f8852619181c2374844a178946651a947696686b251b43e31cc864686d83f251940cf94d83e21cca3fa1499c3a19180ce0708dd211c8dda1ad94a65de8d9e17846b73cc8d9a54a923e41485e256494962c2949d178c1867294473149834295da5ee91c942e255933d033e1b611c992a11c8bea9cca1b63768aea19180ce1789485033cf3254a923e2faa7323768aea19183428ac80ce541447386d84725dba1b695d87aa661964667044731918dda2baa1b62faa7323cc952a48f905211c85e2564949d178cf323e48de25d944733cc952a48f8bea9cc8dda2ba86460d0a5761eaa2b203395265919541033cdda2ba8f3254a923e0d0a2b295387aa95d90523668fe22faa73219185260618f92379973e62aa47a0e3838a8be80ce8b1a75a72943e30f88731112cd9a36796990f8c6461498472070a8a2374844a0f897be729444b14981c270e866a91c43e319184721498dd2a2881c20f895c21128d9a567869e72043e31499c3a0f8942e71c88e63ac835a4c583e511cc64611ca1b651944731498bda2daa35e19181861a1a1b69cc95b21e2a6420f888e63ac90ca98e8c1e0e3a4062d68a250f8e36e0f887f21de86b50f8c6462f688da3db943e5ed9c71040c0fe02f81020f8847217880860a289ba002888a106837e0be9841178c9ba10685260708bda0028c5a0fc9556) (ReplayFast.packedGroup 6 0x3838a9637391aa12490da7a94cb706ea59a48c4a972a5940926bc1ba32b8cb625c8c8a3b8a0ae43e89ad493d29e40c800a5f3523b48e900606e90164969706493525b06e803201382ce692929e06d91e6509524f40b93dd48ec1ba401a706482923300293d9482c1ba28b80323298cae0138c8a0b39a4a37381be3eda45614151ff002930147ac00a4ad4a9769a9ec2723454f3728a95141ca32329804e16ca4721418519128c54e12851e706e896e25da881470d2921a282ce19c8a312dfca8231445b316c8b7d46ec3b247451b723191553c0c34297b466b19a8f0244c51ab9ee91aa7a0854a78551ab14e856e7c24acb2b2816e036823145fc3f20f492ad45dd3fa37893e1459c7921e38815457c8221e09a81456d8c228c50eb43a9f4a7d58e267d650eb43a8e4638c9f5d43ad0ea7d351337fe8e3e394a0093c0ce36397a00135ec54a7374b6b2da9be215d9ce52dac56e15a9bf52adc5467ac478791c87866304507184860e3c0439b0e685066a04a6787b8b2526be7ea66693051e9c8c20d34103401903a04046b71ad85211cbce467c844533d9801220842cf13b8732951873237695d61ef89ae1ec87a61cb82ce1148a66210a1c20404a676589632891995d1cbc732951873237695d61ef89ae1ec82ce114872e210a1c202f472f1d98a668fe900604084021cb4a6744c9661114cbda8d78b6a2cc98ca40e83863fd8ffa2e98ce6a0c8c2635e8ab62999ba629a84528d6513b21080bd44ce3421aa9611257cfa225749cb2b68ade2728935449c7524d5504727089ca2c94e87405a57d384ca7a4794c6f9669ae92afce8699646ab21b8101011c04e00d802601191250b3c73295195d61aa9d7e9e791321aa87be26b87b21e987328db8dda20584fa141850a0b3810221b8bda2da86462af84020ed8c6e47f9d8656594ea54b8e56a1d8de6230a1ba72e4abf57096ae5929606411943e37988c2a1d9f410b3cbda2daa79e1aa8f6640e82ce3fea2728c28e122af913a6e9513394d95d61aa9d7e44c513b191a4269e39df544cc7be26b87b21cc83ee0fca8d2040886e19194750b3e3660b3a35144ad99a5f851279e7958d448ca8a8d88a8d444c86e4ea41c314981c1442ceb254650ef28595593fbc9ce2f18fee2b9484f213956516dda2616d50eb3879f511cbc72e543885253d472f21b872d436c3b20ed9c0d1cbc72e5654ba72e98efa17d50cb21099ad42bc81a77550a75348f11426c00a594885259e5093002999e21499e941ac00a67e88526684d47243917a351a86d3d1cc3e3d1500f2bb94cd1f9c2521f94a2718f8a25027d00e02744830d78481082c20a0084df71cc8df5228c62e228505f4a398010b8c0460b84bfb2fe97a93c8c8523c846e732b86e5413c22e06ea2c5411d60619f9475409c00a5d7501f0029a15406c42e10a912a4eb4ff30e08f3630f93e93fae22a8084fe330d94053f6cef204d4fcb53e8fc710096153efc00a3554f9300299e93e2e1ee5544f6f40893cd3d8c3622d0a5dd3d1cf360e0917d318cb223184f3f0fc96f9171c5c63ab4f2f36c8f1f10096693c5c3ee3ab4773002877125acb4200282f225a4eff0fb8db93b9d0165594ecb0029a053abc00a5d64ea740599ed123e4221234e9b81a94653a5c6221ae4e8f27a8dd9350ce9e3504e7f0fc8db9393cc0e5584e1b0fc974937dc00a5d54def002953536fc00a5244dbb002974936cc00a5544da3368a6125e54da309e826209c9b11361cc82872481b20697b935fcd7e09c827a6c94d7f71d826a6e34d670ab86b9342d65222b9635123c48e92d9979123c48e3424d574179679351e49a7614d43952a05d34cdd8260f4d2b2c7a815342e4c25c64cdb3bca1d1328caf6a0b4c932be8d9e6044c872f989fd312d0fe6e482766c74c2f3009561303c3f25d64c07100967d300c40259e44ff13f846d2d6c04a2d64bff7959ce217b9dfd2fcdcf214f9ce12e4cb926c8498301a8981266cbf209d8999282cd2a282428f0a3a84d2fcdc9e09a9bad2fbe19a3a3a0552e4db7a14f9b5d2e3dc427289b2264f9c992e1deda14f9e4d2e0c97225d98712dccd762dca619051c0360514b770599bc9155daa26b5855669c4b733d685152d7c53273c4b5b014839d2d5c06e3f69a712d3de4e728853e7b64b4b7909ece14f9c9520cca8220c4af336e92392afce7a97d4aa734b863224d4023008a501298c166161a105293cc26201817a3864a3b7b5a4427274a2b3d396a5289cd162b1a0a5287c00a53745df0ab862a2b18ead031c0c647a45bf16f85dd26dc52606d406302d8061244c9126fb82566c8494b3628e1624da49a252499b09f9b2125ac8f6585494b34a8ad910ee89210e48a303588a124cde561509ee123ac8ea7ef49176d79bb61509b79232c8ca7ec4913093826a6d048fb7459bee15c9ce123bc57272548bb22e9e9923ade4e1509ed9239dce21509cf1238dfb2792857272748d779185427b448cb7b5854279248bb77b85427a2488b))) (q (q (ReplayFast.packedGroup 6 0x3afa56506bc1ae28c4d3302080926ed8cbb0d99dad27acdda0c497de27a974132de0820164cb301b8cb214b852a6a84cb36b5853a6a64caf0a9a15532ac7b21cc8ca71499c39326cc9a157852e6c64c9b6c785466dd488341e8881324e4f21104c8f36086a500cc0329aa4c8b00ca445087c0320874c7f00c8d312fbc0322fb443b00c8439195c0321954b8300c90c50ebc0320eb469700c86952bcc0326644ad700c9a21297c0326274a0f00c8eb926bc0322bc497700c93b9081c032081497300c939d048c032048496f00c8e55041c032041495f00c9215255c032486495300c8e69253c0329b648f300c8ffd238c0323ce48df00ca31d236c032975489b00ca47d004c03200441f700c81f520fc03228347df00c8d491f4c03237e47cb00ca1991e9c0326e946ef00ca0551a9c03232e405b00c80590fec3fa7ba9c6a15a9e151a7c3b6731468b1a29e7214e9efd1a2c56e1529e0908cc232238445300c845108cc23215b857670a463f14b9b51176de5a79f856278a40431c08041169ca3216ca46291c459b002974d0f3dd864cb83ce814450722687d1137de1215a9c650fec3fa14e86ed0fede5e1519c3d08cde6a15a9cbd012cf06109842e246835a1e5403f002823200f938201292ae13785060fe454f5728a31141c03e4e0842e40c93f29a7886e3a89f7a0fc87ae4cc93961b09019137c03e4ab84024bf404b08c803e4e08cb2014802e14184de012831a40c9ab9141cbea9249362012a72e6b4423300f800a4e0842a10b82324cc84de40180be21b88424fc93ae0e49a81137c03e4e083fb8fe804908cc03e00283ee45f92fd012c422014802e10b83260128719074c42a1088a5e8ee8a31056c5a6456404b32c8c8e3b6403f32c8422014802e323842e00f804a056a3fa5798ede1c6415b012895a0b38a3232a842a1088c8e37298c1012c04a25382ce28c842a108a3ba08c98c1012c03e0b38a32012886610a842e20590364f18caa32781d2383936a0568de67b841d310a9036109869e90c86523b48ac6a1f415b10a842e20593c632a84263278e0e4da8de67e485da7a7404b00f82ce28c842a108842e20f804a05681d27069e3215087ca08ce67a2a0a87d074c15a00f82ce28c883e108805200b87de790895a1c495e6767415b00f82ce28c883e10a8422014802e10b9ec677f8712759895a579404b00f82ce28c883e10a842210b98c20129ec677f87162579ee5012c42a108804a1f79e1e14a9e41012c42210b9a4100fc2ce28c842a109803e01298ea056903607486a690c821619441d34e38caa10a8c9e4d78e0e13788b6613415b01298ea0b38a3232a842a323842e4e28dca36687c9012c2ce28c8caa10a8422323804a4e28dca630895640891a9012c2ce28c842a012938e23c88de4d7937e19c84de253884a7ab404b40589520b38a3210a8422253993500fc03e4d79a5a4df92960b38a3210a842210b95d6056850621281869059c1900fc03e153937e23698e900fc5ba4a5804a00f932a08c81d20fe82ce28c8caa10a8422323938a3728d9a73d43fb4a5932a0fea3b24bd454f0b38a3213785074a582ce28c842a056884a0619c51124cf5e28c432b3bd87a508bcc7e8ab41bf00c842a8cb41bb002983906dcf5a9fd413b15a9e09015e3b204e404f002990500cc0320158cb5010c86602f403300c80429559231010c042953803247f840247a403300c82ce3298c8a375a436010896e5f6850500cc2ce010803201381ba19181b506ecca6322854d015d2f2010c00a12481ba3298c8a06f93f60b38a320158dd6508804240e97d24b8a8423248b0a50340571248ca63228689010c49206f81ba00c8056013804208b97a69ffa55a4d2422f06f84924b893f60b38a323298c8a37296c2508a84214184ae99941bf1cc9806408832a32b8c8a1248ece329822e5f4859a4f78dc64b282ce28c81be1a1935a18f459b12481ba3298c8a5b08b0237282ce20b422f32b8c8a1248ece06e8ca625c8ad649f89ae5b091e63b8a0ae25d822e6328dca8d88fe6470859aa1b9f2e7d19ebe1f393b12b5d0220ca8cae32284923b38ca64f78dc60b3903a4d6a01525dc49249f89ae81a98ca4f6468b37296c10cad02228b8cae32284923b38ca6371868a0ca93da0b38a324d6a0167f3903a5f4a842733855e18fc69e7d8432b32284923298dc606e896e00c8976013a5569ba8b0a81c832a2b5862a18f84a2130a5f91a2cc8a1248a2e3298dc632b8ece06e896e06f93da365a5569ba832a1a284ce7d841bf32284923298dc632b8ece00c804e0b38a324d6851a7f39f061519cce80581be40e97d1124c49206e8b822c0924e5f491ea4b2903e48244930fc81ba2e08b0a12493392e0d24e5f4849244a923a2e08ad618f862a3738d5e002924e5f48c9a9134dcf00c804e0b38a3240f81b62a54c9b8ec94164f6449332d82ce28c924e48e81ba00c8ca6015804e3268c8a010903e8ec9a4a5328c5e686831e06da4fa2c09292) (ReplayFast.packedGroup 6 0x2a7be06e52e718983e94b8cb221dc52db2eb8b9e12e84be281453301b853269c852e69b453315185326b5475396a8752a0e52d71cc800a59d52d300296154b0c53a69952a74b09e0215a92a535bcd6e15552cb23a856a73752c32d285464a94ab72ad853e1519d392addd6615a9d2d275c9d62ad44e313893514aed2ba71f8e2e72152bb4ae852e7288e3672a52bb7198e3671752b732b89d671d52a72d29c5614e9c2135bda6e1549a6518fdf1e15a9e21137c63ea30441f10784de151853a70d463f0b3903e374452b14a92a635b836618f9b5514ad2aa14a83666ac452b6b0852a6de52ab74e83666d752a7154853a7584d6f74c852e74b49d7157852e715476b13b895a0b385a24a992aa3e88dd22a18ede35b8cb21daa57227552ab1ec82ce25685a213b917e4a992b619092a94adc4ee0b3895a4a985a20708a829ca52ab1688b6e1cc52a72568159007cb029cd8dda00749ff27f84ce27e515b760821e20f4bf37989cb615a9f8d0f3cd8a456931e37583cd178c60e76185e1239dcf6239856e2fc48cb2328f4b3d2854a15b9e053d2defa14e9e6935edb521529b692fccd7a73d4b4f72f85467be49b72fc88e91a2c9b6058a02a3e68f4904ecb4e04e85461a252a333b90f94a7df027f2853a79e4f5f7329fca15a9e792dadafa69d856a6a948eb6f99be214e9bed1a2c53a70b41cb362880607245131a288e9112cdd2070a8a21129ca5072cd8a3d781ca144413b04e9c5d23ecb6a23e529705992314a4ca82070515f0ae80bd2e9cefa7098ba53c4cf12535800a13b98393c4cf120b381b944cc2460704f1306e8f1260d884a040840285995ed3c4cf120fc96d1429e52e6c54f130e481ba5758eb266590a64c78f111f9cf5a457464791b81590f4c6460f4410340f81010ebc5ce1f9404b01283ad1efc7be0f44c8f1ef89b92afc07e9d7442710991311f5c42a32345ab1f585a9168e3ba168478f1e38abd4a2c42e3a086a52fbd4ba2fb4a4f18e8a4d0b8cb3e0b846cb91c86c9357cd5e34d509767b99ea42599e5407c00a67846ab1aa901d4a0dac26d5453701b853614b854a6b645376b585366be527f0c7876149dc00a21c886664546ab00286aa6464fc70028fc549cd2726a69aa61589aa149cd272154856e6b652736be855a6b5525f6c0806e6be85426a8525b21b99f9493c6aa67a488b53e956222286a948bc7ba1dc514b0b3877113dcd6205584f544cc15e035805934ac0122094c8f3458c8d33fc86621287e121dd71a21d973132acbe2a2b922e4524c7b035a3112e8cf061e54a8b3f6971923fc30201647e300298f1039c96e0398059022c08a639474f33d8015038ccce03844576a0882223fa485080cec61f0408b13b8089042ccaa0b3408b042808a12b8d29042d04282d90ea1088b1e31581f62e78ba22ea90ba42f8a8a3e682026bd87e295b83d604293a21208925080c4562ea90ba1088c1e0f682021d34a8b42f8b1e3158baa1088a9a2a29d8a3ec8c1e33f875e1d283da31e820225d50bf37090bd43ae76e846466b43a866a39291313f3cd3a1a94caf7c59c9614c9ecd1f8cfce108805a25d80a62a3474f01687521ce8c79199c7e29cc46631d39a81160c662199915616045271498cad359c52662145a714985a506dc52606d4d471498d6528cc526351401714980150e6c39a28c403300c8a311e1c5261e150bf42f8a31478d1e228c4c8b3228a3116dc5b628c4e133848a31011c04628c42cf0b38a3148ec5268a350a714990a53a5c5263a55233149a155252c5262524bef2fb8a31008c5260084b731498b712ddc5262dd45df14985dd28aca2a28c51071499105180c526180505f149905d211c84628c521b149a259178c5261785217149a405482ddf628c4f4b1498f4947fd68a28c49af26b8a31415c52641551eb5068a311edc7b628c51e71499881082c5260824fd31498fd11dac5261da51df14997d933fc52633f51c3149a105145c5261455063149906122cc52622c517f14997f90b8c5260b8515b1499319455c52683d510f149910d13cc4f228c512b5aa8a311bac5261ba50fb14997d5436c526a2c50c7149925d28dc52628d5037a228a31267c52626749d714989d5406d4a228c4fff149a8093d7c5269fd4f3b149a821362c5263624edf14991dd115c52611548cf14988cd3b6c52699e4ed3149a6153b3c52698a4ebb1499df939ac5269034e57149a461383c5269264dfb149a2f91d7c5261d74a471498a45330c5263304dd7149a0a11bbc6ee28c4daf36b8a31167c59e28c45971658a31161c58628c45931648a31163c58e28c41b306c8a31162c58a28c45831608a3115fc57e28c45031408a31142c50a28c41a30688a31144c52614446bb14986b91a6c69a28c4dd31498dd1071c526071451f149851d146c52614645ab16a8a31168c5a228c4dcb1498dc91abc6ae28c46931a48a3113ec4fa28c419b0668a31069c1a628c4dcf8ba8a31370cdc228c4d5f21e9155352e45e)) (q (ReplayFast.packedGroup 6 0x52483ee1128c3e9caa16608a90063f6883a1df95564448d96494918e22c422b0ba8356558820252483ee112951a0dfa72a8598aea4018fda08a8ea221b8c3e4448d96494924a428918e446a3fe1cd9552574a59a43b8a490d5c8f2087433381b8ff635a87a5087c2021dc8ee608783325468fda13c433308795663bb8ee604d88c5087c77e1eb821e3dda5c653e8ee602f884254d883a5599552198845a819421f087a6ba20e421f5589566080949246d888a54642030879566080953621887ba0809536087844a0f28a55080d10a080883a0878ee63f694fa1ee833208783c90ccc21e559820220e9562357a21e112421f080883a29395622138e9e84e844a817a08e4899346401a03a44242032f6821e5598202112a13a4d8884d087c21e0cc8eb254d421f4058fba546821e54d9136218926627391c629583565ac8449087cfba08789ce9ae43574058fba3a4904280ea166112421f54690163ee92ae53e80be010886e5588f5a40694de3a1821e4998e92471a03a1128db21a586610cccfba21889ce29587a211242032f68202546a1ce558835a0cc936655586b254d42030d88202a1b890e0e48f662cc918a4d98a321999d860d58845295c3624108a55080c76621382029fe43cb3b983c9295cee60f28ee6558844a5fa99f5293d03287b8db1273cec6087488b1e88889231c7a253e484f54d95621ac8229198cbda31590163ee8e92555951a2cc8b422ba8b0a55698e2558a5c653e884e37b8f5a23194920e4834231b86623ca48c73bd88c68a9a8562dea795116d5562f6a78e364a7fa9598caa5598ee625e821e5248c5630e8aea2c2955a2858a4aa159181087d0163ee845a959914625e95560878d9227394fa02f88620108dee40683923d694de6188a124428c3a3a1926246183b629649cf9bb9016273421f451955630e92ae9bba566028a0663ec9536306838221888360c1955a087a071116e6ee405845a819953621889cf0c483c9218d0163ee913a53e445b9bba566028865e5ec43cb112877223c95663bb83ca37b8eb23d6845a5468d928198e9280e92224899052823886245a804220ea79a53e48f340c8f890f2c3821df83c9116c22a3ac94c67bb95660e48a2e30e845a10695522f9a59a315955a2ba8a163788a5646090528a58ab1116ceb2546832e5319eee5598f5a0e48bd64ab901a21894de49988c2471912e1dd8cda86097f61af845a36c8d3e3a4881e6a08be69668fb23e097ca1428c5638594ba2ec8b2e23c48634068eb2537922a54646b31f192ae3dd90223658c361ac838250a9252492918e471886211297ea20e8dda8fe88b241087725548b0a5568fe23fc8b8a537940250d831653e4863408942a492911a494918e30d8d963cd886220e8dda22c82ea0c494fa3a887ae53e8f7e54648b32baa57225e8a4a36c8a162c29559218d0222f3901213cc7ba53e40572cc84f2643990682da7ae53ea166401a1b664283f25be805664598e2411991913ce6c253e8f3e9b0803e2f68b320d0a166966a73297b96b6401990a87f915a8078302087805a55ea2222738c1e3088bc62b98fee2938d2602f915e33f886213c8626168405701594fa0628c3a218a3fa40c991a28b90063768aea6438a1637892120fc96fa22c91822958d9248287ae1a498da0ca8f1122cd0523288f72073957a1f8486301594fa8fe90326468a2e4018dda2f688b28f188626438b261eb8142636832a3c4869229797423cf4a5f53e8a2e00f83f25be8a5e8889b9e368504728b803e46294361f88ff23c44fff40ca60535ed29e24c854a15b9e11245cf5a3ff453b2458d7a15b853a6e0503b6cd856e6c54fcb15b9c352fcc3420f6862287d438f0e3821a0f6493324c929d23bcbf223b857615b9c2123bc8ee7904e9b25686b9367dfbe64f9fa1192de4e7e79fc676a864aa194d6f6fa9bee14b9be5311c2ae070479b1e68c466a3871e6a74c471c287066a146b300286b12f4c00a3f24b2f4118d39259c3860cd455735b8556157856a6a6464719188533608d6a05647eb00293f11e6dae66a887126a446b337b885255841f32f681f1112c6b21fa947a40e879a51d82ce21c8e9a11247eb00294620b3879a51d887200294620b3879a51d8d9a1fa896651b923e414879a51d97e6377800a51882ce1e6a73611249671fa923e414879a89f94751fac79a51d901630fa7e11e6c00a518903e87b94651acc00a51841030308059027c09e00292b1027c09e4a687ea4b786b204092da49e41030b38d9a21c89624088d4220e89661e68101259dfaa7f48a7a89247eb027929a40fa0ba4af92ea0b38962259a06a9c192c64b38d9e30e8de22bb91d5027d2864ba8c463bd92da49e809e4b78bd60cb89622cb896646fa08e2f4a54620e409f4a192ea4b6927a31182ce2cb896602787ea48f52db8ec92de1aca1b64af46b30b3887213781c21ac92c54a1d03a4a1a16649e528763283ee4a14b1b2cc92da86d87f504fcbae2e78b1a04f41bb) (ReplayFast.packedGroup 6 0xa08a3204a81120f281d22fa98263038ba29e39a561ee9ec9074c1d23d984a21688cf6143890a1808822205894e0e5873a1bd450f16884a2143823e1de8d6e2d78769143cdd21d38ee22b2a8690f2ca320a0800a0f2411315487ba04443cb21c8e4d044c28249d800a01285360f2842a15486ba1438612183a7e62ee8efa044855a7b28ed63669fcd156cbea19485f514dc3ca04a8282154800a35d83ba49d86ba3748c0e2e8910e1eb86122658cf29f99eca8119cae061822a64143cb04a85520a08f6612b85b21ae860224287ae1ee91d90eec7ba154412b1548f669ca929204a83ba29891c214da02904ac5522fa8f6648581c286da72a8b6802228ca7322e5828a45f828200286ba24289521ee812a02492767b28ed696f9d1e0f29bbd0eec552070a72a4a48a6a86d8bea9cc8f664858282002878649c815a0208092201a2de8bd89ee135a2321ee9eca15642831548f662faa13a40c8faa3148ffe33b86724a490323ea8ffe1ae8cda33b8c5200281d21578b3a14c88860a088921f4877a69f83ba697455f1ae90323ff8faa33b855e2dca7069098a9639c841a43e92b919cc90a9e78955157c00a1ae877a08f8b7235b876a0618672287455328c87710dfe41e0df85521579c29336cfa21d6a16644f4897059816232c8745075c1d62254c6f38382c10aec2ba4238c6d2dac00a9f0457776086fd15bcb6a15b857669946e31b898b52f8cbe286e895d32bdb4e7709dd264f9d51246c1f62464cab25ba569040c0820578101175c5d60f1893e5b74ca37789de63879ddd31bc86e4324c632c48b0a36c4c377ed856e79b4c2f29f809a3b44c1b49d8a4d303ccee2e8477f1df83f9302c1866634ba335d8dc92e2cd8a4484b7b042a8c128ec00a015499f28e8dda2c8899d2d3ce16107800a2064b4b2c88b1e2694a3b2f692161ae85a11b7cbda13e91e28db86e21b7a3666aea3aa19088b125cca3a2d385761529c590dbc36e35f495b3598e6a1b247330d5821d159ceba2b744ef7cb856672b410b13b8109137ceb63af86a5042c732137895a04286ca05982ce48684de256810a1b289720b342bf36082bd2cbc55e6cd4ae715885766c7452f14b9b811cbcae6394872d2b9dfae3929f1d297df267ef8e367f2473313b87320b3895a13784a205681c23768a7e47744df13787311dacd6e73b854673e44df13782ce1da8d7640f8dca3b789951dac2ce137876a25685a23768a7a4774a5b1a18c49295c76200f491b37e883d1dac4de2a08c562e782ce13b891a1da868b0258cf61a2491b1378a8624681660b384ee48640d7035a681275c7f686da119273ccae27592b526ece463979f25176c27e112455b99b85da15b855a7cb49731e1809a246e5721cc470b7ce870a3928e2a7f9470b1c29fe123fcbae2ce8fcd23cc2fa0a247eb26e8db91e5c606302478f02d806a03d86726b890651c2ce367fa47072c7a249194c30e23f46471eb9101171c78e8b743e724683e5102c69219443e70d68ba10f4e72a31787724018405075c1d6764871e78d41d71c2870674f404b645804a3769a0e3b59eca0be85c63b283d221099ae0f995622bd9dda0c897ee612a13a3ab823607543e764583d221099ae0f999fa9249a4635543e764583d221099ae0128dda68385c63b282fa7b28ed62bb9dda3e48322318a13a40184090f4c04a3769a0e1718eca64582fa7b28ed67ee9db60c88af6558a4922bb99f9012c04a2c299e9012c3866458eca0129a0e3b59eca0be83d259e83223d89db627390c90f4c3d26f78e4d0f4cbea85191a24648aea84e99ae210911e6c29976944a28668a89b2377923667e404b3b299161fa8bda29583e619199ae0f4a1660d0a5ee012943665d98a21b08dea1e5956225c9a023f991027dd4797645864666b99761b083e62958bda0e182463e48b163ca99fa0cd91020629c910f4c3d20f9464723c83e759e87c227381f23c58f060e1835a8a1891a0f987965f1849a125847a1914a57645884266b88f259e89ce8db92563c549cf3ac8f1523ce13a0f4ceae0f48e4d171d91623c85c666b911e65d87ae27348f36458eaa0be8b423b590421c89dea23c83229ff9561171d9162969a0e29599763d88fda59e900684ea7fe1714a573ac8a55296cb323768b122c0918a1714a573ab8fbe171a7fe4018c8d293c72202f49cf002967a3c5800a5e98c2d23cc00a64580be21099ae6838fda65d8eb23034193024a7f2a0783863b38c26064890a36248c757e965222d967d16ac17205785a922cc5b2128875e1a4488b016817a83147a733b8fa208187a6a2a4863435908a92f484710b802e014927d1dfc41e38b81391c8d00687b902e3a9471781aa1aa2c0a24a8b546b320c8c5d1a5ca8231746837b9853e72b46674a98b49198c6626d79b6e1c39b59198c6626ea87226e846631c187166ef463f1a1868208744f3108842a056445b9c08c250f2c3c6095949507ec00a07e437f18f9c790d5caf6678422b54683565588202)))) (q (q (q (ReplayFast.packedGroup 6 0x2780720009afa03b80227a680d601f81021099bb60248d3209e9742112407f2288aba035825a760402303b802205386ca01c81926ed807e603419305386ca7c9809e7948e4231c81e901fc14e00880ee01c84f27c986ca01f9f8e056809e6be828e2ae825901fc87a24f807e6ed8102760980d03bc022053815a01c862e18d9e9a7e39f2624f807e6ed8dde1348a5d01fc27a250402301c814e1b2815a7c9809e794800203b9fa201f8cde008862e7a690626ed8e4209e90ce0f290b60d8836638e844276b9fd21c0810a064863d008de52000807202786ca03b9fa201f85aa0569f266be8f3a37580229a083923ac93e6291923a2dd9e9a34c9bb609e83c9053c14e084824207b425b05c83d620186b5090c4c66ed9e5243c90c241c82420ee9ca609a8061090c14e1319bb60279e5208481ea15f90b27b788820ee4213000820f2de86b9053de5216e84c66ed80721869e9a92e90ce42d8002027860e16c81ea03b90d641c9ede3588d120539fd238b81ef1329fbd053dfa2258917242d80b6019841240184ca7ef8ccaa188d9e2608c2a47280fa3ba80dd03bca7e0269239027c1ee7c984ca80d40730279f2607b9d160279f260539bb60969e5201980720d883ca0839e9901cdd160279f260539bb60969e5201980720568166000844a03b8c2e7e88cde0839e9a1c9921a0009dae0bda57220e420f0279f2638d84a67ef40ef7c980b237781ea42c907a21780ee7a641eb43c843e7ef8f8e7e8414f0279f2607b8072020809e05681667c99d1679480020539e9a02e885e43390b607a843e2b09fa107ac09e0008785053c09e37784aa297409f03280727459e520008b7a05381c228b81ea13290da7ef9fa225f809e45b41eb7458dde0009fb28de825e2a8800a556414f15f9ede05585ee13a90e2439a0fe42290f27ef843e7e88f8e7ec80eb2a881e901cdd1672986ca16c807203a9bb62de824a000814e1279e9a17e8a1d053c0b2092814e16e860a1819f8e0909e9903ac6ca133807301c9fa27949ca616c86ca00080ea6ed824a02ca812925906641e8b7a92b9e9a18186b903ac4c61b240737ef86ca01c80cb1319bb501cc6ca01c9066027d07a92b83b901cdca66498cba7949ca6649836209280b201c80020278cca053841202880ca7a6a4ae1c990ce1c091ce0b28319032c49a1b2400300083ba6be80021ab829a6ed828203280ea16c82460839d16729814e0849fbe0a781ca7e3429f02c85f20f1a8ba105429b13180010a5ca42139a8110a0c20e74580ca03a85b200086067a680ba1829f8e1849fca16e9ca60538246090c86292e42131328001069d08641b80f503ac4ae00040cb00084ae79480020a99bb6019820e74580b20ab82461a886ae132a3be1268eba7ef9e9a7b78d0e32f8241000c2467c980027f281a67a680ca79480ea6ed80662cd41ef38f9fb1069c00203bc4a629740eb7c980027f28e3e7ec82aa1b280cb13b800303280021259e99032c0027a68d2e7c984f20839d1605686ca21486320598aa633081a614882ce32a80ea17580ca2409f8d03ac0027a6815a27b820e2c482c1000df260839d1600080ea03b9e5205686ca06b81ee319806601f9bb627d9fa107bc94624f9fd27e3863a0af40ef03a80020839d167c980ee6ed82c20ad8f8e1619fa27b7806a9f790666ca40ef130800103ac00203a84d26ed40eb0008d160839d167c985ce02e824603a82c20ad8f8e7e8806a08480ee0d8836676b84be794815a214895a3378eba1f1863a7e3893e0f181ee42c84421c0819266f8e0907bd07e45381ed084c00208380ea0ad8d167459f2617380ba091906641f914e12f815a214895a3ae87c618e9f8e24f83c607bc8d207b8fba2a78e09000c20e7459f261739fbe28f90d609182127b78d0e1b184a2056907a43d90720a082aa6ed82961a383fe00042970aa9bb60259f267ef82461e39fa23408b490a0c2967c942137c99fbe0849bb60a082aa0a5ce5e7ec42837c9820e7458a3e435908a17380ba0919ca605383ae0798a9e0f19f8e18e8e163f98e5a7f4421303a8d827c9820e7458a3e43390b60ad82c2059821224f9f8e18e851a17090f27944213059820e7458a3e41e90f617382461a3878e7e88a7e0a0420f091829a7c9820e0a782966ed84a2084850e1ea934e3838ac627b8d067e39e9a24f80b617284fd143c20e0a5829a1b284ef12f8a5d0f2c0b61748c75084c20e0a682961289f267f4821238e9fc9084dfd22898e5a7ef420f82d9fb20a689ba7ef9f2638f9fca0f2810a40187ea084820e8cf43cb7ec9f263989fd10a6c29a0a886ae38384ca8ef43bb1269e990a6c29216c829a0a883ca0ee84b628043bb0a485b20a883ba0a8829286d83cb16c83ca7e890ea84843cb7299fb225e8a422a6800a2de99dd0eecdda1fd433b0aaa49e1b2428302681c5074c00a10681c2374833904ad8e63ea92a23ff41130f2811204a828200281d21b283ba3299eca3b584ee7f341d30028552) (ReplayFast.packedGroup 6 0x132849a23f407348b804d019c15a030800a0198ffe05685b286d80c6007a1b63ff8072497815a16c804e1ae821e45f80da3e5a02a1ee852614e99e209588e628d8d7a3788c05019c00a3ff8066087a1b6386406705684ca01986a238540c706a82920aba76e47b88122ea80c60f6806676594b1036cfb2865a0663d48aaa2fc86fe1d8a78a71380c901cc01e981872246a404f01c8b7a1c8804d035cafe2f98a0a382409f1328511013c04e01c8042007408300088ba64f88d501fc5a22a0815901bc06e2d585464b0404f86d8b7a0134073a34807205685a22a09aed01cc07200f801e3ffa7fa36a87a61aea4921f0407301c801e01dcf4e40c812a445407300792461ae401f007903201d403b10b8a55007c01e3738f52370a19601c803a02785b206b82ce020877237085b2027803a01c801e3738f5206c81a201f87621e7857501fcdc2865803e01f40830b387ba020800a53ea1f63cf40831c687ae1bc401f0278dc216c81a206b815a1a480820358bea007a2ee08e40d7370815a1a4807200e809e16c81ae0b3800a087801e385881a10088c67e483b276f40830208dc201c85b206b82ce1dc81b20b3883e86d800a4f4408337085b201d815a02787ba3e581b200f895e03b40770b38a2a1c8807501fc96e0f740773708fb616c87163dd8a2e370809e01c8fae3048fb61538a2a16c81b206881ae05698fe81aa2d6762a16645280760fa807e02080da00282ce1a4881901dc2ce25b8c9e002a09e45d80da020407301ca166370807228a85b23ed871681a809e63fa2d60b3803a28b872205680c63dd808203680d677380e201d800260b91f683f844d038cf767788ca260b849e47c888275740d73dd9e667a080e238791f279d849e2209df101dc2ce01d871e0359ff23378abe42c90c28458d2213a898674a86224dc84e1036dfd67a1a0120359de5020deea0209f0d031c62638540837859d727bd9f0a3358cce356880901cd03201c803a370879e0b3815a1a4892501ccdc216c80720b3a1b63708ffe020407300f809e37085b206b815a0b390320078072322814a2f48dc216c815a06b809e00e9032007807200f8c8a05280c605382ce40c803e06c81ae370801e01c904e2498c8a036814a031a1b6068896e76687921e6a0b210e800a23d8c4e1cc90ad053cdc216c803e05681ae0078072322a1b606881b225b803a02782ce0f68c228658d8e84287c20028692131849a120873220689d207584de29f88f67719cda7559d421fc9d69052cbea8bb403b00e84921d09a820e48dc216c81ae0b3922d035d16233540c718985ad00ecf5a0278dc216c81b200f80c600e8d2a0b780d605680ef2faa265035cf5a031839637085b22cfa0ea06b815a0b380721dc40c71248dc216c81ae0b380d21dc8dc216c803e322809e0358bea1f98346305837645980c5035c0d61248dc216c803e322809e9219a8296a903612481b2370a2d252c8c4e8bb40d737085b2124809e03480ee035938503bc1ae45240d33d68392115409f03480ee37085b202781b2190832606ca81e9ca8a6a95ba1b60b38a3a3708ffe0b3800a044c722042c0be040c84266740ef034809e37085b206c815a0b38ffe1d6849286580ee0c797de29f8dd903bc7a287d8bf224940d729fa729034c2ce86d8dc23ff85b2020c1ae02040cb376a72a9e240c33ff801d027cdc20568ffe0078dc216c815a06b80723708ffe0b3a1b6020c00a386821d01cc03a95e9fda95e8622760401f86d8b02286a7369cc801e18aa7b1019c5b206b8b1e1448d7a38c88c9008c392241a1de578a5a60868bb611640030008b7a01c80227f280827e380ca0309fd24108fd63f780660278e060008b7a01c820236f9f8e0329afa0f187727458bea21380d20448045027c0022de80720808dbe7f480227f29afa28788be54683c61dc9d160d2809d019cb7a01980830008b7a01c8082032cffe002821d020c0022de80720089fca02080c340b889d02ec10a41040832d19fd1019df8e000893e7c980821ae84ca131849a12b9fbe6ed9e9a7948d0e02d80662778cca42c958641e888e11b408324f9f2601c80227f285ba18a861e1849d167a69ede0f180ba0558082079908642090d2849814a5e78c6a21f8475027cfde2b48bea2f140830089fca0008a3674586ba1849ede1879e9a01c86c634381ed01cc0727c980d603280727c980227f280822b1809d020c0ee02080ca01c84f20089fca000814e74580c2040a3ea0a38b960e28b16193a1f68a0414f01c82627c940ef03280727c980227f29ca612882524279d15035c27a6ed40cb01c886a7c9409f0989d1501fc62aa1d407301c807e6ed407301c826a729407f01f9d1601c80227f2809e42784b216c409f01c9ca609d9fb101cc072745807f09580c901cc0720089fca1779fb209f90626ed4073032859279480227f2800209f82567ec9d1618a8ac660796ba7e88a2e119402301c802237784ed01cc4ae008c14e1b2815a7c984f2)) (q (ReplayFast.packedGroup 6 0x4399de022801e048897a2d491a2414a57e0449965048cb1e2e290bd043cb7a04099e60bc8c322ca80ee40c804216e80e636c99ee4018eee0fb974a5e98e160388bd64f48aee1188a166678eb265988c20cb8e864efa2a249892660738e9246191c644ba56a81999323c987762f08d3e1af8b9a2fb41032de80e636c804203b903267b90063bb83ee5d297a6038a76e67784626678f5a3ac83926599862230832e3a197ca4999b7e20940ef2de80ee8fe99e503bcb7a03b8f5a3ea8e9245a91a24148efe2de80424d18eb267b8e8665940ef2de80e636c804216e999e0e083ee316a3fa6398c5e5d28b9e2ea8bca67999de0218aea2c490ba0bc80e2285883667ba7fa3ff8f4e01d9b664458e92364a2161b59b2e34b91ae6bd83b60f586ae16f40e72de812a2de80ee67980e60fc974a401810e64180be210999e3f68101044cb7a5518eee67aa2c21b4999d043cb7a1ee8f1d042d99e040ceb265940ef2de80e69ae8b7a3c78b7a03b80e60fc974a859928e3ac9006042990503bcb7a2cc80e667b83f25d2804216e9966043a1664a3a2064018dda64181ce2ba9646379a57e667926a3d6839234d919a61894ae2848aae03840e72de80e667a903204a40e72de83f25d28f1e014cb7a4088c3e01085ba1dba13a659999e3bc88a60e0914260599e6014831219d9905014c34297b8dda2fa97422d8a66a12ea26638440432de80525548e7e01087ba03940432de811205280ee62493d264180be0108101044c0ee40c8121010c0720109019039cb7a3cb80532de80ee62480e65d2a1e25e98112968999e03899ee0e0818601498e68fe814d061cb7a62480e65d2a1e2667838203ba5a267b97a603881124f4a4922b5814f677808620d40e70528c8e03941132de990603b9892878a5a2044414b2de90061c881232de80ee62493d29fea60633b8b8236ea18603940ef2de99ea40880ed043cb7a3c740ef2de98920528b7a048814e65980ee1ee805103bcb7a04380ee5d299ea4f49906493891e0e191fe3a88fda6678fea31f99e63c09669053cb7a554810e03b974a67a8c3e053990649390020e180e247fa2863a8999e37797f20e08f3648f925267291b2677a14668a8dda679414f2de95521e88f1d052cb7a6248b7a048955204ae1663c741232de80ee5d299ea87897a6667909203883820489b0e6398fe267741232de80ee5d2a896410924201487c1043cb7a03b974a67a88720438d9a0008dd2639a84a62c410f2de955206199ea21c80ee5d281d23668002180810e6418c1a8e98ea24009cae0d592927ee410f2de99ea21c8d9a00087ba59a80523509cb26798bda2df40ef2de80e667a9022323840d014cb7a039974a59a93d203ba1e2a2597a66679966038838201499e62f6a76e6778c3a20d8af267b40532de83825e980e24018c325fa99ea40c99ee3d088ae44d883649899de6f4808a6d1801e136805103bcb7a3cb40e72dea05901cc90a40c8ffe9fe8cee01c40e32de901d036cb7a1dc40d70d191f9032cb7a1c840c3698856a6a140af0ed83b2698851501ccf660cc406f01b852e6e5406f15285626dd40672b99b95014c84a539403b73f854a73b401f00787b2013401f003806e06781aa0198a8629d8a8200e80723e68fa236d8daa013801e924a7fa95988463159af6014805a032820a1d880ae0e7891a1e093a224940af1b886a64e8848a3859a9501bc06601c8f9a3e8800e013801e01ba1b602b80c2009802a9fe8b4e2c197a683a80a20e787621ff850619940c302b801e01980723e680c2267806601c8fa295940c300780ae86d806601c800e36d89aa2c190322d340af16886a2003403b132803901fc8ea26d85464b2403b01980723e68fa2401800e013801e1688cb201f88962a181aa1d1803a014897602b8d52048848a34780e61ee839e0308dda0c740c31688b6e1d887fe14a840675e92d502bcfa206a803a3e6805225d8a8602b810e32140530b582e21d8403b014a68e00ea77e1ee831d01cd8e6003c06636d804e007800e01c80c216883fa01b86ba03587223d386722838b5a48740d70038c5d030c00e1a5806501cc00e317800e81a806636d801e01f8a821ae83fa1c88b8240b93d1003c04e01c800e2c587ba0028f1e080400f00385a213180c2003806601c8fa201380d6307838a2a380a21ee865e0c740d740c8066007800e01b8f9a29ba0ea168a44a1328a020028731031c3922418821030c01e00385a21aea44a01b90320198f9a01c8fa236a804e1d884ca13187ba1e7813a38c841e28d8626035a0625bb86be1bf8c960028e0a83a837a031400f40c801e0198f9a01c863e3e88db636a8d920138a762a1917e0328762030a02a95b92325d0800e437928214a85d9003d7424018a2e1ae84ca126879e16e80da5b3800a280863e08087320038cae678836659f8d0a46740db1ae8a36189a591031d66a667996667b9eee2128f4222b832e6f540c32ed8bb23058cb21ae80c228d92e5030c03a) (ReplayFast.packedGroup 6 0xf0c092003857d0c1c09212b800e3ff800e16c8cfa02481e61848e162c48949079c5b200081520798232389805d079cb222d28d8600986a21464153166a3bd017dcaa15c9e55013c992010400f00381e6017804e05482260248eda3f48cf21f286a2138422712b8091079c04e0548092058c4ae00740a3002842d013c05e374a76e003c162080800e3748a7a266400f024800e3d381e60eb844e40c8ff9003c2020588912024815201781620138b660288306113820e12b873e1e7800e199881610e8eda413404f0838b3233c90c601380ca3f488ce74d83fa8568fa205b90c6013803e2cc8bda56fa6ee264889a0b5822610d839e4598f0d079c2020588911054c05e33c8092943898a010405f017804103cde8a14f9c41017c16233c80928a28a7a43e89e63748fd23b69d369438fa68e787f61f28d722d58b92009802a0178c261059c1e03c826a08040f37079dfe0548b92107809209182a226d8bfe4aa80b203c9066845907e13d81e61f183c20e7441737480929438b9204e90fa33285be700841609182a241689b63e880b21a0872a3244417024a50e04e8b9237490fa08385ba05a861a7108416433877e42d8fa2a19868116fc13a2e48dd20248ab614f85be7b98fa21df45bf14fa86642c90c241e9072a049cf20a8820e12685ba1059e8916bce9e0a2416b2448201058c09a2a18cf285b91e6071816205a8dd23f487ca61845632818041024c10202442870fb81b1024c20202482850b1c68608040930b1929202442c7010809215882c62c581c1158c2c60a182010b1c002166872e1588c6e12f8159024c0420b18b2202442c70b18091166cb220104093080809209e859a08040931a19b89020c4d602085ba119408313582ae45f8c4629a8a2e20c80024368082216a0aa017809216b9bb26bc9e967f09e4e76a864a92e8cd243390b611087021c49f6e203a109020c512020853916bce1e6ee9e9e01e9fa516ac27a166c26a71c45931d5912515fc4ae16c456b09f82010adc2b615a45771e5862e15acda208045631588e523899f29158c5627c7420b0028209158ce2a7ed42676eb82666d0415f00d815e15842870a185690a6c29e365829915adf1e09f9b890a1c28609e9bad158e57a32d455f0fc8201156cdda27545530cc82f64ef81910b3c2ce09693be053454f16885562dc444b13e88b10c7c6fa039423b02ea3f908ac6ca99385a1080c00a080822a0c783ee112422b002822a08080d908ac00a08a87ba08e454b40c854787b8041112c7ae1124537966804114bcd3e894804114acbe6010452343e857a1ba42cb00282c9143c00a0a742e300282e1141cbe627e414b0fa814913fcb7a3f1400f2de800d13ccb7a2da44ef2de8a3913acb7a318404b2de8049139cb7a2d344e32de899d07ecb7a07e41bb2de81b9136cb7a29344d32de88c5133cb7a4b4441b2de841908acb7a08a42032de8201015cb7a01544ab2de92e1129cb7a21d44932de9259123cb7a1aa448b2dea4a5120cb7a16644772de8a8911ccb7a1f8446f2de9099119cb7a351445b2de9069115cb7a409444f2de8e9510fcb7a25a44072de840510ecb7a123442f2de8819109cb7a300440f2de87d90ffcb7a1b340cf2de80cd0facb7a11c43df2de87790c2cb7a0c240ff2de80fd0f4cb7a1fb42bb2de82b90f2cb7a23d43bb2de88a90ebcb7a28d43972dea2050e2cb7a7b243872de92fd0d9cb7a65e43632de93950d5cb7a67f434b2de99f10cccb7a642432f2de974d0c9cb7a65a431f2de94910bdcb7a64342e32de9a090b7cb7a59c42cf2de99a50b2cb7a5d442c32de996d0afcb7a68442ab2de99710a7cb7a59b429b2de96790a3cb7a58d42832de967d09dcb7a655425b2de99a1094cb7a59442432de93ad08ecb7a53e421f2de98d9086cb7a58542132de9875082cb7a62542072de985907bcb7a57e41eb2de9719075cb7a5cc41d32de96dd06ccb7a5be41af2de95ad06acb7a24b41a32de8921067cb7a24a41932de9919061cb7a629414f2de99b1052cf3294ca26904acb322c6a119048ca0201041132de800a669410f0508041042cb7a0f083ee0f4410382d804103bd05a01040e72de87c1038e1b6010408b9fe8ffe40c8cee08140430028041014d03228a40432de80e636c80ee5e980e201499ee040808a59aa492677804285990064ef8462073957a66740ef2de80521c88b7a36e80e636c808a3239669014cb7a0398db2022966a86199ea40880523238db9022cb7a0398db2010808a67a80ee67783ee5d297a6038810a6798b328fe90066388ff267b918a667410b2de83ee5d2808a2d082f204299ee0409095042cb7a0bc8b2a03b99de0398db20fb974a5e980e22858c4202299ea81791a23d1999e3ac934665990068f441032de804222d88c204240ef2de8efe2de80e636c8b1e02299ea639a76e20b90066799a465fa999d022cb7a0398db201085ba03b900640c99ee3bb8bd60fb974a5e980e204099e630c82f20379906))) (q (q (ReplayFast.packedGroup 6 0x13190a60034027004801a1ac802613980760834027004801a03e86a20708a6691240130048102006806a2c9802e20c842a009860a0228202183802a178841a02680ae6fe82566ce40af002848a0fc8de20b2406b017801300b8012038a50d004c42a009860a132802e35d860e181802a0068db633c97ca010811a2f9a64a04881323148f9a004402f12b80261a880fa00b8232009860e182842a08088fa093825601a8042026c132050883e12a406b40e800d00bc16600b81c2149a0aa026816a017cb16010402f1a8802700a801a03e820e00982ae8d8802e01a9116028402f0098856320a3620838d8a919809620a402712b81b600b805e0038d8a415817a0098d76145986202c87ba06da43a02b40b3003a81e002a4fe03083ca02c405f362905605e9af66bf820d00bc20e03e802e0ac84b208c402f083802a03e800e12b802e08c82a207288fa0f388ee01785fe3d783b63f2402f12b856d00ac0fa2168e6a36086123d6851608384ae00a823215b82b2003402b184820e39a8f5a36085160068bf608b87d6943813e010401b00a820e2c4802a083802e04581b603e813a00684ae08c413b36289ca2b68ade37c8bae145411736282920ab856500bc02a083802e0ab8116286a58a90f411712b802e00a820e0ab82a600380fa3d2811635a811a01041170ab82922b8402f00a820e00b80fa12ba44900ac6a200a402f2c3804100ac152045802a00b802603e818e05581c200a802e009813a2378b0a353852225c413b070813a12d8d861ba85b104ec1c212b8139063cd3e2378041045c042055815203e818e0858b0e07f81160718971063c15605480fa07084ae2c2a449055c612183a07a01040130048c25054cb0205440130048581054ca1a054816103ec0fa0104153184860e2b741232e78bae27f411b74d86ea50e411726fa07643e910633c850503ecaea8a240f72bd8afa03bc00a0d240670198ae62cb404b03b804a03e40ef03b804b05f80f600287ba01240fb080867a03dc00a10940ef02e80ed03ccc7e0d0838e016904e045a5ba18582b503acb0a01040b7271811a7cd80e502cc21a0bc811d027cbda0cd40930fc81b1020c00a07a407b038a0b6070406b30da001017c93a0f181d1005c65a068400f02484ae017800e024807a005861e12784660484017024805e01e885a020801601a88ca0ab809d01ac092017807a2168082005853a0038002235806a22e80b640a915241d827e03d409f024805e01e885a005853a08083ae05440173388015020c05e0038082048407b017800e07981220208092017800e07981220ab807a181820d01ec00e024816a01e805e20c809101ec0b2017800e024800214e89321509ed203a9eea03c82ae0808e9a05485ba000861a22e807a02740f300085423899ed503ace2200040b379581e602c8002387851102cc00e7919b5e017809202c883279240b301a9dfe02c9ce20a4856902cc0b217b815609781a603a40631668201017c0fa017806208980f2738824a05fc10208040f303c806203e805e00380920408202083817e092818e132849a16e9cea64f9d1103cc22603e805e01889b6092820214f800e7b48cde6088296166a449018c0fa018805e0038226024801a09185ba18682660a88202063830614f80f209b9ed10c1c18e7919dee09bd93e1328b85099c2260188092006824603e805e912826e1a88201091c092003820e0a8816b132812103ec00e024816a6fb80fa127861a04882a208340fb018809205a9bee0069c520039c9a0899c1e3378412258805e6089c4202d81e60489ca20a88d0e08383ae16e9caa92e8b8e35890ce4358e2e42d91724729072110898203e8eea96541e71328091005d0fa007801505ac16a080859a87e8201018c05e0038226608809200085b20c18266048823240a915241d806209181e693488f9091c60e127820e71082465764063000902a454907615c826e127806277b4267089826616c43077268572791426702480422c8826505fc202083824a1839d09017c05e0898b9105ac1ce244405f040805e024801a05a405f0249b22000857212b9b5d003c17e024800e15f817e024805e099c202083860e24441e7097826e6fb417f024805e05f820e29f8202079860e099827e0959d0d079c22605f8a7e0178202003853a09f88c905fc05e070415309588e5017c00e024805e02682ae376855a0548cea6f68a7220a4153000a3be21688ca3918511017c05e003817e3ed80923ec8f5a05480a634084b61a88b4a84ca3bea1c89a5054c5b239a81e633a815105fc00e00081fa0248b1e2a4817e15685b105fc6a2362405f003800233e830607e83c216c841601785a6009817e13883fa3a087d642a8e462d28231138e06a1c18b4a8b343fb00383c216c8002024830607e841601783fa16944173898b1e08c43c300380020c181fa02490c612d874a0f084e21058b1e8ef44e381a8706846441739583fb05e8e6a1a88b1e84c894a3f9881d) (ReplayFast.packedGroup 6 0x11805200e802200585ba01683ba22f8f6682d806700283fe120804a2f68202033809e50c8afa0b28b0a72fa78e920857a371405b00885ba016800a376a59a82d84aa08f83de0c49d060ec9cd5016c0462f6802216e800a966a0b608f83de2599bf20ed9d05011c02200585ba0028045014c02200585ba002a21a011c1aa011a59a82d842e385823e0f79d21011c8c222f8455008c02200ed0061514023040820200585ba008804a00380462cc8bda100a21a00e83429ca839631e928e02f83b601085baa1d820219f80160028b162c2842e5ae9c4672184ae13184ca1179c366ce82e61a7403b002828200e8041011c1020808402005810208080220128042003800a011805a0a0805240c8ffe143a70636493ce0b7405b002a1860af8fda1ee8191011c016040804216e800a3ee88c200e8396966a1b6073828a3f687ba154403b2f98202315800a2c58b0a143832a0b74023040820210081020808042008a1b6002850e50ca59a0b74023008803a0a280423dd81020808016002834284e80e227a80560ae8f2a3a882ea0f8825a22986c23c8403b00880373dd823a0a240230108e9e3dd8102080801616e800a00d80ba81aa70610b8e160089fd650c845a0d58d5e1434023002842e00840370058fda3bc803684e98161ee847100dc0360058fda3bc800a0b78386133803a605825100eca322439256a1b8f66011988a1b6850a23640370058ef2040820250c803686d850d00dc00a84e80e26058259008c04a03282e203b8d963bd8149005c04282d804286d8202010800a0c9801696682c1005c00a00583660fc808203281da118827610083920a3a1f621e93bd005c0425428042002801600897a60b08dea0128c3e0d885ba86d905a9cb8b220c990060aa8aee3fc8b2a09d80360d98e163cc82ee0e99fb500dd7a62439256a1b936645e81f63a28bbe08b87d604991a5008c00a00880260a3802b0108bea87140271008201008c04a408820200282c250c80220104017020804a40880163238309005c00a0058081008e1b60c940170fb828d004c00e005831e1fd80a634084ae12fa1222f7812a108801a00880124d5802a3c2a1ee0d783523e8802500aceb6412800e00c84de1bb9032128850236080a219a8b22080802a6e640131fd80a63408592005a1222f7812a108800e0658ce626380123c287ca1b986ee3ec40231fda1222f78c5a1fda12200585922f7a0b6008402f0fb8251008c3365b58f968d4401700680a604a87f684880160088bde4d5842296aa1f20dd84ae0098be23e5a3f9009c4a206f82b5008d3563ad84220038dae165859e3e786ee1f789c296aa1f28b782b6016849605b8ace34e40171fd8302065928e0298d028488bde108801a003801600d89c612f849612b80b66ad981e0088fb23ea8dae162900687a85c690b91a689484ee080a21661880260e4881608f864e00b803a5c5870e16a9b8900edb8609a9c6d00bc02a38d827a09c9b3100ac27a09c9b39009c39e03ca87600280be10b81ba19f9b99008c3024a380b61eb8f4e3d6802600884a1009c78a0418636238843a0db8201005c7f60298d0284887ae065812a108801a003865212f849612b836a009859e161819a8fb815e9708fb63eca066005843a3d487ca27083729f58709009c2b605c816e05d84a261880233e6a3f9007cb322f8833e22285b1006c08e00689a236989f2315401b00684ba023800e007801a00386ae0ce8dd9007c4c616d401b1118e8ea2940130b49355003c01e004801a00384ba1b2401f008801e006800e00480263e6915612e8555009c102003801e0088d761478c5a2f98bea0514023006801216884ba003401f00384ba3d6801e004801a04082021688d76008837e0389d3633c8cee95980429b780f5008cf5a00680121688d760178026007854e0038102008804203689e2810401f006801200384c21688d7633880e274d401b00381024a5800e0078029003c04201e801200386ca1688d7600b9d36338801a153402f01780120408a5a080400f04082021a1800e00b80120178c49003c54640c803a00b801291a853233d9d36856806601b839204082021a1800e32690fa01082b66e68b0a0f5826a2739c4a1f3893a0f4406f00e802e004a46a14c8cf674da15a04080420ad8b0a05b80da08d905e1d4406700e802e004a46a0038c9a04090fe080403b00b8012128803a05c89163ec875e003806604082020b1826a0ec9bfd00ec02e04082020048da100bc546040802e1a28b1a010402f00b8012003806e040820209e802e004800e01b809604082020958dfa00e402f0408a6100ac1020704017005819d009ccf229e9d35007c4ba007401b15d84d5004c01a004857e00980120588c45009c01a00480fa12b88c9006c01205884ae0098f9a3b6801200680fa40c8102070a44a2c9820e080802a01f83ae113841e199802e003893a21288660fc83d203180da01ac7ba06c402f04c814231f84a900ac202095824e)) (q (ReplayFast.packedGroup 6 0xa82f5009c0160038f120028092003a166a23903200b866e01940070ed8842009817e00b8f5a0a28eaa02a8fda23c8fb2008800e00f801600d8f6a1eb809e0c88d061219c0a756a16e167858e7729d4675b8cde001846900dcfda005800a081808e0fc8475009c84200b828a008800e00d802601f807a3e8859e8598322331928a75280ca83e80e5009c086005800a9478ffe4018fda05f802606182063bb80de1eb81ed009c02213e8692009815a020809692c4037008800e011803640c8fa233180c612886ca029893612f806219a40370be800e00f8016002a1660c89c0e03280725978035022c08e022404700885464018fa23f683f201186920294047005800a0818eb2074400f011817e003800a1ee80b70fc81ad022c3f20cb4077005800a0fc81d1016c3f205f40530fb832d00dc1d20fb81ed003c00e05f4023038807602d8059003c0e2008800e02d808a44c8c0a012402303887ba00880361ee8c3a0144037036852a1ee828a00d8016002840207b838650d40db30c8b4203887ba005800a10081ee0a780da014a5a21eda60e11b829a0004053062800a005840207b80ca01440db038800a1ee84020a7818a00581ee30c80aa03b80f2014c0520e983822fe80d903cc00a00581ee9fe87b6012846e0fd40ef02a800a1ee8402038829e00581ee30c8b2a0ec83a2014a7fa40087b601282de3f8802d014c402014800a00581ee14a8c5603a82de20d926e036c02e023804902ac0ca9fe806901dc00e21c804901bc016082406b408804900bc52a00b80d9017e02a92c403340c8d4a00c405b022800100de1ba0c5920e8f1804e02a402f100806a03e8036017804a03f828a3a78bce00b8bea03c80160fc80ee016900250d83429ca80e20448aea01b8a16365818a01da71a46b40ff01a80fa00d802e03c80160fc80ee0168f0250d40fb01a805e3ee8679017c00a01a8bea4d880363bb80ca03c83f201680fa0d08c5601780ea01b811203f81ce09897a20f6887a305a2a639d919e26c91823648bc69bea19639e8d1a25e810e15840ff01a8bea4d88c5603a83d2044805e03c83f2016834200580ee00d8eee2ba80ca00b82ce2ac887a4888c7e97b828a1ee8f1a11c40fb01a801603b802e1e8865611f847103cc0629ca40ef0028211036c06231540cf1a68201031c6ae08040c3402a39102ecf062e940b700381f902ce79e1144033003803102bc00e26b40a70039129027c00e1bb409b3808221023c00e406408b0038dd1020c00e0e6407f0038dad01ec00e52e4043276804101dc12e010406f002825901ac00a094405b6ab81d5014c00a0a04037002814d00bc00a090402700391e9005c06a00d800a0058536009401700b80ca01a8036005808e0b24017014807a005884201a800a01f81b1014c02e1ee84d900bc06a00d800a152804a408802e0b2808a026402f00b854a0129022005806a00280520a297ea01d405300b806a01b402f152804a408801614b85ea01485ad009c0820b7401701a8016002805a009a0fa07583f208087be00b4027032802600d800a01f83ee026c2de023cc8e157407f157800a2c48109009c06a0028456032807e06c80263bb808e01a80369b082c9009c00a01a801600987ae06b408f04d8df501fc06a040807d016c102016408b01a8036020c3ee0b2405b01a80da080806a002805a0fc81d5016c082016820201283f22fa820201a80161d985ba002840e06c886e13684a69c29006377808a9cc8481022d3aa9c7a201020c06a01fc07a036405b080806a00d805901ac036002853601a80460b7406b01a807b1e8801501ac53601a4067002806501ac102002803601a80260b7406b00d801616e876e3ac853613c84d9019c192210814d00dc036019806a0128a9e16e80a20328e1602e8aee50c8062801406b019804a00d8a9e00585ba01a80420408be6080807a401943101ec35a3c1a6322008c12308979101ac04200d806a080800a019804a28b83f20ff8f6d01ac066012803630e806a4168b22285900637a8aee365a4c6465919246192022928a22399406b2c880163c18066012803628b8a9e16e800a078905a4018aee3fc81d69c283fe240822e8f39fde17985f27be89ee7aa406715280660108016002a0b608084021eb8281019c0ca00d8eee010a0b600585ba00282020d384021eb84d23ac80fd00ecd962bb8a1630e8f320bb900e0ea8fc100dc0e200d804a15280ca00e84820fc83ee0808c8e143403b005803a01187a21434047100817d00ec01600284da0cc88423ac825900dcf7637a8a9e16e800a408803600e8e160d580ba46e9fd500ec17e019801616e804500dc01616e8036040820200e80471db802100ec1020198201008c402143401704080220368046005803a00882020fc828a3f6800a01a407710180d901be6c203640470118041019c3f2120405b0fc82c9011e1b6011405300282fe3a88055011c04600885ba01681a23d9805200ea0b608083f2019405b) (ReplayFast.packedGroup 4 0xd1801d00ac0068fe80023e88f5a2cc802200383020c3802a11280760d0a0523e080d100ac0062cc805d000c006003800a012803601a8d9600a805621b80029879aba0ba83e205f402b00d804a365806a0098006008800e005800a00a886e0ae8f120bd86de638890a1234037002800e0cc804a01b8ea212483ea0018bda008806a00d80023e1a61e9e3970e494924a6ae837a428911a0ba83be1cd818210c869208a4037003800a0cc8492136806a012806e0018022364803600b869200e80461eb847a0a683e60144047002800e0cc8ea20c986c217a8e4a7c4403b00381f219181dd00dc06e00380062f68b3200884fa24280361b791e202c80ba035843610240378f1a1ba16c402b0018bda003800298f970e9bb82d68e1402700180ea3764007003800a02180063dd806a009811e0cc8b2a365802a00d819200e82f63dd800e002838a2f391d2030852e10f4037005800e0098f1200880063dd800a0cc802a0ae84faa1b805a06c402b365800a003811e3dd806a350821a1eb87fa08740270018f7601a800e0028ed60a2a1468c58fda3de832249291121eb8325001c00e00184da1528049001c04a003800605f84fe012800605f800a00383320218026))))) (q (q (ReplayFast.packedGroup 3 0x58f12008800a06480060158c3a004802e009c38220d8dda13a82f5008c002001800e00f903200c8ffe37f80ad004c0023d680062f68022003803e03384fa168a3c6004a572263831a0b68d29006c17e006800600380022f69362136884200b8402000801600281ee02380b5006c026a318019007c0062f68b3286e805d006c17e06280f6001800e00f80022f68b320088dda4d880be210802e007a6ee959a0660c3897a0068012010a0e23648a5246192060da8bc61718662020827a1948e6e02886923b0401f0008f5a001a3fa2f6800e00f8fa200aa57200680120138376) (ReplayFast.packedGroup 2 0x1c0060038002005800a0068f12015821a004802e0238285004c012003801a0058f12008800a064800630e8025004c0062f6801286e800e006800a0058f1200881920158c3a00f800292c801e3398f5a3d58f529ab802e1a9838220d809a0bd4013003801a002800601584fe003801a)) (ReplayFast.packedGroup 1 0x38800e0028002001833201b817e0048842022802d004c00601b802200384d9)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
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
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z672:=zu 13 0 [12,15,9] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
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
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  intro h14 h16 h36 h56 h60 h78 h84 h92 h94 h110 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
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
  have good : Claims4 f s31643 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111),(zp false [39,53,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u16 (R u14 Z788 14) 16),(R (zp true [35,37] [32] 0 1 (by decide)) u36 36),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1505,(zp true [21,31,62] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(zb 24 0 (by decide)),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1072,(zp true [7,25,37] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1611,(zp true [25,28,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.1.2.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z331,(zb 55 0 (by decide)),Z331,Z331⟩,⟨Z1172,(zp true [11,22,37] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1886,(zp true [31,38,41] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2832,(zp false [17,20,30] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z489,(zp true [11,31] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1307,(zp true [14,25,37] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R u112 Z2077 112),(R (zp false [29,54] [40] 0 0 (by decide)) u94 94),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨bk107.2.2.2.2.2.2,(zp false [20,53,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z907 u20 20),(zp true [41,62] [32] 0 1 (by decide)),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u14 Z1525 14),(zp true [22,25,37] [] 0 0 (by decide)),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨(R u84 Z187 84),(zb 28 5 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1102,(zp true [7,28,38] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R u16 Z1639 16),(zp true [25,38,61] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u60 (R u56 Z2633 56) 60),(zp false [9,17,54] [] 0 0 (by decide)),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z351,(zb 61 1 (by decide)),Z351,Z351⟩,⟨Z1191,(zp true [11,26,38] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1956,(zp true [38,41,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u56 Z2851 56),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [14,38] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1337 92),(zp true [14,28,61] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2155,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨bk45.2.2.2.2.1.2,(zp false [23,30,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 6 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u84 Z970 84),(zp true [7,14,22] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1574,(zp true [22,28,38] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z247,(zb 37 0 (by decide)),Z247,Z247⟩,⟨Z1125,(zp true [7,37,62] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨(R Z1755 u36 36),(R (zp true [26,35,38] [] 0 0 (by decide)) u36 36),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z372,(zp true [7,14] [16] 1 0 (by decide)),Z372,Z372⟩,⟨(R u56 Z1216 56),(R (zp true [11,35,37] [] 0 0 (by decide)) u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1985,(zp false [6,20] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(zp true [25,31] [16] 1 0 (by decide)),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u92 Z1387 92),(zp true [14,41,61] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3179,(zp false [24,30,53] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 17 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u84 Z1031 84),(R (zp true [7,21,35] [] 0 0 (by decide)) u36 36),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1590,(zp true [22,38,61] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.2.1.1,(zp false [5,51,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 42 2 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1151,(zp true [11,14,61] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [28,35,61] [] 0 0 (by decide)) u36 36),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2780,(zp false [9,33,39] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [7,35] [32] 0 1 (by decide)) u36 36),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1255,(zp true [14,21,38] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2029,(zp false [20,51] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨Z2990,(zp false [20,23,63] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨Z724,(zp true [28,61] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [21,26,28] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,30,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3234,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zu 63 0 [62,61,31] (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [35,62] [16] 1 0 (by decide)) u36 36),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1510,(R (zp true [21,35,61] [] 0 0 (by decide)) u36 36),Z1510,Z1510⟩,⟨bk109.1.2.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨(R u84 Z175 84),(zb 25 0 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1089,(zp true [7,25,62] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1615,(zp true [25,31,41] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z335,(zb 55 4 (by decide)),Z335,Z335⟩,⟨Z1178,(zp true [11,25,28] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1890,(zp true [31,41,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2836 u120 120),(zp false [17,20,54] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z501,(zp true [11,38] [32] 0 1 (by decide)),Z501,Z501⟩,⟨Z1315,(zp true [14,25,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u112 Z2084 112),(zp false [3,5,6] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u60 Z3063 60),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u60 Z3063 60),(R u60 Z3063 60)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u84 Z922 84),(zp true [7,11,22] [] 0 0 (by decide)),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u14 Z1529 14),(zp true [22,25,62] [] 0 0 (by decide)),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 5 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1106,(R (zp true [7,31,35] [] 0 0 (by decide)) u36 36),Z1106,Z1106⟩,⟨(R u92 Z1658 92),(zp true [25,61,62] [] 0 0 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [9,18,39] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z356,(zb 61 4 (by decide)),Z356,Z356⟩,⟨Z1195,(zp true [11,28,31] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z1966,(zp false [3,39] [40] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u56 Z2856 56),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u92 Z1347 92),(zp true [14,31,38] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2177,(zp false [3,17,20] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk109.2.2.2.1.2.1,(zp false [23,39,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 13 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u84 Z1016 84),(zp true [7,14,31] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1578,(R (zp true [22,31,35] [] 0 0 (by decide)) u36 36),Z1578,Z1578⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u14 Z267 14),(zb 38 0 (by decide)),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1133,(zp true [7,41,62] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z1772,(zp true [26,41,61] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨Z2734,(zp false [9,24,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z382,(zp true [7,22] [32] 0 1 (by decide)),Z382,Z382⟩,⟨(R u84 Z1228 84),(R (zp true [11,35,62] [] 0 0 (by decide)) u36 36),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1993 u110 110),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2946,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [25,62] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1393 92),(zp true [21,22,26] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3184,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 18 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u92 (R u84 Z1035 84) 92),(zp true [7,21,62] [] 0 0 (by decide)),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1596,(zp true [22,61,62] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,53,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z308,(m.conC 4 (by decide)),Z308,Z308⟩,⟨Z1155,(zp true [11,21,31] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk107.1.2.1.1.1,(zp true [28,38,62] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R Z2784 u120 120),(zp false [9,39,51] [] 0 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,38] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1281,(zp true [14,22,25] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2041,(zp false [20,63] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨(R Z2994 u124 124),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z762,(R (zp true [31,35] [16] 1 0 (by decide)) u36 36),Z762,Z762⟩,⟨Z1471,(zp true [21,26,61] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3238,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3238,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u60 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 60),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [37,61] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1516 u94 94),(zp true [21,37,61] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.2.1.2.1.1,(zp false [5,17,30] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 25 5 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1094,(zp true [7,26,37] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1619,(R (zp true [25,35,38] [] 0 0 (by decide)) u36 36),Z1619,Z1619⟩,⟨bk113.2.1.2.1.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z342,(zb 59 0 (by decide)),Z342,Z342⟩,⟨Z1182,(zp true [11,25,38] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨bk109.1.1.2.1.2,(R (zp true [35,37,61] [] 0 0 (by decide)) u36 36),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u56 Z2842 56),(zp false [17,23,39] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [11,62] [16] 1 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1325,(zp true [14,26,37] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R u112 Z2093 112),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 10 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z954,(zp true [7,11,31] [] 0 0 (by decide)),Z954,Z954⟩,⟨(R u14 Z1535 14),(zp true [22,26,37] [] 0 0 (by decide)),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp false [5,20,53] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 31 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1110,(zp true [7,31,61] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [26,28,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.2.1.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zb 62 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1199,(zp true [11,28,61] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1970,(zp false [5,9] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨(R u56 Z2860 56),(zp false [17,30,53] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z565,(zp true [22,25] [32] 0 0 (by decide)),Z565,Z565⟩,⟨(R Z1358 u94 94),(R (zp true [14,35,37] [] 0 0 (by decide)) u36 36),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2203 u110 110),(zp false [3,17,33] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨bk109.2.2.2.2.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 13 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u92 (R u84 Z1023 84) 92),(zp true [7,14,41] [] 0 0 (by decide)),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1582,(zp true [22,31,61] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z283,(zb 41 0 (by decide)),Z283,Z283⟩,⟨(R Z1142 u94 94),(zp true [11,14,25] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1779,(zp true [28,31,37] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2754,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z389,(zp true [7,28] [16] 1 0 (by decide)),Z389,Z389⟩,⟨(R u84 Z1233 84),(zp true [11,38,62] [] 0 0 (by decide)),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2006,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2006,Z2006⟩,⟨(R u60 Z2959 60),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 (R u14 Z672 14) 16),(zp true [26,41] [32] 0 1 (by decide)),(R u16 (R u14 Z672 14) 16),(R u16 (R u14 Z672 14) 16)⟩,⟨(R u92 Z1442 92),(zp true [21,22,38] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3195,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 20 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1056,(R (zp true [7,22,35] [] 0 0 (by decide)) u36 36),Z1056,Z1056⟩,⟨Z1603,(zp true [25,26,38] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.2.2.1.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z320,(zb 48 2 (by decide)),Z320,Z320⟩,⟨Z1161,(zp true [11,21,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1870,(R (zp true [31,35,38] [] 0 0 (by decide)) u36 36),Z1870,Z1870⟩,⟨(R u56 Z2795 56),(zp false [9,53,63] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,61] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1293,(R (zp true [14,22,35] [] 0 0 (by decide)) u36 36),Z1293,Z1293⟩,⟨(R Z2047 u111 111),(R (zp false [24,29] [40] 0 0 (by decide)) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2998 u124 124),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [31,38] [16] 1 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1487,(zp true [21,28,38] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk107.2.1.2.1.1,(zp false [5,6,17] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3244,(zp false [30,51,53] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u112 (zu 63 1 [62,61,47] (by decide)) 112),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z883,(zp true [38,62] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1521,(zp true [21,61,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨(R u45 (R u14 Z2336 14) 45),(zp false [5,17,53] [] 0 0 (by decide)),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u84 Z183 84),(zb 28 0 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1098,(zp true [7,26,62] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1625,(zp true [25,37,41] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z347,(zb 59 5 (by decide)),Z347,Z347⟩,⟨Z1187,(zp true [11,26,28] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1947,(R (zp true [35,61,62] [] 0 0 (by decide)) u36 36),Z1947,Z1947⟩,⟨(R u56 Z2846 56),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [14,31] [16] 1 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R Z1330 u28 28),(zp true [14,28,31] [] 0 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,5,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 3 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z960 u20 20),(zp true [7,11,41] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u14 Z1539 14),(zp true [22,26,62] [] 0 0 (by decide)),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 33 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1114,(R (zp true [7,35,61] [] 0 0 (by decide)) u36 36),Z1114,Z1114⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,31,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,20,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z367 16),(zb 62 5 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u56 Z1205 56),(zp true [11,31,38] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1976,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1976,Z1976⟩,⟨Z2893,(zp false [17,51,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [22,35] [32] 0 1 (by decide)) u36 36),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1382 u28 28),(R (zp true [14,35,62] [] 0 0 (by decide)) u36 36),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3153,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 17 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u84 Z1027 84),(zp true [7,21,25] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1586,(zp true [22,37,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z292,(zb 41 4 (by decide)),Z292,Z292⟩,⟨(R Z1146 u94 94),(R (zp true [11,14,35] [] 0 0 (by decide)) u36 36),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1784,(zp true [28,31,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2770,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z398,(zp true [7,31] [32] 0 0 (by decide)),Z398,Z398⟩,⟨Z1241,(zp true [14,21,22] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2021,(zp false [20,24] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2971,(zp false [20,23,30] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(zp true [28,31] [32] 0 1 (by decide)),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u92 (R u84 Z1450 84) 92),(zp true [21,25,31] [] 0 0 (by decide)),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z3209 u94 94) u110 110),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(zb 22 3 (by decide)),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1067,(zp true [7,25,26] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1607,(zp true [25,28,31] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.1.2.2.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z326,(zb 53 0 (by decide)),Z326,Z326⟩,⟨Z1165,(zp true [11,22,26] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1878,(zp true [31,37,38] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2827,(zp false [17,18,63] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u14 Z472 14),(zp true [11,14] [32] 0 1 (by decide)),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1302,(zp true [14,25,26] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨Z2053,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2053,Z2053⟩,⟨(R u60 bk43.2.2.2.1.2.1 60),(zp false [20,30,54] [] 0 0 (by decide)),(R u60 bk43.2.2.2.1.2.1 60),(R u60 bk43.2.2.2.1.2.1 60)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(zp true [31,61] [16] 1 0 (by decide)),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1491,(zp true [21,31,37] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨bk45.1.2.2.2.1,(zp false [5,6,30] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3258 u111 111),(zp false [33,53,63] [] 0 0 (by decide)),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.sepC 63 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R u16 (R u14 Z789 14) 16),(R (zp true [35,38] [32] 0 1 (by decide)) u36 36),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1506,(R (zp true [21,35,37] [] 0 0 (by decide)) u36 36),Z1506,Z1506⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,9,54] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z172,(zb 24 1 (by decide)),Z172,Z172⟩,⟨Z1076,(zp true [7,25,38] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1612,(R (zp true [25,31,35] [] 0 0 (by decide)) u36 36),Z1612,Z1612⟩,⟨Z2575,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z332,(zb 55 1 (by decide)),Z332,Z332⟩,⟨Z1175,(zp true [11,22,61] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1887,(zp true [31,38,61] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2833,(zp false [17,20,39] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z495,(R (zp true [11,35] [32] 0 1 (by decide)) u36 36),Z495,Z495⟩,⟨Z1312,(zp true [14,25,38] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2079,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2079,Z2079⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,53,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z908,(zp true [61,62] [32] 0 1 (by decide)),Z908,Z908⟩,⟨Z1526,(zp true [22,25,38] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,18,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z189,(zb 29 0 (by decide)),Z189,Z189⟩,⟨Z1103,(zp true [7,28,41] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R u16 Z1645 16),(zp true [25,38,62] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u60 (R u56 Z2639 56) 60),(zp false [9,17,57] [] 0 0 (by decide)),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z353,(m.conC 7 (by decide)),Z353,Z353⟩,⟨Z1192,(zp true [11,26,41] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1962,(zp true [38,61,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u56 Z2852 56),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1341,(zp true [14,28,62] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨Z2174,(zp false [3,6,39] [] 0 0 (by decide)),Z2174,Z2174⟩,⟨bk45.2.2.1.2.2.2,(zp false [23,30,57] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 6 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z971 84),(zp true [7,14,25] [] 0 0 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1575,(zp true [22,28,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,23,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R u14 Z261 14),(zb 37 1 (by decide)),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1127,(zp true [7,38,41] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1756,(R (zp true [26,35,61] [] 0 0 (by decide)) u36 36),Z1756,Z1756⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,23,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z373 16),(zp true [7,14] [32] 0 0 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u56 Z1217 56),(R (zp true [11,35,38] [] 0 0 (by decide)) u36 36),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1988,(zp false [9,17] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,54,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [25,38] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1388 92),(zp true [14,41,62] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,23,24] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3180,(zp false [24,30,54] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 17 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u92 (R u84 Z1032 84) 92),(zp true [7,21,37] [] 0 0 (by decide)),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1591,(zp true [22,38,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,51,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 44 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1152,(zp true [11,14,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [28,35,62] [] 0 0 (by decide)) u36 36),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2781 u120 120),(zp false [9,33,54] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z405 u80 80),(zp true [7,37] [32] 0 0 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1258,(zp true [14,21,41] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨Z2032,(zp false [20,53] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2991,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z732 16),(zp true [28,62] [16] 1 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1466,(zp true [21,26,31] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [3,30,54] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3235,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u60 (R u56 (zu 63 0 [62,59,55] (by decide)) 56) 60),(zp false [53,57,63] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [35,62] [32] 0 1 (by decide)) u36 36),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1513 u94 94),(R (zp true [21,35,62] [] 0 0 (by decide)) u36 36),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z176,(zb 25 1 (by decide)),Z176,Z176⟩,⟨Z1090,(zp true [7,26,28] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1616,(zp true [25,31,61] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z336,(zb 57 0 (by decide)),Z336,Z336⟩,⟨Z1179,(zp true [11,25,31] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨bk45.1.1.2.2.1,(zp true [31,61,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2837 u120 120),(zp false [17,20,63] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z505,(zp true [11,41] [16] 1 0 (by decide)),Z505,Z505⟩,⟨Z1316,(zp true [14,26,28] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R u112 Z2086 112),(zp false [3,5,17] [] 0 0 (by decide)),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u60 Z3073 60),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z934,(zp true [7,11,25] [] 0 0 (by decide)),Z934,Z934⟩,⟨(R u14 Z1531 14),(zp true [22,26,28] [] 0 0 (by decide)),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(zp false [5,20,30] [] 0 0 (by decide)),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 31 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1107,(zp true [7,31,37] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1660,(zp true [26,28,31] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨Z2681,(zp false [9,18,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z358 16),(zb 61 5 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1196,(R (zp true [11,28,35] [] 0 0 (by decide)) u36 36),Z1196,Z1196⟩,⟨Z1967,(zp false [3,39] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨(R u56 Z2857 56),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [21,37] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1348 92),(zp true [14,31,41] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2178,(zp false [3,17,23] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk109.2.2.2.1.1,(zp false [23,51,53] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 13 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (zp true [7,14,35] [] 0 0 (by decide)) u36 36),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1579,(zp true [22,31,37] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z270,(zb 38 1 (by decide)),Z270,Z270⟩,⟨Z1134,(zp true [7,61,62] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1774,(zp true [26,41,62] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨(R u56 Z2748 56),(zp false [9,24,57] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z383,(zp true [7,25] [16] 1 0 (by decide)),Z383,Z383⟩,⟨Z1229,(zp true [11,37,41] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨(R Z1994 u110 110),(zp false [17,20] [40] 1 0 (by decide)),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u60 Z2949 60),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [26,31] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1412,(zp true [21,22,28] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,23,53] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3185,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3185,Z3185⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 18 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u84 Z1038 84),(zp true [7,22,25] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1600,(zp true [25,26,28] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,9,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z309,(m.conC 10 (by decide)),Z309,Z309⟩,⟨Z1156,(R (zp true [11,21,35] [] 0 0 (by decide)) u36 36),Z1156,Z1156⟩,⟨Z1833,(zp true [28,41,61] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2785,(zp false [9,39,54] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,61] [16] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1286,(zp true [14,22,26] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R Z2043 u111 111),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2995 u124 124),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z764,(R (zp true [31,35] [32] 0 0 (by decide)) u36 36),Z764,Z764⟩,⟨Z1474,(zp true [21,28,31] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp false [3,39,54] [] 0 0 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩,⟨Z3239,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u60 (zu 63 0 [61,59,31] (by decide)) 60),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [37,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1517 u94 94),(zp true [21,37,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp false [5,17,33] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨Z180,(zb 26 0 (by decide)),Z180,Z180⟩,⟨Z1095,(zp true [7,26,38] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1620,(R (zp true [25,35,41] [] 0 0 (by decide)) u36 36),Z1620,Z1620⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,39,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z343,(zb 59 1 (by decide)),Z343,Z343⟩,⟨Z1183,(zp true [11,25,41] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [35,37,62] [] 0 0 (by decide)) u36 36),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2843 56),(zp false [17,23,53] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [11,62] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1326,(zp true [14,26,41] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R Z2098 u120 120),(zp false [3,5,30] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u60 (R Z3077 u28 28) 60),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u60 (R Z3077 u28 28) 60),(R u60 (R Z3077 u28 28) 60)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 3 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z957 u20 20),(R (zp true [7,11,35] [] 0 0 (by decide)) u36 36),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u14 Z1536 14),(zp true [22,26,38] [] 0 0 (by decide)),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,20,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 31 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1111,(zp true [7,31,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [26,31,35] [] 0 0 (by decide)) u36 36),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.2.1.2.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z362 16),(zb 62 2 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1200,(zp true [11,28,62] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z1972,(zp false [5,17] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨(R u56 Z2861 56),(zp false [17,33,63] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [22,25] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1360,(R (zp true [14,35,38] [] 0 0 (by decide)) u36 36),Z1360,Z1360⟩,⟨(R Z2204 u110 110),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨bk109.2.2.2.2.1,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 13 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u92 (R u84 Z1024 84) 92),(zp true [7,14,61] [] 0 0 (by decide)),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1583,(zp true [22,31,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z285,(zb 41 1 (by decide)),Z285,Z285⟩,⟨(R Z1143 u94 94),(zp true [11,14,26] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1780,(zp true [28,31,38] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2759,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2759,Z2759⟩⟩,⟨⟨Z391,(zp true [7,28] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1235,(zp true [11,41,61] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨Z2017,(zp false [17,53] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R u60 Z2961 60),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),(zp true [26,62] [16] 1 0 (by decide)),(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨(R u92 (R u84 Z1444 84) 92),(zp true [21,22,41] [] 0 0 (by decide)),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨bk107.2.1.1.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z3205 u110 110),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨Z139,(zb 20 4 (by decide)),Z139,Z139⟩,⟨Z1063,(zp true [7,22,41] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1604,(zp true [25,26,41] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z321,(zb 48 3 (by decide)),Z321,Z321⟩,⟨Z1162,(zp true [11,21,61] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1875,(R (zp true [31,35,41] [] 0 0 (by decide)) u36 36),Z1875,Z1875⟩,⟨(R u56 Z2796 56),(zp false [9,54,63] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z455,(zp true [7,62] [16] 1 0 (by decide)),Z455,Z455⟩,⟨Z1296,(zp true [14,22,37] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨(R Z2048 u111 111),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2999,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [31,38] [32] 0 1 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1488,(zp true [21,28,61] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [5,6,20] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨Z3246,(zp false [30,51,54] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 63 1 [62,61,31] (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z904 u20 20),(zp true [41,61] [16] 0 0 (by decide)),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u14 Z1522 14),(zp true [22,25,28] [] 0 0 (by decide)),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨bk45.2.1.2.1.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z184 84),(zb 28 1 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1099,(zp true [7,28,31] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1627,(zp true [25,37,61] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z348,(m.conC 0 (by decide)),Z348,Z348⟩,⟨Z1188,(zp true [11,26,31] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1949,(zp true [37,41,61] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R u56 Z2847 56),(zp false [17,24,39] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,31] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1333 u28 28),(R (zp true [14,28,35] [] 0 0 (by decide)) u36 36),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,5,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk45.2.2.2.1.1,(zp false [23,30,33] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 3 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z962,(zp true [7,11,61] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1541,(zp true [22,28,31] [] 0 0 (by decide)),Z1541,Z1541⟩,⟨bk49.1.1.2.2.2.1,(zp false [5,23,30] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 33 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1115,(R (zp true [7,35,62] [] 0 0 (by decide)) u36 36),Z1115,Z1115⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [26,31,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.2.1.1.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u16 Z368 16),(zp true [7,11] [16] 1 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1209,(zp true [11,31,41] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z1979,(zp false [5,53] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨bk49.2.2.2.1.1,(zp false [17,51,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z613 u80 80),(zp true [22,37] [16] 1 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1383 u28 28),(zp true [14,37,41] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3158,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 17 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u84 Z1028 84),(zp true [7,21,26] [] 0 0 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1587,(zp true [22,37,61] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.1.1.1,(zp false [5,30,53] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 41 5 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1147 u94 94),(zp true [11,14,37] [] 0 0 (by decide)),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [28,35,37] [] 0 0 (by decide)) u36 36),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨Z2777,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R Z400 u80 80),(zp true [7,31] [32] 0 1 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1244 84),(zp true [14,21,31] [] 0 0 (by decide)),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2025,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2025,Z2025⟩,⟨Z2978,(zp false [20,23,39] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (zp true [28,35] [16] 1 0 (by decide)) u36 36),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u92 Z1451 92),(R (zp true [21,25,35] [] 0 0 (by decide)) u36 36),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R Z3210 u94 94) u110 110),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(zb 23 0 (by decide)),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1068,(zp true [7,25,28] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1608,(R (zp true [25,28,35] [] 0 0 (by decide)) u36 36),Z1608,Z1608⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,20,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z328,(zb 53 2 (by decide)),Z328,Z328⟩,⟨Z1166,(zp true [11,22,28] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1879,(zp true [31,37,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2828,(zp false [17,20,23] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z475,(zp true [11,25] [16] 1 0 (by decide)),Z475,Z475⟩,⟨Z1304,(zp true [14,25,28] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨(R u56 Z2059 56),(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,33,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(zp true [31,61] [32] 0 1 (by decide)),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1492,(zp true [21,31,38] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk45.2.1.1.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3260 u111 111),(zp false [33,54,63] [] 0 0 (by decide)),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u60 (zu 63 0 [62,61,59] (by decide)) 60),(zp false [51,53,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u16 (R u14 Z791 14) 16),(R (zp true [35,41] [32] 0 1 (by decide)) u36 36),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1507,(R (zp true [21,35,38] [] 0 0 (by decide)) u36 36),Z1507,Z1507⟩,⟨(R u45 Z2312 45),(zp false [5,9,57] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u84 Z173 84),(zb 24 2 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1077,(zp true [7,25,41] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1613,(zp true [25,31,37] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z333,(zb 55 3 (by decide)),Z333,Z333⟩,⟨Z1176,(zp true [11,22,62] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1888,(zp true [31,38,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2834 u120 120),(zp false [17,20,51] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z499,(zp true [11,37] [16] 1 0 (by decide)),Z499,Z499⟩,⟨Z1313,(zp true [14,25,41] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R u112 Z2080 112),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 0 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u84 Z920 84),(zp true [7,11,14] [] 0 0 (by decide)),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u14 Z1527 14),(zp true [22,25,41] [] 0 0 (by decide)),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,20,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z194,(zb 29 2 (by decide)),Z194,Z194⟩,⟨Z1104,(zp true [7,28,61] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R Z1647 u28 28),(zp true [25,41,61] [] 0 0 (by decide)),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u84 Z2664 84),(zp false [9,17,63] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z354,(zb 61 2 (by decide)),Z354,Z354⟩,⟨Z1193,(zp true [11,26,61] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1964,(zp true [41,61,62] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u56 Z2853 56),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,61] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1342,(R (zp true [14,31,35] [] 0 0 (by decide)) u36 36),Z1342,Z1342⟩,⟨Z2175,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,⟨bk45.2.2.1.2.2.1,(zp false [23,39,51] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 6 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u84 Z972 84),(zp true [7,14,26] [] 0 0 (by decide)),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1576,(zp true [22,28,61] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,23,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u14 Z262 14),(zb 37 3 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1128,(zp true [7,38,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1768,(R (zp true [26,35,62] [] 0 0 (by decide)) u36 36),Z1768,Z1768⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z376,(zp true [7,14] [32] 0 1 (by decide)),Z376,Z376⟩,⟨(R u56 Z1221 56),(R (zp true [11,35,41] [] 0 0 (by decide)) u36 36),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z1990 u110 110),(zp false [9,20] [40] 1 0 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [25,61] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1389 92),(zp true [14,61,62] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3181,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 18 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u92 (R u84 Z1033 84) 92),(zp true [7,21,38] [] 0 0 (by decide)),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1592,(zp true [22,41,61] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.1.2.1,(zp false [5,53,54] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 44 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1153,(zp true [11,21,22] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨bk107.1.1.2.2.2.2,(zp true [28,37,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2782 u120 120),(zp false [9,33,57] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z406,(zp true [7,37] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1261,(zp true [14,21,61] [] 0 0 (by decide)),Z1261,Z1261⟩,⟨Z2035,(zp false [20,54] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨Z2992,(zp false [20,24,53] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨Z750,(zp true [28,62] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1467,(R (zp true [21,26,35] [] 0 0 (by decide)) u36 36),Z1467,Z1467⟩,⟨Z2242,(zp false [3,33,39] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3236,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R u60 (zu 63 0 [62,59,31] (by decide)) 60),(zp false [54,57,63] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [37,41] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1514 u94 94),(zp true [21,37,38] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.1.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z177 84),(zb 25 2 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1091,(zp true [7,26,31] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1617,(zp true [25,31,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z340,(zb 57 3 (by decide)),Z340,Z340⟩,⟨Z1180,(R (zp true [11,25,35] [] 0 0 (by decide)) u36 36),Z1180,Z1180⟩,⟨bk109.1.1.2.1.1,(R (zp true [35,37,38] [] 0 0 (by decide)) u36 36),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2838 u120 120),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [11,41] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1317,(zp true [14,26,31] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2088,(zp false [3,5,20] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨(R u60 (R Z3074 u28 28) 60),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u60 (R Z3074 u28 28) 60),(R u60 (R Z3074 u28 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 0 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(zp true [7,11,26] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1532,(zp true [22,26,31] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(zp false [5,20,39] [] 0 0 (by decide)),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 31 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1108,(zp true [7,31,38] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R u92 Z1669 92),(zp true [26,28,41] [] 0 0 (by decide)),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,18,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z359,(zb 62 0 (by decide)),Z359,Z359⟩,⟨Z1197,(zp true [11,28,38] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1968,(zp false [3,39] [46] 0 0 (by decide)),Z1968,Z1968⟩,⟨(R u56 Z2858 56),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [21,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1349 92),(zp true [14,31,61] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2201,(zp false [3,17,24] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk109.2.2.1.2.2.2,(zp false [23,51,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 13 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u92 (R u84 Z1020 84) 92),(zp true [7,14,37] [] 0 0 (by decide)),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1580,(zp true [22,31,38] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z276,(zb 38 3 (by decide)),Z276,Z276⟩,⟨Z1137,(zp true [11,14,21] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z1775,(zp true [26,61,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨(R u56 Z2749 56),(zp false [9,24,63] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z385,(zp true [7,26] [32] 0 0 (by decide)),Z385,Z385⟩,⟨Z1230,(zp true [11,37,61] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨(R Z1995 u110 110),(zp false [17,23] [40] 1 0 (by decide)),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u60 Z2950 60),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [26,35] [32] 0 1 (by decide)) u36 36),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1440 92),(R (zp true [21,22,35] [] 0 0 (by decide)) u36 36),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2225 43),(zp false [3,23,54] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3186,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 20 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1042,(zp true [7,22,28] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1601,(zp true [25,26,31] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,9,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z310,(zb 48 0 (by decide)),Z310,Z310⟩,⟨Z1159,(zp true [11,21,37] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1864,(zp true [28,61,62] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R Z2786 u120 120),(zp false [9,39,57] [] 0 0 (by decide)),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,61] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1287,(zp true [14,22,28] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨(R Z2044 u111 111),(zp false [23,53] [40] 1 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2996 u124 124),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [31,35] [32] 0 1 (by decide)) u36 36),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1475,(R (zp true [21,28,35] [] 0 0 (by decide)) u36 36),Z1475,Z1475⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [3,39,57] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3241,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u56 (zu 63 0 [61,55,31] (by decide)) 56),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [38,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1518,(zp true [21,38,61] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk45.2.1.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R u84 Z181 84),(zb 26 1 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1096,(zp true [7,26,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1621,(R (zp true [25,35,61] [] 0 0 (by decide)) u36 36),Z1621,Z1621⟩,⟨bk113.2.1.1.2.1,(zp false [6,53,63] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z344,(zb 59 2 (by decide)),Z344,Z344⟩,⟨Z1184,(zp true [11,25,61] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1939,(R (zp true [35,38,61] [] 0 0 (by decide)) u36 36),Z1939,Z1939⟩,⟨(R u56 Z2844 56),(zp false [17,23,57] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z511 u78 78),(zp true [14,25] [16] 1 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,(zp true [14,26,61] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,5,33] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u60 (R Z3078 u28 28) 60),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u60 (R Z3078 u28 28) 60),(R u60 (R Z3078 u28 28) 60)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 3 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z958 u20 20),(zp true [7,11,37] [] 0 0 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1537,(zp true [22,26,41] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,20,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 11 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1112,(R (zp true [7,35,38] [] 0 0 (by decide)) u36 36),Z1112,Z1112⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [26,31,37] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.2.2.1.2.1,(zp false [9,20,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z364 16),(zb 62 3 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1201,(R (zp true [11,31,35] [] 0 0 (by decide)) u36 36),Z1201,Z1201⟩,⟨Z1973,(zp false [5,20] [40] 1 0 (by decide)),Z1973,Z1973⟩,⟨(R u56 Z2862 56),(zp false [17,39,53] [] 0 0 (by decide)),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u92 Z594 92),(zp true [22,28] [16] 1 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1371,(R (zp true [14,35,41] [] 0 0 (by decide)) u36 36),Z1371,Z1371⟩,⟨Z2205,(zp false [3,17,53] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z87,(zb 14 3 (by decide)),Z87,Z87⟩,⟨(R u84 Z1025 84),(zp true [7,14,62] [] 0 0 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1584,(R (zp true [22,35,61] [] 0 0 (by decide)) u36 36),Z1584,Z1584⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z286,(zb 41 2 (by decide)),Z286,Z286⟩,⟨Z1144,(zp true [11,14,28] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1781,(zp true [28,31,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2768,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z392,(zp true [7,31] [16] 0 0 (by decide)),Z392,Z392⟩,⟨(R u84 Z1238 84),(zp true [11,41,62] [] 0 0 (by decide)),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2018,(zp false [18,20] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R u60 Z2962 60),(zp false [18,39,53] [] 0 0 (by decide)),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z679 14),(zp true [26,62] [32] 0 1 (by decide)),(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u92 Z1445 92),(zp true [21,22,61] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,24,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z3207 u94 94) u110 110),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨Z141,(zb 20 5 (by decide)),Z141,Z141⟩,⟨Z1064,(zp true [7,22,61] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1605,(zp true [25,26,61] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z323,(zb 48 4 (by decide)),Z323,Z323⟩,⟨Z1163,(zp true [11,21,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1876,(R (zp true [31,35,61] [] 0 0 (by decide)) u36 36),Z1876,Z1876⟩,⟨(R u56 Z2797 56),(zp false [9,57,63] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z459,(zp true [7,62] [32] 0 0 (by decide)),Z459,Z459⟩,⟨Z1299,(zp true [14,22,41] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨Z2049,(R (zp false [24,29] [46] 0 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨(R u60 bk43.2.2.2.2.1.1 60),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u60 bk43.2.2.2.2.1.1 60),(R u60 bk43.2.2.2.2.1.1 60)⟩⟩,⟨⟨(R Z776 u111 111),(zp true [31,41] [16] 1 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1489,(zp true [21,28,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [5,6,23] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨Z3252,(zp false [30,53,54] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u112 (zu 63 1 [62,47,31] (by decide)) 112),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z905 u20 20),(zp true [41,61] [32] 0 0 (by decide)),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1523,(zp true [22,25,31] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨(R u45 (R u14 Z2338 14) 45),(zp false [5,17,57] [] 0 0 (by decide)),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z185,(zb 28 2 (by decide)),Z185,Z185⟩,⟨Z1100,(R (zp true [7,28,35] [] 0 0 (by decide)) u36 36),Z1100,Z1100⟩,⟨(R u16 Z1628 16),(zp true [25,37,62] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2626,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z349,(m.conC 1 (by decide)),Z349,Z349⟩,⟨Z1189,(R (zp true [11,26,35] [] 0 0 (by decide)) u36 36),Z1189,Z1189⟩,⟨Z1953,(zp true [37,41,62] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨(R u56 Z2849 56),(zp false [17,24,57] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [14,35] [32] 0 1 (by decide)) u36 36),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 Z1335 92),(zp true [14,28,37] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,5,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk45.2.2.2.2.2.2,(zp false [23,30,51] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 5 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z967 84),(zp true [7,11,62] [] 0 0 (by decide)),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1572,(R (zp true [22,28,35] [] 0 0 (by decide)) u36 36),Z1572,Z1572⟩,⟨(R u49 Z2505 49),(zp false [5,23,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 33 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1121,(zp true [7,37,41] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨Z1731,(zp true [26,31,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.2.2.1.1,(zp false [9,23,30] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z370 16),(zp true [7,11] [32] 0 0 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1210 56),(zp true [11,31,61] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1981,(zp false [5,54] [40] 0 0 (by decide)),Z1981,Z1981⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z618,(zp true [22,62] [16] 1 0 (by decide)),Z618,Z618⟩,⟨(R Z1384 u28 28),(zp true [14,37,61] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3171,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 17 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u92 (R u84 Z1029 84) 92),(zp true [7,21,28] [] 0 0 (by decide)),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1588,(zp true [22,37,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u113 Z2521 113),(zp false [5,30,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u78 78),(zb 42 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1148,(zp true [11,14,38] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [28,35,38] [] 0 0 (by decide)) u36 36),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2778,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [7,35] [16] 1 0 (by decide)) u36 36),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1251 u120 120),(R (zp true [14,21,35] [] 0 0 (by decide)) u36 36),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2026,(zp false [20,33] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2979,(zp false [20,23,53] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z688 14),(R (zp true [28,35] [32] 0 1 (by decide)) u36 36),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u92 (R u84 Z1453 84) 92),(zp true [21,25,37] [] 0 0 (by decide)),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3211,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(zb 23 1 (by decide)),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1070,(zp true [7,25,31] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1609,(zp true [25,28,41] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z329,(zb 53 5 (by decide)),Z329,Z329⟩,⟨Z1167,(zp true [11,22,31] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1884,(zp true [31,37,61] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2830,(zp false [17,20,24] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u14 Z478 14),(zp true [11,28] [32] 0 1 (by decide)),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1305,(zp true [14,25,31] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨(R u56 Z2065 56),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨bk107.2.2.2.1.1,(zp false [20,39,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z782 16),(zp true [31,62] [16] 1 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1503,(zp true [21,31,41] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,6,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R Z3261 u111 111),(zp false [39,51,53] [] 0 0 (by decide)),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u56 (zu 63 0 [62,61,55] (by decide)) 56),(zp false [53,54,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R (R u16 Z802 16) u48 48),(R (zp true [35,61] [32] 0 1 (by decide)) u36 36),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1509,(R (zp true [21,35,41] [] 0 0 (by decide)) u36 36),Z1509,Z1509⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,9,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z174,(zb 24 3 (by decide)),Z174,Z174⟩,⟨Z1082,(zp true [7,25,61] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1614,(zp true [25,31,38] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z334,(m.conC 9 (by decide)),Z334,Z334⟩,⟨Z1177,(zp true [11,25,26] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1889,(zp true [31,41,61] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2835 u120 120),(zp false [17,20,53] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z500,(zp true [11,37] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1314,(zp true [14,25,61] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2082,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z2082,Z2082⟩,⟨(R Z3047 u124 124),(zp false [20,54,63] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u84 Z921 84),(zp true [7,11,21] [] 0 0 (by decide)),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1528,(zp true [22,25,61] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨(R u112 Z2478 112),(zp false [5,20,24] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 30 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1105,(zp true [7,28,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R u92 Z1656 92),(zp true [25,41,62] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u84 Z2670 84),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u16 Z355 16),(zb 61 3 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1194,(zp true [11,26,62] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1965,(zp false [3,20] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R u56 Z2855 56),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,61] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1343,(zp true [14,31,37] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨Z2176,(zp false [3,9,39] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk109.2.2.2.1.2.2,(zp false [23,39,53] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 7 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z988,(zp true [7,14,28] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1577,(zp true [22,28,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,23,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z263,(zb 37 4 (by decide)),Z263,Z263⟩,⟨Z1131,(zp true [7,41,61] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1771,(zp true [26,37,41] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2731,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z380,(zp true [7,21] [32] 0 0 (by decide)),Z380,Z380⟩,⟨(R Z1222 u20 20),(R (zp true [11,35,61] [] 0 0 (by decide)) u36 36),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z1991 u110 110),(zp false [9,24] [40] 1 0 (by decide)),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2942,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [25,62] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1390 92),(zp true [21,22,25] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3182,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 18 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u84 Z1034 84),(zp true [7,21,61] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1594,(zp true [22,41,62] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z300,(zb 44 4 (by decide)),Z300,Z300⟩,⟨Z1154,(zp true [11,21,26] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk107.1.1.2.2.2.1,(zp true [28,37,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2783 u120 120),(zp false [9,33,63] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,38] [32] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1279,(zp true [14,21,62] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2038,(zp false [20,57] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨(R Z2993 u124 124),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z761,(R (zp true [31,35] [16] 0 0 (by decide)) u36 36),Z761,Z761⟩,⟨Z1468,(zp true [21,26,37] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(zp false [3,39,51] [] 0 0 (by decide)),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩,⟨Z3237,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 (zu 63 0 [62,55,31] (by decide)) 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [37,41] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1515 u94 94),(zp true [21,37,41] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z178,(zb 25 4 (by decide)),Z178,Z178⟩,⟨Z1093,(R (zp true [7,26,35] [] 0 0 (by decide)) u36 36),Z1093,Z1093⟩,⟨Z1618,(R (zp true [25,35,37] [] 0 0 (by decide)) u36 36),Z1618,Z1618⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z341,(m.conC 2 (by decide)),Z341,Z341⟩,⟨Z1181,(zp true [11,25,37] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨bk109.1.1.2.2.1,(R (zp true [35,37,41] [] 0 0 (by decide)) u36 36),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u56 Z2841 56),(zp false [17,23,30] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11,61] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1324,(R (zp true [14,26,35] [] 0 0 (by decide)) u36 36),Z1324,Z1324⟩,⟨(R u112 Z2090 112),(zp false [3,5,23] [] 0 0 (by decide)),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R u60 (R Z3075 u28 28) 60),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u60 (R Z3075 u28 28) 60),(R u60 (R Z3075 u28 28) 60)⟩⟩⟩,⟨⟨⟨Z35,(m.conC 5 (by decide)),Z35,Z35⟩,⟨Z953,(zp true [7,11,28] [] 0 0 (by decide)),Z953,Z953⟩,⟨(R u14 Z1533 14),(R (zp true [22,26,35] [] 0 0 (by decide)) u36 36),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(zp false [5,20,51] [] 0 0 (by decide)),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 31 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1109,(zp true [7,31,41] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [26,28,61] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,18,63] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z360,(m.conC 6 (by decide)),Z360,Z360⟩,⟨Z1198,(zp true [11,28,41] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z1969,(zp false [5,6] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨(R u56 Z2859 56),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [22,25] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1353,(zp true [14,31,62] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨(R Z2202 u110 110),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨bk109.2.2.2.2.2.2,(zp false [23,53,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 13 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u84 Z1022 84),(zp true [7,14,38] [] 0 0 (by decide)),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1581,(zp true [22,31,41] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z277,(zb 38 4 (by decide)),Z277,Z277⟩,⟨Z1140,(zp true [11,14,22] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1778,(R (zp true [28,31,35] [] 0 0 (by decide)) u36 36),Z1778,Z1778⟩,⟨(R u56 Z2750 56),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z386,(zp true [7,26] [32] 0 1 (by decide)),Z386,Z386⟩,⟨(R u84 Z1232 84),(zp true [11,37,62] [] 0 0 (by decide)),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1996,(zp false [17,24] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u60 Z2958 60),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [26,38] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 (R u84 Z1441 84) 92),(zp true [21,22,37] [] 0 0 (by decide)),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3189,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 20 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1044,(zp true [7,22,31] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1602,(R (zp true [25,26,35] [] 0 0 (by decide)) u36 36),Z1602,Z1602⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z318,(zb 48 1 (by decide)),Z318,Z318⟩,⟨Z1160,(zp true [11,21,38] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1866,(R (zp true [31,35,37] [] 0 0 (by decide)) u36 36),Z1866,Z1866⟩,⟨Z2787,(zp false [9,51,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,61] [32] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1292,(zp true [14,22,31] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R Z2046 u111 111),(zp false [23,54] [40] 1 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2997,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [31,37] [32] 0 1 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1477,(zp true [21,28,37] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3242,(zp false [30,39,53] [] 0 0 (by decide)),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u60 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 60),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [38,61] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1520,(zp true [21,41,61] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk45.2.1.2.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z182,(zb 26 2 (by decide)),Z182,Z182⟩,⟨Z1097,(zp true [7,26,61] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1623,(R (zp true [25,35,62] [] 0 0 (by decide)) u36 36),Z1623,Z1623⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z346,(m.conC 8 (by decide)),Z346,Z346⟩,⟨Z1186,(zp true [11,25,62] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1943,(R (zp true [35,41,62] [] 0 0 (by decide)) u36 36),Z1943,Z1943⟩,⟨(R u56 Z2845 56),(zp false [17,23,63] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [14,28] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1328 u28 28),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [3,5,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z3105,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 3 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z959 u20 20),(zp true [7,11,38] [] 0 0 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u14 Z1538 14),(zp true [22,26,61] [] 0 0 (by decide)),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,23,24] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 33 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1113,(R (zp true [7,35,41] [] 0 0 (by decide)) u36 36),Z1113,Z1113⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,31,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,20,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z366,(zb 62 4 (by decide)),Z366,Z366⟩,⟨Z1204,(zp true [11,31,37] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1975,(zp false [5,23] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨(R u56 Z2864 56),(zp false [17,39,54] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [22,31] [32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1381 u28 28),(R (zp true [14,35,61] [] 0 0 (by decide)) u36 36),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2206 u110 110),(zp false [3,17,57] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨bk109.2.2.1.2.1,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z88,(zb 15 2 (by decide)),Z88,Z88⟩,⟨(R u92 (R u84 Z1026 84) 92),(zp true [7,21,22] [] 0 0 (by decide)),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1585,(R (zp true [22,35,62] [] 0 0 (by decide)) u36 36),Z1585,Z1585⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z289,(zb 41 3 (by decide)),Z289,Z289⟩,⟨(R Z1145 u94 94),(zp true [11,14,31] [] 0 0 (by decide)),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1782,(zp true [28,31,61] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2769,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z395,(zp true [7,31] [16] 1 0 (by decide)),Z395,Z395⟩,⟨(R u84 Z1239 84),(zp true [11,61,62] [] 0 0 (by decide)),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2020,(zp false [20,23] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2965,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(zp true [28,31] [16] 1 0 (by decide)),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u92 (R u84 Z1447 84) 92),(zp true [21,22,62] [] 0 0 (by decide)),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R Z3208 u94 94) u110 110),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 21 3 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1065,(zp true [7,22,62] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1606,(zp true [25,26,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z325,(zb 48 5 (by decide)),Z325,Z325⟩,⟨Z1164,(zp true [11,22,25] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1877,(R (zp true [31,35,62] [] 0 0 (by decide)) u36 36),Z1877,Z1877⟩,⟨Z2807,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u14 Z471 14),(zp true [7,62] [32] 0 1 (by decide)),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1301,(zp true [14,22,61] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨(R u56 Z2052 56),(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u60 bk43.2.2.2.2.1.2 60),(zp false [20,30,53] [] 0 0 (by decide)),(R u60 bk43.2.2.2.2.1.2 60),(R u60 bk43.2.2.2.2.1.2 60)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(zp true [31,41] [32] 0 1 (by decide)),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1490,(R (zp true [21,31,35] [] 0 0 (by decide)) u36 36),Z1490,Z1490⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3255,(zp false [30,54,63] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u112 (zu 63 1 [61,47,31] (by decide)) 112),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z906 u20 20),(zp true [41,61] [32] 0 1 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1524,(R (zp true [22,25,35] [] 0 0 (by decide)) u36 36),Z1524,Z1524⟩,⟨(R u45 (R u14 Z2339 14) 45),(zp false [5,17,63] [] 0 0 (by decide)),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u84 Z186 84),(zb 28 4 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1101,(zp true [7,28,37] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R u16 Z1633 16),(zp true [25,38,41] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2628,(zp false [9,17,39] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z350,(zb 61 0 (by decide)),Z350,Z350⟩,⟨Z1190,(zp true [11,26,37] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1955,(zp true [38,41,61] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u56 Z2850 56),(zp false [17,24,63] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1336 92),(zp true [14,28,41] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,6,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk45.2.2.2.2.2.1,(zp false [23,30,53] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 6 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u84 Z968 84),(zp true [7,14,21] [] 0 0 (by decide)),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1573,(zp true [22,28,37] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.1.2.1,(zp false [5,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 33 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1124,(zp true [7,37,61] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨(R Z1754 u36 36),(R (zp true [26,35,37] [] 0 0 (by decide)) u36 36),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,23,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z371 16),(zp true [7,11] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1211 56),(zp true [11,31,62] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1982,(zp false [6,9] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(zp true [25,28] [16] 1 0 (by decide)),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1385 u28 28),(zp true [14,38,41] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.1.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3176,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 17 3 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R u92 (R u84 Z1030 84) 92),(zp true [7,21,31] [] 0 0 (by decide)),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1589,(zp true [22,38,41] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,39,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z296,(zb 42 1 (by decide)),Z296,Z296⟩,⟨Z1149,(zp true [11,14,41] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [28,35,41] [] 0 0 (by decide)) u36 36),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2779,(zp false [9,30,54] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z402,(R (zp true [7,35] [32] 0 0 (by decide)) u36 36),Z402,Z402⟩,⟨Z1254,(zp true [14,21,37] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2028,(zp false [20,39] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨Z2989,(zp false [20,23,57] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R u14 Z696 14),(zp true [28,41] [32] 0 1 (by decide)),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u92 (R u84 Z1456 84) 92),(zp true [21,25,61] [] 0 0 (by decide)),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3232,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(zb 23 2 (by decide)),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1071,(R (zp true [7,25,35] [] 0 0 (by decide)) u36 36),Z1071,Z1071⟩,⟨Z1610,(zp true [25,28,61] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z330,(m.conC 3 (by decide)),Z330,Z330⟩,⟨Z1168,(R (zp true [11,22,35] [] 0 0 (by decide)) u36 36),Z1168,Z1168⟩,⟨Z1885,(zp true [31,37,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2831,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2831,Z2831⟩⟩,⟨⟨Z488,(zp true [11,31] [16] 1 0 (by decide)),Z488,Z488⟩,⟨Z1306,(R (zp true [14,25,35] [] 0 0 (by decide)) u36 36),Z1306,Z1306⟩,⟨Z2076,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),Z2076,Z2076⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z783 16),(zp true [31,62] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1504,(zp true [21,31,61] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3262 u111 111),(zp false [39,51,54] [] 0 0 (by decide)),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
