import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s21828 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 819749693805658140) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751783057) (lf 6272631652368769122316) (lf 106114751783057) (lf 106114751783057)) (lf 1892581) (lf 864780748316999696)) (node (node (lf 1171471) (lf 9371720695450234617886) (lf 1171471) (lf 1171471)) (node (lf 105565599989932) (lf 8781587024572645507120) (lf 105565599989932) (lf 105565599989932)) (lf 1144045712696983758) (lf 954868685058244672)) (node (node (lf 1677893641) (lf 7822338316140471222316) (lf 1677893641) (lf 1677893641)) (lf 954875284410613892) (lf 17249050869) (lf 7084360451406527102992)) (node (node (lf 15637815465) (lf 7822338321638029361206) (lf 15637815465) (lf 15637815465)) (lf 942163) (lf 3547567) (lf 819750793317302296))) (node (node (node (lf 13221568645) (lf 1144009971319816220) (lf 13221568645) (lf 13221568645)) (node (lf 1387172460461703188) (lf 1153029266142167052) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15906676933) (lf 138549404860440)) (node (node (lf 113811198828687) (lf 7527136360068471586846) (lf 113811198828687) (lf 113811198828687)) (node (lf 69823350956063) (lf 140753059315792) (lf 69823350956063) (lf 69823350956063)) (lf 8389566549) (lf 774698303697911824)) (node (node (lf 2080563215) (lf 7600878309163263246382) (lf 2080563215) (lf 2080563215)) (lf 15772262603) (lf 1153061709118619838) (lf 9371810759746200797200)) (node (node (lf 24741897609229) (lf 9371900854828492554298) (lf 24741897609229) (lf 24741897609229)) (lf 1098995421161226388) (lf 3375445) (lf 837769590141796376))) (node (node (node (lf 1677860873) (lf 864793387331960860) (lf 1677860873) (lf 1677860873)) (node (lf 11437512784544503578662) (lf 9002866873271107174420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15906726091) (lf 116553870237724)) (node (node (lf 114910844559497) (lf 7822194198753371848744) (lf 114910844559497) (lf 114910844559497)) (lf 106115691307167) (lf 8523800631) (lf 837748699420655632)) (node (node (lf 4362313745) (lf 7822347324439237607470) (lf 4362313745) (lf 4362313745)) (lf 936861435992506508) (lf 3424537) (lf 112155286536216)) (node (node (lf 34637770743847) (lf 9371900865823608832078) (lf 34637770743847) (lf 34637770743847)) (lf 1777877) (lf 3309923) (lf 1135012667535654936))) (node (node (node (lf 13624500363) (lf 1135020364117164060) (lf 13624500363) (lf 13624500363)) (node (lf 11585104751532957909018) (lf 8781505954281794551846) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1135037413930598572) (lf 927848737165393964)) (node (node (lf 98966046916740) (lf 7084369473998944649260) (lf 98966046916740) (lf 98966046916740)) (lf 1581247) (lf 8255266875) (lf 6641584550441164013584)) (node (node (lf 88859811084653856798556166) (lf 9371810779537410097204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1071970524325265550) (lf 3326257) (lf 774711497837576216)) (node (node (lf 35737416622125) (lf 6494019600652427411464) (lf 35737416622125) (lf 35737416622125)) (lf 137453047988378) (lf 3391869) (lf 819741997224149020)))) (node (node (node (node (lf 1597573) (lf 927836086473162780) (lf 1597573) (lf 1597573)) (node (lf 864788446912544936) (lf 1153011673955860492) (lf 864788446912544936) (lf 864788446912544936)) (lf 1876131) (lf 10938974232)) (node (node (lf 43432789794827) (lf 6862999530218191224862) (lf 43432789794827) (lf 43432789794827)) (node (lf 138550948823212) (lf 9003074054247129382960) (lf 138550948823212) (lf 138550948823212)) (lf 1144045712428351662) (lf 927853686511222860)) (node (node (lf 3959660571) (lf 9298086849239174463532) (lf 3959660571) (lf 3959660571)) (lf 647239) (lf 2089087) (lf 9371756716550672252944)) (node (node (lf 32438747504683) (lf 9371900852629469298742) (lf 32438747504683) (lf 32438747504683)) (lf 1990867) (lf 3457353) (lf 927837185984806936))) (node (node (node (lf 13221666949) (lf 918833285130780700) (lf 13221666949) (lf 13221666949)) (node (lf 12148170901) (lf 1044931880103051278) (lf 12148170901) (lf 12148170901)) (lf 15369543845) (lf 107212987154460)) (node (node (lf 1187857) (lf 9371810767442782191646) (lf 1187857) (lf 1187857)) (node (lf 34638576082975) (lf 140753462165614) (lf 34638576082975) (lf 34638576082975)) (lf 139104664461493) (lf 837748699420622864)) (node (node (lf 104464276209814) (lf 7084387489496965791790) (lf 104464276209814) (lf 104464276209814)) (lf 1679437) (lf 17249067261) (lf 9371873810140984098832)) (node (node (lf 59926672416805) (lf 9371864829330008408128) (lf 59926672416805) (lf 59926672416805)) (lf 974871) (lf 3490133) (lf 954863182198259736))) (node (node (node (lf 756683911430455428) (lf 1135009369000722460) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 9076653868811560468630) (lf 1099005862360285204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16846250155) (lf 139651063988252)) (node (node (lf 936845489248256136) (lf 9371756729744811786280) (lf 936845489248256136) (lf 936845489248256136)) (lf 105015911309471) (lf 17114783927) (lf 954842291477118992)) (node (node (lf 1351843) (lf 9372080992216517935150) (lf 1351843) (lf 1351843)) (lf 100949364644900102929465414) (lf 3391773) (lf 139646432673816)) (node (node (lf 105015240155303) (lf 17181769811) (lf 105015240155303) (lf 105015240155303)) (lf 1007709) (lf 3441009) (lf 1135019264605519896))) (node (node (node (lf 42334217707533) (lf 1144052852273938460) (lf 42334217707533) (lf 42334217707533)) (node (lf 138001528610987) (lf 7010555475006696325162) (lf 138001528610987) (lf 138001528610987)) (lf 1135037413527748780) (lf 927848737702264884)) (node (node (lf 116560313360516) (lf 9371765739143089799212) (lf 116560313360516) (lf 116560313360516)) (lf 2105537) (lf 17114816747) (lf 6641602564839673528336)) (node (node (lf 127005875364007) (lf 7822347327737772490804) (lf 127005875364007) (lf 127005875364007)) (lf 663631) (lf 3408183) (lf 1134999473395925016)) (node (node (lf 26941055115281) (lf 9002803816279254106120) (lf 26941055115281) (lf 26941055115281)) (lf 8389369933) (lf 3506557) (lf 927828389891653660)))) (node (node (node (node (lf 1597575) (lf 810743593928343580) (lf 1597575) (lf 1597575)) (node (lf 32439284441139) (lf 1153014972490792972) (lf 32439284441139) (lf 32439284441139)) (lf 1990891) (lf 107214463729688)) (node (node (lf 113809185431691) (lf 7822230222052832739358) (lf 113809185431691) (lf 113809185431691)) (node (lf 35738356244527) (lf 1099005865178857534) (lf 35738356244527) (lf 35738356244527)) (lf 202317522370608) (lf 1144026468625399884)) (node (node (lf 12550660251) (lf 9372080991117006307372) (lf 12550660251) (lf 12550660251)) (lf 4765294601) (lf 14093884494345342271550) (lf 7527109330774125920272)) (node (node (lf 8633913991695816810658) (lf 7822284280641524072506) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 12544308438262509879364) (lf 3391821) (lf 819754091852234776))) (node (node (node (lf 9597689991) (lf 1144013269854748700) (lf 9597689991) (lf 9597689991)) (node (lf 2007221) (lf 9002749779680795328532) (lf 2007221) (lf 2007221)) (lf 16040911015) (lf 102265520603164)) (node (node (lf 3288473613) (lf 9298113863140357341214) (lf 3288473613) (lf 3288473613)) (lf 69823216672815) (lf 1135041812513980596) (lf 954842291477086224)) (node (node (lf 2080612377) (lf 7527136368864564609070) (lf 2080612377) (lf 2080612377)) (lf 100344827939109294114947084) (lf 141304291885248) (lf 86863432089624)) (node (node (lf 11879686285) (lf 9298113881832055013440) (lf 11879686285) (lf 11879686285)) (lf 2023641) (lf 3473751) (lf 918836583665713176))) (node (node (node (lf 92368641532036) (lf 954868679756480540) (lf 92368641532036) (lf 92368641532036)) (node (lf 12953493673) (lf 1153055654958497812) (lf 12953493673) (lf 12953493673)) (lf 8389500973) (lf 954870333990141982)) (node (node (lf 7748434236364146507923) (lf 7084333445201925619756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200551866527) (lf 25233899636) (lf 6641539514444890226704)) (node (node (lf 29140078370853) (lf 9371765743541136310324) (lf 29140078370853) (lf 29140078370853)) (lf 114912858300559) (lf 3359007) (lf 819741997224149016)) (node (node (lf 131403384971431) (lf 6051198663690790535176) (lf 131403384971431) (lf 131403384971431)) (lf 614427) (lf 3375481) (lf 1144027563506122776))) (node (node (node (lf 95117487743109) (lf 6641602572536254922782) (lf 95117487743109) (lf 95117487743109)) (node (lf 16980123835) (lf 8781587021274110623786) (lf 16980123835) (lf 16980123835)) (lf 8523735119) (lf 1135014320695902262)) (node (node (lf 3691241495) (lf 9297996777246626889772) (lf 3691241495) (lf 3691241495)) (lf 1630403) (lf 2072701) (lf 9297933711458680799248)) (node (node (lf 8486322024707295297670) (lf 9372080995515052818484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5436448785) (lf 3391803) (lf 837764092583575576)) (node (node (lf 4362477609) (lf 9003074032256896827400) (lf 4362477609) (lf 4362477609)) (lf 1040479) (lf 3408255) (lf 774711497837576220)))) (node (node (node (node (lf 7158066364012550996100) (lf 918829986595848220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816485367955) (lf 9002803818478277361676) (lf 102816485367955) (lf 102816485367955)) (lf 15906709733) (lf 112161125400600)) (node (node (lf 113810124972175) (lf 7084387480700872769566) (lf 113810124972175) (lf 113810124972175)) (node (lf 35738356211743) (lf 1153052359644790852) (lf 35738356211743) (lf 35738356211743)) (lf 16577896691) (lf 1144030866671910996)) (node (node (lf 15944730714125) (lf 7822230230848925761582) (lf 15944730714125) (lf 15944730714125)) (lf 180325276221448) (lf 141304358985919) (lf 7527136352371890192400)) (node (node (lf 1417261) (lf 9298077849736501100602) (lf 1417261) (lf 1417261)) (lf 1098997070630109380) (lf 3408207) (lf 927840484519739416))) (node (node (node (lf 11208351879) (lf 927841584031383580) (lf 11208351879) (lf 11208351879)) (node (lf 16443154581) (lf 8707655917696434176020) (lf 16443154581) (lf 16443154581)) (lf 15638249640) (lf 112163272884252)) (node (node (lf 114908697059469) (lf 6862963506918730334248) (lf 114908697059469) (lf 114908697059469)) (lf 106115691405471) (lf 2023543) (lf 774698303697944592)) (node (node (lf 4362330137) (lf 9371810776238875213870) (lf 4362330137) (lf 4362330137)) (lf 114912724082829) (lf 3482023) (lf 98959536390168)) (node (node (lf 1433647) (lf 9298113888429124780108) (lf 1433647) (lf 1433647)) (lf 2023623) (lf 3490139) (lf 1144016568389681176))) (node (node (node (lf 13624254603) (lf 954875276826345500) (lf 13624254603) (lf 13624254603)) (node (lf 12886376616) (lf 7010555471708161441828) (lf 12886376616) (lf 12886376616)) (lf 130307900154029) (lf 927848736896958504)) (node (node (lf 46732801155093) (lf 9297942734051098345516) (lf 46732801155093) (lf 46732801155093)) (lf 140200551768223) (lf 2056315) (lf 7526983229984559317008)) (node (node (lf 8412490009117514285188) (lf 9297996781644673400884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1071971074416656582) (lf 3457321) (lf 927828389891653656)) (node (node (lf 8781505959783715651726) (lf 1153002877594271752) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1728667) (lf 3473785) (lf 756691601501437980))) (node (node (node (lf 774698310208405636) (lf 7527046288075924013086) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953493677) (lf 8707664940288851722288) (lf 12953493677) (lf 12953493677)) (lf 140203773485231) (lf 1135014320964337722)) (node (node (lf 12282224791) (lf 7822284272944942678060) (lf 12282224791) (lf 12282224791)) (lf 6778626117) (lf 1711436586065690716) (lf 6862972500923845558288)) (node (node (lf 1333091880732508168) (lf 7600923349557583544374) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 14027448465) (lf 3408193) (lf 954857684640038936)) (node (node (lf 106114751783085) (lf 1044916486805815308) (lf 106114751783085) (lf 106114751783085)) (lf 1769680) (lf 89619861536784) (lf 954855485616750620))))) (node (node (node (node (node (lf 1106053) (lf 837764092583575580) (lf 1106053) (lf 1106053)) (node (lf 97318390276241) (lf 6493992581253686394892) (lf 97318390276241) (lf 97318390276241)) (lf 1925349) (lf 878307490117713936)) (node (node (lf 25840603766799) (lf 7084333437505344225310) (lf 25840603766799) (lf 25840603766799)) (node (lf 1135012671697354924) (lf 9002947953457562779696) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 1144045712696983726) (lf 954870336271843392)) (node (node (lf 1261021641035644936) (lf 9298077842039919706156) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1026932878448541828) (lf 17249050861) (lf 7600869285471334072336)) (node (node (lf 15637749897) (lf 9298077847537477845046) (lf 15637749897) (lf 15637749897)) (lf 679955) (lf 3375433) (lf 837765192095219736))) (node (node (node (lf 10000375941) (lf 819754091852234780) (lf 10000375941) (lf 10000375941)) (node (lf 1387172460461588500) (lf 8707800028486463782924) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15906676901) (lf 138551552344088)) (node (node (lf 7600842263877932630150) (lf 7600923336363444011038) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638576148527) (lf 1153051260938453072) (lf 34638576148527) (lf 34638576148527)) (lf 8389566517) (lf 783705503086870544)) (node (node (lf 86441664369572064459407374) (lf 7822239238048180518958) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 13758980235) (lf 1153061709118554302) (lf 9298077826646756917264)) (node (node (lf 59926403964965) (lf 9372080998813587701818) (lf 59926403964965) (lf 59926403964965)) (lf 680007) (lf 3391829) (lf 864791188308672536))) (node (node (node (lf 2751602697) (lf 918836583665713180) (lf 2751602697) (lf 2751602697)) (node (lf 11437512784544503578646) (lf 1153025968144105492) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16846282987) (lf 116561319460892)) (node (node (lf 792713258540826760) (lf 9297933724652820332584) (lf 792713258540826760) (lf 792713258540826760)) (lf 140200686117039) (lf 17114783987) (lf 864770297587531792)) (node (node (lf 4362280977) (lf 9371873826633658515502) (lf 4362280977) (lf 4362280977)) (lf 1062963875027697804) (lf 3473689) (lf 113254932381720)) (node (node (lf 25841409253391) (lf 9372081013107238862932) (lf 25841409253391) (lf 25841409253391)) (lf 778333) (lf 3342691) (lf 1144019866924613656))) (node (node (node (lf 1155085) (lf 1144027563506122780) (lf 1155085) (lf 1155085)) (node (lf 11585104751532957843482) (lf 8781587019075087368230) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1067481769849749676) (lf 878307492130979886)) (node (node (lf 116558232961156) (lf 7527091331768779194412) (lf 116558232961156) (lf 116558232961156)) (lf 12953575601) (lf 17114833147) (lf 7084306408210998558736)) (node (node (lf 100617059377319) (lf 7822338320538517733428) (lf 100617059377319) (lf 100617059377319)) (lf 1712209) (lf 3506485) (lf 810740295393411096)) (node (node (lf 3288719405) (lf 7010528434717234380808) (lf 3288719405) (lf 3288719405)) (lf 6241820749) (lf 3416479) (lf 837756396002066460)))) (node (node (node (node (lf 1138823) (lf 954857684640038940) (lf 1138823) (lf 1138823)) (node (lf 864788446912544912) (lf 6494019602851450667020) (lf 864788446912544912) (lf 864788446912544912)) (lf 1925351) (lf 13086457880)) (node (node (lf 43432789794823) (lf 7084360459103108497438) (lf 43432789794823) (lf 43432789794823)) (node (lf 138551351476396) (lf 1153051258790969392) (lf 138551351476396) (lf 138551351476396)) (lf 7449976913) (lf 954875282128011340)) (node (node (lf 3959676955) (lf 9371873825534146887724) (lf 3959676955) (lf 3959676955)) (lf 13893165191) (lf 14093884496544902529118) (lf 7084369458605781860368)) (node (node (lf 90068884478223274941366282) (lf 9372080996614564446262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728659) (lf 3490121) (lf 954858784151683096))) (node (node (node (lf 13221798021) (lf 927840484519739420) (lf 13221798021) (lf 13221798021)) (node (lf 16443154611) (lf 6272631656766815633428) (lf 16443154611) (lf 16443154611)) (lf 16040927463) (lf 107213658325020)) (node (node (lf 1140973581) (lf 7822338308443889827870) (lf 1140973581) (lf 1140973581)) (node (lf 69823216705583) (lf 140753864818804) (lf 69823216705583) (lf 69823216705583)) (lf 139104664330421) (lf 864770297587499024)) (node (node (lf 104464276209806) (lf 7527109347266800336942) (lf 104464276209806) (lf 104464276209806)) (lf 100344827939109294114947140) (lf 141304359002305) (lf 9298113855443775946768)) (node (node (lf 59926672416781) (lf 7822347334334842257472) (lf 59926672416781) (lf 59926672416781)) (lf 12618104422855913029654) (lf 3539285) (lf 1135007169977434136))) (node (node (node (lf 79174032212100) (lf 1144016568389681180) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953510069) (lf 140753058824212) (lf 12953510069) (lf 12953510069)) (lf 15772246187) (lf 878304192522305566)) (node (node (lf 936845489248239752) (lf 7822338313941447966760) (lf 936845489248239752) (lf 936845489248239752)) (lf 140200551866551) (lf 16577781943) (lf 1134986279256293392)) (node (node (lf 1368227) (lf 6863008549512073887796) (lf 1368227) (lf 1368227)) (lf 100948774286038799349235726) (lf 3440925) (lf 774706000279355416)) (node (node (lf 97318524477583) (lf 17181769823) (lf 97318524477583) (lf 97318524477583)) (lf 680011) (lf 3457393) (lf 1144026463994478616))) (node (node (node (lf 42334217805837) (lf 6346436652957855711262) (lf 42334217805837) (lf 42334217805837)) (node (lf 9224227823600260169882) (lf 8707655929791062081578) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1957999) (lf 954870335466537012)) (node (node (lf 1237015) (lf 7084387488397454164012) (lf 1237015) (lf 1237015)) (lf 17248559281) (lf 17114816699) (lf 6715389541134645952528)) (node (node (lf 6715398561535624495238) (lf 9298086853637220974644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5436465169) (lf 3424567) (lf 783720896249823256)) (node (node (lf 3288703017) (lf 1062977064535949320) (lf 3288703017) (lf 3288703017)) (lf 6241755165) (lf 3539325) (lf 954849988058529820)))) (node (node (node (node (lf 1204363) (lf 819750793317302300) (lf 1204363) (lf 1204363)) (node (lf 102816619602099) (lf 7010555458514021908492) (lf 102816619602099) (lf 102816619602099)) (lf 1925315) (lf 107214866432024)) (node (node (lf 87420906365063) (lf 9297969747952281223198) (lf 87420906365063) (lf 87420906365063)) (node (lf 35738356244511) (lf 140753059168318) (lf 35738356244511) (lf 35738356244511)) (lf 1657385143260282928) (lf 954876383787122766)) (node (node (lf 12550627475) (lf 6715425586424339398702) (lf 12550627475) (lf 12550627475)) (lf 5436383241) (lf 115457101795695841518534718) (lf 7600896307069098344464)) (node (node (lf 8633859947400709554314) (lf 9298023806540972556346) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12544200348022960848916) (lf 3457357) (lf 837768490630152216))) (node (node (node (lf 10134560903) (lf 837769590141796380) (lf 10134560903) (lf 10134560903)) (node (lf 16443154581) (lf 1153011674492731412) (lf 16443154581) (lf 16443154581)) (lf 15638249700) (lf 107214866432028)) (node (node (lf 5435957257) (lf 9371900839435329765406) (lf 5435957257) (lf 5435957257)) (lf 69823216672799) (lf 1135041812513849524) (lf 1134986279256260624)) (node (node (lf 2080612369) (lf 7600923345159537033262) (lf 2080612369) (lf 2080612369)) (lf 100344827939107644646129676) (lf 3252619) (lf 92361661317144)) (node (node (lf 15906250925) (lf 9371900858127027437632) (lf 15906250925) (lf 15906250925)) (lf 1777815) (lf 3490135) (lf 927843783054671896))) (node (node (node (lf 2885804043) (lf 1135012667535654940) (lf 2885804043) (lf 2885804043)) (node (lf 12886393012) (lf 6494019616045590200356) (lf 12886393012) (lf 12886393012)) (lf 7315497005) (lf 1135014319085289502)) (node (node (lf 1220629) (lf 7527055302971760164908) (lf 1220629) (lf 1220629)) (lf 105015642808479) (lf 25233899636) (lf 6715326490739862650896)) (node (node (lf 99517413531813) (lf 7084387492795500675124) (lf 99517413531813) (lf 99517413531813)) (lf 131405666967695) (lf 3473695) (lf 837756396002066456)) (node (node (lf 131403384971407) (lf 6493920521460625080328) (lf 131403384971407) (lf 131403384971407)) (lf 1007643) (lf 3408249) (lf 1135023662652096536))) (node (node (node (lf 112709673787525) (lf 6715389548831227346974) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550840493) (lf 1071984266072408106) (lf 12550840493) (lf 12550840493)) (lf 8523735087) (lf 878307492936286266)) (node (node (lf 10671546515) (lf 9371783753541599313964) (lf 10671546515) (lf 10671546515)) (lf 1663171) (lf 14020088513050675347548) (lf 9371720687753653223440)) (node (node (lf 1384489) (lf 7084387493895012302902) (lf 1384489) (lf 1384489)) (lf 663569) (lf 3440955) (lf 864785690750451736)) (node (node (lf 4362477585) (lf 1153055654153191432) (lf 4362477585) (lf 4362477585)) (lf 778271) (lf 3441023) (lf 810740295393411100)))) (node (node (node (node (lf 4630683653) (lf 927837185984806940) (lf 4630683653) (lf 4630683653)) (node (lf 133603213631667) (lf 1153018271025725452) (lf 133603213631667) (lf 133603213631667)) (lf 16443580645) (lf 112163272884248)) (node (node (lf 113811198713999) (lf 7527109338470707314718) (lf 113811198713999) (lf 113811198713999)) (node (lf 69823350956087) (lf 1062977069367787600) (lf 69823350956087) (lf 69823350956087)) (lf 16443662515) (lf 1144052856904466556)) (node (node (lf 1946329101) (lf 9297969756748374245422) (lf 1946329101) (lf 1946329101)) (lf 1663051) (lf 141304358953151) (lf 7600923328666862616592)) (node (node (lf 26941055131685) (lf 9371864826031473524794) (lf 26941055131685) (lf 26941055131685)) (lf 972894631594852500) (lf 3440975) (lf 954862082686615576))) (node (node (node (lf 13355835527) (lf 954863182198259740) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 9002803822876323872788) (lf 1499191) (lf 1499191)) (lf 15638233256) (lf 113262784528412)) (node (node (lf 114908697059465) (lf 7084324435803647606824) (lf 114908697059465) (lf 114908697059465)) (lf 140200686117051) (lf 974963) (lf 783705503086903312)) (node (node (lf 4362330129) (lf 7822338317239982850094) (lf 4362330129) (lf 4362330129)) (lf 130306155323589) (lf 3514795) (lf 100059182235672)) (node (node (lf 26941189349415) (lf 9371900864724097204300) (lf 26941189349415) (lf 26941189349415)) (lf 1630359) (lf 3539291) (lf 918839882200645656))) (node (node (node (lf 11476787339) (lf 1135019264605519900) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 8707655926492527198244) (lf 1531963) (lf 1531963)) (lf 139104127590605) (lf 864785690750451747)) (node (node (lf 46732801187861) (lf 9371729710346070769708) (lf 46732801187861) (lf 46732801187861)) (lf 1581121) (lf 8523849851) (lf 7822131135164449013776)) (node (node (lf 8412526037914533249156) (lf 9371783757939645825076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 936862535504150670) (lf 3244331) (lf 954849988058529816)) (node (node (lf 8781505959783715618958) (lf 6272640657369000624136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 2056395) (lf 3506553) (lf 774706000279355420))) (node (node (node (lf 918828891648401546) (lf 7600833264370896437278) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16980123829) (lf 8707718983484380266544) (lf 16980123829) (lf 16980123829)) (lf 140203773452495) (lf 1144021520219095098)) (node (node (lf 12282159239) (lf 9298023798844391161900) (lf 12282159239) (lf 12282159239)) (lf 125908377247941) (lf 1711436585663037532) (lf 7084333429808762830864)) (node (node (lf 128104984289447) (lf 7822284278442500816950) (lf 128104984289447) (lf 128104984289447)) (lf 14027432081) (lf 3440961) (lf 1135001672419213336)) (node (node (lf 97318524526737) (lf 8707529812508821061644) (lf 97318524526737) (lf 97318524526737)) (lf 2097368) (lf 107212047581200) (lf 1134999473395925020))))) (node (node (node (node (node (lf 1138821) (lf 864785690750451740) (lf 1138821) (lf 1138821)) (node (lf 106114751766673) (lf 7010501415318493364236) (lf 106114751766673) (lf 106114751766673)) (lf 1990885) (lf 1135014318145765392)) (node (node (lf 43432789811215) (lf 7822203200455068467230) (lf 43432789811215) (lf 43432789811215)) (node (lf 138551351525556) (lf 1071984266475061296) (lf 138551351525556) (lf 138551351525556)) (lf 1076488969238724782) (lf 1135014321366990912)) (node (node (lf 1269787) (lf 9371864818334892130348) (lf 1269787) (lf 1269787)) (lf 8412670172895966150788) (lf 16980549869) (lf 7822230214356251344912)) (node (node (lf 8560081976655523119240) (lf 7822347328837284118582) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1745107) (lf 3408201) (lf 864786790262095896))) (node (node (node (lf 13221601413) (lf 837768490630152220) (lf 13221601413) (lf 13221601413)) (node (lf 1482931) (lf 1153051256375050252) (lf 1482931) (lf 1482931)) (lf 16443547845) (lf 139651063988248)) (node (node (lf 7600842271574581174410) (lf 7822284265248361283614) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 34638576148511) (lf 1071986469256413292) (lf 34638576148511) (lf 34638576148511)) (lf 7852433461) (lf 810727101253746704)) (node (node (lf 105014032031887) (lf 9297978763947629002798) (lf 105014032031887) (lf 105014032031887)) (lf 13893197963) (lf 1153061708850118846) (lf 9371864802941729341456)) (node (node (lf 59926403964941) (lf 7822338327135587500096) (lf 59926403964941) (lf 59926403964941)) (lf 974919) (lf 3424597) (lf 918834384642424856))) (node (node (node (lf 2751668233) (lf 927843783054671900) (lf 2751668233) (lf 2751668233)) (node (lf 11437512784544503480342) (lf 1044949472692011028) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16040943819) (lf 138549404860444)) (node (node (lf 936828446616682632) (lf 9371720700947792756776) (lf 936828446616682632) (lf 936828446616682632)) (lf 140200686117023) (lf 16577880247) (lf 918813493921284112)) (node (node (lf 319523) (lf 9298113871936450363438) (lf 319523) (lf 319523)) (lf 1062962225558880396) (lf 3490073) (lf 116553869918232)) (node (node (lf 97318524510351) (lf 140747421147156) (lf 97318524510351) (lf 97318524510351)) (lf 761939) (lf 3375473) (lf 927853678659469336))) (node (node (node (lf 24740957921293) (lf 1135023662652096540) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550758555) (lf 1071984265803972646) (lf 12550758555) (lf 12550758555)) (lf 1135037413930401964) (lf 1135014320159031342)) (node (node (lf 116560313360530) (lf 7822239236948668891180) (lf 116560313360530) (lf 116560313360530)) (lf 17248559295) (lf 16980598971) (lf 7822176171160722800656)) (node (node (lf 100616656707719) (lf 9298077846437966217268) (lf 100616656707719) (lf 100616656707719)) (lf 5436465229) (lf 3522869) (lf 918826688060915736)) (node (node (lf 4362477615) (lf 7010555456314998652936) (lf 4362477615) (lf 4362477615)) (lf 8389369941) (lf 3441021) (lf 864777994168942620)))) (node (node (node (node (lf 1204359) (lf 1135001672419213340) (lf 1204359) (lf 1204359)) (node (lf 864788446778294416) (lf 7010528436916257636364) (lf 864788446778294416) (lf 864788446778294416)) (lf 1990887) (lf 107212987154456)) (node (node (lf 43433863667727) (lf 7527082316872943042590) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564735) (lf 1153052358302613552) (lf 1564735) (lf 1564735)) (lf 7449976881) (lf 954875284275494988)) (node (node (lf 10671579283) (lf 9298113870836938735660) (lf 10671579283) (lf 10671579283)) (lf 1035941177349128326) (lf 14093884496544902398014) (lf 7822239221555506102288)) (node (node (lf 102816082665643) (lf 7527136375461634375738) (lf 102816082665643) (lf 102816082665643)) (lf 1744981) (lf 3539273) (lf 1135002771930857496))) (node (node (node (lf 7231862348606289805445) (lf 954862082686615580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1482917) (lf 6493992585651732906004) (lf 1482917) (lf 1482917)) (lf 15638257831) (lf 100066497314844)) (node (node (lf 26939175854089) (lf 9298077834343338311710) (lf 26939175854089) (lf 26939175854089)) (node (lf 69823216705567) (lf 1153055660864077932) (lf 69823216705567) (lf 69823216705567)) (lf 134705544077493) (lf 918813493921251344)) (node (node (lf 104464276177038) (lf 7822257252446690033710) (lf 104464276177038) (lf 104464276177038)) (lf 100344237589254090412032012) (lf 17249067201) (lf 9371900831738748370960)) (node (node (lf 59926403915789) (lf 9298086860234290741312) (lf 59926403915789) (lf 59926403915789)) (lf 1777875) (lf 3359063) (lf 1144014369366392856))) (node (node (node (lf 92368171745412) (lf 918839882200645660) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282405033) (lf 9003074038853966594068) (lf 12282405033) (lf 12282405033)) (lf 1941613) (lf 878307491057238046)) (node (node (lf 10403094675) (lf 7822347321140702724136) (lf 10403094675) (lf 10403094675)) (lf 105015911243935) (lf 1144050111280365750) (lf 1143993478645252112)) (node (node (lf 1400995) (lf 7822239241346715402292) (lf 1400995) (lf 1400995)) (lf 100949364644900102929465358) (lf 3473693) (lf 783713199668314136)) (node (node (lf 131403519221927) (lf 140753461166163) (lf 131403519221927) (lf 131403519221927)) (lf 1007699) (lf 3482023) (lf 954876376337989656))) (node (node (node (lf 95117487743115) (lf 9371702681051725103134) (lf 95117487743115) (lf 95117487743115)) (node (lf 12953542837) (lf 1153018273038991402) (lf 12953542837) (lf 12953542837)) (lf 7449960527) (lf 878307492667850806)) (node (node (lf 2080579607) (lf 7527109346167288709164) (lf 2080579607) (lf 2080579607)) (lf 17248559281) (lf 16846315707) (lf 6862963493724590800912)) (node (node (lf 8486285992611741450374) (lf 9298113875234985246772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5436465169) (lf 3506487) (lf 810742494416699416)) (node (node (lf 4362477613) (lf 1071984263790706696) (lf 4362477613) (lf 4362477613)) (lf 8389369885) (lf 3359103) (lf 1134993975837704220)))) (node (node (node (node (lf 1597579) (lf 837765192095219740) (lf 1597579) (lf 1597579)) (node (lf 100617462112403) (lf 1044931879968833548) (lf 100617462112403) (lf 100617462112403)) (lf 1990851) (lf 105564055535640)) (node (node (lf 113809185431687) (lf 9371756724247253647390) (lf 113809185431687) (lf 113809185431687)) (node (lf 69823350956091) (lf 1153052359242137662) (lf 69823350956091) (lf 69823350956091)) (lf 202317522141232) (lf 1135020368882270286)) (node (node (lf 837756402512576650) (lf 6862999539014284247086) (lf 837756402512576650) (lf 837756402512576650)) (lf 180325276237892) (lf 141304358985975) (lf 7822257235954015617040)) (node (node (lf 8633913990596238000266) (lf 9371810782835944980538) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 12544308438262509879316) (lf 3490125) (lf 864790088797028376))) (node (node (node (lf 11208302727) (lf 864791188308672540) (lf 11208302727) (lf 11208302727)) (node (lf 12148056213) (lf 6494019607249497178132) (lf 12148056213) (lf 12148056213)) (lf 128108541542568) (lf 105564055535644)) (node (node (lf 82209907429028706310520840) (lf 6420241649148895789096) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 69823216607263) (lf 1103514964915290292) (lf 1143993478645219344)) (node (node (lf 4362330141) (lf 7822284274044454305838) (lf 4362330141) (lf 4362330141)) (lf 100344827939109294114897932) (lf 3293443) (lf 94560953008152)) (node (node (lf 15906218125) (lf 9372081002112122585152) (lf 15906218125) (lf 15906218125)) (lf 2023635) (lf 3359067) (lf 954865381221548056))) (node (node (node (lf 9597722763) (lf 1144019866924613660) (lf 9597722763) (lf 9597722763)) (node (lf 12215287976) (lf 7010528450110397169700) (lf 12215287976) (lf 12215287976)) (lf 68726792233005) (lf 1144021518340046878)) (node (node (lf 29139004497941) (lf 7600842279266732589100) (lf 29139004497941) (lf 29139004497941)) (lf 140200551833775) (lf 3080310) (lf 6862900443329807499280)) (node (node (lf 125906229502117) (lf 7527109350565335220276) (lf 125906229502117) (lf 125906229502117)) (lf 131405532717199) (lf 3490079) (lf 864777994168942616)) (node (node (lf 131403384938639) (lf 1044916486537379848) (lf 131403384938639) (lf 131403384938639)) (lf 104576584825608356753915930) (lf 3424633) (lf 1144030862041055256))) (node (node (node (lf 112711552868493) (lf 6862963501421172195358) (lf 112711552868493) (lf 112711552868493)) (node (lf 16980074677) (lf 140753059004458) (lf 16980074677) (lf 16980074677)) (lf 7449731119) (lf 927848738104918074)) (node (node (lf 12282159251) (lf 7527136367765052981292) (lf 12282159251) (lf 12282159251)) (lf 1613893) (lf 1711436586065756268) (lf 6641611572038928285712)) (node (node (lf 22542605918217) (lf 7822257256844736544822) (lf 22542605918217) (lf 22542605918217)) (lf 14027448525) (lf 3522875) (lf 918828887084204056)) (node (node (lf 91880723694654925561987088) (lf 6493920523659648335884) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 17248755921) (lf 3473791) (lf 864783491727163420)))) (node (node (node (node (lf 9463472261) (lf 954858784151683100) (lf 9463472261) (lf 9463472261)) (node (lf 8929043885775664726162) (lf 1153025967607234572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15638241477) (lf 113262784528408)) (node (node (lf 96217938911371) (lf 7822257243650597011486) (lf 96217938911371) (lf 96217938911371)) (node (lf 35738356146207) (lf 1071984268622544976) (lf 35738356146207) (lf 35738356146207)) (lf 9224480056519836713138) (lf 79166716444688)) (node (node (lf 10478164980977407000588) (lf 6863008546213539004462) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 5302231115) (lf 141304358887615) (lf 7822284257551779889168)) (node (node (lf 26941055131661) (lf 7822347331036307374138) (lf 26941055131661) (lf 26941055131661)) (lf 1098997070630109332) (lf 3457359) (lf 1135006070465789976))) (node (node (node (lf 1122313) (lf 1135007169977434140) (lf 1122313) (lf 1122313)) (node (lf 34638307680295) (lf 1153018271562596372) (lf 34638307680295) (lf 34638307680295)) (lf 16040960235) (lf 116553869975580)) (node (node (lf 114910844559503) (lf 7527046293573482151976) (lf 114910844559503) (lf 114910844559503)) (lf 106115691372703) (lf 1040503) (lf 810727101253779472)) (node (node (lf 1946361873) (lf 9298077843139431333934) (lf 1946361873) (lf 1946361873)) (lf 130306155323533) (lf 3440913) (lf 102258473926680)) (node (node (lf 34637904994347) (lf 9372081008709192351820) (lf 34637904994347) (lf 34637904994347)) (lf 2023575) (lf 3318163) (lf 927847081589604376))) (node (node (node (lf 13624270987) (lf 1144026463994478620) (lf 13624270987) (lf 13624270987)) (node (lf 11584834533905444192282) (lf 1071984265669754916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 130307497500845) (lf 864785697394393132)) (node (node (lf 117110136283283) (lf 7084360466799689891884) (lf 117110136283283) (lf 117110136283283)) (lf 4362592305) (lf 8389615675) (lf 9297870661063897497616)) (node (node (lf 1368103) (lf 7600923348458071916596) (lf 1368103) (lf 1368103)) (lf 1071971074416656526) (lf 3375405) (lf 1134993975837704216)) (node (node (lf 1450033) (lf 6494001586253917896712) (lf 1450033) (lf 1450033)) (lf 1663131) (lf 3539321) (lf 783713199668314140))) (node (node (node (lf 918828891447050372) (lf 7822194193255813709854) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16980123821) (lf 9002866888664269963312) (lf 16980123821) (lf 16980123821)) (lf 140203773452463) (lf 918841539252813888)) (node (node (lf 1677910037) (lf 9371810775139363586092) (lf 1677910037) (lf 1677910037)) (lf 117111747289221) (lf 17249050875) (lf 9371729694952907980816)) (node (node (lf 11342766217) (lf 9298023804341949300790) (lf 11342766217) (lf 11342766217)) (lf 114912791199888) (lf 3473729) (lf 1144008871808172056)) (node (node (lf 106114751783081) (lf 9002677717688710758412) (lf 106114751783081) (lf 106114751783081)) (lf 2097360) (lf 89619861569552) (lf 783720896249823260))))) (node (node (node (node (node (lf 1204357) (lf 918828887084204060) (lf 1204357) (lf 1204357)) (node (lf 106114751733905) (lf 8707601870102859120652) (lf 106114751733905) (lf 106114751733905)) (lf 1876163) (lf 1144021517400522768)) (node (node (lf 43433863553039) (lf 6715425577628246376478) (lf 43433863553039) (lf 43433863553039)) (node (lf 138551351525548) (lf 140753059053616) (lf 138551351525548) (lf 138551351525548)) (lf 1144045712696787118) (lf 1144021520621748288)) (node (node (lf 2080612379) (lf 7822347323339725979692) (lf 2080612379) (lf 2080612379)) (lf 1630279) (lf 1153060609606975724) (lf 9297969740255699828752)) (node (node (lf 1400875) (lf 9298113876334496874550) (lf 1400875) (lf 1400875)) (lf 1728707) (lf 3424585) (lf 918829986595848216))) (node (node (node (lf 11074183301) (lf 864790088797028380) (lf 11074183301) (lf 11074183301)) (node (lf 12148170917) (lf 1153055654421626892) (lf 12148170917) (lf 12148170917)) (lf 16443547813) (lf 89620801110044)) (node (node (lf 7600842271574581174406) (lf 9298023791147809767454) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 69823216705591) (lf 140753327947884) (lf 69823216705591) (lf 69823216705591)) (lf 68727329169461) (lf 819734300642705424)) (node (node (lf 87421510402190) (lf 9371765740242601426990) (lf 87421510402190) (lf 87421510402190)) (lf 8634004080183119200394) (lf 1148555360443678910) (lf 9298086833846011674640)) (node (node (lf 26941055082509) (lf 9298077853035035983936) (lf 26941055082509) (lf 26941055082509)) (lf 581655) (lf 3473749) (lf 927841584031383576))) (node (node (node (lf 92918464454789) (lf 954865381221548060) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819292327) (lf 9002947938064399990804) (lf 12819292327) (lf 12819292327)) (lf 16040943787) (lf 138551552344092)) (node (node (lf 936845489248256140) (lf 6641611585233067819048) (lf 936845489248256140) (lf 936845489248256140)) (lf 105015911309487) (lf 17114783975) (lf 927820693310242832)) (node (node (lf 352291) (lf 9371900848231422787630) (lf 352291) (lf 352291)) (lf 1062963875027648652) (lf 3375389) (lf 138546786828312)) (node (node (lf 131403519221931) (lf 140747421245460) (lf 131403519221931) (lf 131403519221931)) (lf 761931) (lf 3408241) (lf 954875276826345496))) (node (node (node (lf 42333143965709) (lf 1144030862041055260) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015911211163) (lf 1153052357631524902) (lf 105015911211163) (lf 105015911211163)) (lf 9298226494919463764140) (lf 1144021519413788718)) (node (node (lf 954862087049461892) (lf 9297978762848117375020) (lf 954862087049461892) (lf 954862087049461892)) (lf 1581233) (lf 17114816755) (lf 6420241635954756255760)) (node (node (lf 100617059360903) (lf 9371864822732938641460) (lf 100617059360903) (lf 100617059360903)) (lf 5436465229) (lf 3359031) (lf 954855485616750616)) (node (node (lf 3288719377) (lf 1044931879700398088) (lf 3288719377) (lf 3288719377)) (lf 6241820701) (lf 3473789) (lf 918821190502694940)))) (node (node (node (node (lf 1335431) (lf 1144008871808172060) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 8707628891700623392780) (lf 1466419) (lf 1466419)) (lf 1892547) (lf 107213658325016)) (node (node (lf 87420906365067) (lf 7600869293167915466782) (lf 87420906365067) (lf 87420906365067)) (node (lf 35738356244535) (lf 1071984267414585406) (lf 35738356244535) (lf 35738356244535)) (lf 202317522370640) (lf 1135019269370642508)) (node (node (lf 10671579275) (lf 9371900847131911159852) (lf 10671579275) (lf 10671579275)) (lf 5436399685) (lf 14093884496544365527102) (lf 7084387473004291375120)) (node (node (lf 6862972516324592599178) (lf 7600923351756606799930) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 64327135043605) (lf 3375437) (lf 1144009971319816216))) (node (node (node (lf 2617368583) (lf 1135006070465789980) (lf 2617368583) (lf 2617368583)) (node (lf 1482901) (lf 8707601874500905631764) (lf 1482901) (lf 1482901)) (lf 16040911047) (lf 107214597963804)) (node (node (lf 3288473615) (lf 7822347315643144585246) (lf 3288473615) (lf 3288473615)) (node (lf 34638307647519) (lf 1153055660998295662) (lf 34638307647519) (lf 34638307647519)) (lf 1135041812513980628) (lf 927820693310210064)) (node (node (lf 855771350710796430) (lf 9297996778346138517550) (lf 855771350710796430) (lf 855771350710796430)) (lf 100344827885064449117683724) (lf 17249050817) (lf 9372080975723843518480)) (node (node (lf 11068532859376786292748) (lf 9371873836529263165504) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1777863) (lf 3424599) (lf 864793387331960856))) (node (node (node (lf 92368641532038) (lf 927847081589604380) (lf 92368641532038) (lf 92368641532038)) (node (lf 12953510057) (lf 1153052356423565332) (lf 12953510057) (lf 12953510057)) (lf 8389501005) (lf 927848736225869854)) (node (node (lf 12013707411) (lf 6862972516317008347180) (lf 12013707411) (lf 12013707411)) (lf 140200551866543) (lf 25233899636) (lf 6346391609265000529936)) (node (node (lf 1466531) (lf 9297978767246163886132) (lf 1466531) (lf 1466531)) (lf 100949364644900102929432590) (lf 3522845) (lf 810734797835190296)) (node (node (lf 131404458762415) (lf 1152998479547695112) (lf 131404458762415) (lf 131404458762415)) (lf 1007691) (lf 3506545) (lf 1135020364117164056))) (node (node (node (lf 112711552835723) (lf 6420241643651337650206) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953542829) (lf 8707718980185845383210) (lf 12953542829) (lf 12953542829)) (lf 7449927759) (lf 927848737836482614)) (node (node (lf 3691192343) (lf 7600896322462261133356) (lf 3691192343) (lf 3691192343)) (lf 1614019) (lf 16846250171) (lf 7084324422609508073488)) (node (node (lf 8486322021408760414342) (lf 9371900851529957670964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 663629) (lf 3359035) (lf 819749693805658136)) (node (node (lf 3288702993) (lf 140753058725896) (lf 3288702993) (lf 3288702993)) (lf 778319) (lf 3383707) (lf 1144001175226662940)))) (node (node (node (node (lf 1597587) (lf 864786790262095900) (lf 1597587) (lf 1597587)) (node (lf 133602945179827) (lf 8707655913298387664908) (lf 133602945179827) (lf 133602945179827)) (lf 8929278100447367282850) (lf 107215269134360)) (node (node (lf 96217938927759) (lf 7822239229252087496734) (lf 96217938927759) (lf 96217938927759)) (node (lf 35738356211759) (lf 140753059217476) (lf 35738356211759) (lf 35738356211759)) (lf 202317387923504) (lf 1135023667417153620)) (node (node (lf 1946378253) (lf 7527082325669036064814) (lf 1946378253) (lf 1946378253)) (lf 180325276237832) (lf 141304358985967) (lf 9371783738148436525072)) (node (node (lf 8633913991695749628042) (lf 7822338323837052616762) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 12544308434414017740820) (lf 3359055) (lf 918833285130780696))) (node (node (node (lf 13355786375) (lf 918834384642424860) (lf 13355786375) (lf 13355786375)) (node (lf 16443154597) (lf 8707628896098669903892) (lf 16443154597) (lf 16443154597)) (lf 128108541542568) (lf 107215269134364)) (node (node (lf 79724190736521) (lf 6715389554328785485864) (lf 79724190736521) (lf 79724190736521)) (lf 106115691405487) (lf 1135041811574325428) (lf 711647907975233552)) (node (node (lf 2080579601) (lf 9298023799943902789678) (lf 2080579601) (lf 2080579601)) (lf 114912724082885) (lf 3350935) (lf 95660598853656)) (node (node (lf 8707655931444491223180) (lf 7822347340931912024140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1728663) (lf 3391835) (lf 1135009369000722456))) (node (node (node (lf 10403029131) (lf 927853678659469340) (lf 10403029131) (lf 10403029131)) (node (lf 12886393000) (lf 8707628904894762926116) (lf 12886393000) (lf 12886393000)) (lf 139104127639757) (lf 878307491728326696)) (node (node (lf 46731190542357) (lf 7822203208151649861676) (lf 46731190542357) (lf 46731190542357)) (lf 140200551833759) (lf 3080308) (lf 7084261372214724771856)) (node (node (lf 8412526040113757855906) (lf 7822257255745224917044) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 131405532684431) (lf 3227943) (lf 918821190502694936)) (node (node (lf 7010555477762724118670) (lf 9002677715489687502856) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1728715) (lf 3449251) (lf 1144052852273938456))) (node (node (node (lf 112711552835717) (lf 7084324430306089467934) (lf 112711552835717) (lf 112711552835717)) (node (lf 16980074669) (lf 1153052357899960362) (lf 16980074669) (lf 16980074669)) (lf 69826438094895) (lf 954870335869190202)) (node (node (lf 10671546503) (lf 7600923344060025405484) (lf 10671546503) (lf 10671546503)) (lf 5704884293) (lf 1711436586065756252) (lf 6715398548333900709904)) (node (node (lf 26940786663433) (lf 7527136373262611120182) (lf 26940786663433) (lf 26940786663433)) (lf 114912858316945) (lf 3375425) (lf 927836086473162776)) (node (node (lf 97318524526761) (lf 7231790286609372577804) (lf 97318524526761) (lf 97318524526761)) (lf 17181638864) (lf 3506559) (lf 918826688060915740)))) (node (node (node (node (lf 10000343173) (lf 1135002771930857500) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 8707745985290935238668) (lf 1482805) (lf 1482805)) (lf 16443613413) (lf 116561319460888)) (node (node (lf 96217938911367) (lf 9297996769550045495326) (lf 96217938911367) (lf 96217938911367)) (node (lf 69823350956079) (lf 1099005866386817104) (lf 69823350956079) (lf 69823350956079)) (lf 2007157) (lf 711647907975200784)) (node (node (lf 1302559) (lf 7527091332868290822190) (lf 1302559) (lf 1302559)) (lf 13893214411) (lf 1153061709118619886) (lf 9298023783451228373008)) (node (node (lf 59926672416811) (lf 9298113878533520130106) (lf 59926672416811) (lf 59926672416811)) (lf 9002984002601856041108) (lf 3490127) (lf 1144013269854748696))) (node (node (node (lf 22541666230281) (lf 1144014369366392860) (lf 22541666230281) (lf 22541666230281)) (node (lf 11437260579116744491030) (lf 8781505944386189901844) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16846266603) (lf 116559171977244)) (node (node (lf 114908697043081) (lf 7600833269868454576168) (lf 114908697043081) (lf 114908697043081)) (lf 140200686117047) (lf 974903) (lf 819734300642738192)) (node (node (lf 4362313753) (lf 9371864819434403758126) (lf 4362313753) (lf 4362313753)) (lf 1062963875027697860) (lf 3408153) (lf 105557411463192)) (node (node (lf 34637904994343) (lf 9298113889528636407886) (lf 34637904994343) (lf 34637904994343)) (lf 1108004269683425430) (lf 3514795) (lf 954868679756480536))) (node (node (node (lf 11476885643) (lf 954876376337989660) (lf 11476885643) (lf 11476885643)) (node (lf 11585104751532957909034) (lf 8707655927592038826022) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1135037413930598604) (lf 864785690951942188)) (node (node (lf 117110136283269) (lf 7822230229749414133804) (lf 117110136283269) (lf 117110136283269)) (lf 175926223028272) (lf 8523833403) (lf 6346436645261274316816)) (node (node (lf 30239724216359) (lf 9298023803242437673012) (lf 30239724216359) (lf 30239724216359)) (lf 1071971074416623758) (lf 3506477) (lf 1144001175226662936)) (node (node (lf 26941189365801) (lf 7010510420318724866056) (lf 26941189365801) (lf 26941189365801)) (lf 2056347) (lf 3375485) (lf 810734797835190300))) (node (node (node (lf 918828891648401540) (lf 9297933719155262193694) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16980025517) (lf 1153025970023153712) (lf 16980025517) (lf 16980025517)) (lf 140203773255855) (lf 927848738507571264)) (node (node (lf 1677910025) (lf 7600977387255553949740) (lf 1677910025) (lf 1677910025)) (lf 1026937276964839618) (lf 16980599021) (lf 6862999522521609830416)) (node (node (lf 11879653513) (lf 9371810780636921724982) (lf 11879653513) (lf 11879653513)) (lf 696403) (lf 3522881) (lf 810743593928343576)) (node (node (lf 97318524493969) (lf 1153002877862707212) (lf 97318524493969) (lf 97318524493969)) (lf 106994141370981130044981282) (lf 107212047613968) (lf 810742494416699420))))))
set_option maxRecDepth 524288 in
private def p21828 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1445aa813f0aee1df25b1c13f0ef92d8656982de8bdb0b4c096457789be0a545ae85ed0bde15dc5afc1f105bd2d761f884bd0a192d6e25e84d48b0f175c2c34b59968e0c522a7c5810a9d2d5e0a0813f0d412d5609f877096a7141c118828096a312f45a7c4df052a2d0626a85d10bde0fc42f6850c9667137c1f882a709821432475c4df054e2afa470c0bd11d6238447e84e30a522d0443b8b4904ad23861f884df097a13542e885ef0bda143415382ad11c221dc07c8b328ddf04f43774b4d897e13525a5c2f706312d2616b89e0968f144c2c14b3389be0fc4286850b051a0aac238812d166623425a1c37f072502f605e81351685073e0e782088a7b161c2eb853c968b0bdc54b4b43817a2d06098877296230c2418b45bd892e165e2ea85d70b9114d65888596800300042de8534967f10ec2a140bd817a2cf443b459f89aa11c42cf85d8967b04fc3a54b3b8b7e16a2289c5ef0b2d02f605e851300a1159e00e80788a2704440a0813f15ae1a843b784bf0ace2adc09583b301d6020404b8099162a0fe43b587770efa0d8c14f81bf08ee144a2b3cad70ede12fc088828d05a20b343be876b07e213542e885ef0ace17b40df851101d611dc09380990eed2cd61f884bd1675197659c8494817b13940288773167a02f20dfc2b1166902f632e811100a204f459f8ad7156e04ac37783b301ee025c1fc816b11a202f405d8045037d2cfe32e8111027a2adc09586ef076e025c04783e10896064a59ec773051a0b4416482cd11fa238446884bd01de057c1228b110acd2cee23984950a222ce657585c4966f0dfc06d84a507ce0e522e5c04306120dac18b459f892a15ae2e685ca8a270fc42b6856b0b7e175c2cf85f3069a0f3c2894b3582be0912599c0a111ed2cc62688b0f961e1782597cae30af121ae1f6837f01ae21aa462c37f01ae2312596c0f9165704440974b1b863e0f824eec9dd09a12c3e2f185d290d712844354b0989ba128c27b4af5961e133a549c4c90a5714ac46049e386fe23162508394873b0e14255839c91730b2c4f148b581022bd2435c3950fe3168c2f185d3099d1d8656485d28dbf129426840518fe221ac3f8805101f22c2458d8761027a1b7c45a824b051122d602880f9057a04b404b88b5161222e458e852f07622bfc462843905562a4a594c4bd15a9090e1218b2784c215a42b8c5e30ae12c9626d8ae6964717bc2b3447988f2130a299c5330acd2c8657585d08b5b17bc2d683aa8987130c26384168aff16042bf4b1f8bea16762e6859c9183138c29040518fe20144435c8c110d52c6625184d0918712fc55a48c182621d8245dc3ed116f128427b40518fe222dc02883b307622c6445d8b0d117222fc462852d15fd22fe25f88bd87e2137c1538b130a1901463f888b716360144462852d07f5014602886df027a1d82028cb1d11860fb426d83f1097e014445c82a70a1a17b42f785df09ee13e425088c1036a0dec45e4051963a230c26d83f1097e044415c812b0102025c04c88b5117e0ac423b80510a192c7629783fa957f084455f4b1b8fe222ec58cc13f0ec12c5e1688ab6962b14a41fd4b138bda2c462f785d109a901462fa85cd0b3a0fe41b1805095e30fc415a8af0961f0e9418b4b0d85722ada585c37b07f12c261648ab6960f090c582c5d70ad515062eb85409607113c5564b018bc6178427c4ad395a617b257fc2c515fb14841ef812895f713a4273841695f313ac168852695ef0e141ce4af580c6030a1ccc38507310146184834e809f013c001805088fb11e423e841695e7137427b4af188e6143a577c2bd15db03e4094410f821e023c0934aeb8bde17b2574c3f109820a6c28648bd889e22f2573c3f109820acc286416982d20922572c4c105362b52571c5e30bc12b862f28ad9072916962d284f70bae179256fc31915bb168c56dc5e30b092b662eb85a495af0b2407c8ab695ab0fc426d89e50a1a17842f185f0885710ac28f45558b7e15522a4c5e30a912b4e2f7857693cb136c27b49e389d62786264852093bf08cc25849dd8bb615162df85448b870634145455b87be04ba233c505083e119a03fc05f07c101ee03d800500fd10b621284b08397072c216817b0a6d062e099873e80a7014c0e1818a8aaf015c03e45338bde1742017c55b0a6600ba2a8c2db04a50c1617783048a6f00e40b645338a66155a217c3ff0a6e170a1abc2f100760d5c217830c887f10fc22083e088d30bbc0158429060511962258061032906d61e083f882c306d40a3c465080611a2017c147005e070c0b040a78bde1542052c0a50016029a4edc36f153506fe4ee89db13c206fc4f149dd93ca277c0de89dc93cb07040dd89e48a7717542eb857a8a7317642ed85390a7616242a28317074e040a568c385073a0e6c24f82f509ae0c64567c5d9087717342c444398876100421c4acd870a0f041df4acb86ea0c7c1ad41d183a2111c24244ef89de13b420b4445821e0062221c44508860f82564c5e30b452b1e2d285d70a952b1618e832c958714ec2cf4ac189d6148a244c447032d121e244840b090d2afe0848260957b112c1f0426584ca017c0ca4abb81e60434097417183aa05c255cc41b08652ade0888128956b08441214ab381b2040a558c37f07860e5202cc129021a038202bc05700b20f8210ec0cf0439) (ReplayFast.packedGroup 6 0x2cec2b14bcf854e230a5e6c4a509461f4a5e5cb6716422cca598caeb16652c1e5988b08948703bc2a0c4bf16660a9c1088b070be512761f3837f129e1e744b880ef097e2ccc06b83f101d317c42f985f7093a2b242a08b430622040a072c2e905c2290a003c0e9000e03925e4c4a109a12f1e002804a978b11cc24445a389b6168a5e1c3110b592f062a9834e977f137c155850c977b0bcc1f04bbb87222ee617a8340976f0ebc1ac4bb5877a04ba5d9c2ab15b92ec61618520860710841814baf894a1fc459b4b8787222e1c19a4bad8b2a17da5d5c7f107212ea626e85ae974f12742ed434585ea0d125d2c40d09612e8e21282fe84c309842bac5750bd52e8602a8078973f13ac2934b9d879e0cc25cdc31d0b5d2e6618485d6813f04bc04ec09d013e00620b8c03902e12dee226850687130d3c05684948437086c1c4442f89822dea214c5870b6610ba182c42906092016235852688c710f4231477385ea127c1cc45a98a5216a21dcc3b906c11bbe16b8128812720143b980930ddd2e5e2ce85f509112b7e17b83e315be2d0a5cac7f107292e4e1a48b1f0a152e461f280d9094e0e525c7c4c905ae149a018c03100952e3626d88fb897a23ea5c5c2d115e92e26025800d01c12bd627585208aa716742a94add88e6143a561c4db0a1523f61d484d091f711c428548f9804200741a34217898a085c1c448f7875610ec18b43f787820fda47ac5f111bb2b8c2f748d189b621de25e850a8cbf2b9c5908b668cb7004c070441b88362ae420684ae8a6b2b741c84443958617a21aac44306aa0c9a25dc309069512ce0108300885f128457a4093812610bc1b788f4885f024c3b98b0b075e0da447b8acb013212ea049c77309660dec1bc88f511ee0c2418e809311ba14fc47c83c1162a23f425e84710a6a0d220fac5b309a9024e259837b11ea0de447b831d06121dcc054809302e6197c32d88fb07d2113c0fa8b8911f20f041fd8531170210bc25dc87702622012217c47511a2025c235847511a20b64096812b077a0f7c29341f5889e0fa418e830902020c5c2c185850b0e10ec28985910b9217641a4832b092e135423a846f08da0be425d842f03e92e2617b8b4306562e1e2c985a6970b0d3c58f850e8a7f0f8c17b853f16852e0e1e08b1497030d2424785cf9586173a45ac34b116a0cc246ec0d3100a035c06a88f9073a2372568c31515a20caa5bfc0f300312df625e8b7b89b614325bcc44f09252dce1888b428a87109418144b38ee6150c5b984b311f60ff429488fd16ef12f45bac53909a92dce3b981b511f2035c4024b718ec20e422a1c773036a23e41bf8b7101fe12cc47d83f907fa0ebc29488fd07e212f426a85d10ba62bac2d68ac906220c245a188f707920f8c28588f508d612de18f8358896706d447c84a107ca150c1ca4405896e10142594b7182021dca068c0f301a10ffe2718522800300041ff439d87820e725b7c4df0a192cb604d835e95e314a4578441d883a0c0a2f7c3ed15e5058e0b181da8ac317bc267442f885e1582578c4c9118117be1d283148bc7138c28f45d7863a0d222eac3cf09f1173601483028b8311cc15884888b7f11341a145bb88e20d222dcc4db15e1024e04988048b6f007c010839a81f703ec01b83be8b6b0d9c227858186560d24289858e837f13040df418b826e062a0a2c3ed13c9014e0a2805282e3052c0b8439786fe0e5a1a5c3ef06950e561bf839487230dfc1c8450d87e21432091c3f30245143e1f8850e8a170fc4285434f87de0d3a1a4c3ef06910d361f7834c8aeb16042ba45658b0215922d8c5bf0b6112762df849c8b1716fc2c545938b9a164a2acc5cd0ab114462eb85108b67175c2ea45378bc614da2c8c5e30b2116be2f785ae8adf17bc2b743ff8b820ffa1eac5bb07a916c62dc83d48b5f16d41ea45378b6e0f521d5c5b1075514462d783aa893b16cc1d5448987e214421c5c14b0a6d074621881d082b7053424441498292056a17fc2ef05fd0e261c4849c84cb053413240d1871603420abc14902ad05660a4815882df052c0b7418f829a063a0b6c14b02d905ae0a5816a87430e141d0439b870a0e6a1cfc385073d0c9e179832686030bbc180430385de0c0a186c2f10619065e0a68196832305340c84195829a06520c9c14d032508760a7821c85930b245964a93857e2a4a0e5c14b039511960a6846496db0c7c1a14b6b812e2d9608882cd0255131e59084d08857131c21545a989c62d222d1c4a70b450e4e1bf83ed089e0bdc5b283930b5216fc2f484f896cb0fb408d84f9066a2b862f485958b7e16522d1c37f07da168a56dcb3b0bd12b4656d85908b4713dc06d8ae08a7f2b7418a4093817a23ec02887730a7e024c1e088f8812701140494589894223142a1c76109ad14fe02880bd11f61dcc5b28045012623e414381b516d60d8c56880d3020614e42a184d50b9a0e942c483168127035c462886b0b460ea42f1853f0205023e047809300312dae07580ed162e21da462c3ed11892da62e984d696cf12fc2684b65817a23ec47e84bd0ee621ac47c83c1017a14c41fd4b55897a136c470c3ed094622ee59884f68bc312f426d8577894213442e981cf8bc6178445d40bd91c2014405e857703e20ec427185290a42147c21c81cf150d14ee29d82de8aef2c5405ec8e1017a)) (q (ReplayFast.packedGroup 6 0x4a2068c10d01a123ae08584dd110d15b615280f117e6042c2b685550245197e15c812a8b77134458784fa84430e5410882208a830c741a644d387b6148a1d5c0f716fd0e4e1b7831d061216ea157c0970255076e1b7839281cb093c1d580e503b6134c157865f0a82237658e83b1078915060ed83ab049e094407284d3055e12941f380db0a822f545ff465f81b60f9c252865e855f1ea43da82af179a2c741d883c50faa0c4647585710be22cca157c1090f5223743e9852f163a0ff41d8836317961f54271852b15fe147c161875b08d60abc1bc831091bb042426e88870eb623742f881fd16661f52443c211054a2c9c5f945418a5a197a269c2e903b603941d5824f0a82221c3d484bf09a6174c57182710fa60fb427d845104de1de2443c1db0756036c1f380e50a82093c5fa865f97ae2e522c4c37907f90abe3d487cd0f1603c418482af17e115061388bcc862304cc358424582661ab20edc3ab01ca1d14252824f0e76076c07580f10e622c3439e8bcb0e9207f62968afe83b70394127873b097e0eac3a284a506221d2426885d10ba6029c5918aeb15c62f3c39e81db0e622c341d98b1d0e8e0f944f241db849e1cec1598ae7048a12241e9815d08d611cc0918737010207f415b81da86231d14252852d15fe1cc425f84d30ba22c8c5f78bf50e7903961d5824f01ca0c4441d80ef0b12128c4328b1d04e20ec44238541078a219a2c4c0e5049e0c4441d80ef097e09441d585890cbe0fec1d884d30ba22c8c4438c0117a2219a600c52b04e20a34461884697a32f3c4e2c271108d221e20288868cbf03941278bd50756162418889c5107603bc25f865e938b0fc41f9886715fe1faa32fc3fd06c6134c2e8853900821b241bc885f061227142d64311849e09445ea83ab01ca162425280d90622197c5e884b9078a2ffe2028a5097a3093c07283ab0b12129406c83110cbe2bfc55880ef01da1f824b3c4a517290c461fe8363097a13442e98ac9062203fc29c465f907e12fc32f458985ca14b42978589094a03644b38b73897e12f441f496797a220f432fc0ef1561162641d8bd910ce219407784a309b6134432f85d10fd62c8c5758bcf171a142c423885f08e6044451f881c81cb0ba44b38aff0b120eac06a8bd5049e04f41fe83fb07662c345b9870d0e5a1c5415380e496e72bfc1bc8ba7090e2dcc5278bc3938211d44a34ba78582025c0964b73890e293c592c47308e2250257fc3fb13e70ec41d98afe938f2e9c26a49678b120eac06a8bd5049e04c444b896707fa03bc25f89c7138a2d3409e85d10db616b41bc8309115d259e296852f11ef22cc5aa88b08b130eac245cb371592174c25284d687870b1429043ab8786122c5ea8251049e0eac20288f707ce16243ce8791094212fc26885d315c613ec2f784510f2609bc3b6458984a2093c2c4894f097e03bc06b83e706fe271c52584d5030617442e989d90b5a2b245b948f7905e1ce42508a51110f04044f9818315550eae1e1837f0916094412783fd06c6221c4118739097e03bc1d586bd008222f4415837510520bdc18c843b0bb22d3245ec3ef061223da1d5c36306fe0dec1bc882910560bdc1f78309062a10ec1d5488789160ff41b18b1d07660ec41e18251049e09c444389670f260f1425f88bd0f3d259e58e83b107fa09441e2813d01ae0f9c5a680ef097e0dfc2e885d30bb62b242a28b430206259c1f88bc292cf1c2417b837b12cd221e1f3879101ae2c944a88aff0262221a592c37f07e212f426a85d10ba614e456480ff17862d0a4b6c4bf07ce035c5ca43c384a20f0c2d9824f169a25321e1c5f304a20f0c4ab879b105a093c4a6848b17fe25b4592896f17eb0aec275852107620fea592c4bf17ea2c9415c889097ff2c741d98b0d17f50f0e128824f129a2fe42f283c297f312fc0fa43c585c214aa1e1c2510f3620b4127894d091603bc25f8b4d0ba22fe41e183c507d60ff42d6896306ea0c244b44bf997f2258c09e870517fb0dec1fe4bfb826222425fcc36f0be6166c599896f027a1c145fb896d163a138c1fe83b106f2147c4b4846b17312fde26e844f09f1122e5ea8251049e14b42978405091625344b78bd917ee22f44ab4bf784a214b45ea852f080a122c4b7896d049e25345ec82e516262fd626d8b250a1a2e3444882b112d2044448c8a3f814204aa245c52f0a5a0944127848b10461e444a78951093b12f4435448b8a5e14b417682e504a2093c25f8bf5093a28fc1f284a109b613442e885d315d62b8c28584f30bc2113c5c6848b091a20a44158375150528fe12884bf17ea25643ce882f01ae04c409e88930e0e044409580970132246c243896b056211d451f449d897e2fd459985f30b661344250849d105d2fd63cf897110d620c25f9c0f117dd2fc60468bc19782048a5c3c3e305ee2e1a5f7c2a511852fb62d885e88ac7129455842218ac608825f5c45509f1262e25f84bd13152fa61d983fa960f128c583440d881a12d25f3c47315292ac63f8831093bb0204091439781360322188c37f15620e5c18889dd02050c4618885ad0ba2134a5f2c36f15bd1d861f1876107292f8e25283e317292f8617b8b4297bf2b6c4f24bdd894a1c1a5edc4db098e14325ecc4bd097e26225ebc4bd097e1eb25eac251000d2f4e17483fa97a312841f28b948ac7) (q (ReplayFast.packedGroup 6 0xc7428985af18fb0e8c2eb4ba588022e92130c26115e513362038415096107362078415099a073263dc407081e10ca3b3c4a112dd0c163b380430d6100ae015830498f312f45f14c7785ee1ed263ac04513dd2d0625e84df055a2d023b0c4a501b21d8426b4c7386de16f2638c4bd1681150e1e08af70a8618aa637c45303de01a450b4c6d86ce0ad461d4c6b81da040a19ac46507c10cbe19783c706692fd62968bf498d3079c59a45b58b6a179a1a8c35107c1102e20c84330816117a633c379064d3196042834a98c70bdc3ea49e18a5a0afc4f044118806104425744d188ee1342630c4c90a49317e6108b0897530fcc5d44c5d807a032262dc09b06b92fae26e8bea98b30ab45b74af585762bd262bc455088d2c9e2018b2698ab0b0c2954c538312098a628c4a31842310a2bec1e5052211d416f84950ad615f2627c4a1186d31362528c3698970b7c5978446989311d462385cf0925311e23a85408b7b16f426a405183e207b40284c45973a13e2286c5c50b8e2bac2c8850d173b0f245ce4c4389463106227844695e30b5457848c18a5223024fac31d061230ba1afc3f9075e0d7a178c4bf097a25fa0e6c2f1070e0efa036c06d00e200620e4c1cd0392149a211ca19071e27d20abc42302ae109c2834c3f897a30d261ec37f07c614da31fc63f0c860062317c62f0c5a00622cfc4bd0b3d14d61f482f7094214d418a4c3b897a30e62388489163e150261bc3e305ee2dc65b884d69753042c5d44c3587c60bdc2528baa98630fec1d88c3098670b3455b4be997d204b2618c4e305b2148218cc36f06312b5625e82a115a92f6e25084bd05422f6a617c4bd09be11c45c9412187e60c7418483150b06144c2d6812106950c661f182f709aa174c2ec8ac908762d0c0808318985b07b416f4c2b889e30a66108446984f113c1b78c25863a0c245c04c2387d20bdc1aa4be381b22f8a610c5e5183f16cc26b480586120c741bf83e305ee0c542c185130b5e0d2426c8804983b04b41d983f898130a54147883e8bdb03e42f64bb195b60e42552c379154a2ba61d783f8954b026c23f835e94bb0fc457585ad079a2d724f5c37907f20ebc1d9835b07ba049a443c3e317c11c463888c0889a312f42684079842201e2377c3e917ed1a4608588868b8313042e0418b8276062a345c4db15d11a2607c86ee8c570f041cd460f89be0a545ae45b58ad6125a1aac4a1175501761f0805d06a90c3601b830c8b030c742c045a5863a0fa42da449b8222049a241c52f1801109625385a507290d661b3842482df05bc61041758be22b8c4f2416f82ea05641ac852d02de13fc241860f0d22126c344460f889e183a308c3c10731183e20784130902101c2198c1f183a11c4552416f85e6104c178840f06f205bc1ad44ff85de0bcc1bd833e8907188c098864686b30bbc20a840f080e30045fe84af08660d6434b8b450d1d0d660048017002a00441ac868b09422aaa1acc44f154d05de56d844682eb101c209815908c2117c17782f3184201d40b9c37b068105be04d848306b105661798387002a005c08f852f163a0ec41fe8c2106f205cc0ac8271022a0f8420784130902101c21983c10012105400880e5049601340b784b505ce13fc4f58aab008a1844252861e82e7103c2718bb10a3d05662978b1d081e30841fe8379183a0f04209848102b203940b7c60f026218aa0acc407081e10cc004801102e60134008840f02e605bc004840702ee0814100815902ea199e23a84710ccd05d64f68a6502ea29720bbc011081e05cc0b78c1f08e205da610cc210c1604dc2ff4c21826204cc2fd4c1f8c9204c4312417793da29940bb8a84983b18ec098861c84cf099c1f04c1b8a9e047221bc437009a01144ea4b7989ca0f82048c091064a0d6a27dc30901ae14fa27ac37116f1097e1678af484bb097c1e9825c888f13d41e484fa8327016c2238192983304c43294c1782621f0a60ac2f71149304e112824882d7161c5884039807205aa608c03502d9116622c8416981f1aac36b81310d850ea602d815a848310c41c5423f84820ea411f49eb93ce27b424689ea8327074c0c942af85820aba345c68d0d1600625d8c41317de2ec42404bb389be2eca606c0f9057a04b2605c471072613045cb441d80421072012c4bd00493026376880300ce23b2261c00f0022130a388cc0900d601943884223894a088a604c6c100d2210a603c0e504a915965e782548a5714ac1d88b1c84472cdc06d85ab0aca088a602c465088e09941f04bf3888e06422b4c549180501e60858bf3054a15a202bc057004601e2211c42302ad15a62b4857104b9300e1f5806b023905c6218817098030f041fd4bff8a122f5a5f8c4a30f6d2dbe25e8b6e804f009c015839a97df103c209848497ab0f2c1a44bd388fe2b025e8c3cf0691126e25e849a975b04b41ee83bb06c1126e5898b8c884b0c742388331175a142a10ec3c1019e126c10e8424979f03945e5c3c117a52dfe1e0839916fe2bda212c4b1084a0e6a067caf70732033c5bfc02901c1134626d802589a22c842854023804600941cd408f81e6023c222c0f3025a04ac07b8444958b130c292405580aa028a23cc52108f2148a08dc53f062a16142c8811b15890c2e088812a812b0c2c04a835a964f104425a4aff8142217a079c10d01e6) (ReplayFast.packedGroup 6 0x12dc565846b0136122415a8816957330045fe8c7510a221342598b4486bf04d41af442b86f22cb220cc42b08322ae42834b7186d215f21afc09102720d7c2718529162a30045fe83fd07621d143a0851f186e11ac24f8b7b18492b3e29d84d4954b14a45fe48c1875e0d6a090c2f7024116fe184836919650d7e3a484bd054213542e88aeb091211ac23984710e6e1d0c1bc809b06bd165e63b87b08a7f053c0a582488a3b07ec06144f3859e133e58a83b1118111ee41880d910cd024629f8b7101221f021c5cacf09a9024665e84a1071a2e7c5b8853f0e7e0dec1c587a3012210143ca800701b62cdc5238ad906d20a2c2f287bd00ea111c18f85be871714fc5cf837b197a12841f284bf099e32345d5409196e214fc5cf8bfd0a622c2c1d8837b197a12841f2811f01221ef41b4844b05ea2fdc27985970f5d024658583af17fa12dc5658091154a147423d838a997b2e7c5b8853f042a1efa5cfcb710a7e2e7c3dd4cb986f20fe20e7c1cf0be1288e0358a22992710ec5884b9f973e2dc429f8c4f0f7d2e7e5b8853f0f7614fc5b88c928b2f0b2c5cf846b0b2d324e0da836306f232e41f487bd089e324c2234cb9893e184417a83e90f7a113c64bc31d192d1086031811c883f108420f8398996b128c5b34ca786120234650c47519652cfe0818b3f16212eee0408aca96e314fc5b8813110a52dc60988b708ab30da4184808d0ab12dc629f8bbb16160f0442884a107ca0dec5b884d7191b0bd42e98ae3088e2fde2268451068e01d404944f389ba12841f2837f16e2135c17a85d10ba62ea4571831b09e6113419f4bc1884211825ddc53f177621442508c3710992eee29f80ed07e606d4643836306f2213442783e9089e0c741848c93170211ac23a881715a20bd4308849f09e60f3426c8bb1191a20d25d8c4bf138d2c3e12688268e67113417a8bb08aa311442a84559855211d45e0442587ca109229fc13502ba329a24ac36f0a7d05760ae8509027204d416d8c8717b61d12189c02101950c3e65084d4852716d4223418187ca12845b38b0f15e505760ae8139026a04ec0c083f30e921cec34e84bf01e20a4c1bd81b509aa1d142e885d906fe16b42b5830f06121d0c55284b70e6e11ac0f28494852704e409a8741089e0a4c65f81b507820d8c65e8ca50b910a4e09c81350e820a4c0f682730e690a4e1f484bf0e7a2fdc0bcc1f50bc9057665a8139026a04ec0c087490d3a1324149837b161606d41d9874507ca12845dd821305962e7c126824908d61ccc0ae84d716e217642ac856b02f20c4c24a4bbb86f606d43a283e5023e1cf40488bbb15e61d0c03a85e706d21cd42b58cb8852713243a0829305962e7c235844f184a06d465fcc4f0e8930961b18379184a1d0a149c74107d21cf41498ad317ed32f61b18496997711ac25b4cb988a2125a65accb5049a060265ac139026a07c43994cb181da03c43d54c5d90ca0bdc42d421586f606d20b6c4a115e502560408c5c81232c2c1d983b1075e0eb45fe837b063e12dc23d8aa5012a024428e851707c2045410a816c87170ecc1d88213049209341c54cab88a2111a0b6c249049a05b2622c54d0a9e164c2f58c4497330d945cc4ca988fa323256ac1f303ca1a8a4f1c3e513c506066588ca905b6060464384a3026a04e43a2874907ca2b520c0c18119612eee1f2837f15e6177c2f48ba916760c6c5dd4181830232a2044c369092900060448000983f01d41a34a91861229f61bf89c68aa32c3c223418183021542187c3f30e8a1cec1f284bf01e20d5418789c6869314ec26b4181894629f40c0428387ca2bca0c0c181183e101465584a3027204ec16d825906920b5414186b1053a1aa21a4c4a30f161e0c14ec3e518bd0a0e1bd82db154a07fc14e828300ea2a440c180ca853b04e414982dd0f660da45414181983e128c165840505b60d2414e8180869304e409a813b0d3a04e409a84c9059613ac293846b0e6e2a9426b874306d20c241a44c1f995604e409a813b036a0dec34e4a7d996a307c2bd418184b2079453e8181152132de09c8740995704e409a8cab0e8132d614e8ae983ca0b7a25bc37515d212da1e3c37507f10bee17d8610869317442e9851315c60d241e783c709ed32ce24a85cf069d319e1b983690d5d2bde1bd8c66885b0e6c2168af6995732ac658c13502721ce2657c59115c632bc6448446995f0fa427c83cf065532b62b585e699573144654c135194f04e43a34ca58b661dcc1d284d4994731344174ca1961e1bba64fc2f707c60e4264ec4c905962e7a64dc42105fd2cbe29d8b4c95a72cbc16f45a7897e16ea2b0c60f15a630b2225c3910b4e2b2421d85d30ac10c9e22583269933161c18a4c9786122b425d8cbb1088d32562e384f4866732241994c9386120c741b785df0bd2179c28985950b1615ac1a583311622125c0408063007a0774061440188021212648c3c115ed05fe0bf825897c32b8c223476789461d9a29fc3e317c214fc56483a50ba61352647c06914491dce2d9858709ae1dcc18a4c8d89920b5429343a3874614da645c4c90a3d02561bc809499130bd424f8610884b03642124c878a623002219c4db09ba265220cc4190865321618e8c3c97d70fa45f54c8386de1252640c367011a311a2a9c367011a048c2a98c468b2f135c2cb848e98ff)))) (q (q (ReplayFast.packedGroup 6 0x2e225acc4ab16b121d63b8813110e932f665e880c99971df4407813d0de531de63b87fe848708440858242822b005400b81150969332609e8542998f04dc2a14cc587ce259a46fc0d511bd31ae635877a91bf035c46f4cc38ede04fc4004cc198022eaa65fc2310a0d32f6098887e9943024c09f880c98ef036406a880a98d704c44064bdd80420c0a356cbdd00ca01ac3564c658d7a128c3654bdd8d3a01a43a04bc58f9604fc42e4bbd984217ba574cb670bba15fc5744ab99572221a5c7c68907be2e3a5c2c0970bd92d6e184836b069d2d0e23b8b8495c3035c5a14ab98b42144c5cc4593812e023c01185b70185153658b82d109d60ef463b812a89a72b8427c43338a9a153c2c985eb09f2111c1e783328773134c1dc4a638a5e0ff22d8c4dd06fe12842d885e90505148e23f852289130d4c24341c394e2070c5314361897a1222097c2d90142149c1ed83df06c20eec0974a5387ca1284594487189e20572074c4bd07e21f6c3a5848310fa0dfc1f380d712ce21c4125887301de09d443a80e91665235e1b6859e8e571cb4395414f829e05341354773810e32823b5c3ef097e03c45b385d10a2616b41e58c6480a3014404981eb03de1b8a395c72b11251cb625184a511611cae2508890834b069452946e78dce150a19ec33d02c11b9e2508bdc86a312f436f4125824a0d422fbc76b0e5617dc5fe86e68bef1cac3b5872d11b217dc46b82150dcd17de3b584a107ca135c2e98ac90bee1ff2396c76b0a5e2ef2395c76b0ee61b9a04cc09918191c7625085ef15b6278a38ac33d00f50aee15d852a8e0b11c45e28b8c8db7144c57586b18bae0e9428545438d62150a182c3050d6331ac38e826d0d611b261f68ab88d631b242f985b30d622d6c39646c98d621cb438a8c6b0e3a1c142a146b198d61c7436481fd0d621b6a386c0e508711ac609886b08e0b2ccc125870c8a871c1436d85430d611c16635871d03fa1cb4182c6c90e0a31ac38e86b1000e2d5406a872b0a5e0394182804f13b1314e0848c52995313746294a7f85c20ba41738a7e95bb136c56e4ca7969232361ef868898ef01742934c7583ca2cd2029c24d00a531ae358813f0d91098626e8260976b1374108826093bb2ed4293454382621b220aac21304d501de2db854280df055422e81b700de01dc00c46e585562772029c8d309920904124402f805e014a182c305008a1b92631c13b02ba1b2a090c37f024128fe1608a3e988f0ac46054c3b858a14aa61cc5f115c61bba618c44f03ca312257dc44f07da136c1c98b010b3105c61b38c38801b003400980a2814b07540b88431014a2fbc24384851692100c57d4c2586ce30ea603cc1b0b55254625e84bf12a12fde02d818e978b2c7c1a74123821603c41528122978301745da4bbd812604fc3fe4bbb854e31c2224c52d18010646224819096b3138c2834aa598c61f2a530c0cd01c127ae14f8bc491b70b6c15a48d58aca094a469c4c90a4d233e04c89ea82bf0ac40af8a608dcf1b9c09e87fc8ee71dcc46d84bd11a61dac46788d506f206d418c88d6919f0dbc25e83f113ea0c2423488cf154a03ac076828d156e21ba3b9c8d30ee623642948b1509c630041d883fd11ae147c1b1837905ee11ac46a8b9906122d623b9c8d307d2113c5dd88d7036a0f041b1837911aa0c2418e8ad105ea1dcc30885e5093e111a5ddcc4f11a52eae6038252973f14a461844c586ce311a10dc4c504350e261b6838880af0e1402b44fb86ce13ea5cbcbc106810ee61dc852496f710c424246e580821b92596c4db09f10b5626482d50a7e32a225ac38717790dde203841509690d7604d8377063e0d72587c4dd1573114427c42fd85fa0e6a27ac1e709e92ace22881ef092d0afe26482bf0a49176e1b485da8ae315c42f84aa588e22e5c2eb49dd89be31c22aac471109d0ad61af8091056a155455989dd0f2a2ff410a85290f7e1f0c3f8cb37094a12f43f849dd93ba09d40484169858e05a24eecab306be27743e18b410f5d27762aa8aa5012117de06b83948aab0ad4083835f01222acc3dd836f15721f0c25e8b0f0f7a0de40da83f90f7e0ebc61a87950aaa09d43d7455585ee0fcc15684df16ba17c42f985f7187a161c2aa831b062a0d6c1d389dc961f0dbc18e830908e227d45c087af08a609dc0494ab986de138c2948b1518020ff41d887bf06f2147c61b87bd08d6127c18e83090a0e11345c04ab382620ad23b0c27f01250ad61af8091056a1cfc076876117fa0dec5858529036a0ebc42a8851097a0dfc559883515722c3a559c0ed07e60acc5a68bb118e2174418483d3014e048c5dd884e8ec30d7c39f80ed07e621343b08855097a11a44278379036a0c64428446986de0e4c238831d0612166c5c983cd0a210e8623483a08ec30d7c426809109c614a460083fd06de21441bc83e305ee30dc427849f063a0c24283844d15a1176e0f18ca68ae315c413142b586be0ad439f88270fea03b45968855097a13542e885db0a2615143b0884d06f606d40228ab310a11d861af876110a206d41bc8393109d2cb61af82b5104e02445968aa510992cb639f87611706214255cc0d90ac5040e0698102856b0d7c04883f30e7e1fd40768439008a2ae42948855097a13542e885db15d6151463580d3073a21441bf8319138e21341838309109e) (ReplayFast.packedGroup 6 0x39432c81490c3a039c06c827d1462054433044cf85de034c06b862b0d2510ae21581a7034229a2215ca1303362832172c9af08ea24e2162c27104de051a0e0c30905ee1692090c2c1058a070409084cf0df90706172842b02420af4160828d0a3e1bdc0e08a53124907061b9852f0f020ff45b780410be616cc2c38b4b1622247c1ba81c08a3f22fc215438987122c42172c2e502420b042a1878b027a2072267c78f027a2082215c2b90582048437c8783027a2052182c06b00d21aea0e5cb7d094223d2090c8cf05720af416082c5051a048448e89271242137c23881cb0a1d0486182812105820b14146842b097e21ac267894705cb0b9460044cf851a123626d8c70885720842608b13085d0c1609082c1058a0c144a488cf163a14bc4a183c117fa251c49f84fb10410c1609082b9057a0b04182891d125e130458e852f07822ff4496831912550c1646784df057a0b041468b5d039717cc2fa85b30b3a0b945fe81c107262d3448f41c1969a2482090c2b905820b143c1878f119e1e24090878d0a5e2ff41fe878706c627d2090c2c505821e3c15c8783057a1e0459985f115c61cdc2f786ef09421e1c10a878a81d32fe42f940bd8132048407481c1017a0c14467842b17fa14bc0498809101e11c414d81ca885702f418284bf119e1234297809309aa174457584cf0bee10ac4f583691215133e5b5880906d2133a246c0bd060a233c1fd83fd07660d8c24685f716d6133e4048803101e27d4403448d86c610ac0498b0d099e1b944074305919e2e7c29481fd0bee2ff404988070b9e202205ec8cf060a02f41d8848d173e14a427181fd0a3e2ff42008b52891b233c18280bd07820ecc24680930a5e2e9c5fe85f7099e1b944858905121e13ec3be44cf91de23cc62388ec891b12fc24686cf11e5123625f828f099e2d8a05ec3f906c62c7405e8093162a12fc585848d0d9f0a6c267c4d50ba231c42898aeb09be1ba4477448d812623cc4858bc5051e135418483eb0b9e0c742e885d30bb217742fb85130b2210ec2bf81ff17322c4416f848d007a22d2182c8cf16d60c1c2fb835f01260c141fc8b0b06c610ae164890b0b9e2f12182c35f01262dac2fb8307119e047c1d9849b01021dec09f86f0838303a4090809903820c14406835f963a0ecc586430785a2133a182c80d03fa0c1409e8771117e1df2182c6ed117e1bca0e0c099038214bc6668092838303a460084bf03821cd44058319100d070635c83fd06c6300425f83750e6a202c40480ef00820dfc45e40e981d2070466180928383048407480990a5e07f447484bd180223943b781c117fa0c64471412181d204844398ccf0edd048604c8305060e0ad4297858918020ff45fe8363097e0d7c3bb877902421dd21afc4bf01e20fcc1af88ff12020c24486435f82620c644054307897e0c1c049852f18022ff41af874a860f12fc3a58307110214a46008bfd06bf21f418c8878860f03bc25f84d50ba22bac289829b03961ba44f58a5d08d621ec437830708550c1618287db0e9604f4367430599a204cc63041c18dd6200409e876e81d3026407481c1060a2a4c29484e31692237c04985f703ca1064543835f04151066271841891bf024c59e87da8ef7242c2b1c1e508ea16fa182c80f060a2d8c0494305901e14bc3be8ccb0b1230045fe890b121e13ec48241c195e2203c578877d026204f44408b850de503a604c80e90381012607d85b7009103a618285630ef6237c049813101d1237e2b1813f0ef51ba6184836908e22f4443b43058ac61dec5c288df101a12f458e824b07821ba446c830491bf1dec09e85638ef6158c5c286b90082050c049852f0496300446f800713b2093c02745638ef61f6c09c80930a5e3004125856291b30354662477b8e6a1dec04988d90d422e1409a874a91b31cd43bd8b8890ff32942cd477b8e6a14bc1258c010eda1fc43bc41c1813207043bd480d96ae024a3bdc80d0bee1cd43bd8093026a1bc23bdc80d0bee14bc2c4877b17fa1ddc3a58775011a31b2406c7350d42334c049877b02661d2a3bdc52f0bee11cc28482bd15ae1dec1fe877109120aac54a46f18e960b2446783690eed07060e085f7053e11cc0e541c181320704049824b0132024c2978c010ac7237c07480ed02621ffc40584bd0ac507062fb847303821bc43bdc52f057a2fa20e0c5f703820d8c23983fd0a5e1bc6049829f039712f45898360838317dc239850915ae2fdc16480930a5e0af41fe8489152a29dc0de81c1151a299c0e58aa885930a7c63a41558592044464e84eb0326055414540999206239c635887f15ae23c43bd880d027e04f404986f1181a07f404c8b850102244448488d909be29f618482ab06d22d0a481c77b120632f2486c37f1761240e3bd80ef097e240c378813d1019240e467890907de0c244818a7d1219240e467890907de1dec10a890308d224440fe8ca08baf03bc55a45cf86120d940f284751906173c2eb46db86ce113c26d8b2d08e21b6c2ef4cd589b612f41b3831d171a11c41d18b9297db2fb437743a3874617c22d3c4a10b4d334e5ab873498ef128c2dd4c61826e1cd246fc8df18ed118e16b8c60880310f4200846299a31ae409886a0999f04c44004ccd8d72050c39a4b898282024a55ecabd04d5090e0788242837f03bc0df401f803e)) (q (ReplayFast.packedGroup 6 0x6f62858b1f16b5065600e8ba082e713b410d416f83aa09020aec3e1076e04a20acc403000a0652097caf3109504560e983a881c70a7c56e40e188fe04ba048c2d908fe02841dc812f0a2a277200ac37b1839002600480e101c6005409a81330122180a073c413080e05ca071c0150c6e0384004815d0c8d038600480e101c6056431b40e38012056409982b50c050386004813505b60ad42fd40178762178a00ac16f0013045407380090826005c20781cf002a18cc0de81cd0cc619dc0718657022a00543098633039a14bc07041cd802a04540e781bd0cf618cc3098679039a127433b41cd822a005407381cf037a19ec1778611093e131a0dec6330c2607f4070c13f0ce500560e78ad701ce073c08882f3002a03840fe865f010207341c781bd06c218921c7c3610c9106f60de836188e20d820e6c6230c0a04f432340e1802a073421a4015839a039c0e78015077a0ecc08882f316162dac5f78af90cce03843428c270cf90386070826d175507360e7811105e6073416d80e705de00242098415002e103c2038253086e12bc240853101c613fc1cf8471155e0e3c54c439f899e187a0e6c1cf022212d200ac1cf162e073c08882f3039a0f0400a8b0d156e1a143418687051a294a1b0c30911a217d42ce834f86d20d3a00ac1cf039a0f0408882f301ce30cc55b828d06c20a3416d84ff0012005c00a801114a6187c09f863e86c30fbc31186970ce219944c5869b06fe03bc23b83090a2217cc1b0439b8b3617cc3744233897e03bc2d640e1961a0ecc177851f01c208cc1778398846708cc1cd40e185de002400b80e1099a0e7a27fc63b0d0d0e3e1c78a4e865b0cb457c438797160cb61de8b16839f073c3268629027e18320e7c1cf0ca20cb43318652865b073c32882ef0c2218ac20a840709e2277a0e7c629065a073c329432d871a18a408a864b01ce00242098017081e14bc15d80e30cad073e08a864b01ce2fd432a84db039e2e3208ccb990b3216441f5831d07de0bdc55c8c3d02320cb20b9c4ff0c3605ca179c2f3070e2de2045c3e50bed00060458000896b13ac25a417385de0bcc0b945358222197a22fc4df11f506f609e8606822b04540738009002e0054008845f037a18fc33184490c8e0bbc308849f0c92131e25e84c7171906f6073811508be182c0048413002e103c31781bd090214d434b80e30d3214bc2388a4f01aa09ec335453585de002400b8534837b18bc073811508be182c12d81fd037a3062317c0e7022a117c305862f03fa112409886508c5f1374084860b05de18bc308849f177918be1f683ef0d322e3466a85f10d1a2b8c27c844d027a13fc2a1460b85de187c30586110cc6127c31185ef09ba177c57588fb0892189222fc11501ce002420a8017080e0e34071864f09e2137425084af08be182c2f785df15d623ec312852d18f619a222fc38d082a101c32784f1095e128426e811501ce091c22f852d0c5d117e2788413080e190c31c845f1605193e004838d002e038c08a80e70c9e196431180d70cde31ec1b484fb148a0dec347466f827a181232cc009071a005c071811504b6039c209840f0a5e06f432bc48118f6292c06b86590c49193e323852f0c8618e41778c7b1689190e3058009002231ec1b48aa106f6193c2ff462f8c9211c4012461b80ea11820decc3b0379169625088ba837705042a141158376039c1778009002e195c08a85358c56184411980e0822b045463d8415080e12bc317813f0c3e188c18483690a6a128430d8a9f06f61692317c6470c860dde250828398420a0a08acc7b04b60fbc0048017002a00442718529022a2d2433180e306ee182c3178309139219b60778bb086ef14a41bb813f0cd30bbc30f8aab14960e3c54b437784620dda331c2ef0012005c315861109560382330c4dd07de0c745f646578cae06ea32cc4711551195e5a8863a8c9f012c02089ee8c77192409f86248c3b0a5452941bb837610d630e8602837706ec21a863b0cae039c327866d06d22d342ec843b1622011430b443581ce1a1c0dd86570012104c20784070022185c21a848108e2013402289ec8c9f104c2078b85090a2e3a0ddc1bb0c2d091e06b871c837b138c08a41bb837619b407784bf01ce0fbc1778309138e0dfc341843704a506ee30e860304b6039c2098015081e31ec31d8b850cc6065c242847514e606240498203150a06f40dd8a8f048e299231dc2b50c99156608585588c3b185c09e8636871311c426f88770be6161c2fa859d0ad60db418483888ab70b5c5a480f90ab510ae2158a5914aa067450245fb827617fa2fbc4a715c916960a085fa8a1f137c238850e899f04fc32140e781ce19fc267861c8a3f13940a444cf827e18ea258c1b506c6329210fcbc90942174c57182828293044425a40e781ce052434a84e50c3a12d431d8111043d052631d84f101ce0bbc30e8149099a04c4308864f15ae2eaa0a4c61d01ce05243378ad7043f04c4327414985de10dc30e84bf10d61a4a073c61d043e1a5431d81490cde12fc073866905de21ac34984378c5608cc308421f8c3a14bc00b8009081e101c008863b099e300407180e5086e19620a4c0e7049619a2073c415080e087c07386930292120c258414985de1842073c67501ce1a5426e84250c39039e10f838d06ee12940048017080e) (q (ReplayFast.packedGroup 6 0x4d442c446590b204fc3e34437827a04c42a188cf1165102e550840b154510ae09888b287170da41c5839684cf018413343cb87962e4a20acc930bb10e8e156850e872f011458842ed994a17ca170c45f063a0e8c61742a9839a21820f5caef07ba0af407c88cf00122c2c5fe837b076214fc04780730682008417680ca83d332942f28c4283bf11d461340c9899a120439f401d8192007406341a9870a008c2ab412984f604a43ff41a18a66175a0cfc3ef190906460cf8a2c818701c4061418f870a0f8205ac0db166e017e5638c02808704a402f804304f610dc13d827105d210540c7812900be06440dc81ad0b1202d20c8c5090c4904a60c8827b03d604a20c8c18f082a010c13d87df055a29fa0c7c8dd04f620c402f879e81fb036c1f38c07166d02e606d80d50f69027604e8444816b120c1fe87970f321dfc1b1845318aa0e5a02fc04304f6017c098813d0a5e120c58e83fd0da222441d9837b0b1217ec301405f91ba1054021827b016a017c0ee82eb026222541fe83631669017e0dc827104fa02e4232818f0322017c0d58b1c817309ec20a8043016a062417081e314d102d615482ab1129010e1708c3b04f60b9c05c852f163a0f045f483fd000e025c0508363179e013c02188310e7220b435e882b0fe612f41bf804503d222f407e89d2808714bc5e7827b163a0ff41b180b917d2028404b808100862f3c027827b0782001c09e86e10a86035c022843913a9010e35287990ec601940f480430b9614f405a40b985ce1054138827d04f602e2094cbcf0fe502e661d86250a5e2c741e08be907fa0ecc0038bf7179e04a41ef81570342062405c883112de232406b81df1469068629783fd06c6231c0d08919008a2b7c48b81ad0c3d02e60c482ab14aa29a421581a901721c52312c7390f3e1dfc311c109097a15c230fc811027a1bd20d0c9191022035c3bf419d833a068230dc1090ae1184e0c78bf70c1b017c093457189be06241558571177d1056138827b082a22244128c3b12b612f458e83c112ae1e4c09e86ff035a0c644aa441584f609c420a8824835b14bc5fe41a581b603543ea41a1834218340d681a48c1b280c0d18a0a8c17182c48a82a71225182e15582b11295067e302819f145d06a60d4819b14dd181e0d18a388c0b28dc51a81a91455180e4148797122e04c45d3888c872f0c74184860307c60e5a301c957185e25ba2fdc4fb111d17de0198acc802f005c1fd416f971e05bc096455381e2154a130c10904c1178e02a89e084ab22e412a45cd8a620ff22dacc391665147e3778515994a179227fc44f18ed13b61b8844f06610f261e4802489d32b0c273cb39091d136625e84d383ea0e6a265cb2111a111a61ba83fc87b713ac13541a1833a296c53581a1142d0f4e1f2833589b612f42d242e385c614aa132c26506690ed61da8bc0814718442e68c9080b7016c05143d18e6e11d43a1433187a20f4c2698330853b0f6c5db83f884770de462d405580aa08ec234840f053911f627384e908fa2b1221bc4ff0e9d076e47587a880ab10dc02a84cb053a08ec234852d09b213b46008bfd0f36076c3cb44ed82623004123889080ab08ec27f823b09da1d3a001cba10006015227fc13102661a92276c13d0da1133606d80d50f7d132e27184eb05090016002865a8893303c09e842582661d521cfc133056a1c0214ec46904760fb41cf84eb09b20a744a984a309ee17942d98425113213ac1ef868916ce25ca212c133056a1c3a14ec29d09d608ec0fe8889082b04c43c9429d88d208ec1f684eb09b2128c27b85e916762cdc14e81fd0892227214ec4eb026211243da423b882a08ec39c846909d61cf42518449053a1d1220ac23b073e1cfa11dc39f0476209c296846909c61124202882d09422f3c21c8aaa8477132c0fe84cb08d2138c27584cd000e101420a87e3175608ec09b84ed0d81105627184cd080a001c265846909b2105426c88eb09da109466344ed894614b42c48bfd14a2036441d885f10b20afc267c46b184d133622484cb873e094c64684c78fca12d609b82b50d85120606c885088d3120427184b5073e214c12784690a5a30043a38007080a219406c84a50872292225ac48109c60e7c25a8852893b0ad4099871e89031274240852d057e12d62248baa893b10dc24e839f09c612be09888a6893b1204234839f09c61f0424e81fd0eb9127627184eb0f6e136429682bf0d221eaa240c481073e138c3e084d909c611ac28b848103fa1d7409983fd18021acc1b1837b06f21f4c3e481190f9d120628b8c010a2e001c23480d509c613ac1fd8405050a27cc660824f026210e43968a4888ef04f409886dc88d30e7c271895f08d207f4449446989c620bc098879c886f0f7c34488d4886b1284416442d827e1d3a20ac4250fd5104e1e0842c881f128c1f68c5e880f04d41dcc13f0eb90ea65cb8146873f13ac27182db05090e5e17b8ad0871f113c2da86ee8603113c40342ff86f20e5a0acc30102b20bfa0d5c3ad07c106761c781a70356067452b438f871e281c0cd8a0e871f067c0d48a0084d32f144d4426784d2099a1b0c1b304150d562508c9e864f0bdc50f40a582960292179c3e506a90bbe1e0807680c30184193424186ca201210dc3f108d1074e1f78c7e839f0d9c62441cd86ce27d20b4c4cb02d1) (ReplayFast.packedGroup 6 0x12f457d844f06de13a4457846b079a0de404d823b053a0adc100801d018e07641eb818d0aad07264e1843703bd059e25e821a822f025401281bf17ea04c445888b3089e2bec1b788af06f2102a074c26d01ca095204ac11701d207f40b387b5134212f466488cf0129059e53183630a5e07f401281bf03921f540e687cd119e150c0ed81670f15076e16080a117d107260848025037e0fac6648b1d076614bc0fe88cf174e121c0e489c112820aac5f388bf057a26120e4ca6306c614bc1f7831d0392137c23889cd0a6e16642f886b0839314bc4a384750e1a2aa2074c11703b60ed42978025037e0fac074875b03921f342c485ca83930fcc18e836703921f5426f8471074607ae2f885f50a6e167463e41c9952614ac62a87a9051a154c3c540e9804a06fc664852f0b1203a40e681ea81d314bc2c481eb0a5e10ac00b8a9308d62e642cd85b3169a03a208bc1c903fa00940df83eb022e1ed43e987d5021216d41f886ef0f52177c07c82bd15d604b45d9878b014233543e64117839207f411f8117133e261c45f89c2822f00940df82d51992136c1f88025037e0fac46782eb133a12f42278cd5022e0d62175c025037e04241f883eb0b6a33544c242d583fa26841088988847f07240fe8025037e2bbc082813d0a86233c5c282d5133e08fc4e142d587d6077c1f8825d19aa267212ec3eb07e21bbc2ef8aeb176633544a041df9382077c4a3423f919e07344df41c983921f4c3da8025037e1bbc2f285b3047e2d343d4423f83921d6c3da87d3004a06fc37785df15d6316429987d4839304c4458889d004a06fc0e48897042312fc18741eb826222ba0edc107021222720e4c1310a6608fa0bcc2b1184903a6098889681730204262402581720094074835f035a1fac664875a81d300945fa817903922f64432886709aa03a426541c9817200945fa817903922c3429a83b301022c2c1fc854306ea175c16a8bd909b606f409e87cc83932f6445988b109aa17442d98aeb0736234465d88ae82f302e40128bf515ae08fa05cc0b9035a172a05cc02517ea02e44328867097a03a446885f30b662c645a6882d049620ea074c46b08e212dc42f40b9804a2fd405c81310fa61ea407487d4817300945fa81310fa61f5426d84bd11c2133204ac4d31339009601287b5108e02540d68cc8812b00943da8847133e02544ba824b000e255c20280b9094603c61748a50812b12fc5a685d115d604f42a18bfd0a5a26842e08ac306ba24b2012c0f102f20254405886704fa09e426f851110ca20b45a084a30fd61b9401282bd01f220742388aff025902560bc80f103b614bc04a877904f207243cd409583b614bc175817901e2025413c8cc901e20d2c1088b550622261c09881eb11610846078821104b90d2e4e1876717790256487813110fa332405e837b119e241c1cd830906d2161c38280951621076e0bc80f117fa150c09e877904f21e6c13e81c98faa12f428787d307da2f3445d416b82d60e6a078c52d03fa05e41fd83fd17fa0ec41ba8543039209f413c805513c2148416180f10696189409e81db0eb503c607883c2839321f409b877882f307240bc88670a2215c45a087ea82f307240bc81ad14c6150c1b1837503de0b5409e87cd08e2197422f41798392066412d82890a1e092c301817913862ccc4c34015812e00522ebc13d0fa507260fe852d0bae14b40fe8bfd0392150a312c8b102621f4a30fc5e70ad62aca0bcc6c917b205e2301c5f10be62b8c2d986c91316135211fc23f049622420e4c1c9027a1d6a2fdcbfd0a85175e3f58bfd0b9707242a145758a5a2d04433457183fa03e415e8aef10ce04b408284df097a02042b8881d170a02842a1885f037b11c40de453d83ce1dca270c867103a079c27045338496178a288c8bf1075138640e837305562cd21d3c37318d10d2e3a281370fd50b5609e87d484bb253445f896e847f23dc3f54211905a1e6c0f58bfa839304dc099874481e325344b4891901e215620b3c2ab18d100be1088abf1186097411f83cf09c20e9c017834a80df059c26488d303920b5423f81d100dd058e05081628a1f137c26e89c2899b092c3cd448d961e15d465443c380aa0f0a244c2a318a50f0e1e1889086bb11ac238835d1339120656b88a4879b11cc44243cb85360a7c4914213887a06da029c21309d6014a1ddc3bb16550ed644e81310f6906fe0df87c683eb07d42bd41bf837e0ed42968532876b26ec23289a5079626e442c8b5512c60ed41258980876b26ec3e383cd11560ed415382b1132e24ec5b58cc8876b0f2c4dc848d1375094627583b4837f1f1c29983fd079a22ac3e381bf127604845f48097090106fe1e688ab03fa26ec3e382510a6a2fa44cb82bd176626042f98a43160a06fa128c3cd115607f44dd847303721224128899715ae0ae44c082b1152909461e688ab03fa26ec23981b909121f1c5d982ab0be62a5458282bd1302290c0dfc1bf12c6094446544818b96150a1e6c4cd0f8d03a626d80e915cd0f2e29e88ab0902269429787c701da143c4dd83f10bae150c2c489b708e20da418484bd073614441e683ca8a7b143c4dd84bd0bae14f42a145d78f8e172e09e88588a7b233c26989b68a1f1f1c2878533934a04fc42c450f8f8e07f445584cd826221621dac11105a22e2c1da8ac08903))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac23a80888673123c5c085c7079e2c02024c38500910c960068aba86270b3405083bb06b50c3e3e787c903af0a6c605414d829605340eb42f9887e1182169c2f505a50bae09f81ae85c311c455c42d587de2e6a169c31b067d068e5088a090346289215cc1410d490ade19c807a856704fc3eb42af827e1aa214ec1410d69097609f86b284ab050409f86b4847f0dec60f421b85a62bb20e0c75f0f96233c5b587d10f1e11d40e0420797be0e52102c45d08b10806254845b0a0d055616b827302a907ae101825681c30dd45b6409d85b2038407980090139038616c80e101420ef409641df87620ecc57e41d983b22be20edc2d11581076616883bd1655056e168811104d504560ad81150c1906be0a081ae839304fc0a086b2835f04d434f41858f6e1ecc0e087b082e30c741b383eb08e60fc40848bb309be07aa0b3c297089e128c625415f818e0fe204dc22d03090086010809b02e2057c25f81af02cd06ee0f28ace835f04d43ad8b9f0faa2d443da8b6b037505c604d802102be1ea409a875b0b521f540a08543119e2e143e6878b06d20b220afc13f0137000404d87bf004233244bd84bf01de057c0b889b302622294467821b135505c625f8529083213541b789cb13921744550823306f20c244d5415f837e04c445288cf17fa26ac29484d91365026e04d80010f7e00844c8813d0262150c4528b85126a16a437289b280fb137c1f882e080732c5c1d98b0a804300e4010800100fa1ea425f81350eb6057c3da81410a862dac0b3c78b03ca0a5c567415f8fa604d43ad84bf051e05042a181f505be07943c5815f0a621f545fe85b508c9057e46787cd05b2025c00a812d025606fc1de83df099e149a03ec13f007300043df802112f626c401c89b309b601f449a82b118e101f6000897b199204c445288bf16d6264201cc00100421efc03e803900ba332208bc4930b8a171c2898ae30baa0d3202ec2d1022213ac1858b17065a0ecc1db8b0b00b900e6000803880fb00044d8897b0f7e264409e81310a86229446789ab00fa24d4075c47501730fbc25f836909aa0c242e8866d0a262f5203ec2d9002a08440df40218002008403e80eb0002008403e85090a6202e409f813515ae1d6a05cc13f0f6a183c2f88ae30dde05042fd81be80fb142429887bf136202e403e8990817304c445280b9199103961b9839b0b0e03a205cc109170a233c5fe825d037d008605c802101d62b5c43880e48173008404dc0010f7e01f666482b5090100e601c88a48043000408b8001004201f40dd8001004201f404d813f0fa9026e05c809b01720b5c07c86ef170a233c2ef812d0a26020409f878b098a1f3205cc13f026a1d6a03ec7bf136226cc37785df0a2604f42a1807d114a03e416b8b85119e04b449a80b91355045e3da813f1321042e0f285be81d704fc3e940e980822c4204dcb85119e25145b889be804306fc0008021136614c40a085fa8043026c01085430282150c000813d0f7d039e184853c818f0b5c07c84c90d122e3c09683d907be0d5c5a483f5077d008600081bf018e06fc073837b09922c2c1d980e505ae1a245c7853f011e0f740398343068210f401083a90366032a072c13f0eb5031e3408683114a0dec46780f90d120b5c5c789ab07ba04b4047846b06120da4040807319660d040ee8312813704cc2a1809580020ad203ec871007304c43df4025988a047200ec06b08a606240f181af0aba157c2b78595173a122200dc2c30a45000601c800103fa219c01281bf003621941af852f108e073442f88cf03b613842a1401b807200040fe8867004a06fc00d853515ae020441d84c1003a207423985c1056217d40b8856b10be233c03e401d8002006c0128b6b01d5006e01c800103fa219c01281bf108e006c40e8473176617d42ce856b003a01f627a8542803b00e400081fd10ce00940df88cf0726217a00dc039108e00e400081fd10ce00940df8511039a2bfc2f6400180721fac2e580010a5e00e43a287eb01da162442f89c5004a06fc2ac81cd103a3154433400180721fac2e5803910ca00940df844f0002211c3f5801b04020814103881d028e00e43fc8745004a06fc1b7801d10be0de421c8a9a803b0dbc6408b47072d006e01c8865007203a44338025037e113c3a280ed06de006c40e847309ce16e200dc025037e00e41b780e910ce113c15b84bd043613a442f846b06f2026c11d81d9018e0074192818d00f9000601c87eb0b9600e43f58025037e00e41b78865089e000442f83790aea102a000c309004a06fc18e836f00721d14227810b09ba0fa407686410c7a03943fc8045072e160c59f8ad10a262ea40e9801b05f212ec1c0838308da11bc0004039804a06fc01c854300ce025408b8ad706be04440fe83eb06e2057c3e987d50f52113c26d84c106b21f3451f878b03ce11cc158850d0925057e01c8cc881d70ae455b83b3022228fc1be83f88073025408b853501022b5c08881fd004a06fc46782af00721f543d487cd02f21e2a01cc025012a045c08882af03fa233c24381df05722adc075853515ae0d7c0df81c901ca00e40b38941119a057c4c24117822e09c404a41df964a2f0a08bc095022e1f4c07487d509b61d6c5aa8c710f360acc12587a881d314b407441179992025401281bf022e14b409888b11166) (ReplayFast.packedGroup 6 0x1d745b588cf00721e343e785cf0f91014e09a805280e70da424b405d95c605b2029c07300a600bc09f84a102820a7400c805d03822e143a7818504e61d2c107c55109ad070616d833b177a1aa202ec05d03821d4425f81af05e6113417a844f08a21d5c11f874a8383128416c8b6b002a0c9461b87a480bb1a94353805d04e606bc22886a08113113c0d7407380a600bc09f81410d6a0b245b58b850605014e01781410382014c044813f09420a741078073030b0a0c3a94073899204fc25083e701f20b5c467853f00121a246538b8f025a023c1ec83dd08d60d5c04083bf07ea01cc0c2816d0bbe17a42f28513167616cc1aa8bc90f8a0e941a7407380e60d043998342841f132409f84a10d4a1a7c35186a901f20b5c1488261041e092417dc24d02dd022609f805d01120bec0c08750811304fc18981e501110c4e1898780864b12fc179821f0b2d0226467813f09420f9c1bf80890f421e043d3810902da0a4424683ef0bd21dbc2d88b3b0cc20c6c1c883250f49022625084bf0642087c14b878280bb1a9c0c086a880a70704017813f02820a7402e84a105b60cec56b874f00a630dc3ab405395ae1d340f282cb16160ebc1d980531596135c3ac80890bb10cee35281550d3d017609f84a1067601743a68751052e2ba219dc6a70d460a5c56a8320866717a459d835483830704017813f094205041f3837f0d6a0b243c787b9119e042426e816d05221f442ef85e907de15bc16a85af167632a45e2831b07221df4192c37b00ea2ee20e0c2db0a6200bc09f81410d6a2ff40e043218a762d9a18ac36d01cd0a4e250837308960bd419f844d05250c4e0c08782860704fc5eb821f0f710b2609f875e853b006406ec48b004100be00c8020804f07944f5829f16c1006609f8019004e12ac01780dd026a05040da836304d60a7417587530eae0de408483eb00fa1d6214ec02f0282037414e82a596a21aa2135c1b506c60f041cc82f516160f1c357830919320e6a06ec01904ea009a017c019004e09ac06e802e84d70f0400c802709560e6417a8b83028206d435a836306f208545e287d10612173c3c78315170a10ec5eb85d909a9037606e8302804f04fc01382eb04d60f0409a81b506c60de4652839b0eb109ae00c83c1162a009c017c1350ebd009e0138019078200bc3cb836f04d6233c3cc8b1506120c742e7879f185e1dfc5b58792805f009c135802f053b06d41b188cf0782329416485f30736183c3d98b6b0f1100be00c83c1036a0d8c58a88cf178a1f4465282cd0b9e15ec2b9859b08de1e3c5b58b850f722f5c3d684d5051e17445af8c2d164600ba135c01907822c5401383c1053a05040da836306fa329416485f30d46183c0508b650d51009e01383c116160baa013c0190282085409f82db004e1ad40b9c5a904a5009e25e84d50ba216cc575839b0c1e27ac35786a90d460dd418f831280330064600802705b614c415282b5077213241e0838501f20d5c1df401990e206d41b183c104d60a94585817304d621c400c813f0ea50a96175826b804e30040da82db018e14c2131c367186106561f486da82d30a940b4416d87ca05b20adc4eb02b504a613e8128802f14a400b40b7816e065212ec3e715c1090e000885083ff0fa419941af87ca169a0b4c4dd048504661b28118813f03644b34027804e006416d809f056a06d410a836307720f040b48173827e147c3ab4169827e0bea04fc027028204fc04f4027827e05a40da802706f2002416d8c010a62085400c836307821eac31087b70f9232943e7828f0af6173c5af878d02e61da20b4c2db180206d40138531042a00641b183c1027e05a409f83ed036a0de4004821506c60f0425f81af194a0a3c2bd85e505be2d7c37781e50c321e1c0b98764835f1ecc0ff87b0830f179437741698f42147c3d240278282097400c8141180206d41b183c105b60fb4298813f0d521a9c084828f194a13742fc857b0ae6179461682df04c613e435081dd15aa061c22680270139027e35988710d3d0066600801915ae027c10a81b506f20b6c15a8531193a11ac09f8757059a1d6204fc01915ae05040d7801915ae0504438809e803305a400c8406835f1b7409886b282d3006443883ed028206d41b18169027e1d443ab81af097e0de43ac81ff89aa0c740ff85d282d321c41bd809f827e1a7a00ccc01070a0b6c00c82190a61006660081b507820f1c1bd8531003213ac0888ad7013e2c5c168812b043a03dc02d826a8227146c222409f870a086456b809e81eb2dfc08980f502d10bee09a875280330554168811109d60e1400c8b1b013e0c92166c367078221fc5cc422b85b20d3206ec52907ee12ac5ac833b0c2100ee114822b192100661c2811109d60f84190832305a2053c0a483c101be0eac00c8b2b00762b3426180d1895a0bea04fc2cd022213ac0a4814f059a04441e0838509d60d741f080df06460eac04f80dd01a10866088854c81a30864068435d843a0d721adc22f06b50d7616785c307b5037e06f82fc82d30f041c282fb019e05a21adc23119210d5e16b80f9171e0d5c0964303895618441ce80df0a520c0c5ac40278046009c0db434d88fa11e21a5cc010a8507fe227859115c60cac6448c4082e70b640ff859282d305cc1638169069509861f68260869713bc55e84168113)) (q (ReplayFast.packedGroup 6 0x128c27b85e916762cdc0ba41b3979600042d18b370b4209bc5758c590f6d06161f38184834b1e7c0d2802e83631cbc38e8716834b058c3eb877d179600040d2871d04de1ee20b1c163002a0e7a0b1c01501e214c424e83ed1802008406d818482833004010410d836606c407040f1802a305a017c0f1005e0376278827d017900be017801501ba222c4b0810d119e13644ae410d802a043206ec0dd005d04d61f3837f159214dc12e831b0689037600a80dd115206340e08015097a0f0426a85b3073632e445140dd81ba005412983c115ae058c4678b85042a06d41b18135002a070c25e814109be0bb42854141828224a20b1c0150126094c12c8ad7002a04f4390870f097a137c26a8c710dca17442d9828d0df62bac1cd81f710ee1c6c2358162808b010402286e280fb0d9c03e41c388e611c44994135935e04d449c41c1833e22920ddc1b50146100c57b418d802a05ee09e86d6828b25cc4c78471017104b600a813d0e1d03c60178145025a03c444981bb112903c606a812d1796001c202872b01e104b60bd818d12e2235456b895909be0af407c812d010204f438388cf170a25ac53e891a837b2544435418d87da05ec0c68ad71796000406b81850e3a256a0c6c17b031906ee1f68bcb0002035c0c2418d92a221ac0ba405b831a016a0cfc4bd11b105ee5e5819e82eb2f2c000414582e200540a2417184a62b5c142410d827a1c02017c02f09e2043405e40ad86e612f40de839b0612167c2c380ad062d050665286e50736263a09ac26908ea0b32086c27d021a00543e1875504ee05c400a8b850d5609dc3d784df097a17b404080a102e9043600a810d04fa1d52086c27d002a1e143e184bd01621ebc5898bbe81632b5c129402f805e02643be8b550ed900be086814102f600bc05887530eba103c3a740b183f22e142f6821b0142041409a8bcb0002001c20281bb07ce1e7435980db179a2cdc51d85ab0162306a0ddc3ed09b6168c3cc88b70bbe2bac5c6413583861e7a017c0150f8200543d78795005e17a459d8b37026900961b884ed004905ee0a0826f002a2b5c0a2c88b114e2d544544141828205140bd419f891600020a2c19f037607041f684db028a000445b85a30bbe1e44598879283831edc3d583110f39051616080f316fe127c5ff84db028a177c575850b08d607040e48b3316aa1e4a0e4cb8d0f4d07061608a3f01422eb20ddc7d70f721e7c1f68bd7160d05ee142814184de05020bac1bd0f79050600a87c30f4613043ca8baf026b321c3df410d826a070400a81750f2a1d3c3bf87930f3e1e7457782ab021a05ec0e4814082eb07040dd817515de04340e18b550f6e1e3426f82ab16ba17c42f98ac90b662cdc0008b7f093e135a0e4c49f16fe00020e1c7d7081e1ee20ddc0150f5e1f043c281bb0f8507060e08ad70e9d070656b81758eba1d7c3a683ed094627942ef8aeb08e6234209ac13502ea05c20cfc7510ebe1d3c188875282eb05d40cf87a10f021e443d581bb8556128c0a0419f833e1dfc3c9860b0f3a16d40bd81410f2e000424f83a704d5067e1888bf10f6e1e0c158814082f71e4c0e5879c82eb1f5c3c787ad0f721e7c1f681090546128c5da4171802a1ebc3ca87a306221f0a09ac26f026905061f68b28827f113c3dd4135802a1f043ca87850f461f0c1f684a3056205d4217411b81f20b5c2648c1282170dcc652402f87da2c2200ac135002900661f383eb037d005600c802f002a04fc5a88752802b005413a8019005e0a74216402f897a00bc467813f021613542e885b315d60e6c30787b2822b0da42cf410b919e12f45b584d5097a17442d98aeb073627ac3c440538b660e6a017c01502e2050409f82750549006600c8021005e0054029810b0a52138c20c813f17fa1d5c61b82f7093e2a5c64d850682170b24029c02f002a233c085825b00a614a42718b49162a005c5cf841917fa0ecc08a813f09e229d446a827f017a10040c48aa708a61e1a029c8cf002a006401083e7053a014c09f87d106d20c240bd8bc5154a046a0bdc8cf0fa20c241b4825b06f62c2c1d9819f170a121c3c781e508ea32cc5408a9d087209fc0bd86130385067e27887ad17ae0a3c26a85dd04fe15fc61680bc821700bc4678015021614a41838b9f17fa04fc3c187b30b9e1ec2085c10b027e1ee2085c02f16d6233c0858bc5027e1e3c2e787d0821700bc5b588cf16160ecc24d8081027e1e3c2b187d0805f00bc12a8141033e042c09f8015173e1a7a0cfc0150b520baa085c10b028204fc3518ad50d4e0a44597410b82820aba029c13f0f3d00be09f8141002a0bac18386b4802b04d401783b9005e042c0298b6b027e233c00c8021002a142416d87cf0f6e042426f860f0be2067c3e4837b0b990616250820682e304fc14e82b8821700bc029810b002a142416d8531030a04fc3ae88cf15ae1f3c5fe87b702e21f220c2c0150a120b6c298813f0eba1eac4678bfd061d042e09f878c80a70724017c015003217840104015826a014c1dc82490382042c029802f119e0b6404b8015025604b408283bd027e1f3c3e483ef0481042e12481c100a6061409f875d0f1a233c07c82d7171e1f3c096846b0102042a0c2c18500a604fc3db878d0f560a3c25f81ba8493014c0e441c180a60aca0c2c13500a6050409f87d70d66) (q (ReplayFast.packedGroup 6 0xebe00a864505b614c414381430d96233c43085cf103e030e04e81fb012e030a1d2c01505b61d1c294831f061f09d4058418f816a00541878529031e0e9c13b80bd03da04e43f387ef08a612f4639418f802a1cc4062c01505b60ad413040b5802a0b6c1d285010a52063c05a827504fe02f410a82b50582233c062829510ce212c431837f07de0c241b4866d0afa20fc5c28820852b07b400a80ff022a211207fc2950ac1031600a87490e8607b408a40b586f6005416d8215056a001c1d780ff119e02d4418886708f6218c2528369148d02d6467837b002a0b6c25e8027018a01d405a40c5818a032c04b81dd022a206a07fc7ef0fbe03fc3f543af802a1d2439c87310e8a12f446786df00a61d0a1d4c1390fdd063e1d28529002a063c13a831f02861b345a886c0863f00543a48b510e79063e1d2852909fa14041d4831f075e06d46488b7f0c22033419b818e875f005400381430d9a1af42a180ff897a129406c8ab101fe275a1a8c6bd06a2150a18fc529002a1d2434e84bd03e6009c39b81150e860dd418f80a111820f1a1d4c01505b609821d3c01502720b021d2c01505b61d1c29883a306f604e43f68039119e0a1c424886100ea0da4062857d012e207a1d1c01507261d1a187c015061e1d1a081c10319210e8609882b501310d661ac820701ae0af21cfc0150e920e6e0a186cc872f127c1178c90869b0d341cac0150e8a0e545298ad705361cea1cac0150e8a187439e439382861b2a1c1c7b90efa1f541c0c33317d50db61f481be840f12841f2820686870d0c390435f86aa21321aec33f0e3d0d66257885286af1f0c3e08a530f7d0d3e1f288ba869b050c1894345802a1d1c4388730868721541a0c13d0f850cfe3e0813d10a50cee010824286630f9445b4325909e0abc2684313802a1b3418986ca862f0054130431387a6150a005c00b178d0c4637d80150d750b0e064879484cf0b0c292407f98021012030c06104ce01fa187c1390fd90c1e22a81ae8607025c16c8be88603155442a42f985f23024425829b10650be64208855054e20d215cc1430d810a8e15182f9102a0a3c40942a39082205c1518834853f0ae41808291053e212a180c815052a208217cc291052e20ca0f3c1e7102e07cc35d41e783ce079436142ed82862132175c8170e6e050c35d42d3896a1cfa046c6a3011a1aba166c85d06ca218a164c7e705ee1faa160c7e316a21fba15ec4c70e7d065e17b885c80ff01fc0cb42b9902e2104155885485671b0c042884e8563077424b42af8942090a156c2f711610a962508c20853b1f9436181370e7d0a0e1f48b2c808b0114355426b9142113c453424984d2092444d8295114109860c587e50d6e050c398418b8316095636181390d39092615082ad1319090612080bd08a6216a120c451060108de36587ed026e1d1a111c7410fce04dc362420f8f9204c445641f980ca01ac39141f7846e08d41d0419b82661d720a2c015028a04240cd41cb970a03e430941bd856a22620ddc01507d60fb44d3419b802a05140cd85f10be615242d98c03169a25da0d6c2b5114d069e1f88015028a137c0cd8109026a17c20cdc4df166623ec4bc413581ae0f9c2a48421026906460c886050336181a0cfc0150f760fac00a87bb0f5e01ac22984bd09be0d643de88cf056a1d520c6cc15114106161ce89fb01ae0082082c4df02120fc400a83e701ae041408e806301c204d438d85990be21ba2082c3e709be04241f880150a8e152c2a78aeb15b2041422f83750e3505e60f7859e820b0dfc12e82d307a900961f6844f00ce009207ec4a10f7d026600a84250d5500be09888a0802702640178199002a004c07e80430502094c56b8131111503f604c802f01fa004c0cc828b0002035c1f38289026204f4082817915ae1cac4498207112905e600080d707ce06340bc872b040e224a0bcc535161a233c5b5808107662c2c0c2894f123625940bc896a831b06f44b841058dce1c24103870681fb00bc0cc8bcb0515004e04c802f01aa004c0c681ad05d206ec00080070262093c1738a3d01fa067c111815110d903f60cc8aef020a0f7c0ab8a33034e03f20ddcbcb002506b60c6801301320354017819905120ba456b8c01000e101452881310e55069620f82f8831b1594009c099005e094c0c68013033e0082009c3c107f606940cc828b050213942808b7f1922004c066818f042a06ea0d2c17503322b5c140418d83320a0400a8ad7026222a20bac1310319058e0cc80430511026604c802f034a05d40b1804282eb05d45e58001000e101417481ac82c7120c0b141c188a2114c3e441ad81b62f3452841a5834a06b4017407d821201f20d9c01500ca01ac38c41ad802a1d540cc80b581620a0204cc02f016a0262078c455144902d63cf80f1035a120c0008271016906b63cf80f10fae2f2c0e040998f3e00bc0d980990396000405ac0db07ce1ee459b81090e3a16ac05a87d70a9e1f2c08e81ad00ca1ad20e5c099078206cc0cc8b1d051107261988c028383000425380db13c62b642f28caa836702640d987d70946083a0d9c35f0ebd026600a87c2805f00bc098802f013213c405e827d034b005415a81330d55026601780990349058e3f880008133058c04c81758f3a0fb426d84bd17961694000409982c606cc04c83ed09b6) (ReplayFast.packedGroup 6 0x51412687f5041a00fc21c89e6828b210442a88bf1069014e1b9804116e9014605982e900a20514029416f895e1f020a2c25b00a208c41178c91004208b41748023030a140c294827f012605bc467818701ae04040e58b85049a08240c8410185e205144bf8101135d051606b81a7028906160288231045e324401080b305d2008c29887c10262229c467806d135a25f40a9c4bf020303bc0ae405180460ba4080827500a2054c387405180460ba408085290a06112413f8093046208bc6488021035a188c0c2824d00a208340dc80d7027a28e408284530e3106e635587850bda235c0d9c0a10f7906b61a08720830b024c03a813d020a01ec0d9871908a6061203ac4df17761e8a029c02300ea14a413a8995037a12f446784d500a6263a03ac0230a6206b44c988cf00722dac08882d104e626b44d389370256024c229807482df05bc0988b410f85064e467825b04d2188c0a28b851261061e3e184d90f7905be084825b0eaa22a406b83f1097a137c638849509aa092409a85d282bb0fbc5484153827a1eba080c0b305d2008c1ae40b385d2008c2788531016608c41178c9102de08c41178c910042054c6488021094213c415a8187029609cc049814708a227c452681af020205720c3c4a1029609cc01c80930eaa11440bbc177118905c61e08385056a06d410a87e506c6213410c8ca5030e21020b7c02305d202cc27885310486059441a806d056a1f920b2c4bf035e0bcc226844f08a20bd4426823f012505763aa806d0f45052e27888990f5e01b443584bf12e503ce139815b0416071c0e281d881670ba42788531004608c41178c910166090c15783e501e609cc4208c2115e503ce2788093050e11440d782a1106902ce118822f1922008407980b3046208bc648802102ba052a059c231045e324401080b30126057613984a1177a1eba0a9c4a1177902ce648802109420fb42788451088e17a459d83910d5607bc03289e91512108c059833d150505360da83c10c6a037c1ba809d109e0c5440b414b81260834228824d029306bc3d140f389e221ac12384bf027a303c38781550e15032e06b813d036102d6098817a80eb02040f181ce80e3035c0df402d8ba62b245c88138804701c401682db016a13c4298802301e60a2c03a837b0196080c12c40f3818a03ca086c01503da07943fe40f3802a03cc13987db03da1144086846b193a1f840d78139842a1faa086c015042a1fac1dc849081e7005427882db050e1f8c03a837b002a032c08681fb0fd22dc43ee407185b602d42788531005a008c03883c310e2025e00a8c510fbd01c603884f104e6005412082db012e0ad400a87e70fc20fa40d787eb018712fc1cb85ba812f327423580c5002a1f9c3ed80970b8e2b8c62b84a10fd606d41b183ba812f07b4641407180e20b6c15a801505060bfc3f0407180e2031412681b9002a1f9c3f187310fb207c41c78367027101c606280150fc60a0c3ee85eb03ca0522011c02d016a13c416d853100460dec01c8287050a01d403681eb0195008e05a84f105b614c40168023016a13c416d8531076a0a12011c4f105b601b41d788cf001213c400a82db050e008c0ee81e5018612fc0388819102a087c079407185b2025c166814d00e21112079c815103a206c37783c106ce1452061c62d0186204a011c2db09e20a1c467801501e612fc0118843051e087c1908397037d008e25f801505b6113c0d781f505be0a3c1518631108e0b3404e83c1004503ce00a8837106620e41b3838e80db233c0048ad7170a046c07c82d7171e0a1c0a5843102de05940e880f3090a080c0a9806d0425053e0408262829315fc14882de805b0b6c00a8261016a13c416d8171042202d427882db0a620054130829309d609cc168811102920cb458b830b029e05741d9819306460fe40ad83ab056e0cdc114822700590a4e00a82db042e17f4360829b0d7e12fc1478b4d043e17742a1857f0782037c16f809d03cd085e00a81f302861cf410b83b70e75085e0638689036a0f743a283e505250756118821680df0b5c07c81d5157601ba108c0b509e20b6c00a8211050a0f3443887df0d6e1f9c25183bd16d10f3616d80b08787005443887e6877f07cc64a83bd95c600541b88c4318820eec21a4211816a13c416d8531002a084413083af84e60896168832d044a0c2a150cad704c10846150801505f61b1436082110d7d0bfe5fc85e485f700540f981430e761d041d7873c8543005416d82610537046c07c82d705f50a0e3f386ef0fc5065600a82a105361f8209cc4f105b60a1c0ca81fb002a04e417f87e8832b005409c87dc81c7233c00a8283032a177c57580e30d16206c5c28838861f0c3c35e43bb889e32ba1dcc4a117c2171a1dbc28f165d0ebe377828f15a50c3e5c885428507113c14142cd812e14720c7c4bd169e0d4205ac2db016a063c1d283af061e02d40c783a5075e14042948015076e050c06688cf06a20ee413f80bd03da114c14a8863059a173c2de8821170a2dca1dcc8cf002a0b6c5a888630b9e20845c2825286a3212c26c8844819b005416d86cd0d8212f4013860f01fe0c442f980bd0b6609fc1a886bd19222dfc52180cd04361afa039c56b00e50ede00a82db04d22d4442143af802a0b6c298885b075e0ed658b83b7043108960c9822502b5)))) (q (q (ReplayFast.packedGroup 6 0x2b442780e1038e2132008c00f05d20044009852901660a12008c00f03a20ba40068011005200c4280850309fa14a413a827f012600cc01a8021070a0f041ce8215036a08d405181a90182100c0ce4035919e024c08081cb170a00d44ca898f1252078c08a4035919e121c02d80d7006a26bc49c8369157206244d4837b14e100d608488cf00b6035c1f884df0c4621dc49985f1023204d40c9403385d200c413f809304ea14a428181d1001e0044014800d007a22a444c81090c46220c0198021073a034c01a82150b0a15a4450403382120dfc1f380d70066151c2d08c03023a0974450806305ea0dec1a3403389be0fc457585af08be21dc18d81a7114500c60e8800f002200a4174800d007a229c298806d119e25f44d6815300420f0410a81b500ee0d8c0698539169900a6174800d007a1f043aa8529119e1f0c3de802386d205aa008c2e9001a004401180290a5209d413f809300660f042db813d035a1c3c3118031062217b445f870a806700a413a85290a060044174800d007a008406b813d035a1c3c0828be50e3100a600782e906b9008e00881d105d205ea008c00f03a20ba43e087550a5209d413f87af0f86024c3118785002217b4050816e802301d43d7400f85d213c4007805303a20ba400787e509e214c4008806d106a05940b8833a80230744174800f0fca13c4298800d0d86004413982d102220554049883508a207bc0d7833b078200ec01180f314f629e411e825702fa297a008c1d105d2003c3f284f10a6200344208011078216dc1e084dd0d8618d409f809d036a21340f38363071d0046174800f10821374157824307ca308445b400f85d213c429881d1001a003c1458285002202c401484f11116035425180f7080a001c12c8183149100a6278875500722b5c02c80f702490046008813d0162303a008c4f10a620144355400f85d213c429881d1002200a40078273012611440128021070a086422882e9001a228403581ff07820fb40da807706c6034c0e4400f8052004400782e909e214c40e8800d050e00dc467800900660084024c385078216dc0da81f700ee02fc06082390c22028c5ee8403081206dc04e808f0a320182019c2e9001e13c429881d1006600a201bc4f1007a09ac44c88a1004a1bbc01085e90b1600d60da836306f22c4445140298022003c17484f10a62074400687550f76016446787bd06ce00a43d7827305a20c2c0498147016e02ec511402986ce18541f684dd02121bbc33085df06fe074c0108475078216dc04e87848023003c1748011006a09cc0498451004a00a201ac011001e0ba4278853103a208540108033848e052a014c2150041004600782e909e214c40e8875500da00e410a8148801f0ba4007827301261144278853103a20034008802500420f042db8031009600cc01b8acd0a362cac0bd4025894205da008c2e9001e09cc049845109e214c427581d10eaa1aac088815503de019402b84510249003e17484f10a620744006800f0022037c01083c102f60094264811b02fa0122012c3ed05d2003401e813d0e1e1c2c38c80ef097e113c37785bb0bd2127c014401189e21aac3d787bb00b21bbc1b8802500ce17a4069859516760cbc17a862b01fa327c010400f85d213c4143853103a2003401a817b01be00841e085b70062012c0078011006600dc0898acc81bf091c096403585d213c4298800d0c2e18543aa86ab01be046c063803481bf0ca417484f10a62037c0a44057807603cc1e080570046285a01ac035171e145c21881d5040a23e402541d183a2047c06241d984ee02f20e8c2e905a6047c17483a0830f007c0c341cf8d9a136436341c780d2114c259832682bf071462787e6829b005441d885f082a2d3209fc15f029a20d4157813f0485071645280150fd5070e38780150d8106f636b80150d6d0676132819c83731df412388f2834f11ac11d41a5827a1f5a0c3c3c105fa324420983c700962e9418684990bed061609b87ee82f326d44d889ad05c2269a0b7c6ab0f861ef4633817882b71f040a4c7af01fa1e8c3df84dd027f12fc1a7407d8f921edc3eb807d0f9d049e1c187ca81bf06d41b183c10c2a1eec06f83c7013a1ef4073878481970f9419a877d0196203a092c1490f7d040e152833080b7070c1724059827e1f0201fc45107ca2acc6568b2c80470e140d2400d804600fc174805b001a14a4029c28504a62b5c15e40298a8a040a006c05b00460ba439f803f0a62140427e800d00520ad43f28ad7119e20d44278301017100a642a84bd0e7e209c361812b1922034c029400d8e7e2154413884105a6137c52187e5106a00345c2829f18e1003639f8855104e2104521883505a61f9407c86c302560e141e08399036a32445bf802914c20164093821b024a0032095c855097a1cfc064805280b70ba401f8023002614a4142805b016702c40b7405b804600fc17480130a52016c14280b301ef0f041c282b5042a06d410c8363111607a445040b380420ad4058848b1115016e01f82e9002614a4142828b0046094c02d8ad7181d016e2948051826604f43aa879515ae044458b832d05a21e8c09580f7097e2ebc01081b5043a0d4c02d815a807f008c17480b300a2214c2948855097a00fc16987e5119e134c4274145845e0e7201fc27f01261b0c0f782750e7e) (q (ReplayFast.packedGroup 6 0x26001802d039e00140048031006704dc3f4403181ca0612004c3fd18020fec1b1800107660f945868009066a218a004c4a107ca010421480e50bca04ba001c00508d200c400180990062005405a8003806200cc0028035006e16a420c825309c600543de86ab0c2a002413f8201012608ac0f780650f0a082c50a8087000628a201bc015002605bc3b04035806200540198005006a1c6c1b48037083200ec00a85a90e1612fc07784e30e361804004800506fe0f9c06b8baf172a22f4380849f007a011410085070456115c1b0809b16f6005a01bc01509b21c8201ac13d006300cc0028031109e1cfc361829d07de0dac18480e901ca160c42a85a9106a08cc1bf803a806309840028c01006600c41b180350d3a1d0c0f980e7022a1cdc5cf8748806b00c40a186c70a860fbc184837f0cda1afc06384d90d9900ce0028469006a00cc224829c806700e414280350066001401b80471802056a023c005006600e41428035008e0d7406f835b0675011e004873f10a618d4361884f10820dcc07484dd0b0a0c545718817066208ac068833a807300d4019800500720fec1d8825f04c202d435587bd062a1e1201cc033000a0e1a01ac00508d200d41428009002a00cc00283a310e200e40de85fd0d821b1c26e83690afa040c35d854301a208aa01cc3a30286085c1a2403788c6156c052811a806b001401988b9002a0e8c4388035037a1a7436386bf03b611ac05c4035800a050c1c38344806700142348033068600dc01980350866001425e80390aee00ea01bc033068600cc01a8005006e00ee600833a80731cfc36180e5109d00de26d820707ca22dc2ef8aeb11a20c0400980d704e605bc04940358f821c7c07289ac80670014234839f000a300400a802d069a0982018c00507f900b643487470d960394430402987ca0db2013c33302d9008e41f830710cd007e00a83d3107620741e5880b0d1607845b04011897a027c25283c8801f0ea43a4400d90aa002e1e98242800b0ba400681d1001600540028529001e004400f87ed119e2184011883d15ae01b41424023802a12fc011838b0ff5008e3228047013a03ac40f401f8016004400780050a520744174800d003e0a1405880150fbe128c0118c2b0fcd008e00a87df004e1f841658139002a1f7c251838d01b210140038a4105ba008a013c02d1969007e002801f04e60894002801f001600540e880270fc2132413987db08a2003401487eb070a0f042db80fb049a0132014c4a11851009e00f8273001600540e887db08a2003c0d787eb07822c2c3f383e90185007e008800b001e0014294801505d2003401e8287003e233c03680290062009c41988470112210a013c377004d00c6467800900920032013c03d004d00a64678015042a009c1bb883302a62112013c015029a0da442f401f85d2002c007801503a21f8c00f82830bca009c3f583c10961009e00a838d02bd007e26e8015042a040c3f54011801e0014294800b002a074417487470e62233c3a18011050a00e45b582d106161d040a787368023002c00a800f03a21cc44678743000a14a43a382e9001a01b439d80110e7a00e41398b6b05a20c2c3a08241021a0f4404083e906ce045a008c4bf002a233c3a18609043e1d141e085b7036a02741b1857d0e6d003e002800f0a520ba400f82850022002a00fc00b003e001429480150726003c005801505d20a84002800b0a520054174800d050e0c5c117802700521b141778c4f0a8500a600580150bfe003c00284c905ae03e429f811b001a2e3c28b843103aa01bc1268c10801f007c0028529001600540068029001e009c63286bd0d7e2d9c2e98ac915c60c3c62181870d89003e00580050a52007c01482e9062e0ebc0074029802a0e4a007c2e900160c5c00a80270d7e0ba40e18005001600545a685d305262b8c00740278016050c00fc00b002a0744398801f15ae074400580150e62007c088869d000a14a43a3800d007a1cec0138739094607cc00a84d706920dcc2ec829708761cdc58880910e85009e005801503a21cc400f83af0009007e00580150d3a0014294874705d20034142873d003e1cec126804e803f07cc00a84bf051e087c16f87450af60f040854005803e001456b82e9004e094a00fc0050016005400f8029119e2e141a88b5110c62dc4410401f804e0014174800b002a2dcc17c8029119e0d4400f8b51106220fc0d084d48053002c00282e90a62140400f84f102860332013c00505d214c4278800b002a003401e827504fe02f401388cf052a0d4443183690afa2c44410858d170a15fc17c8c2c804f0ba429884f104fe02f413a800b002a007c1cd801501fe0ae200fc2e90a6213c400283a500150016174853109fa140c28084f1001600540e8800d0fde189c3148731074e12f413a8277004e02f43ee81ed062e007c1638023070a0f041cc85b71922033c07a841d000a298455e87e707c2114c57b89da80471f7c39880070fd6129406c817f1475007e25e8195159d004656b8316801f1bbc362400b83a20ba4006803d001e00443f288530a52215400588cf0046213a005c01105d2003c4298501001a1b0c0058029003e3242014c8270a5204aa005c2e90022003c429814500220ba400788530a52215413a884109be09fc281800d0486024c361800b0ace) (ReplayFast.packedGroup 6 0x2c651885a801b00240018005001a300400f800f10a9007e25e801f109a209c1218be30e7d007e25e8023018a1f7c61a87ea801b00240158003000a00346008027050a2b5c5b9801f04d220c461a8866803f3004013801f0076038c1578048807706fc414884d011620da013cc01004e00ec1348831189a219a01dc8cf0076013c426403b919e063a013c3fb0766043c1fe8c01022213940d58af7164e1104283401f905e21a442d8c3f10c9003635e86cd097a000c36280050d3a2f8c1a540098006002413d826d04f200345e582db0486002c42e884b0702203a005c2db00150036434885b0e8e2f2c023886480130014600800d001200ac001801f056a057a00fc6b70d9a1b0c5ed8542801b0024006801f04ea0af446d82c0804732dc3f3401f805a0314429400d801200ac12a86b6801300146008003001200a400682db04da090c00184a1003e0f4c4258af315b6327a00fc3d310b9003600484f10056000c01d8041003e0034071884b004e219a00fc02b001213c402088cf000600ec1398b6b15ae007c011880e803f007c192881680830c4c361403b808a2132004c02b0006002413d826d10d21b2c42d8849119e0aa2004c02b00760104004827f017a000c002804d119e0ff41b1805310ce218c1f1819708a6325a029c8cf052a013e42081cd109d013636686c301fe070a004c03b00121d1c4348047897a0c62020c02b04ea214c43486cb119e2b5c01c81d7107900ee00182690076010413f884d100e03fc42140418006216a01dc27510b500ae0028c01005500c6054807b017a01a4513402b805600c401d84f104fa298c05e800106c6010c03484a5007b114c5c3403b806200ec010802b0152000c009826d04f201ec02081a5094200f40dc4041800600ec01880670042006402084bd000602a4015801304f201ec1368005017a04f43db861b02661d740908a1d054e092c3d5403b8056000401d8031000a011c20288690942001c3a4847b14a1011e01580a9000609e4434807b101e128401e403b8056000401884bd005600ec1e9882f17c61d1a01dc3e30006001413c803b0083136c250833309ed00f6001800500d2011a01dc0a900f600ec05e4031805600f4018803d0006010409e87ca8083000c01e81bf00060f4c09e87c8807b000c0df802b0152001401e84f104f609f409480bd000e12943a0885d01b212f40208ab101de03b441b87e715de0f7c12787f702ae013c0a889d0807b000c01e404b86fa0ff2024c013109a214c12183e317be0d7a023c455144e2894208846680770904023402b809600ec39f80490f5e042400187bb00ce0fac054800500260264600833b009a09fc049807b05ee288401581591936068a026c37f18021f0c26f87c106ae0cc414682ab0bbe2fa43c282d5036500be017884c807701340258003000a014c13f8013104e215442684bd17c600ea029c04b0152000c002809300f604f4600884d067601a402082f7139e12cc510404d8096012400280a9067e300419d80df0019012e0248143063d01260028c01009202a4001833b00960d74026873f00a609cc00940538f76024c03d86ad00a311540a38a24809b04f41e9885480970014600833b0152000c13b8275012601ec003804b0f761e5435680c9094a0bdc4fe8ba313ed012e054813d01620982024c0a9028600146008015000609843a087490e8a12f41ca874704ea30d439c4047828e323a022c015007b216c42e83d3037d000e0028bfd000500e64308015135900b645380150fd90026010886480070014234802d0012000c01c803d03fa1a7c022827104f6315454986a90d4a02342b686a6808b002401c802d000600f40fe869f0d66011402a86a513c21a9c4758bf50d5101160028c01007200b4359800304da1aa426e82790d4200241f6803d03fa1a7c3578005061200042508c6708a2176c45d83390d4612e42358266807b001401886b300660f9c19a86b4807300146008003007200f401fc05513c22eaa01ec003007207f4004800107ce00b413d826d04f2066c63381330ea61d2c30f8b0e807300240098003005a09ec13682790002319c01c803d0fa200fc3bb403d8002128406581ef08a2111c03985e680731f5c3db83890f9d00b60028c01000600b40fe800900020f9c06b813d007213c4138827d152602f40218131094a1b5411086d28073000c004802d027a00040fe8bf508ee04c401bc2470da900b60048003005a00c613d8012805b00240018005006200dc394872716aa1c0c136802d0e2500de09e8008806b00146004031800a3004001813d0002035c009826d09b206c2016c2470065002600180090d3a1d0c016874903fa1cc4042803104e204a4549873d0ada1cea018c0050012000c34e8743005a1d24184836b0e8e00cc0fe873109420f9401880550ed6278439d403184da09e439e87350c3e2bca016c02d04e20e2439e402d8e8e136c056400980060014004812907fa0fec6008363076200041e280d9005a1b1c431804116ed00b601680110d9900b606c84a500822cfc29c88fc802311c4008400980060014004802d0d961b1c1848369006200ce600800080630fbc002837f07ca19b435f82bf13c211ac02a833904f2114435c402d83fa00cc0fe836b026e1fb40748587087617242ec8ab3169a1f6c3f082790bc5))) (q (ReplayFast.packedGroup 6 0x240fe802b80561d5c09e86d8805704c4122402380aa2d24129400d817a12841aa8ad90bca17bc43a400b801a002c004801b979600fa006c005001a008c0058009003600ac42082530e7e329c57887e5102e03b42ac8589109d00ae0028009001a008c005800304a610646538af111b61f9c3ee836f0b9e2a841bc87e880370014004800b0035008e006800b0012000c0028285070e0ad43f387e5012e1fb200dc8b904a50036006800b0012015401181fd13c20374015801b0d961b0435e86b711d61afa00dc00b0012015401189e103fa000c002802b0062011c25f8049009a00cc0b4856d0106021440f801b10c100ce3f6821f00650136424844f035e00ca024c0050006002400581fd00aa278402380310fbe20bc4128371089e0fa426e84f90bbe179c053856b024602bc05582b11516058450d4047806220f46288822806320a442d88430fce23ac41b402b8016008c0068003000a09bc3ff80bd0946051c120807f1559008e004800b00460a140b982608047003400480050056008c36586c310e20e1c0de402b89e20762011c005001222e4005800300460e1c0158031104e20d442984bf07d213fa018c1e702761fb43f087df02ce1f72015c2cf008e2b041b8846b0056209c3f288530566213c62184430a8100ae1678ac108d604ec1df87ec8047213442d83870785003600680030332002c0048055000a008c16d81fd13c200ac144816318aa300412184a500621c4403483050d6e1afc0c480788063001460082db0486298c1b1803c8057002c0048023001a000c0cc807b000a2bd415d84b9048200ac3658c6507d216ea015c003058a0b9c63740238332002c0048003000a0a0445c825100461adc36186bd0d7e07b425f829905be15ec2d986df0695008e002819900160a2c00180090502003403d80690046209c0f784f3041631bc2828c01143212941214023801a0664001807b02760014004819900160a0403480030516094427887df08a628942828c01006212940e2400d8332000c004800d109a07f4111400d80061b140058009000a0b6c14082510055002e0118009000a0034600804909e209ec13f801707fa02f4235836303160de4229804d00160252026c8db109d002e17b83e3001501260028c01004601340008c4f00460014600804d00020f8c00182790482012462e836f0b12325c430404d80920ad40064049809200146008001001a008c08f8c4f046d01260028023009a214c6008048809b318c0064047859e2f4a006c0230012000c0028c01008e13c413f801707fa02f42358363009a0de402787eb05921fa41f1800c809f0014004804707fa01341bc84e304fe005c0018b9f080232fa026c005008e0fec1d682750012138c13f8017180a09ec001826109e202f45cf820b03ce0bac03d8a6d143606243884047800a30040118009008e014460081fd070e329c027804d119e014c02b885f0b9e207202bcc23097e0ddc4194053903e173c4304047800a3004011804700a31fac62787ec808f00146008023001207f4023804d90a601266278242808f00146008009070e329c023804f0092000c026404f85b2077c1fd404d85f61a72024c00903fa079c151800903fa0b7c0a185790a8601740e14047994e0e1c3658849107a0a3c25f81f3159d00a616c847f07fd008e001802904f621340118003005200243a08005180206fc6538837097e03bc02386c5119e057442b404780061d0413d82ec8053000c004800510b6011c3f38871109a09b442184dd008e1f9c438884d180206fc250802909ee17942d984a116ce092c41b4047980206fc1c38ca71086060441b4045802a228409887ba80831c6409e87ba807700542244035863a0c241b285ad0b1e0caa017c06901e100ae09d87e6804f04240134013871a005406b82c2801f04240084009801200540018013001e13c413d827504fe02f40158269006a26544d9810900221f0a015c0090026003c13f84f1017a09d413d802b0006001401d802f0282011c0cf402f802a1eec4c6802f03263004038403b84fe13c405e827504f600540018719038604241ad85430d56004617b8026801f00240098003001e004413682791796000401d8041070606e422a802480832f2c000899b048e049a01dcbcb000202f44de89a305ee04243eb802781ae017c12e4011801e002400a800304d226d401a8c4f1365003e0088bcb00020f4c0018009001e0044002801304f209b405e8bcb003200040a3803b0082233c1bc802703820dbc5514041808e01f201dc4bd041e266430d88bf127a2e144c1402781ae221c09885ab113e153c0848c02802300240018011004e00140a0402789b606ec10388b701ae17a459d801506aa1eea008c009002a00140088c0113610046004800f000600541c687c101ae0d644678178801f0024009802b00060014007827900f6004439786f30e4a01ac0284011805600141a583d30021007e0a3807b0d4207043568a24802300ac0048013001e09e405e800303f201ec00286b301ae08bc4ff400f8012005401580050e420d2c00a83d30e3d0036229800b86121602004c00d0056000c00280090252300400084a5001616240078c3710b9003e2528c370e82004442b400b8d8a1b3463c869c80130014600800d0012000c000800b10ba313c434400b8002) (q (ReplayFast.packedGroup 4 0x313c658810707e6114c5e5800106fe006417b80110b121f3c3d584bf00690056007827904da002c5e58001000a00240fe8003041e128400a8131048e226a00ac1470eea1144553841b1559004e004800f03fa002c0018005002609ec138827d01ba058c03d8c010832000400380db005601ac4fc4013800a3004004800f007e003c0058001001207f4001800504da09e4009807b028e007400a813d006e11da00ec1330262007a00ac75d0d3e00bc3a540138062003e0058009001e000c002801d18020084011804504a6004c02a8015191611ac55c83fd06f2228c09887bc803b002c01d800f000a008c004400f8016003c08f83a0801f002c00281410006002c00a800f003a22841c68755004a13c413a827f113202f40c68026804b0054016826b0049007600280090606329c1c388cf0016000c00e84f109c609fc00b83fd017a10041b18507093e00a4035803c805300543dd896d12ed007600e8c4f002a00e427d87c0803b00543dd898d048e269a007c00b001e00540ba8754801f002c00a8033008213c413a827f017a0074355800f0385007602084f104fe02f400485a904ea00cc0058015000a011c014813d0039011e0018005009500763d187850f5e0dc400e40418066002c00a8c4f06b900ce005801500060102018c00b0006) (ReplayFast.packedGroup 2 0x7800b0012000c00280131796000400684e304f609c413e8c5505c6037400b85890802001c0218bf30a0e036c0c88b27084e1034242400d8012003c00d8015001e09e4136800b0026000c0028009179600040fe800d179600040fe8c4f0496004444f875d055a009a008cbcb0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21828 : (runProg 6 (evenMask 217) (s21828,get4 s21828 0) p21828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h36 h56 h60 h64 h76 h78 h92 h94 h110 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u30 := (R u94 Z1519 94)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u36 Z2250 36) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u36 Z2645 36) 56) 60)
  have good : Claims4 f s21828 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5090 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,Z6933,Z1235,Z1235⟩,(R u113 Z2506 113),Z4010⟩,⟨⟨Z300,Z5221,Z300,Z300⟩,⟨(R u94 (R Z1566 u78 78) 94),Z7675,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,(R Z2834 u120 120),Z4566⟩,⟨⟨(R u16 Z576 16),Z5482,(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z1779 u100 100),(R u94 Z3197 94),Z4828⟩,⟨⟨(R u92 Z1033 92),Z5681,(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R u45 (R u43 Z2114 43) 45),Z3620,(R Z4967 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5114 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z7021 u64 64),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R u113 Z2554 113),(R Z4114 u76 76)⟩,⟨⟨Z346,Z5269,Z346,Z346⟩,⟨Z1582,(R (R Z7836 u52 52) u64 64),Z1582,Z1582⟩,(R u60 Z2958 60),(R Z4736 u76 76)⟩,⟨⟨(R u16 Z729 16),Z5525,(R u16 Z729 16),(R u16 Z729 16)⟩,(R u109 Z1924 109),(R Z3260 u111 111),Z4867⟩,⟨⟨Z1101,Z5742,Z1101,Z1101⟩,(R Z2206 u110 110),Z3707,(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5138 u78 78),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1382 u28 28),Z7270,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2713 113),(R Z4167 u78 78)⟩,⟨⟨Z398,Z5321,Z398,Z398⟩,Z1606,(R u43 Z3018 43),(R Z4757 u78 78)⟩,⟨⟨(R u16 Z791 16),Z5566,(R u16 Z791 16),(R u16 Z791 16)⟩,(R Z1991 u110 110),Z3434,(R (R Z4913 u76 76) u78 78)⟩,⟨⟨Z1159,Z5842,Z1159,Z1159⟩,(R u112 (R u107 Z2269 107) 112),Z3773,(R Z5019 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5176 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1489 u30 30),Z7543,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R Z2782 u120 120),Z4344⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5444,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u94 (R u92 Z1652 92) 94),(R u45 Z3125 45),Z4786⟩,⟨⟨Z959,Z5616,Z959,Z959⟩,(R Z2048 u111 111),Z3551,(R Z4937 u76 76)⟩,⟨⟨Z1203,Z6806,Z1203,Z1203⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),Z3874,(R Z5061 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5095 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1249 u120 120),(R Z6945 u64 64),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u113 Z2510 113),(R (R Z4050 u76 76) u78 78)⟩,⟨⟨Z315,Z5236,Z315,Z315⟩,⟨(R u94 (R Z1570 u78 78) 94),Z7683,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,(R Z2838 u120 120),Z4624⟩,⟨⟨(R u45 Z628 45),Z5492,(R u45 Z628 45),(R u45 Z628 45)⟩,(R u43 (R u36 Z1789 36) 43),Z3211,Z4837⟩,⟨⟨Z1044,Z5697,Z1044,Z1044⟩,(R u109 (R u107 Z2140 107) 109),Z3656,(R Z4972 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5119 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1339 94),(R Z7113 u52 52),(R u94 Z1339 94),(R u94 Z1339 94)⟩,(R u113 Z2558 113),(R Z4124 u78 78)⟩,⟨⟨Z353,Z5276,Z353,Z353⟩,⟨Z1586,(R (R Z7847 u52 52) u64 64),Z1586,Z1586⟩,Z2990,(R Z4740 u76 76)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5532,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1943,(R u112 Z3293 112),Z4888⟩,⟨⟨Z1108,Z5767,Z1108,Z1108⟩,(R u43 Z2224 43),Z3713,(R Z4996 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5146 u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1412,(R Z7285 u52 52),Z1412,Z1412⟩,(R u113 Z2725 113),(R Z4188 u78 78)⟩,⟨⟨(R Z404 u80 80),Z5351,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1610,(R u107 Z3044 107),(R Z4762 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5586,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2017,Z3452,(R (R Z4920 u76 76) u78 78)⟩,⟨⟨Z1179,(R (R Z6685 u52 52) u64 64),Z1179,Z1179⟩,(R u45 Z2300 45),Z3828,(R Z5034 u76 76)⟩⟩,⟨⟨⟨Z263,(R Z5192 u78 78),Z263,Z263⟩,⟨Z1507,Z7570,Z1507,Z1507⟩,(R Z2786 u120 120),Z4444⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5453,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R u94 (R u92 Z1664 92) 94),(R u109 Z3145 109),Z4800⟩,⟨⟨Z980,Z5632,Z980,Z980⟩,(R u56 (R u36 Z2055 36) 56),Z3574,(R Z4950 u76 76)⟩,⟨⟨Z1213,Z6827,Z1213,Z1213⟩,(R u45 Z2337 45),Z3878,(R Z5066 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5102 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1255,(R Z6970 u64 64),Z1255,Z1255⟩,(R u113 Z2515 113),(R Z4072 u76 76)⟩,⟨⟨Z330,Z5241,Z330,Z330⟩,⟨Z1574,(R Z7810 u52 52),Z1574,Z1574⟩,(R (R u56 (R Z2862 u52 52) 56) u64 64),Z4648⟩,⟨⟨(R u109 Z660 109),Z5508,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u36 Z1841 36),(R Z3236 u64 64),Z4851⟩,⟨⟨Z1090,Z5711,Z1090,Z1090⟩,(R Z2176 u44 44),Z3672,(R Z4979 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5126 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u92 Z1346 92) 94),Z7200,(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,(R u113 Z2614 113),(R Z4146 u78 78)⟩,⟨⟨(R u16 Z367 16),Z5301,(R u16 Z367 16),(R u16 Z367 16)⟩,Z1590,(R Z2994 u124 124),(R Z4745 u76 76)⟩,⟨⟨(R u16 Z778 16),Z5543,(R u16 Z778 16),(R u16 Z778 16)⟩,Z1967,(R (R Z3312 u120 120) u124 124),(R (R Z4904 u76 76) u78 78)⟩,⟨⟨(R u94 Z1135 94),Z5777,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u107 Z2229 107),Z3721,(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5151 u78 78),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u92 Z1450 92),(R Z7292 u64 64),(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R u56 Z2749 56),Z4232⟩,⟨⟨Z455,Z5421,Z455,Z455⟩,Z1614,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),Z4771⟩,⟨⟨Z894,Z5597,Z894,Z894⟩,Z2026,Z3460,(R Z4925 u76 76)⟩,⟨⟨Z1187,Z6749,Z1187,Z1187⟩,(R u45 Z2310 45),Z3858,(R Z5041 u76 76)⟩⟩,⟨⟨⟨Z285,Z5209,Z285,Z285⟩,⟨(R u94 Z1549 94),Z7620,(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u56 Z2795 56),Z4508⟩,⟨⟨(R u43 Z531 43),Z5462,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u113 (R u65 Z1720 65) 113),Z3158,Z4811⟩,⟨⟨Z988,Z5652,Z988,Z988⟩,(R u56 Z2065 56),Z3591,(R Z4955 u76 76)⟩,⟨⟨(R u56 Z1219 56),Z6879,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u45 (R u43 Z2394 43) 45),Z3882,(R Z5073 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5107 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1286,Z6980,Z1286,Z1286⟩,(R u113 Z2549 113),(R Z4090 u76 76)⟩,⟨⟨Z335,Z5258,Z335,Z335⟩,⟨Z1578,(R Z7831 u64 64),Z1578,Z1578⟩,(R u113 Z2921 113),Z4692⟩,⟨⟨Z676,Z5515,Z676,Z676⟩,(R (R (R u36 Z1863 36) u44 44) u52 52),Z3241,Z4860⟩,⟨⟨Z1095,Z5730,Z1095,Z1095⟩,(R Z2202 u110 110),Z3682,(R Z4984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5131 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1352 94),Z7234,(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z4160 u78 78)⟩,⟨⟨Z383,Z5316,Z383,Z383⟩,Z1601,Z2999,(R Z4753 u78 78)⟩,⟨⟨(R u16 Z783 16),Z5550,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1973,Z3335,(R (R Z4908 u76 76) u78 78)⟩,⟨⟨Z1148,Z5826,Z1148,Z1148⟩,(R u107 Z2238 107),Z3739,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5166 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),Z7426,(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,Z2770,Z4288⟩,⟨⟨Z475,Z5429,Z475,Z475⟩,Z1618,Z3105,Z4776⟩,⟨⟨Z932,Z5606,Z932,Z932⟩,(R Z2043 u111 111),Z3512,(R Z4930 u76 76)⟩,⟨⟨Z1198,(R Z6763 u64 64),Z1198,Z1198⟩,(R u109 Z2324 109),Z3862,(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z5214,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1556 94),Z7639,(R u94 Z1556 94),(R u94 Z1556 94)⟩,Z2828,Z4548⟩,⟨⟨(R u107 Z557 107),Z5467,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u36 Z1743 36),(R (R Z3182 u30 30) u64 64),Z4815⟩,⟨⟨(R (R Z1014 u28 28) u52 52),Z5665,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,(R u112 Z2084 112),Z3615,(R Z4960 u76 76)⟩,⟨⟨Z1229,(R Z6912 u52 52),Z1229,Z1229⟩,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R Z3974 u76 76),(R Z5082 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5091 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1239,Z6934,Z1239,Z1239⟩,(R u113 Z2507 113),Z4012⟩,⟨⟨Z308,Z5225,Z308,Z308⟩,⟨(R u94 Z1567 94),Z7676,(R u94 Z1567 94),(R u94 Z1567 94)⟩,(R Z2835 u120 120),Z4568⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5486,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1780 u100 100),(R u94 Z3199 94),Z4831⟩,⟨⟨(R u92 Z1035 92),Z5685,(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R u45 (R u43 Z2115 43) 45),Z3652,(R Z4968 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5115 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1333 u28 28) u30 30),Z7023,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u113 Z2555 113),(R Z4116 u76 76)⟩,⟨⟨Z349,Z5270,Z349,Z349⟩,⟨Z1583,(R Z7839 u64 64),Z1583,Z1583⟩,(R u60 Z2959 60),(R Z4737 u76 76)⟩,⟨⟨Z750,Z5526,Z750,Z750⟩,(R u109 Z1925 109),(R Z3261 u111 111),Z4881⟩,⟨⟨Z1102,Z5752,Z1102,Z1102⟩,(R u43 Z2216 43),Z3708,(R Z4992 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5140 u78 78),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1383 u28 28),(R Z7271 u64 64),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2718 113),(R Z4168 u78 78)⟩,⟨⟨(R Z400 u80 80),Z5325,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1607,(R u107 Z3037 107),(R Z4758 u78 78)⟩,⟨⟨(R u16 Z794 16),Z5571,(R u16 Z794 16),(R u16 Z794 16)⟩,(R Z1993 u110 110),Z3436,(R (R Z4914 u76 76) u78 78)⟩,⟨⟨Z1160,Z5862,Z1160,Z1160⟩,(R u45 Z2297 45),Z3774,(R Z5020 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z5177 u78 78),Z247,Z247⟩,⟨(R Z1490 u30 30),Z7554,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R Z2783 u120 120),Z4384⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5446,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R u94 Z1653 94),(R u109 Z3134 109),Z4789⟩,⟨⟨Z967,Z5626,Z967,Z967⟩,Z2049,Z3569,(R Z4939 u76 76)⟩,⟨⟨(R u56 Z1205 56),Z6810,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u45 Z2334 45),Z3875,(R Z5062 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5096 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1251 u120 120),Z6959,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u113 Z2511 113),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z318,Z5237,Z318,Z318⟩,⟨(R u94 (R Z1571 u78 78) 94),(R Z7684 u64 64),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,(R u56 Z2843 56),Z4626⟩,⟨⟨(R u45 Z634 45),Z5493,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u107 Z1828 107),(R Z3232 u64 64),Z4839⟩,⟨⟨Z1065,Z5707,Z1065,Z1065⟩,(R u109 (R u107 Z2141 107) 109),Z3658,(R Z4973 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5120 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1340 94),Z7189,(R u94 Z1340 94),(R u94 Z1340 94)⟩,(R u113 Z2602 113),(R Z4128 u78 78)⟩,⟨⟨(R u16 Z355 16),Z5286,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1587,(R (R Z7848 u52 52) u64 64),Z1587,Z1587⟩,Z2991,(R Z4741 u76 76)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5534,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1964,Z3294,Z4892⟩,⟨⟨Z1111,Z5768,Z1111,Z1111⟩,(R (R u43 Z2225 43) u44 44),Z3715,(R Z5000 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5147 u78 78),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u92 Z1440 92),(R (R Z7286 u52 52) u64 64),(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u113 Z2726 113),Z4212⟩,⟨⟨(R Z405 u80 80),Z5391,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1611,(R u107 Z3045 107),(R Z4766 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5587,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2018,Z3454,(R Z4922 u76 76)⟩,⟨⟨Z1180,(R (R Z6687 u52 52) u64 64),Z1180,Z1180⟩,(R u45 Z2306 45),Z3829,(R Z5035 u76 76)⟩⟩,⟨⟨⟨Z267,Z5193,Z267,Z267⟩,⟨Z1518,Z7574,Z1518,Z1518⟩,Z2787,Z4448⟩,⟨⟨Z512,Z5454,Z512,Z512⟩,(R u94 Z1666 94),(R u109 Z3147 109),Z4801⟩,⟨⟨Z983,Z5636,Z983,Z983⟩,(R u36 Z2056 36),Z3575,(R Z4952 u76 76)⟩,⟨⟨(R u56 Z1214 56),(R Z6874 u52 52),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u45 Z2338 45),Z3879,(R Z5067 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5103 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1281,Z6974,Z1281,Z1281⟩,(R u113 Z2516 113),(R Z4080 u76 76)⟩,⟨⟨Z331,Z5245,Z331,Z331⟩,⟨Z1575,(R (R Z7811 u52 52) u64 64),Z1575,Z1575⟩,(R (R u56 Z2864 56) u64 64),Z4652⟩,⟨⟨(R u109 Z663 109),Z5509,(R u109 Z663 109),(R u109 Z663 109)⟩,(R u36 Z1850 36),Z3237,Z4852⟩,⟨⟨Z1091,Z5715,Z1091,Z1091⟩,(R Z2177 u44 44),Z3675,(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5127 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1349 92),(R Z7201 u64 64),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z4148 u78 78)⟩,⟨⟨(R u16 Z371 16),Z5302,(R u16 Z371 16),(R u16 Z371 16)⟩,Z1591,(R Z2995 u124 124),(R Z4749 u76 76)⟩,⟨⟨(R u16 Z779 16),Z5544,(R u16 Z779 16),(R u16 Z779 16)⟩,Z1968,Z3322,(R (R Z4905 u76 76) u78 78)⟩,⟨⟨(R u94 Z1136 94),Z5778,(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u107 Z2230 107),Z3722,(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5155 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),Z7411,(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,(R u56 Z2750 56),Z4248⟩,⟨⟨Z459,Z5423,Z459,Z459⟩,Z1615,(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60),Z4772⟩,⟨⟨Z920,Z5598,Z920,Z920⟩,Z2032,Z3464,(R Z4926 u76 76)⟩,⟨⟨Z1190,Z6752,Z1190,Z1190⟩,(R u45 Z2311 45),Z3859,(R Z5045 u76 76)⟩⟩,⟨⟨⟨Z286,Z5210,Z286,Z286⟩,⟨(R u94 Z1550 94),(R Z7624 u52 52),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u56 Z2796 56),Z4516⟩,⟨⟨(R u107 Z551 107),Z5463,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u113 (R u65 Z1723 65) 113),(R Z3179 u64 64),Z4812⟩,⟨⟨Z989,Z5653,Z989,Z989⟩,(R u56 (R u36 Z2068 36) 56),Z3593,(R Z4956 u76 76)⟩,⟨⟨(R u56 Z1221 56),(R Z6883 u64 64),(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u45 (R u43 Z2395 43) 45),Z3883,(R Z5075 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5108 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1293,(R Z6981 u64 64),Z1293,Z1293⟩,(R u113 Z2550 113),(R Z4092 u76 76)⟩,⟨⟨Z336,Z5260,Z336,Z336⟩,⟨Z1579,(R Z7833 u52 52),Z1579,Z1579⟩,(R u113 Z2928 113),Z4732⟩,⟨⟨(R u16 Z682 16),Z5519,(R u16 Z682 16),(R u16 Z682 16)⟩,Z1890,Z3244,Z4861⟩,⟨⟨Z1096,Z5731,Z1096,Z1096⟩,(R Z2203 u110 110),Z3683,(R Z4985 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5132 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,Z7236,Z1360,Z1360⟩,(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z4164 u78 78)⟩,⟨⟨Z386,Z5317,Z386,Z386⟩,Z1602,(R u60 (R u43 Z3002 43) 60),(R Z4754 u78 78)⟩,⟨⟨(R u16 Z785 16),Z5560,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1981,Z3337,(R (R Z4909 u76 76) u78 78)⟩,⟨⟨Z1149,Z5827,Z1149,Z1149⟩,(R u107 Z2239 107),Z3741,(R Z5013 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5170 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1466,Z7430,Z1466,Z1466⟩,Z2777,Z4329⟩,⟨⟨Z478,Z5430,Z478,Z478⟩,Z1625,(R u45 Z3108 45),Z4778⟩,⟨⟨Z933,Z5607,Z933,Z933⟩,(R Z2044 u111 111),Z3521,(R Z4931 u76 76)⟩,⟨⟨Z1199,Z6793,Z1199,Z1199⟩,(R u109 Z2325 109),Z3863,(R Z5058 u78 78)⟩⟩,⟨⟨⟨(R Z297 u78 78),Z5215,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 Z1558 94),Z7663,(R u94 Z1558 94),(R u94 Z1558 94)⟩,Z2830,Z4552⟩,⟨⟨(R u107 Z558 107),Z5471,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1774,(R (R Z3184 u30 30) u64 64),Z4816⟩,⟨⟨Z1022,Z5666,Z1022,Z1022⟩,(R u112 Z2090 112),Z3616,(R Z4964 u76 76)⟩,⟨⟨Z1230,Z6913,Z1230,Z1230⟩,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R Z3976 u76 76),(R Z5086 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5092 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1241,Z6938,Z1241,Z1241⟩,(R u113 Z2508 113),Z4044⟩,⟨⟨Z309,Z5229,Z309,Z309⟩,⟨(R u94 (R Z1568 u78 78) 94),(R Z7679 u52 52),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,(R Z2836 u120 120),Z4584⟩,⟨⟨Z618,Z5487,Z618,Z618⟩,Z1782,(R u94 Z3202 94),Z4832⟩,⟨⟨Z1038,Z5687,Z1038,Z1038⟩,(R u109 (R u107 Z2129 107) 109),Z3653,(R Z4969 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5116 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u92 Z1334 92) 94),(R Z7033 u64 64),(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,(R u113 Z2556 113),(R Z4120 u76 76)⟩,⟨⟨Z350,Z5271,Z350,Z350⟩,⟨Z1584,(R Z7843 u52 52),Z1584,Z1584⟩,(R u60 Z2962 60),(R Z4738 u76 76)⟩,⟨⟨Z764,Z5530,Z764,Z764⟩,(R u109 Z1931 109),(R Z3262 u111 111),Z4882⟩,⟨⟨Z1105,Z5762,Z1105,Z1105⟩,(R u43 Z2222 43),Z3710,(R Z4994 u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5141 u78 78),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1385 u28 28),(R Z7278 u52 52),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2719 113),(R Z4182 u78 78)⟩,⟨⟨(R Z401 u80 80),Z5326,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1608,(R u107 Z3041 107),(R Z4760 u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5575,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1994 u110 110),Z3437,(R (R Z4915 u76 76) u78 78)⟩,⟨⟨Z1177,(R Z6229 u64 64),Z1177,Z1177⟩,(R u45 Z2298 45),Z3826,(R Z5029 u76 76)⟩⟩,⟨⟨⟨Z261,(R Z5181 u78 78),Z261,Z261⟩,⟨(R u94 Z1500 94),(R Z7558 u52 52),(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R Z2784 u120 120),Z4416⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z5448,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R u92 Z1658 92),(R u109 Z3141 109),Z4793⟩,⟨⟨Z970,Z5630,Z970,Z970⟩,(R u36 Z2050 36),Z3570,(R Z4944 u76 76)⟩,⟨⟨(R u56 Z1210 56),Z6821,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u45 Z2335 45),Z3876,(R Z5063 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5100 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1253 u120 120),Z6963,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u113 Z2512 113),(R Z4056 u76 76)⟩,⟨⟨Z320,Z5239,Z320,Z320⟩,⟨Z1572,(R Z7686 u64 64),Z1572,Z1572⟩,(R u56 Z2844 56),Z4628⟩,⟨⟨(R u109 Z657 109),Z5497,(R u109 Z657 109),(R u109 Z657 109)⟩,(R Z1833 u100 100),(R Z3234 u64 64),Z4843⟩,⟨⟨Z1070,Z5709,Z1070,Z1070⟩,Z2155,Z3660,(R Z4977 u76 76)⟩⟩,⟨⟨⟨Z87,(R Z5121 u78 78),Z87,Z87⟩,⟨(R u94 (R u92 Z1344 92) 94),Z7190,(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,(R u113 Z2605 113),(R Z4142 u78 78)⟩,⟨⟨Z359,Z5290,Z359,Z359⟩,⟨Z1588,(R Z7851 u64 64),Z1588,Z1588⟩,Z2992,(R Z4743 u76 76)⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5536,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1965,(R u112 Z3300 112),Z4893⟩,⟨⟨Z1114,Z5772,Z1114,Z1114⟩,(R u107 Z2226 107),Z3716,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5149 u78 78),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u92 Z1441 92),Z7288,(R u92 Z1441 92),(R u92 Z1441 92)⟩,Z2734,Z4216⟩,⟨⟨(R u65 Z437 65),Z5397,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1612,(R Z3047 u124 124),(R Z4767 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5592,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2020,Z3455,(R Z4923 u76 76)⟩,⟨⟨Z1181,(R Z6705 u64 64),Z1181,Z1181⟩,(R u45 Z2307 45),Z3830,(R Z5036 u76 76)⟩⟩,⟨⟨⟨Z276,Z5207,Z276,Z276⟩,⟨(R u94 Z1546 94),(R Z7577 u64 64),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u56 Z2790 56),Z4476⟩,⟨⟨(R u43 Z519 43),Z5456,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u92 Z1669 92),(R u109 Z3150 109),Z4802⟩,⟨⟨Z985,Z5641,Z985,Z985⟩,(R u56 Z2059 56),Z3578,(R Z4953 u76 76)⟩,⟨⟨(R u56 Z1216 56),(R Z6875 u52 52),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u45 Z2339 45),Z3880,(R Z5071 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5104 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1283,(R Z6977 u52 52),Z1283,Z1283⟩,(R u113 Z2518 113),(R Z4082 u76 76)⟩,⟨⟨Z333,Z5246,Z333,Z333⟩,⟨Z1576,(R Z7816 u64 64),Z1576,Z1576⟩,(R (R u56 (R Z2865 u52 52) 56) u64 64),Z4668⟩,⟨⟨(R Z665 u78 78),Z5510,(R Z665 u78 78),(R Z665 u78 78)⟩,(R (R (R u36 Z1858 36) u44 44) u52 52),Z3238,Z4853⟩,⟨⟨Z1093,Z5716,Z1093,Z1093⟩,(R Z2178 u44 44),Z3677,(R Z4981 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5128 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1350 94),Z7215,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R (R Z2676 u120 120) u124 124),(R Z4150 u78 78)⟩,⟨⟨Z376,Z5313,Z376,Z376⟩,Z1592,(R Z2996 u124 124),(R Z4750 u76 76)⟩,⟨⟨(R u16 Z780 16),Z5545,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1969,Z3325,(R (R Z4906 u76 76) u78 78)⟩,⟨⟨(R u94 Z1141 94),Z5788,(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u107 Z2233 107),Z3733,(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5156 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),Z7415,(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,Z2754,Z4252⟩,⟨⟨Z471,Z5424,Z471,Z471⟩,Z1616,(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64),Z4773⟩,⟨⟨Z927,Z5600,Z927,Z927⟩,Z2038,Z3465,(R Z4927 u76 76)⟩,⟨⟨Z1193,(R Z6759 u52 52),Z1193,Z1193⟩,(R u45 Z2312 45),Z3860,(R Z5046 u76 76)⟩⟩,⟨⟨⟨Z289,Z5211,Z289,Z289⟩,⟨(R u94 Z1552 94),(R (R Z7626 u52 52) u64 64),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u56 Z2797 56),Z4528⟩,⟨⟨(R u107 Z554 107),Z5465,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1731,(R (R Z3180 u30 30) u64 64),Z4813⟩,⟨⟨Z992,Z5657,Z992,Z992⟩,(R u112 Z2077 112),Z3596,(R Z4958 u76 76)⟩,⟨⟨Z1222,Z6905,Z1222,Z1222⟩,(R u112 Z2478 112),Z3884,(R Z5078 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5109 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1304,(R Z7015 u64 64),Z1304,Z1304⟩,(R u113 Z2551 113),(R Z4096 u76 76)⟩,⟨⟨Z340,Z5262,Z340,Z340⟩,⟨Z1580,(R Z7834 u52 52),Z1580,Z1580⟩,Z2942,(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R Z696 u30 30),Z5521,(R Z696 u30 30),(R Z696 u30 30)⟩,(R u45 Z1892 45),Z3246,Z4862⟩,⟨⟨Z1098,Z5732,Z1098,Z1098⟩,(R Z2204 u110 110),Z3684,(R Z4989 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5136 u78 78),Z141,Z141⟩,⟨Z1371,(R Z7237 u64 64),Z1371,Z1371⟩,(R u113 Z2708 113),(R Z4165 u78 78)⟩,⟨⟨Z389,Z5319,Z389,Z389⟩,Z1604,(R u60 (R u43 Z3005 43) 60),(R Z4755 u78 78)⟩,⟨⟨(R u16 Z788 16),Z5564,(R u16 Z788 16),(R u16 Z788 16)⟩,Z1985,Z3394,(R (R Z4910 u76 76) u78 78)⟩,⟨⟨Z1150,Z5837,Z1150,Z1150⟩,(R u107 Z2240 107),Z3756,(R Z5014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5171 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1487 u30 30),(R Z7480 u52 52),(R Z1487 u30 30),(R Z1487 u30 30)⟩,Z2779,Z4330⟩,⟨⟨Z495,Z5433,Z495,Z495⟩,(R u16 Z1633 16),(R u45 Z3115 45),Z4782⟩,⟨⟨Z936,Z5610,Z936,Z936⟩,(R Z2046 u111 111),Z3527,(R Z4935 u76 76)⟩,⟨⟨Z1201,Z6794,Z1201,Z1201⟩,(R u109 Z2326 109),Z3864,(R Z5059 u78 78)⟩⟩,⟨⟨⟨(R Z298 u78 78),Z5216,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 Z1560 94),Z7665,(R u94 Z1560 94),(R u94 Z1560 94)⟩,Z2831,Z4560⟩,⟨⟨(R u16 Z566 16),Z5472,(R u16 Z566 16),(R u16 Z566 16)⟩,Z1775,(R u94 Z3188 94),Z4825⟩,⟨⟨(R u92 Z1023 92),Z5670,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R (R Z2098 u100 100) u120 120),Z3617,(R Z4965 u76 76)⟩,⟨⟨Z1232,Z6915,Z1232,Z1232⟩,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R Z3978 u78 78),(R Z5088 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5094 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1244,Z6942,Z1244,Z1244⟩,(R u113 Z2509 113),Z4048⟩,⟨⟨Z310,Z5235,Z310,Z310⟩,⟨(R u94 (R Z1569 u78 78) 94),(R (R Z7681 u52 52) u64 64),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,(R Z2837 u120 120),Z4588⟩,⟨⟨(R u45 Z622 45),Z5488,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1784,(R Z3205 u110 110),Z4836⟩,⟨⟨Z1042,Z5696,Z1042,Z1042⟩,(R u109 (R u107 Z2139 107) 109),Z3654,(R Z4971 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5117 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1338 94),(R Z7036 u64 64),(R u94 Z1338 94),(R u94 Z1338 94)⟩,(R u113 Z2557 113),(R Z4122 u78 78)⟩,⟨⟨Z351,Z5275,Z351,Z351⟩,⟨Z1585,(R (R Z7845 u52 52) u64 64),Z1585,Z1585⟩,Z2965,(R Z4739 u76 76)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5531,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1939,(R Z3263 u111 111),Z4887⟩,⟨⟨Z1107,Z5766,Z1107,Z1107⟩,(R u43 Z2223 43),Z3712,(R Z4995 u76 76)⟩⟩,⟨⟨⟨Z179,(R Z5142 u78 78),Z179,Z179⟩,⟨(R u92 Z1391 92),Z7281,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u113 Z2720 113),(R Z4184 u78 78)⟩,⟨⟨(R Z403 u80 80),Z5327,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1609,(R u107 Z3042 107),(R Z4761 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5576,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1995 u110 110),Z3451,(R (R Z4919 u76 76) u78 78)⟩,⟨⟨Z1178,(R Z6231 u64 64),Z1178,Z1178⟩,(R u45 Z2299 45),Z3827,(R Z5030 u76 76)⟩⟩,⟨⟨⟨Z262,(R Z5182 u78 78),Z262,Z262⟩,⟨Z1506,(R Z7565 u64 64),Z1506,Z1506⟩,Z2785,Z4420⟩,⟨⟨(R Z509 u76 76),Z5452,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u94 (R u92 Z1662 92) 94),(R u109 Z3143 109),Z4799⟩,⟨⟨Z979,Z5631,Z979,Z979⟩,(R u56 Z2052 56),Z3572,(R Z4946 u76 76)⟩,⟨⟨(R u56 Z1211 56),(R Z6824 u52 52),(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u45 Z2336 45),Z3877,(R Z5065 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5101 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1254,Z6967,Z1254,Z1254⟩,(R u113 Z2513 113),(R Z4060 u76 76)⟩,⟨⟨Z328,Z5240,Z328,Z328⟩,⟨Z1573,(R Z7809 u52 52),Z1573,Z1573⟩,(R (R u56 (R Z2861 u52 52) 56) u64 64),Z4644⟩,⟨⟨(R u109 Z659 109),Z5498,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u36 Z1838 36),(R Z3235 u64 64),Z4849⟩,⟨⟨Z1089,Z5710,Z1089,Z1089⟩,Z2175,Z3671,(R Z4978 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5125 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 (R u92 Z1345 92) 94),Z7198,(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,(R u113 Z2613 113),(R Z4144 u78 78)⟩,⟨⟨(R u16 Z361 16),Z5292,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1589,(R Z7852 u64 64),Z1589,Z1589⟩,(R Z2993 u124 124),(R Z4744 u76 76)⟩,⟨⟨(R Z776 u111 111),Z5540,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1966,(R u112 Z3306 112),Z4903⟩,⟨⟨(R Z1119 u30 30),Z5773,(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R u107 Z2228 107),Z3719,(R Z5002 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5150 u78 78),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u92 Z1444 92),(R Z7291 u64 64),(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u56 Z2748 56),Z4228⟩,⟨⟨(R u65 Z440 65),Z5420,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1613,(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),Z4769⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5596,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2021,Z3458,(R Z4924 u76 76)⟩,⟨⟨Z1183,(R Z6730 u64 64),Z1183,Z1183⟩,(R u45 Z2309 45),Z3831,(R Z5040 u76 76)⟩⟩,⟨⟨⟨Z283,Z5208,Z283,Z283⟩,⟨(R u94 Z1547 94),Z7608,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u56 Z2793 56),Z4488⟩,⟨⟨(R u43 Z522 43),Z5457,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u113 (R u65 Z1714 65) 113),(R u109 Z3151 109),Z4803⟩,⟨⟨Z986,Z5642,Z986,Z986⟩,(R u56 (R u36 Z2061 36) 56),Z3589,(R Z4954 u76 76)⟩,⟨⟨(R u56 Z1217 56),(R (R Z6877 u52 52) u64 64),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u45 (R u43 Z2393 43) 45),Z3881,(R Z5072 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5105 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1284,Z6978,Z1284,Z1284⟩,(R u113 Z2521 113),(R Z4084 u76 76)⟩,⟨⟨Z334,Z5252,Z334,Z334⟩,⟨Z1577,(R (R Z7826 u52 52) u64 64),Z1577,Z1577⟩,(R (R u56 (R Z2866 u52 52) 56) u64 64),Z4688⟩,⟨⟨(R u16 Z673 16),Z5513,(R u16 Z673 16),(R u16 Z673 16)⟩,(R (R (R u36 Z1862 36) u44 44) u52 52),Z3239,Z4858⟩,⟨⟨Z1094,Z5726,Z1094,Z1094⟩,(R Z2179 u44 44),Z3680,(R Z4983 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5130 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1351 94),Z7223,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R (R Z2678 u100 100) u124 124),(R Z4152 u78 78)⟩,⟨⟨Z380,Z5315,Z380,Z380⟩,Z1600,(R Z2998 u124 124),(R Z4751 u78 78)⟩,⟨⟨(R u16 Z782 16),Z5549,(R u16 Z782 16),(R u16 Z782 16)⟩,Z1970,Z3328,(R (R Z4907 u76 76) u78 78)⟩,⟨⟨Z1144,Z5817,Z1144,Z1144⟩,(R u107 Z2234 107),Z3735,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5165 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),Z7419,(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,Z2768,Z4276⟩,⟨⟨Z472,Z5425,Z472,Z472⟩,Z1617,(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64),Z4774⟩,⟨⟨Z931,Z5602,Z931,Z931⟩,Z2041,Z3501,(R Z4929 u76 76)⟩,⟨⟨Z1195,Z6762,Z1195,Z1195⟩,(R u109 Z2322 109),Z3861,(R Z5056 u76 76)⟩⟩,⟨⟨⟨Z292,Z5212,Z292,Z292⟩,⟨(R u94 Z1554 94),(R Z7631 u64 64),(R u94 Z1554 94),(R u94 Z1554 94)⟩,Z2807,Z4532⟩,⟨⟨(R u107 Z556 107),Z5466,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u36 Z1742 36),(R (R Z3181 u30 30) u64 64),Z4814⟩,⟨⟨Z995,Z5664,Z995,Z995⟩,Z2079,Z3614,(R Z4959 u76 76)⟩,⟨⟨Z1228,Z6910,Z1228,Z1228⟩,(R u112 (R (R Z2482 u110 110) u111 111) 112),Z3885,(R Z5080 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5113 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1307,Z7018,Z1307,Z1307⟩,(R u113 Z2553 113),(R Z4100 u76 76)⟩,⟨⟨Z343,Z5266,Z343,Z343⟩,⟨Z1581,(R Z7835 u52 52),Z1581,Z1581⟩,Z2946,(R Z4734 u76 76)⟩,⟨⟨Z724,Z5524,Z724,Z724⟩,(R u109 Z1918 109),(R Z3258 u111 111),Z4866⟩,⟨⟨Z1099,Z5741,Z1099,Z1099⟩,Z2205,Z3686,(R Z4990 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z5137 u78 78),Z158,Z158⟩,⟨(R Z1381 u28 28),Z7269,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2712 113),(R Z4166 u78 78)⟩,⟨⟨Z392,Z5320,Z392,Z392⟩,Z1605,(R u60 (R u43 Z3009 43) 60),(R Z4756 u78 78)⟩,⟨⟨(R u16 Z789 16),Z5565,(R u16 Z789 16),(R u16 Z789 16)⟩,(R Z1990 u110 110),Z3433,(R (R Z4911 u76 76) u78 78)⟩,⟨⟨Z1153,Z5841,Z1153,Z1153⟩,(R (R u107 Z2241 107) u111 111),Z3763,(R Z5015 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5172 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1488 u30 30),Z7508,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R Z2781 u120 120),Z4331⟩,⟨⟨Z505,Z5437,Z505,Z505⟩,(R (R (R Z1647 u28 28) u30 30) u64 64),(R u45 Z3121 45),Z4784⟩,⟨⟨Z941,Z5615,Z941,Z941⟩,(R Z2047 u111 111),Z3533,(R Z4936 u76 76)⟩,⟨⟨Z1202,Z6798,Z1202,Z1202⟩,(R u109 Z2327 109),Z3873,(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R Z299 u78 78),Z5220,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u94 Z1563 94),(R Z7666 u64 64),(R u94 Z1563 94),(R u94 Z1563 94)⟩,Z2833,Z4564⟩,⟨⟨(R u16 Z570 16),Z5481,(R u16 Z570 16),(R u16 Z570 16)⟩,(R Z1778 u100 100),(R u94 Z3193 94),Z4827⟩,⟨⟨(R u92 Z1032 92),Z5671,(R u92 Z1032 92),(R u92 Z1032 92)⟩,(R u45 (R u43 Z2103 43) 45),Z3619,(R Z4966 u76 76)⟩,⟨⟨Z1233,(R Z6916 u64 64),Z1233,Z1233⟩,(R u49 Z2505 49),(R Z3980 u78 78),(R Z5089 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21828 ok21828)
