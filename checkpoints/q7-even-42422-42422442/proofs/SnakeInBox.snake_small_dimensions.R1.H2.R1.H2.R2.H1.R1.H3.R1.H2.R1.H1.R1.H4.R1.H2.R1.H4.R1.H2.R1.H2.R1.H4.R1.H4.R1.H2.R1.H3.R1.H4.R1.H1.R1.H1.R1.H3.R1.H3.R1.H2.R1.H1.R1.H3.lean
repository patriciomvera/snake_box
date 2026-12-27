import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s20310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954876381304045598) (lf 57349) (lf 57349)) (node (lf 128104447402121) (lf 140751447654412) (lf 128104447402121) (lf 128104447402121)) (lf 130306960662733) (lf 140204578824383)) (node (node (lf 110512261111941) (lf 7600977398250670227520) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176664260774) (lf 8560118002699601379364) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 974871) (lf 3473729)) (node (node (lf 10268876947) (lf 116009885630506) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719529) (lf 107764756545584) (lf 106115288719529) (lf 106115288719529)) (lf 1013431976714764496) (lf 13087637548)) (node (node (lf 6509813785) (lf 936823494652854280) (lf 6509813785) (lf 6509813785)) (node (lf 1663171) (lf 1153052359242137662) (lf 1663171) (lf 1663171)) (lf 893035) (lf 1008918476381487180))) (node (node (node (lf 1597587) (lf 105564391079976) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 846766899831537684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 131405666967695) (lf 3178761)) (node (node (lf 11476787339) (lf 14228717640) (lf 11476787339) (lf 11476787339)) (node (lf 1089971177395601554) (lf 801731996492890150) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1777753) (lf 3359067)) (node (node (lf 12282159251) (lf 122608700391472) (lf 12282159251) (lf 12282159251)) (node (lf 12886450348) (lf 140753058463792) (lf 12886450348) (lf 12886450348)) (lf 1925315) (lf 1736867)) (node (node (lf 774711505958748292) (lf 140750105935880) (lf 774711505958748292) (lf 774711505958748292)) (lf 6912811079) (lf 69826438094895) (lf 94568200896536))) (node (node (node (lf 882795696851320965) (lf 123156845821996) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 130304812884139) (lf 8707664924895688933396) (lf 130304812884139) (lf 130304812884139)) (lf 6510223433) (lf 3473695)) (node (node (lf 9961593105864873598982) (lf 17047388286) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93696104730989123407855638) (lf 801734195516145706) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1810643) (lf 3252619)) (node (node (lf 972861642219094152) (lf 17181409375) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216607263) (lf 1153049059901898802) (lf 69823216607263) (lf 69823216607263)) (lf 15638257863) (lf 864777999537930270)) (node (node (lf 127005875364007) (lf 140747420631052) (lf 127005875364007) (lf 127005875364007)) (lf 128107132035271) (lf 7449747505) (lf 1008922874964869144))) (node (node (node (lf 40134926082057) (lf 8265006136212335362102) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060943) (lf 6789167521225479897124) (lf 61026184060943) (lf 61026184060943)) (lf 1745107) (lf 3211569)) (node (node (lf 113811198828687) (lf 950352989393338382) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653869361651925158) (lf 1153035865225297962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305037) (lf 123156242235488)) (node (node (lf 14765211796) (lf 6125057697579801018376) (lf 14765211796) (lf 14765211796)) (node (lf 1581121) (lf 1153052358839484472) (lf 1581121) (lf 1581121)) (lf 128108541313192) (lf 11678122030)) (node (node (lf 57727112241161) (lf 97859890708492) (lf 57727112241161) (lf 57727112241161)) (lf 5302231115) (lf 16577781943) (lf 100066161770526)))) (node (node (node (node (lf 1138821) (lf 1008922875367522334) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 1153011674090078222) (lf 128105521160329) (lf 128105521160329)) (lf 1062970472298815690) (lf 9445881518900173848766)) (node (node (lf 110512261243017) (lf 8265069192104676802624) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622125) (lf 1044938478649671716) (lf 35737416622125) (lf 35737416622125)) (lf 1777863) (lf 3227973)) (node (node (lf 117108257235077) (lf 950367284923760682) (lf 117108257235077) (lf 117108257235077)) (node (lf 864792845495894168) (lf 17181409328) (lf 864792845495894168) (lf 864792845495894168)) (lf 876647) (lf 1008906383028650038)) (node (node (lf 303139) (lf 846774595607740424) (lf 303139) (lf 303139)) (node (lf 1459208065340948484) (lf 8707908152260916215888) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 7315497005) (lf 1144027564714475598))) (node (node (node (lf 2483101701) (lf 112161460944936) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 6567806583544469602324) (lf 26941055131685) (lf 26941055131685)) (lf 8781650092566125265038) (lf 3293449)) (node (node (lf 909820593553129611) (lf 113263388508236) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3825623061) (lf 846774597621006374) (lf 3825623061) (lf 3825623061)) (lf 15101272277) (lf 3375457)) (node (node (lf 6715326495144419672198) (lf 17181597744) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592287) (lf 846777896961245234) (lf 4362592287) (lf 4362592287)) (lf 15906709733) (lf 1144037461594194016)) (node (node (lf 1026915284114751620) (lf 1153029265873731592) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13490512007) (lf 140203773255855) (lf 7527136356769936703512))) (node (node (node (lf 2617368583) (lf 100067235512366) (lf 2617368583) (lf 2617368583)) (node (lf 129754989961386) (lf 140750106034196) (lf 129754989961386) (lf 129754989961386)) (lf 123709085573321) (lf 3227941)) (node (node (lf 87420906365063) (lf 1004417075240370184) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107957911) (lf 140748897255466) (lf 101717107957911) (lf 101717107957911)) (lf 1826971) (lf 3375485)) (node (node (lf 972878684850651272) (lf 1062965524495695952) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115691307167) (lf 1062952878501363768) (lf 106115691307167) (lf 106115691307167)) (lf 16040911015) (lf 1008893187614048286)) (node (node (lf 8486322021408760414342) (lf 828752495148040204) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 119310502109321) (lf 7047094321) (lf 7084306415907579953182))) (node (node (node (lf 9740205152083657170948) (lf 8265042165009354391606) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61027123585067) (lf 801730896981262372) (lf 61027123585067) (lf 61027123585067)) (lf 119311307415701) (lf 3408183)) (node (node (lf 7600842271574514024582) (lf 1062965520469164052) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9076653868811560468630) (lf 103366038798384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810637) (lf 1008913529116033048)) (node (node (lf 14765490324) (lf 7674584199774221926408) (lf 14765490324) (lf 14765490324)) (node (lf 1441187619047669808) (lf 140750643232836) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315742763) (lf 12214992950)) (node (node (lf 31338833158153) (lf 17180262412) (lf 31338833158153) (lf 31338833158153)) (lf 13893197963) (lf 25502253148) (lf 954868684722536478)))) (node (node (node (node (lf 1138823) (lf 139648580960286) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468488) (lf 1153019370671587342) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 61028331806735) (lf 17249059008)) (node (node (lf 7379454317793297612932) (lf 123158187999296) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362477613) (lf 8560172045895129923620) (lf 4362477613) (lf 4362477613)) (lf 2023635) (lf 3424585)) (node (node (lf 2080579607) (lf 1071972721200316458) (lf 2080579607) (lf 2080579607)) (node (lf 864792845495894168) (lf 140750239547440) (lf 864792845495894168) (lf 864792845495894168)) (lf 1990885) (lf 12885426211)) (node (node (lf 1351843) (lf 7010591485112017682440) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 1153051260938453072) (lf 117111747289221) (lf 117111747289221)) (lf 130307833233580) (lf 17046831230))) (node (node (node (lf 4630683653) (lf 139649252048936) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 801722100888240148) (lf 59926403964965) (lf 59926403964965)) (lf 53331750412365) (lf 3293453)) (node (node (lf 1207006484530044938) (lf 139651667968076) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 417813) (lf 8560118003799113007142) (lf 417813) (lf 417813)) (lf 15101272217) (lf 3490145)) (node (node (lf 84628054252196339615170568) (lf 1062965522482430002) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4228309039) (lf 855787295239290930) (lf 4228309039) (lf 4228309039)) (lf 15906676901) (lf 819738704729260056)) (node (node (lf 88859811084653856798556166) (lf 1153049057083326472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1646665) (lf 1144045712696787118) (lf 7527172385566955733016))) (node (node (node (lf 13355786375) (lf 112161863598126) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349415) (lf 1153051256911921172) (lf 26941189349415) (lf 26941189349415)) (lf 114912724066449) (lf 3211559)) (node (node (lf 113810124972175) (lf 116009885581324) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505339063) (lf 8707664936990316838954) (lf 135802505339063) (lf 135802505339063)) (lf 2056395) (lf 3359103)) (node (node (lf 1302683) (lf 140753327775852) (lf 1302683) (lf 1302683)) (node (lf 140200551833775) (lf 1153029269094957112) (lf 140200551833775) (lf 140200551833775)) (lf 7047274569) (lf 864783497096069160)) (node (node (lf 31338833174565) (lf 140748494503948) (lf 31338833174565) (lf 31338833174565)) (lf 128107132035209) (lf 16577880243) (lf 6715398556030482104350))) (node (node (node (lf 92919001325703) (lf 14228570166) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015105904783) (lf 1062939679261065252) (lf 105015105904783) (lf 105015105904783)) (lf 972894631594852500) (lf 3359035)) (node (node (lf 13959831694) (lf 950357388916310052) (lf 13959831694) (lf 13959831694)) (node (lf 3825655833) (lf 140749434142768) (lf 3825655833) (lf 3825655833)) (lf 778271) (lf 13087522846)) (node (node (lf 4228112399) (lf 6789149491433807593480) (lf 4228112399) (lf 4228112399)) (node (lf 141300197728441) (lf 1071986466303623276) (lf 141300197728441) (lf 141300197728441)) (lf 15906726091) (lf 1008911879311720512)) (node (node (lf 57728186064937) (lf 140749434142732) (lf 57728186064937) (lf 57728186064937)) (lf 44535388872717) (lf 1720444884026638398) (lf 7600959365160463040542)))) (node (node (node (node (lf 1204363) (lf 8264961092519480180776) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1153051256509267982) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 100949364644900102929432590) (lf 3187075)) (node (node (lf 1006739467) (lf 112163608428616) (lf 1006739467) (lf 1006739467)) (node (lf 450611) (lf 1153049058962374692) (lf 450611) (lf 450611)) (lf 2023623) (lf 3457359)) (node (node (lf 10671562903) (lf 12617146416) (lf 10671562903) (lf 10671562903)) (node (lf 172627486720026) (lf 1071971067906097200) (lf 172627486720026) (lf 172627486720026)) (lf 1990887) (lf 13423108168)) (node (node (lf 1351717) (lf 855787292420718600) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1153052362060709992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999) (lf 954849992621932568))) (node (node (node (lf 13221568645) (lf 954873083708637228) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 140747420860436) (lf 59926672416781) (lf 59926672416781)) (lf 6510223439) (lf 3375385)) (node (node (lf 43433863667727) (lf 9371954909019137376334) (lf 43433863667727) (lf 43433863667727)) (node (lf 303125) (lf 1153029267886997542) (lf 303125) (lf 303125)) (lf 680011) (lf 3285391)) (node (node (lf 119307280490633) (lf 1062972119954849848) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341871) (lf 140750106279986) (lf 8523341871) (lf 8523341871)) (lf 7047274535) (lf 927825095786348568)) (node (node (lf 127005338443943) (lf 81367081844748) (lf 127005338443943) (lf 127005338443943)) (lf 57729796874249) (lf 7449976913) (lf 9371846792941266337816))) (node (node (node (lf 11208417415) (lf 14228504622) (lf 11208417415) (lf 11208417415)) (node (lf 34637904994343) (lf 8560036937906308562980) (lf 34637904994343) (lf 34637904994343)) (lf 941365585509941392) (lf 3195179)) (node (node (lf 113811198697611) (lf 122607894986764) (lf 113811198697611) (lf 113811198697611)) (node (lf 135802505322675) (lf 1062952877561839658) (lf 135802505322675) (lf 135802505322675)) (lf 6510321741) (lf 3473791)) (node (node (lf 10671579275) (lf 140746615259144) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287656622) (lf 8707908139066776682552) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 128108541542600) (lf 918828891647868972)) (node (node (lf 26940786663433) (lf 828755793682972684) (lf 26940786663433) (lf 26940786663433)) (lf 8560262138234951729288) (lf 17114783987) (lf 9371729702649489375262))) (node (node (node (lf 92918464454789) (lf 7600959383852160712768) (lf 92918464454789) (lf 92918464454789)) (node (lf 131404458746023) (lf 8707664933691781955620) (lf 131404458746023) (lf 131404458746023)) (lf 974937) (lf 3350935)) (node (node (lf 12013707411) (lf 140751649669156) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 1044936275599491120) (lf 4362543129) (lf 4362543129)) (lf 1826975) (lf 783720904101576748)) (node (node (lf 999903581552459918) (lf 7674611221371986198536) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441906360) (lf 8707908142365311565886) (lf 140750441906360) (lf 140750441906360)) (lf 16040943787) (lf 927851484065415240)) (node (node (lf 92919941079177) (lf 129754989428748) (lf 92919941079177) (lf 92919941079177)) (lf 114912724082885) (lf 141304358985919) (lf 7600977379558972555294))))) (node (node (node (node (node (lf 90117) (lf 8265069173412979130398) (lf 90117) (lf 90117)) (node (lf 101716168319113) (lf 140753058463756) (lf 101716168319113) (lf 101716168319113)) (lf 130306960629957) (lf 9445881521099734106334)) (node (node (lf 92919001391241) (lf 8265060184905422045248) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071952929991475342) (lf 8707691955289546227748) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 103367511432038938879508502) (lf 3506497)) (node (node (lf 14295408787) (lf 950357389318963242) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719513) (lf 114361826410544) (lf 106115288719513) (lf 106115288719513)) (lf 1153045214564942040) (lf 1144021519279570988)) (node (node (lf 6510092319) (lf 1044909887320358920) (lf 6510092319) (lf 6510092319)) (node (lf 1613893) (lf 1153049061109858372) (lf 1613893) (lf 1613893)) (lf 893005) (lf 13691387980))) (node (node (node (lf 7158066364012550996100) (lf 954873083440201768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 8707601874500905631764) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 8781650092566125297862) (lf 3211529)) (node (node (lf 13624270987) (lf 123158724870216) (lf 13624270987) (lf 13624270987)) (node (lf 133052920774802) (lf 828753594659766310) (lf 133052920774802) (lf 133052920774802)) (lf 6510288969) (lf 3391835)) (node (node (lf 10671546503) (lf 127557509644336) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 1071986461069115440) (lf 1564735) (lf 1564735)) (lf 1925283) (lf 1736899)) (node (node (lf 1026915284316102818) (lf 7674701293364533772296) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4899528711) (lf 140203773485231) (lf 954858788715085848))) (node (node (node (lf 1105927) (lf 139649520484396) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 1153019371074240532) (lf 130304812884133) (lf 130304812884133)) (lf 114912858317001) (lf 3244321)) (node (node (lf 87420906365067) (lf 950352988990685192) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407757334) (lf 828755793683021866) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1810635) (lf 3449251)) (node (node (lf 972878684850667668) (lf 17181696188) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115691372719) (lf 1153051258925187122) (lf 106115691372719) (lf 106115691372719)) (lf 15638257831) (lf 900806796556959774)) (node (node (lf 6715398561535624495238) (lf 765702099425329164) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 114912455614601) (lf 7315726417) (lf 14228324376))) (node (node (node (lf 9740061028098481635332) (lf 105565330604086) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 34637770743847) (lf 846770199440212004) (lf 34637770743847) (lf 34637770743847)) (lf 1728707) (lf 3244337)) (node (node (lf 6420178585566483398790) (lf 950352989795991572) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651925142) (lf 1153049059365027882) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843421) (lf 1335440)) (node (node (lf 120958896783508) (lf 738665108900970504) (lf 120958896783508) (lf 120958896783508)) (node (lf 4362592313) (lf 1044939579771912254) (lf 4362592313) (lf 4362592313)) (lf 128108407095464) (lf 900819990696493110)) (node (node (lf 31339370061861) (lf 101158828245004) (lf 31339370061861) (lf 31339370061861)) (lf 13893214411) (lf 17114816755) (lf 9371765731446508404766)))) (node (node (node (node (lf 1204357) (lf 14228373534) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 1153012773601722382) (lf 828755251310133384) (lf 828755251310133384)) (lf 1062970472097464516) (lf 9408965512754617893054)) (node (node (lf 6198790635083801870468) (lf 113262583201856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719405) (lf 1062952877159186468) (lf 3288719405) (lf 3288719405)) (lf 2023641) (lf 3342661)) (node (node (lf 14295408773) (lf 950373881993625642) (lf 14295408773) (lf 14295408773)) (node (lf 105565532897448) (lf 1044939574134423600) (lf 105565532897448) (lf 105565532897448)) (lf 1594332549051072546) (lf 1008913531129298998)) (node (node (lf 319523) (lf 7010564463514253410312) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 8781695128555888640080) (lf 117111747322053) (lf 117111747322053)) (lf 130307900154029) (lf 1736848))) (node (node (node (lf 4630585349) (lf 113260972589096) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 6789167512429386874900) (lf 26941055131661) (lf 26941055131661)) (lf 8781650092016033906830) (lf 3178765)) (node (node (lf 1206988890263601156) (lf 14228750412) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 466995) (lf 7010564480006927826982) (lf 466995) (lf 466995)) (lf 14564368585) (lf 3408225)) (node (node (lf 1253401) (lf 17181696048) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 7010591508201761865778) (lf 8523358271) (lf 8523358271)) (lf 15638241477) (lf 1144037463741677664)) (node (node (lf 30239724216359) (lf 8560226073697495678984) (lf 30239724216359) (lf 30239724216359)) (lf 15503843527) (lf 1144045712696983758) (lf 7600923333064909127704))) (node (node (node (lf 9597689991) (lf 8265006131814288850990) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674276) (lf 1153025968144105492) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 114912858284177) (lf 3309861)) (node (node (lf 96216999387271) (lf 116008409006092) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802102669491) (lf 6789203553321033809962) (lf 135802102669491) (lf 135802102669491)) (lf 1728715) (lf 3391869)) (node (node (lf 1269787) (lf 140752455336016) (lf 1269787) (lf 1269787)) (node (lf 140200686117039) (lf 140750106329144) (lf 140200686117039) (lf 140200686117039)) (lf 16577781927) (lf 10604380190)) (node (node (lf 8486322024707295297670) (lf 103365099159564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 128106595131529) (lf 1657385143260479568) (lf 954855490582806558))) (node (node (node (lf 84122371432583) (lf 112162400469046) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015105904807) (lf 828752495148138532) (lf 105015105904807) (lf 105015105904807)) (lf 990910679573217476) (lf 3424567)) (node (node (lf 114908697059465) (lf 950352990869733412) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 855781789896425520) (lf 1515577) (lf 1515577)) (lf 794719) (lf 10939990040)) (node (node (lf 1302559) (lf 8560027915313891016712) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 140751448539216) (lf 106115691421881) (lf 106115691421881)) (lf 7449960491) (lf 900825488254632000)) (node (node (lf 57728185999397) (lf 828760191729549324) (lf 57728185999397) (lf 57728185999397)) (lf 8634004080183119200394) (lf 2089087) (lf 8265006123018195828766)))) (node (node (node (node (lf 1204359) (lf 94569274638376) (lf 1204359) (lf 1204359)) (node (lf 1044936279962452104) (lf 1153022669206519822) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 100949364644900102929465414) (lf 141304291655872)) (node (node (lf 7379454317793767399558) (lf 139650862661696) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4362477609) (lf 8781532974780047196196) (lf 4362477609) (lf 4362477609)) (lf 1728663) (lf 3375437)) (node (node (lf 3691192343) (lf 140752455024682) (lf 3691192343) (lf 3691192343)) (node (lf 105565532782744) (lf 140750642249776) (lf 105565532782744) (lf 105565532782744)) (lf 1876163) (lf 12886237248)) (node (node (lf 1368227) (lf 7674674271766769500168) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 1153052360450097232) (lf 125907840311429) (lf 125907840311429)) (lf 1067481769849749676) (lf 7379409281792660979736))) (node (node (node (lf 4630814725) (lf 100067101294636) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 828743699055116308) (lf 59926403964941) (lf 59926403964941)) (lf 5436465229) (lf 3326221)) (node (node (lf 9887797121270128132100) (lf 1008922878588747854) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825508373) (lf 1153022670817132582) (lf 3825508373) (lf 3825508373)) (lf 14564270233) (lf 3514795)) (node (node (lf 84122774184073) (lf 140751649783858) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 882808893003563058) (lf 4228309023) (lf 4228309023)) (lf 15369543845) (lf 864774701003046936)) (node (node (lf 88859811120682653817520134) (lf 1153051256106614792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 57729796874309) (lf 1144045712428351662) (lf 7600959361861928157208))) (node (node (node (lf 10134610055) (lf 8265069182209072152622) (lf 10134610055) (lf 10134610055)) (node (lf 34637904994347) (lf 1153052356423565332) (lf 34637904994347) (lf 34637904994347)) (lf 123709085556881) (lf 3227943)) (node (node (lf 113811198713999) (lf 14160363532) (lf 113811198713999) (lf 113811198713999)) (node (lf 101717107859607) (lf 1153019372550635562) (lf 101717107859607) (lf 101717107859607)) (lf 1663131) (lf 3383707)) (node (node (lf 1269907) (lf 103363219914760) (lf 1269907) (lf 1269907)) (node (lf 140200551833759) (lf 8560226100085774745656) (lf 140200551833759) (lf 140200551833759)) (lf 7047028777) (lf 1008898685172187176)) (node (node (lf 22542605918217) (lf 140748628738060) (lf 22542605918217) (lf 22542605918217)) (lf 8560262142083443769540) (lf 16846315699) (lf 7084333437505344225310))) (node (node (node (lf 110511187370119) (lf 123157516910646) (lf 110511187370119) (lf 110511187370119)) (node (lf 131404458746027) (lf 140748494602276) (lf 131404458746027) (lf 131404458746027)) (lf 990909030104334484) (lf 3391803)) (node (node (lf 13959831688) (lf 950360687451242532) (lf 13959831688) (lf 13959831688)) (node (lf 35737953558569) (lf 103366441500720) (lf 35737953558569) (lf 35737953558569)) (lf 1843423) (lf 1008898686447255592)) (node (node (lf 86441664369572064459407374) (lf 7674593206973476683784) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 140753327587436) (lf 106115624304824) (lf 106115624304824)) (lf 15906726059) (lf 12886081600)) (node (node (lf 57727649128457) (lf 103366441500684) (lf 57727649128457) (lf 57727649128457)) (lf 59928820162573) (lf 14093884494345342271550) (lf 8265042151815214858270)))) (node (node (node (node (lf 1335435) (lf 100066832859176) (lf 1335435) (lf 1335435)) (node (lf 96218878664843) (lf 738671705970737172) (lf 96218878664843) (lf 96218878664843)) (lf 100949364644899552838074382) (lf 3219847)) (node (node (lf 2885787659) (lf 954876384122617928) (lf 2885787659) (lf 2885787659)) (node (lf 133602945163411) (lf 1153051257985663012) (lf 133602945163411) (lf 133602945163411)) (lf 1630359) (lf 3490127)) (node (node (lf 10268893319) (lf 14161510448) (lf 10268893319) (lf 10268893319)) (node (lf 172627486654490) (lf 140751447654448) (lf 172627486654490) (lf 172627486654490)) (lf 1892547) (lf 13423370312)) (node (node (lf 3020234789) (lf 936852085713534984) (lf 3020234789) (lf 3020234789)) (node (lf 8412670170696942895236) (lf 1153052362329145452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523735119) (lf 86871619387416))) (node (node (node (lf 11074183301) (lf 8265060173910305767468) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 6789203541226405904404) (lf 59926403915789) (lf 59926403915789)) (lf 53331750395977) (lf 3408153)) (node (node (lf 9961448981879698046982) (lf 139651802185806) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 8707908129171172032550) (lf 1499191) (lf 1499191)) (lf 614427) (lf 3457393)) (node (node (lf 119309428007061) (lf 140752455139384) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523341855) (lf 8707718984583891894322) (lf 8523341855) (lf 8523341855)) (lf 7449927719) (lf 1008889889079164952)) (node (node (lf 100616656707719) (lf 801722100888010764) (lf 100616656707719) (lf 100616656707719)) (lf 99135754527527676485877828) (lf 7449976881) (lf 8265060162915189489688))) (node (node (node (lf 13356032135) (lf 123156980039726) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 1153012775078117412) (lf 26941189316623) (lf 26941189316623)) (lf 1008921229322190992) (lf 3244331)) (node (node (lf 96217938911367) (lf 129756532932620) (lf 96217938911367) (lf 96217938911367)) (node (lf 100617327796375) (lf 140750106214442) (lf 100617327796375) (lf 100617327796375)) (lf 794717) (lf 3506559)) (node (node (lf 12684845205) (lf 7674485120582419595272) (lf 12684845205) (lf 12684845205)) (node (lf 1144019871287656606) (lf 1153049060304551992) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 128108541542568) (lf 927836090902626348)) (node (node (lf 57727649128487) (lf 103365501861900) (lf 57727649128487) (lf 57727649128487)) (lf 8560262142083443769480) (lf 16577880247) (lf 7084369466302363254814))) (node (node (node (lf 110510650499205) (lf 954873085050814528) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384938639) (lf 1153019372147982372) (lf 131403384938639) (lf 131403384938639)) (lf 680007) (lf 3375425)) (node (node (lf 12013723795) (lf 140752454975524) (lf 12013723795) (lf 12013723795)) (node (lf 3825541145) (lf 1062950674377408560) (lf 3825541145) (lf 3825541145)) (lf 1843297) (lf 819749701120606252)) (node (node (lf 999903581552427150) (lf 1153014972222357512) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 565315) (lf 8781695118660283990078) (lf 565315) (lf 565315)) (lf 16846250155) (lf 1008916277358231624)) (node (node (lf 128104447402149) (lf 17181409292) (lf 128104447402149) (lf 128104447402149)) (lf 130306155323595) (lf 141304358953199) (lf 8265060166213724373022))))) (node (node (node (node (node (lf 90119) (lf 113260301500446) (lf 90119) (lf 90119)) (node (lf 128105521160357) (lf 140753326931980) (lf 128105521160357) (lf 128105521160357)) (lf 990906280989769924) (lf 9445881521099733975230)) (node (node (lf 110511187435657) (lf 112163071557696) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176664260750) (lf 1153022670682914852) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1777875) (lf 3178821)) (node (node (lf 10268876933) (lf 950360687853895722) (lf 10268876933) (lf 10268876933)) (node (lf 101717107875993) (lf 127555966140464) (lf 101717107875993) (lf 101717107875993)) (lf 1153045214564942032) (lf 1008901984982138926)) (node (node (lf 6510092313) (lf 140746615554056) (lf 6510092313) (lf 6510092313)) (node (lf 11953832472922519257092) (lf 1153051260133146692) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 892973) (lf 1008919575893114958))) (node (node (node (lf 1089541) (lf 109962437656616) (lf 1089541) (lf 1089541)) (node (lf 1053937981793255562) (lf 1153011674492731412) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 8191291231262545068174) (lf 3227913)) (node (node (lf 11476885643) (lf 139651399532616) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 1044926379994775590) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6510288921) (lf 3490139)) (node (node (lf 12282224791) (lf 129749620514864) (lf 12282224791) (lf 12282224791)) (node (lf 4362592311) (lf 140753326932016) (lf 4362592311) (lf 4362592311)) (lf 1990851) (lf 15033720928)) (node (node (lf 8412490009117514285188) (lf 1153025967338799112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13893181639) (lf 140203773452463) (lf 95667712540696))) (node (node (node (lf 1006706695) (lf 7084369475098456277038) (lf 1006706695) (lf 1006706695)) (node (lf 103365704237220) (lf 8707691946493453205524) (lf 103365704237220) (lf 103365704237220)) (lf 123709085573325) (lf 3178789)) (node (node (lf 96216999387275) (lf 116007603929096) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015777091763) (lf 103365501911082) (lf 105015777091763) (lf 105015777091763)) (lf 2056413) (lf 3187075)) (node (node (lf 7969822186296669536392) (lf 140752455188542) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691372703) (lf 1153052358436831282) (lf 106115691372703) (lf 106115691372703)) (lf 16577847527) (lf 918821195066474526)) (node (node (lf 8486322024707362447522) (lf 90163174998028) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 128107132035269) (lf 7315726385) (lf 123155503644696))) (node (node (node (lf 9740205152082650513412) (lf 9371810780636921724982) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 8707628904894762926116) (lf 25841409253391) (lf 25841409253391)) (lf 1990867) (lf 3309873)) (node (node (lf 7600770206283894702214) (lf 116008409235476) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076626847213796245654) (lf 1153051258388316202) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832804045) (lf 1597584)) (node (node (lf 14765490330) (lf 846766899026231304) (lf 14765490330) (lf 14765490330)) (node (lf 4362592305) (lf 1062953978281427006) (lf 4362592305) (lf 4362592305)) (lf 1925227) (lf 927841588460765238)) (node (node (lf 26940786647049) (lf 12616859660) (lf 26940786647049) (lf 26940786647049)) (lf 13758980235) (lf 17114816747) (lf 7527136360068471586846)))) (node (node (node (node (lf 1335429) (lf 123155906297886) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468516) (lf 140747018207246) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1062970472298815684) (lf 141304358772929)) (node (node (lf 7379382255801213173892) (lf 1008922877649223744) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362477615) (lf 140750106165284) (lf 4362477615) (lf 4362477615)) (lf 1777815) (lf 3375433)) (node (node (lf 954846693886673028) (lf 1044951123436044330) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532897432) (lf 1062953972912341040) (lf 105565532897432) (lf 105565532897432)) (lf 1892581) (lf 1008911880586788928)) (node (node (lf 352291) (lf 7674647250169005228040) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 1153049061915164752) (lf 112713432342661) (lf 112713432342661)) (lf 130307497500845) (lf 15033565280))) (node (node (node (lf 2483134469) (lf 14228455464) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416811) (lf 8707628896098669903892) (lf 59926672416811) (lf 59926672416811)) (lf 1712209) (lf 3195149)) (node (node (lf 1207006482449645572) (lf 123158993305676) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3422855189) (lf 1153019372282200102) (lf 3422855189) (lf 3422855189)) (lf 14564368537) (lf 3440993)) (node (node (lf 1677893641) (lf 950360688390766642) (lf 1677893641) (lf 1677893641)) (node (lf 35738356211759) (lf 8707691962986127622194) (lf 35738356211759) (lf 35738356211759)) (lf 15638241445) (lf 711652313672171544)) (node (node (lf 88858040197222780681601030) (lf 8707800026287440527368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13893165191) (lf 1144045712696983726) (lf 954868684319883288))) (node (node (node (lf 10134560903) (lf 9371810776238875213870) (lf 10134560903) (lf 10134560903)) (node (lf 129754989961380) (lf 1153035863748902932) (lf 129754989961380) (lf 129754989961380)) (lf 123709085573265) (lf 3326245)) (node (node (lf 113809185431687) (lf 116009482878988) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015777091751) (lf 846774597889441834) (lf 105015777091751) (lf 105015777091751)) (lf 2056403) (lf 3416479)) (node (node (lf 253979) (lf 1062977062656868435) (lf 253979) (lf 253979)) (node (lf 140200686117023) (lf 8707718987882426777656) (lf 140200686117023) (lf 140200686117023)) (lf 15503777959) (lf 1144001176435408926)) (node (node (lf 1384489) (lf 882795691481792524) (lf 1384489) (lf 1384489)) (lf 128107668971721) (lf 1657385142991847472) (lf 92369580261406))) (node (node (node (lf 92918464454791) (lf 113261912113206) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218744414351) (lf 103365099257892) (lf 96218744414351) (lf 96218744414351)) (lf 8117540287063797563540) (lf 3227961)) (node (node (lf 9731948680) (lf 116009482977316) (lf 9731948680) (lf 9731948680)) (node (lf 4362543159) (lf 936846584397054000) (lf 4362543159) (lf 4362543159)) (lf 778319) (lf 13087473688)) (node (node (lf 2080595983) (lf 1153011673687425032) (lf 2080595983) (lf 2080595983)) (node (lf 141300197744829) (lf 1062977068025610344) (lf 141300197744829) (lf 141300197744829)) (lf 16040960235) (lf 918839886764146752)) (node (node (lf 57727112224777) (lf 103366038798348) (lf 57727112224777) (lf 57727112224777)) (lf 1679437) (lf 1720444884563640414) (lf 105563719991326)))) (node (node (node (node (lf 1335431) (lf 8264925063722461151272) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 140750105985038) (lf 1400875) (lf 1400875)) (lf 100948774286038799349235726) (lf 141304291655872)) (node (node (lf 7379454317793767399556) (lf 7600977402648716738632) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11215908654132681343016) (lf 1153035864822644772) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1827015) (lf 3359055)) (node (node (lf 3691241495) (lf 116010825220144) (lf 3691241495) (lf 3691241495)) (node (lf 4228276267) (lf 1044949469739221040) (lf 4228276267) (lf 4228276267)) (lf 1876131) (lf 12885450816)) (node (node (lf 1400995) (lf 8560117987306438590472) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 8781713156148537688168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 130307833036972) (lf 7526983234382605828120))) (node (node (node (lf 10000343173) (lf 105564659515436) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1044916484390125588) (lf 26941055082509) (lf 26941055082509)) (lf 53331750412361) (lf 3162383)) (node (node (lf 1207006484530044932) (lf 14228766798) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 466981) (lf 855787294433984550) (lf 466981) (lf 466981)) (lf 1008925627771322520) (lf 3162467)) (node (node (lf 101715094462613) (lf 140752455090226) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341879) (lf 1044938479589195826) (lf 8523341879) (lf 8523341879)) (lf 1062977070777794724) (lf 900803498022076440)) (node (node (lf 100617059377319) (lf 140747017928716) (lf 100617059377319) (lf 100617059377319)) (lf 44535120437257) (lf 9372022478413690945710) (lf 954873082366459928))) (node (node (node (lf 11208351879) (lf 113261375242286) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349391) (lf 747687701318516772) (lf 26941189349391) (lf 26941189349391)) (lf 123709085524113) (lf 3309863)) (node (node (lf 96217938911371) (lf 116010422517772) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669479) (lf 8707691958588081111082) (lf 135802102669479) (lf 135802102669479)) (lf 2056347) (lf 3408255)) (node (node (lf 1269899) (lf 882780298318807048) (lf 1269899) (lf 1269899)) (node (lf 140200551768223) (lf 8707800052675719594040) (lf 140200551768223) (lf 140200551768223)) (lf 128108608430249) (lf 11275468840)) (node (node (lf 57727112241189) (lf 93461709930508) (lf 57727112241189) (lf 57727112241189)) (lf 7969930299079227113608) (lf 1126035163082014898) (lf 954858789117739038))) (node (node (node (lf 110512261111943) (lf 9371954895824997842998) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384971407) (lf 6789203550022498926628) (lf 131403384971407) (lf 131403384971407)) (lf 729171) (lf 3440955)) (node (node (lf 10134659219) (lf 1062965521542905892) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 855785088431358000) (lf 35737953558553) (lf 35737953558553)) (lf 1827023) (lf 11275624488)) (node (node (lf 999886538786652302) (lf 8560036922513145774088) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922748) (lf 140753461805166) (lf 140750441922748) (lf 140750441922748)) (lf 16846282987) (lf 1144019868133081152)) (node (node (lf 57728185999369) (lf 1062950674377408524) (lf 57728185999369) (lf 57728185999369)) (lf 59928551661581) (lf 141304358985975) (lf 109961766567966)))) (node (node (node (node (lf 1597579) (lf 954868685393625128) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 6567779561946705330196) (lf 783720904639398026) (lf 783720904639398026)) (lf 131405666967755) (lf 3252619)) (node (node (lf 2885804043) (lf 8265069196502723313736) (lf 2885804043) (lf 2885804043)) (node (lf 100067571941522) (lf 1153052357497307172) (lf 100067571941522) (lf 100067571941522)) (lf 2023575) (lf 3424599)) (node (node (lf 12282175639) (lf 12617244720) (lf 12282175639) (lf 12282175639)) (node (lf 172626681348122) (lf 1062977062656868400) (lf 172626681348122) (lf 172626681348122)) (lf 1892515) (lf 13691805772)) (node (node (lf 10773096719422698307588) (lf 1044938476770623496) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 8412670172895966150788) (lf 8523735087) (lf 7084306412609045069848))) (node (node (node (lf 13221666949) (lf 113261241024556) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 846774596413046804) (lf 103915460059301) (lf 103915460059301)) (lf 5436448841) (lf 3359007)) (node (node (lf 9961593097067773902854) (lf 15034122336) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93694038668630720082395158) (lf 1153049059096592422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 12765570287955020955674) (lf 3482023)) (node (node (lf 119309428007049) (lf 17181409363) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216672815) (lf 1153025970157371442) (lf 69823216672815) (lf 69823216672815)) (lf 16040927463) (lf 10201727000)) (node (node (lf 127005875314855) (lf 828743699054886924) (lf 127005875314855) (lf 127005875314855)) (lf 99135164195684672269221896) (lf 7449944145) (lf 112160387203096))) (node (node (node (lf 7305658333200028598407) (lf 9371954891426951331886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 765702099828031524) (lf 61026184060967) (lf 61026184060967)) (lf 1008921229322158224) (lf 3309867)) (node (node (lf 113810124955783) (lf 17181597708) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642742935) (lf 1153025969620500522) (lf 105015642742935) (lf 105015642742935)) (lf 761933) (lf 89620802043934)) (node (node (lf 14832607381) (lf 7674512142180183867400) (lf 14832607381) (lf 14832607381)) (node (lf 1144019871287591070) (lf 8781713129760258621496) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1049465172316979368) (lf 11543904300)) (node (node (lf 31338833174537) (lf 1062942977795899404) (lf 31338833174537) (lf 31338833174537)) (lf 8560262142083443753096) (lf 17114783975) (lf 7379517371482252951582))) (node (node (node (lf 92919001325701) (lf 8265042170506912530496) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458745999) (lf 846777896021721124) (lf 131404458745999) (lf 131404458745999)) (lf 974931) (lf 3408193)) (node (node (lf 7748434236364146507923) (lf 950352991003951142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 140749836845104) (lf 35737953443865) (lf 35737953443865)) (lf 12986944728738600517712) (lf 918828892922937388)) (node (node (lf 8191210140077751713934) (lf 828737101985349640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 8781713133058793504830) (lf 1614019) (lf 1614019)) (lf 15772246187) (lf 13422952520)) (node (node (lf 101716168335497) (lf 140750239547404) (lf 101716168335497) (lf 101716168335497)) (lf 130305886871749) (lf 141304358953151) (lf 112160789856286))))) (node (node (node (node (node (lf 1106053) (lf 9371873817837565493278) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 140753461166092) (lf 128104447385737) (lf 128104447385737)) (lf 1062963875027697860) (lf 9445881521099197104318)) (node (node (lf 110512261177481) (lf 954876383585747008) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176664227982) (lf 855787294299766820) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1827033) (lf 3195205)) (node (node (lf 14295441557) (lf 950363986388828202) (lf 14295441557) (lf 14295441557)) (node (lf 106115288604825) (lf 129754989428784) (lf 106115288604825) (lf 106115288604825)) (lf 1153045214564909264) (lf 900819991971561526)) (node (node (lf 158336117096472) (lf 6789203534629336137736) (lf 158336117096472) (lf 158336117096472)) (node (lf 1459205866317692932) (lf 1153052359644790852) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 7315497005) (lf 13825605710))) (node (node (node (lf 872488965) (lf 954875282463490088) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 1153012774004375572) (lf 1417261) (lf 1417261)) (lf 8781650092566125297806) (lf 3260681)) (node (node (lf 13624500363) (lf 8265069198701746569292) (lf 13624500363) (lf 13624500363)) (node (lf 3825623077) (lf 140748628820006) (lf 3825623077) (lf 3825623077)) (lf 5973286937) (lf 3318163)) (node (node (lf 12282159239) (lf 129756532932656) (lf 12282159239) (lf 12282159239)) (node (lf 4362592303) (lf 140753461166128) (lf 4362592303) (lf 4362592303)) (lf 8929278100447367282850) (lf 15033983072)) (node (node (lf 1026913085091496068) (lf 7674728314962298044424) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 15503794375) (lf 131407143362735) (lf 100065759117336))) (node (node (node (lf 2617319431) (lf 8264961095818015064110) (lf 2617319431) (lf 2617319431)) (node (lf 129753983303844) (lf 1153022669609173012) (lf 129753983303844) (lf 129753983303844)) (lf 114912858316945) (lf 3195173)) (node (node (lf 113809185431691) (lf 950373879711924232) (lf 113809185431691) (lf 113809185431691)) (node (lf 101717107957927) (lf 1062942977795948586) (lf 101717107957927) (lf 101717107957927)) (lf 1810587) (lf 3219847)) (node (node (lf 972878684850667656) (lf 140752455237700) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140200686117047) (lf 855787295641944120) (lf 140200686117047) (lf 140200686117047)) (lf 16040911047) (lf 927828394321231902)) (node (node (lf 8486285992611741450374) (lf 801730896981164044) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 114912455598217) (lf 7315529777) (lf 139648178307096))) (node (node (node (lf 9740205152083657170950) (lf 954873084379725878) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 61026049810471) (lf 1153014974101405732) (lf 61026049810471) (lf 61026049810471)) (lf 1728659) (lf 3359031)) (node (node (lf 7600842263877932630150) (lf 950367283447365652) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 828760191729549360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810645) (lf 1008895936929988632)) (node (node (lf 120958896783508) (lf 7231862342004387381256) (lf 120958896783508) (lf 120958896783508)) (node (lf 4362543153) (lf 140750240579646) (lf 4362543153) (lf 4362543153)) (lf 7449976939) (lf 1008906381753581622)) (node (node (lf 57727649128485) (lf 129749620228108) (lf 57727649128485) (lf 57727649128485)) (lf 15772278987) (lf 139654823035114) (lf 7600923336363444011038)))) (node (node (node (node (lf 1597573) (lf 9371954882630858309662) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 846774596010393614) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1695823) (lf 17249059040)) (node (node (lf 7379454313395251101828) (lf 14228652096) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703017) (lf 1153025969217847332) (lf 3288703017) (lf 3288703017)) (lf 1728711) (lf 3408201)) (node (node (lf 1237015) (lf 1062965521945559082) (lf 1237015) (lf 1237015)) (node (lf 101717040758936) (lf 1071961172301299760) (lf 101717040758936) (lf 101717040758936)) (lf 1925349) (lf 1008913531800387648)) (node (node (lf 417827) (lf 1153019370268934152) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 8781713142954398154832) (lf 117111478853765) (lf 117111478853765)) (lf 130307833233612) (lf 1144037460319125600))) (node (node (node (lf 4630618117) (lf 123156577386536) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1153014973027663892) (lf 24741897609229) (lf 24741897609229)) (lf 44535523156041) (lf 3244301)) (node (node (lf 9887797121270128132100) (lf 9371954907919625748556) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 417829) (lf 7010591501604692099110) (lf 417829) (lf 417829)) (lf 15101272265) (lf 3473761)) (node (node (lf 3825410057) (lf 950367285460631602) (lf 3825410057) (lf 3825410057)) (node (lf 35738356211743) (lf 1153022671622438962) (lf 35738356211743) (lf 35738356211743)) (lf 15906676933) (lf 756688309945958424)) (node (node (lf 88859811120685952419553314) (lf 8781587002582412951560) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 8486430125394151096454) (lf 1076488969238724782) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 8265060175009817395246) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 1153049057888632852) (lf 1433647) (lf 1433647)) (lf 123709085556937) (lf 3162407)) (node (node (lf 96217938927759) (lf 122606552645644) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015777091735) (lf 7010564482205951082538) (lf 105015777091735) (lf 105015777091735)) (lf 1728667) (lf 3506557)) (node (node (lf 221195) (lf 140753059340392) (lf 221195) (lf 221195)) (node (lf 105015642808479) (lf 1153025970560024632) (lf 105015642808479) (lf 105015642808479)) (lf 9076870068535266164902) (lf 819747500822282280)) (node (node (lf 26940786663461) (lf 1062939679260966924) (lf 26940786663461) (lf 26940786663461)) (lf 119311039013001) (lf 16846348531) (lf 94568603549726))) (node (node (node (lf 110510650499207) (lf 1008922876978135094) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384971431) (lf 1044925280483147812) (lf 131403384971431) (lf 131403384971431)) (lf 990910679573217428) (lf 3277113)) (node (node (lf 114358941237384) (lf 122606552743972) (lf 114358941237384) (lf 114358941237384)) (node (lf 3825655849) (lf 1062947375842476080) (lf 3825655849) (lf 3825655849)) (lf 1040479) (lf 1008895937332641822)) (node (node (lf 4228112411) (lf 747672308155727880) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744825) (lf 140753059151976) (lf 141300197744825) (lf 141300197744825)) (lf 16846266603) (lf 927847086018904128)) (node (node (lf 31339370061833) (lf 1062947375842476044) (lf 31339370061833) (lf 31339370061833)) (lf 42336231399437) (lf 1720444884563509310) (lf 9371810767442782191646)))) (node (node (node (node (lf 1597575) (lf 95668786282536) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 8781713106670514438158) (lf 3154485291) (lf 3154485291)) (lf 100949364644900102929465358) (lf 17248813248)) (node (node (lf 1138699) (lf 8265060189303468556360) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 8707908128071660404772) (lf 1466419) (lf 1466419)) (lf 1826967) (lf 3408207)) (node (node (lf 10268893331) (lf 122607894986800) (lf 10268893331) (lf 10268893331)) (node (lf 172627486720042) (lf 1062963868517138480) (lf 172627486720042) (lf 172627486720042)) (lf 1925351) (lf 13087801408)) (node (node (lf 1466531) (lf 1153022668803866632) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 1153051262549065832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130307430383788) (lf 7600770210677578252312))) (node (node (node (lf 11074084997) (lf 7527172396562072010796) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 1062930883168043028) (lf 59926672416805) (lf 59926672416805)) (lf 5436465225) (lf 3293455)) (node (node (lf 1171471) (lf 123159127523406) (lf 1171471) (lf 1171471)) (node (lf 466965) (lf 140750106181670) (lf 466965) (lf 466965)) (lf 761883) (lf 3195235)) (node (node (lf 101715094446217) (lf 1062965522885083192) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 1071960077353467954) (lf 4228243487) (lf 4228243487)) (lf 1892455) (lf 918817896531591192)) (node (node (lf 96218610196615) (lf 738671705165299724) (lf 96218610196615) (lf 96218610196615)) (lf 57729259970569) (lf 7449976937) (lf 109961363914776))) (node (node (node (lf 13355835527) (lf 1008922876441264174) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060971) (lf 6789149506826970382372) (lf 61026184060971) (lf 61026184060971)) (lf 1008921229322191048) (lf 3162411)) (node (node (lf 113810124955787) (lf 116010825220108) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015642841255) (lf 1153022671085568042) (lf 105015642841255) (lf 105015642841255)) (lf 9224371956932425629850) (lf 3441023)) (node (node (lf 10671579283) (lf 936823494652559368) (lf 10671579283) (lf 10671579283)) (node (lf 864796144030826654) (lf 1153035866164822072) (lf 864796144030826654) (lf 864796144030826654)) (lf 128108474212521) (lf 1144006673993547816)) (node (node (lf 31339370061863) (lf 801734195516096524) (lf 31339370061863) (lf 31339370061863)) (lf 8560226109437932765320) (lf 8523800631) (lf 95668115193886))) (node (node (node (lf 84122371432581) (lf 139650191573046) (lf 84122371432581) (lf 84122371432581)) (node (lf 105015105872015) (lf 846774597486788644) (lf 105015105872015) (lf 105015105872015)) (lf 729159) (lf 3506491)) (node (node (lf 10403094675) (lf 1062972118612672548) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 936849882931986480) (lf 4362543145) (lf 4362543145)) (lf 2089183) (lf 13087604776)) (node (node (lf 999903581552459926) (lf 1153012773199069192) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 8707800055974254477374) (lf 140750441922744) (lf 140750441922744)) (lf 16040943819) (lf 918844284810657864)) (node (node (lf 101716168335525) (lf 140749836845068) (lf 101716168335525) (lf 101716168335525)) (lf 100344827939109294114947140) (lf 141304358985967) (lf 9371846796239801221150)))) (node (node (node (node (lf 1335443) (lf 8265006128515753967656) (lf 1335443) (lf 1335443)) (node (lf 1053937981860438178) (lf 6789140490831622602772) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 131405666967751) (lf 3514795)) (node (node (lf 10403045515) (lf 113263120072776) (lf 10403045515) (lf 10403045515)) (node (lf 133053122240674) (lf 6567806593440074252326) (lf 133053122240674) (lf 133053122240674)) (lf 9076798002143725928598) (lf 3490135)) (node (node (lf 10671546515) (lf 116011630624816) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 1071984262045827120) (lf 12953559213) (lf 12953559213)) (lf 1990891) (lf 13826023502)) (node (node (lf 95119098552453) (lf 1062952875280138248) (lf 95119098552453) (lf 95119098552453)) (lf 5302198343) (lf 7449731119) (lf 92369177608216))) (node (node (node (lf 13221798021) (lf 14228488236) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 7010564470111323176980) (lf 130303739125925) (lf 130303739125925)) (lf 6510223437) (lf 3408159)) (node (node (lf 9961593105863866925062) (lf 1144037464882528352) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93696104730989123407855654) (lf 1153051258119880742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1827037) (lf 3506545)) (node (node (lf 828746454143238280) (lf 17181597884) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823216672799) (lf 1153035865762168882) (lf 69823216672799) (lf 69823216672799)) (lf 16577798375) (lf 756691608480841758)) (node (node (lf 100617059360903) (lf 1062930883167813644) (lf 100617059360903) (lf 100617059360903)) (lf 99135754527527676485877768) (lf 7449944113) (lf 113259898847256))) (node (node (node (lf 1122313) (lf 139649654702126) (lf 1122313) (lf 1122313)) (node (lf 34637904994319) (lf 6567806592340562624548) (lf 34637904994319) (lf 34637904994319)) (lf 1008921229187940496) (lf 3178801)) (node (node (lf 113811198697607) (lf 17181696012) (lf 113811198697607) (lf 113811198697607)) (node (lf 7010591510958326464662) (lf 1153029268155433002) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305045) (lf 94568939913260)) (node (node (lf 12617728148) (lf 1153002877594271752) (lf 12617728148) (lf 12617728148)) (node (lf 1144019320927797406) (lf 1153051259327840312) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1049465172316979368) (lf 1008901983707070510)) (node (node (lf 57728185999399) (lf 140748897206284) (lf 57728185999399) (lf 57728185999399)) (lf 1663051) (lf 17114783927) (lf 8264961087021922041886))) (node (node (node (lf 110511187370117) (lf 109964048269376) (lf 110511187370117) (lf 110511187370117)) (node (lf 855780147877691534) (lf 7010591500505180471332) (lf 855780147877691534) (lf 855780147877691534)) (lf 974919) (lf 3440961)) (node (node (lf 1220629) (lf 140752454991910) (lf 1220629) (lf 1220629)) (node (lf 11511056563710617518104) (lf 104466221613104) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 141302345441489) (lf 11544059948)) (node (node (lf 4362330137) (lf 103363220209672) (lf 4362330137) (lf 4362330137)) (node (lf 1630403) (lf 1153051259730493502) (lf 1630403) (lf 1630403)) (lf 1941613) (lf 927853683088670796)) (node (node (lf 128105521160359) (lf 140750642249740) (lf 128105521160359) (lf 128105521160359)) (lf 130306155323589) (lf 141304358887615) (lf 9371864810638310735902))))))
set_option maxRecDepth 524288 in
private def p20310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fda625c2c10cd30c6433486738d9a19ca333c6d30ccd168e2d185dd8bb217742934c4989ee30dc1a6849d0c092fd62308bf4988f1b6434cc6bd0d31309e2778341184d31160a88c229887150c2ae4c41806a01ac5dd8164987f13bc2eb83350bdd2f7627c834517ba012c0bd4bdd89f20d146118bdd02ae008a4cdc461133530f627084530a0130ee160866b8d8619aa61cc4f7069a181426a8176986f13dc1a68ba2986b17942f185268bab11942f185d488df1184237446b871611aa619c4e9088e0f8c2024c318a521642617c46108d51ac635986b0812b0ea424f40938126001c04a4c2d8a7a30ae294855c9853168c2d28526984f16742f84c2585e20b02611c4f9068a04940bb4c2182a205925e4c1231791307e0ac80c302e930762b9822098371b4c3684c1989de175c19f85ee982f041408080228d971b343654c1585320c62609c6cb0d9a1b52607c11902851a6e34d86ca97d304742ef82e28b2f13cc2cb4bdd82b205da0cec0330339193e25584e708d91886272838b08d91536032864f0d8a18822a5c54d0a96127a37ec1930a9a1bf202dc19306160b5424f854d00b52f3628f852317b92736294855a935f029426b4957832e255a4b4c51f0b21063e0c782b512d126b62ff86109357014c24f49a781f20a760cb829c84cb027413282189337137c237405b80b6071a4c9c10d131b139c0b249818a52163a4bcc4c302c925ce1d4802292bb026c059438786f60e1a1cec52903fe0e72152c1970a2e147c0e580130549255e00880190396146415248c9813202aa463c4ab093d1bf602d81c88c5b1b1c316465b8cb618745f146b78a62164232cc3610619194e2bd84d687130dec1c4461b83222732201c40307fa135a0d3c1910a5a069a30cc5310acf06440d3439d8a86156a0d7c37d073906a602d849e834701540e341a18322068a0c7c1a90322159c0d3803b12ba255c012800b035e089c5f789a7031e0ac44c6899b053a08f412188c912f226b40d0809b07ea186410c45678a62159a0d7c1a90322068c29889ae8353064430d81a913260aac4c682b70ca506a60d4898d0cb2266a0d4c205135607dc4b985390c3607340c7819105320ac44ae803b035214c429989ad134e0dec37e8979179a15a40d7850b0ca21b1c35b46fd973a00ec0c8822318261bf232cc61b17ce186c18083208c37260430d8993040a26ac5f4899a8c37186c4d682431335186e607898d182a25e4113818f032215a44cd895701360adc4ae80f9053a232410c86590c3619444634c0f982a25e4113818f0532266c1218957135a026c2b48c0f0556264a607c979039a07dc1028973179a26ac29c81af18120862605c6c50c9d063e0c68979182a063c4c6818d181625e2329c95d007603e432981a88acf26b42b3898097df064401f8533034d2f961bd802f07ea0e224d7c9ad130206440d185678a5a303a0d0c9ad032215942b38569135e25e460a8bef0342269c004822112ae101c13a83f517c9305611e899a8ca71444151461d8c3a194a37ec191035214cc4d38531135a26044ab840707ea1bf2609c2271302064400481a912ae14c411c89ac97d3090c5f449a38b1e256e2b7857109ad23264bc8981179a094c16b89a2918f03e40c882a30ba6149414e803b039a260446381fb181d231e15d88c7119225cc0d680430092008c4ad80a38146027c608c15d09ad303e2e289aa981b193c362865e98170644605850f0a220a8c00c8222981706440d4800900160a8c28f822298131944603c6c70cb130160c880090351300e0c881a89803195c3154be783222f9a5ffc37d007e14cc1cc4bfd86fa00fc299839a97f7064429681a28caf1b1432b440d891a0b9a203c40d0986101a5fccbbb02cd18c6353863097ef12ac5fac4e708dd186630c865697db18bc344c6c10d11186630c8bec97e7026c11980b297e306440d04bef832200fc29981a48c931b043244beb8afa029c11146fd8dfa2fac0d44bed8c5602ca5f5c53117d317144d64be7853a0a7c005851103512f9607787588b2f137c25485008b2b1654287859697c706340248265036118f6369863c97c314ac2ac4bdb97c210f45ed4be197b610cc3bc4bdf832e2f760a982a297b71dfc21b877697b3011c29c81b097af065c5dd802301f205825eac87f05f21eda5e9c211041614b42ac4bd182aa029c26b4bcf814215cc11245638ac61fd25e6c973130209444bc4bcb89e612bc22a8500979303245e245638aa61f322b0c5630a1a15824b5c1db039e25aa5e3c4f3088a0f8c2124bc582a205d25e1c4f517652f0613789218af216ba48fc921123e127a5dfcbbf0b92171c5ac4bbf95f2170c57d4bbd8aea16aa1eec15900450f5e1ee848907ad15de0c88533035115d62bb857509ad051625981449777054c0aa8022977312cc0a34bb782b202a234dc6cd0d55187e30f869a976b13d41d283e3088610925d9c3a508512ec62e982a2975f25bc4be81df130516ce2bc82248b6316cc28b85b08293177c1ae413f8292123409f4bad814a088a5d5c08907b12ea63b9878d174f060c3a54b9f973e1fb444881810f5d2e7e5cf880d174b05fc3e24ba382a205da5d0cba105f20bc44314ba18f5e0bb43d34b9f830a060c3cd4b9d8a46143c4e6c03b0351259e0c4819c92ab259c016802912a9259e4e6802712cd) (ReplayFast.packedGroup 6 0x5440b1837119d91b3e18f824c897b12f436740e381d211340714bdb989213146104b3f8bca182a4f6cb3f055e2a5233bc27504391626324862e85830c044388299058113c62c485e8858333c418382eb13da15043e1880b029a0ccc0c08319117a19d433b860d0cd60b0423e84e3101613c4282878b08a6113467c88ab116a0f8425e49ed99e20c1c1a68151186e05e424e811f021a00ec4f6831f048a09340b28bcf098a09d430549ed907e0c1c6788c37023e043401d803d006a003c006834d1a1a0c044d389ed043a344442c49ed97b627b4574823514ed2f6e0a8834d02f2033c0708c37093a12341b8815d18b6312430484d10b4a09ec61a820f0a52155c2058bdb08ba2cfa688c331042e2b3a678c307060233c2687cd0f1a2634445624d13845208d44ed4d11845e2792687ca6d14c608ac4e5412981ea04a2637c00718dd343600480190219342e01e81ae9a0b34144394541822a044c3cd43c1879a0f0424f453f8a8214fc24f4d098b560a0a683c7c3094a22f2682c7e11a0706043d34d018f9e06043d04cff96720abc5464cfd89f213dc1af4cfb81f2043267cc4dd115533de3e188bd0302202a67ac73d0e9606043c64cf389d20592678c2eb187533be1b88c5a99db316c1b5848d02ed30ee3e18871118230fc19a81130532175c61d86d6980f301c330464f89aa13140b0438f871e042c3274ceb8a86072a674c00901190fbe1f7868a99cf028401146b78ae61ada20cc6410831339624e817c992f0ce464b4ce3836a0832670c5550aae149a66fc56d0a4d337613d85ae99b72fb41bd4cd983ca2bf2326c6790c99335e2588cd099ab14bc1cc40d782b2035c0ba4cd3875e127a668c4e318b5333e02b83ae999b0f942054ccb874a108a664c11d028d01c60388cc782360502662c2751241330e1cf86c6998303340114cbf873614bc2044cbd82fa32ee06a80db00451afe27486be9973020c09f4cb78232307c5e48c16996b020c0a34cb387c610aa658c533035d32be08c8bc4995b13040b14cab893a051a357c6990d5d32a608d8c78994f0e9422d4ca598361a542cd85ed08fe1062626c1191899328e027820c89331264215435386a605da2f9c6990db217ca650c11305e204c234fc4ef0226175c34f86db0bd9311e2098c470bd9327e2718164993b12740bb4c9b89a2102a64cc04b0119190634c8640812b014c04a4c978b3a17c264ac0350119324e1f28404992300e41cb4c8f89c62f2a351c1270d4531462748c50991b106462385f08d7f05440b045cb8826172c30f86be9917138c6284c89823e008a643c3e3084532162718500990705445eec4e702c103f608f80fc97b315d42d7496b8b0617a2369c5df0c091b360da82e68aef00fc2bb46c787c2104a362c03d07311b0e0da82de8d830fec26b46b98b36104a35ac64b0c6202d2359c035007211b2353c1270d4b014424f46a38242008a350c12517b909960c58264870b07644b5421983c22f620d6c18b035906c60c581b0831b063410c437b86f60e1220ac4ed082913f627584fc82e713c40b945f189de17c22f6c4ef0bd9106e276841a883313b420c441389da104a20bc4ed082d12f635984bc8d3f1acc34f46258d821892336c6c10cd91a1e36386868c8f1b1c32344838d86120a34ec6cd0d391a2e36986a08ce31b4c33846798cf21a2a31bc6a70c6d18a635386288cdf1ae4337450b8d8a142a31ac6c50c69142e35a850a897b1a9425e46a18d4212f234ec6a30979120e34e84828d3f1a7c24141b3831606ca640c21f0a3e087463fc019054511ae25584e508d531f60a88c7b823205da2f9c4ef0be530f62798c3c8da312cc368464f88c2193a62ec0310711068e0c981a2979313e45e44bc589f22f125e7c195179d2f062a48bc09763065c5d845b3832a16ca1cac37d07290e6e1be839a975b06545d640fd88ce03f20d2c191034907260c981c88397064c0e5421d832a0872282c4f30a0914062798500838f064c0e341c5832607120e1c193038511ce230847288db1184236447188c211c21f5c38107d50e5e1be839687330df41cc442589ea1092283c4f30a0d0ebe1bf83ae844b0654112421f832a087a111c195044508860ca8220884f13d4213442389ea108a214c4f5085110ae27a842a8c1713dc305460389ee180a303c4f70c0d0a8e0cb82a28543065c150429f832e0a7a0bdc4f902f505d627c817482ef13e40bb460589ee1812304c4f70c1117662578c5c8bab17642ea4beb832a2faa63cc023182e045c0a04c7789c6140e27984af0a0531d601c840498e70544092834f02fb13e40be4ba389f22e8a638c4e902c131be009810c98db0f8c2044c6b983e008a0bcc4f902f1319e27b8c6698d314642ad4c67824a0d4c5d14c6589ce042c0b04c63893a050a60fc4f9183d31762798c5c98c314b42ae4c5f818603240114c5d89c2113c28046918d861a42368c119010a05022f7c6d309de1b442f74bb389f203845d94c5b89e6140a62cc39f077d315e09f8141023a0c2a60ec4f30962140a34ac6d30d291af60ca8c1c88d71184235462188c2188235dc6bd0d7507d655281f5175d19f6365867c85c30f8c26b42df85be12741704c55820e0474256814298a702145dc4c5197760582627c07700d6008a626c4f902a205d45e480c301d6305c0a04bf788c2)) (q (ReplayFast.packedGroup 6 0x32a62468ca89bcb0eb422b4de3840a0f140204de1855e27c2631c48b18c5377e2678bbb093e14741d74ddd82aa0fa405449b7937e26dc11b89b885cb124423282a305c936e65a58b4786ce2c221b1cb4706c60d9c57f4b47968e0d945794da7810a36e46d347e386521f8a6edc3db07aa14ac0d74dd9896605040a18089061534560a98197054214945dd4069887e10cc3c240679a2a1b52000c067000201a26ebc11d01060c140a346cd86a2177c08e83050d99375608d80730281374e03b806b191537460838bf4889312bc22485009b9f12242804dcd824a0d3c5d14dcb889a1404244848d084a134c0ba4d818a3a064c0ca85230b560a023f1c32506561f8a6b9c72d03061cea5dfc0cb00da03b254fcbbf153d25ae26e896a9adf35bc6b94d658456359244bc439112d32762718c9c9adf093c6c042dd80b20b72649c04d1add0d4e2748c92833b04941a94189831206726e4c59b0be1231e23088c69b8f04640a38c1f189d37161be8d389a3f054468f4dc382a2358a6e0c31f049136fe07880ed010e115a6dec31f06f136ee0b284e30c1d36e628d85130ab536de041855c9b6b0df43918db389ce258a6d8c37d1b5a1c8a211c3810a420dfc28d844d084610926d7c37d1b5b12a426f8c2e98b7138462d4dab8bce135a6d4c37d0702102a5c5cb89162a16ec5c5442381a616b42114da188a210124b0c5ad08550e164b08da1070a29640f289749b4f0df41bf84b307b1369627b846306fe367e2ef8d9e92c712b44b14da382a2135a4fac9e313ea08b44ec4da192c2260c53781d31549367e08e849e9b3b35742c7856f0c0519de05086768f5706043d54d97800e0024074479d843a087c0048d96843306043ce418b831608626cdc497090e05026ccc195044614840114d978a1e069248bc917047224e26cac2cd0a860712489c92b11be08ac4894d938a5a081c01b81a49b0f08046c34d918c52192a2c9c5170b25363e27b84f30c2920de1fa88369b1b09fc2a485aa9b170d0c1b94d8986661fba6c3c5431b0b013c0e44d838ad206326c0cd7f067213dc27c83370fdd35fe19384f709f20ca419587d89afb013c0e34d7b8a86071a6bcc04500c535de27b84f906b535d631880aa9ae713dc27c87d30676213229dc0470a7535c62b5818c8a7714ec0d845278b16149a3a9c0a10b65039602580e48e5f1cfc3a981810e5d027604e8255180f301c14a44818a92068a15fc05501d10af615f8481057935be09981289adb028413682209ad700bc1bd8bed015935a6014896699bb15b42a4842119b9359e0168966980f301c0c64d65813609440c64d638692347a6b0c4b118790b7624e86030c0a152413c82dd0395357e15982a914d1225621f8894912f10cc21b8896912b10e422088949abb15b42c74d5b884610ac6acc0eb08bd0f2e1e5852b00720e6a21ac4a3086a13f26abc0f7013e008a5aac4a309b613f2357c125068a05ea23bc4390b3611dc2f6847908fe13f4357841288ef1b6436d86990d62104c23b84fc8be7166c35c85d70be504262568077021205025a9c10717b92b3e4f28a6d04762c1a555c0390a560f2c1cc4a9f96aa2bdc2e28b5292df15cc298823f0b25258e083846c84c706540c9819704c62b3c54f8259158125864b181e703b607cc4b0496392c607b40ea896e92c72aac4b14d55806a0242531cd5514c6276c11889ca94c708cc5314d5593f22a2c1178ad89aa7154c45046fb85321bea531c23b14c53546096830e9a9f08ac4f5426f84de35226a6caf105562bf254dca7313a208e454d4d4b975a135a6a4c579043d2aae0f08a5495430a643f04a3b853221ca131ca3b04a6098c5504a3b95d609445554a1d94760ad415b8a1c947728ec15c8a749a8f351c4e3822913c1351e117822b14d1297e4eb8ac1046a297a6a2c5310341350e2c489669a83137c2548c5a8e6f10fc39b44d989b213f269fc34d18bd34f60c98191041d34ee01d84729a73139c6174d37885a03ca310c4ab0c4105a6273810b02d134d62738c2098bf34ac62f4d338a52083a4c6cbbb1319317e62f83dd9a5605ec0bc812307b934c62ee86089a5f031406580229a5b05540a98c3b80f201b4011415f82be131c0b44a3f88a203ca303cc350b4718142d186069317144414f454181a203c20b1c4e902c50b06246849b07b104b61808307058221c43e187210e460bac2a0815105321e2c5e48c3b069a34ac0bc829d019e030c42c8023066201e451f812d13151506183854119ed34ae0ab811f02ed34a6326837a81fb055c07e4d2782a2058a692c235047628da691c42108b5105e1f084169a4313443034c898246322235cc43d07c20e7c35c4d1f819e05e268cc4e11a31327622685049873183464e8c5b0916123461c4d1d849a2f3c1224c9d898e13141a68c9d069a1812283c4af08aa141a68dc3e10d39346622985049a2f03840bc4d1382a60fac26b4cf182a60a72624c29906662cc22a0c78b05d60c1c16084e3189233c468b88c10602344c62d848b0a062284282842d10160ccc14c854108a6113445588b5073e34641b5831f0c0a16542f18583053e2cea68cc14d02c60dd426a834b0c0621642cc80b90831345e4058333029a0a642a085d71895345633983189a27183461d4419883205ca688c15302c533c6180887099db138c0b04c4989c6) (q (ReplayFast.packedGroup 6 0x5040828da71dc6190c0428a3f0966342c7328e9307b20ea418f8c7901da3b860508eb69ccb3b8c6e0c085096605043678dc1020203b477080a112e5342e685852d0a521b3a3fcc439087e1fe2685c085147e159c6858dab0d9d2cfe59f860e9a17021451f84b30282190c6858ee3063e04040768eb70ab602847324ee38322065418f82448c87190c0c881930a3a14540428e99060e156c1c286f49b2336440c44ee197de159c29683d89dbf02841124edd8d2e3b6e365896a9db3053420b401b803a006c008898c9daf18641248bf08a27064428985669dab00dc0d34ed381420872768c14d022a0ccc0b94bb789ce118427c8151179230846e18c711bda0c7c06183e5176e3b1426b4ecf808a1a1e01380648ca3062c1bd86870ca12a2e545824d1c7a0912545c03b0c32159c124850f014209c411249cb9516272a700c21f1c02088a756c13f028e0414249849702363ab2766c10502bd349e3068d4098ab0c0c62a4c0f98fa349c1b58c0e9d9708f475c82a3003237a2764c1e71acd38d6024825b0361024602781f901212a065358a8103b6295a50fc2b1143d2b3e0a8817895172a2c71a8ace951708ec11b89e493972a2c4e58ace8a97152c6694ec786c22e82161c5d705853b162bd821e9d8704645dc4ec18bbe182a2f6c47f0bd93afe2ef82250af6180a6e5c0d11b96130c2638ebd884a3aee24d817483870b340e14eb98016002411e82230a3e0a8a739c3b706f538b611f8e06838709dc0fb81c29c370a7414f80130a32072a2bec57d0441381606f8e049aff30d47394d519aa20c321fec3fd1c3535be6bf8d6e92af15f471642a585ae09ac4ab82a5044926360b4898c893312643044e4386fe390a75bc2490c3209124e5c23913950086010800f02193ad6296861a9c0b0f8c7024e9d88823a72759c1b517a53ac624682e89d5f136c2f44ead9776135a3b5c4410ed53aae06984471d530f8c2134ea78d3617a2170c4f505c10e461c8846c9bff03646ff4ea589d21634126853308153a8e1f1844319953a8669780ec9d2b3a5436a4e9f818a305a74ec43910f13a6e26981609d33041c09f4cab891632aa74bc1b504153a56339831a9d2714bc0d74e8f991e3a3a038c4ad00e211b41c880229d2310b40784e8f88a633cc2698cbe80bb06ec02e4c0d981a06b2746c03b17e103a607680f3089603a2745c0ed01e602dc21684149d13076429d4e6b824e39aa743c05503913a1621988889d0714bc6174e79886e0e7c05c8e78909b0cdc4264e8183021ea273fc5170b21220621f8439110139f62b98bac98eb13a42698c75177539ee26981649cf30cdc2cf84189cef15fc4fa823304722b0a73ac38b080926ae02b89aa997f32fc2024ceb8106051c109820b023633aa72cc4530b2d144e28980229ca7177c1a88e5287ef39641fb4cc3885e330a739cc291cb539c60da85df06a20b9a663cb53095a041c6d9815502a60e440118c4f198d373e1c584ab12e601bc1ea4c87810a28fa222c4e1088a373c6434e6f888a1402736c4550b2d38561c78e151bd939ae2ef81be9cd3107c24f468389ba17a230fc61f0d05399e10780ed048e09b40e54dd58a5e0e52321c4b3020e0e3c6ea8db306fa190a1d2c3a50896376a732c97307b1190e5dd8b528003000431286429cc72cf452582ad151d398605581b11cbf18743174e5d836a083a1f5c57d07d525ce1bf89729cb7177c1a8860a9cb30e0c6d64e57889a165a72ac5290ab115360c580470a990eb61d680229ca7185c3024641836a09fa1d6c6a3037601b406683ad00b9105e21980b902e6190420b468b8b6638b40aa84d688f70f8434a868b08f61b1a728cbdf02c138563518e2a9c27152c0e44dab8a1a3852684ca971c262d62292c1931a1114862928521070236aa727c38107d2305a29fc53f0ab1258628d837f0a420e044b04a7f833629fa726c0d308ad083628a851d032606442ac820c9c970b9c16f85db0545392609683789c8f0f1c1e28213196300fc6584397872e00f40af4e458076159a721c3ad004539061e885609c7f021c1084e3d84e22f3a71dc03b1c0d38e628785110bcd38de07c82a29c6b08d44fc4e3397fe36b2718c1c3038a01642a5499b8952266a717c3c70d660e62716c0a7044938ae1d488c69c532fac26b4e278ae6088a712c06d0376082a711c191032a0912710c31f0b29387e1bc8373068e183a0dfc1bf05d138762948e151399386e29785710b1d38662b9858e9c2f14a42ac8e158a2e163a171c48b091a0b8a709c1e316392d7657d8b590b7e2d72708c5df0c11383e57e8b610b7e2d6a706c48709ad382e288851f0b1d38262b9821e9c0f14c46014cc181a62f0a063c0c719812fde06980f08d03139c5fb86809c0b0eb42154e0389ce135a700c0a1050d37fe06f80229947328c1094dfd863e057a206c48b0819328e651808c8da332dc3684dfb81a22f126fcc34d01a205e2653c3d9194e0f5a6fbc52f1a1537d6027808e9be7109c21583a508bd2cfe6ae8b3f0b1d1aee083815e8d032ffc23945cd851a0c9c2cf83690b9a1aec34044178b3e105a6f8c2930522204a6f7c2a305d137b6081810b0045342628e81950a4634226f5c15502c937a6111850f1805379e1bf8463093d344e00c84671a2534f628a851d0ab234f22c9c9cd0a52164a6e8c4ad1ba1) (ReplayFast.packedGroup 6 0x116c235845c833f02cc600818c80e704640ba400f801e335c30680719ba2223a007c291001e14540c881950a4601c46b0858f048e1bfa038c6e3001f01cc007828d00e231f41aa876080e301cc00784e3118a0a343a586e50ec21b341948769029a0a6418c86710d9225ac3c188d302c2054c3c5815500e1003e66b860d00e60a4451a800f0e0237c40418bbf01da031460b832102bd003e2588cd70c1a01cc51a84f7001e1b342ef8da506a2067c0768c5701963a7a0cfc11d1442113464784b100ee03ac0358dd3143a040409b8c171c96086c2a584cb0151003e03982930962335c3068a21146a13dc007808300ee03ac03586f7143a322c0998c17043602a42658e13050617fc13f400f896203b406580c5001e315c37b8c16801f12c46e8800f0e4631e2007cc8f1ac2003c082819f123e0e546ea8922946b374450fc28d10b10a461488072943b05540a9891b989e3a82462c2930ea9187e1aa8c7c865f37443c5407380e60cbc6e880830f150cbe6e888c500e6288466b860d0962246c609878b089a375c447880b115622d4450887107c20e7c176832f1d16187c1b449238a1a14ac733491f8082322a48dc07319ae12c451084f718fa04642fe8de7182634f4626878a918b358446288d3820e1e2a462c0731442113c69e8d610962138c0a08161022e055437280710f151f461948325064e1f4203fcb0b161e16dc586407380e6335c30684f700fe12c418581470926315c0838101020a1e2c447830b191e03b42b0872302de234c4628bae91a7064c6978e30918b0bdc57c81e115450ebe5f680b280ff335c30684b100e6315c0838c1319ae1834258807318ae041403f85670a1a18645f781a7020e0ebc3c5451d876e35aa1d7c073144212c46b0844d01da333c2ef811d1a36247c4698923124e0fd4675407f896201cc03f8561075e346c47688c5124607b40b743af8962335c306807318ae041c03f891b1b4a0414510878b1ac211340768057075e14746d5832118f20284123491b99ae01fc2588073023a36942ef860d18ae041c08284e3144213dc48d8d1b02ca1e2c22680ed00ae377a03fccd70c1a12c40398c57020e304a039c4e3146a03fc0b084b1146a2884685807f00e60f0c66b860d099e05540a985131a360c2c14e80ff143a357c1568a1e9a3713dc6cf4d0b946a03fc5108e4109c605840aa81531a1601ac03b8d1b0a260ae45374d1b946a03fc4cd8d5302dd342e6858a349a2f046c3524d0b81fe266c3c54ceb82de154c44c4a359ba233ac5108e411a1628d43c5806b00ee1c8c0b78c8b0aa61c62685ccd719d6288409b860d111e39040b782f71aa62be2675ca21078e36cc6094ce587ea35aa52ec23314b932ae2868e7e990b03b43c54c4b878601441d74c13991e1e2a422c7d30666211253eca7d178a0d5a53ec11d02320d5a53bca7d05560ad453b4a7d94fa0abc594405b9c620b4c02d45ed8d2a306c2f686c6976f1384737469b982625aa26cc69b09b1019e14c8067187d28f651e8bb706d62bf25dbcb11147b0dc41b68af4944312c4642482f824a2e8a40bcce50c151bf609281768cb7196c13246f58a560e6a02cc6fd0392016424f46d9847e364a34cc13702bd17ce2f98a21056229da2f9c2b9055e28f21e6c3cd0ac113c60158d9100c901be07980f102ca057c03d806f1aad0e3e228838f0c420e2c1a981031b9e37b20b7c16f0ea911f61a48d1682df13c44178cab0f3e05bc4108c8f02fe1f345e4815109c61bdc37a81611aaa20b4061cded018603b20b7c4f1105e05bc278882f1cb220b219ec453176e33cc0af84d3007a10120b7c82902de206c19e847d0f990cf66478825194e30e46e1882b1062205c19e85f288fb13c4417816f1036323c412882d1cae349c4158831067e17ca0b7c4f1105e323c412843d188a1f344168e571a4e20ac418859b0d7211f434c816f0db217c25dbce591d1d13c626d8cab0f3e1d540c087cd030a20846e18817188a206c37b86f518960c7c40982990662085c18b86710d9213c44168bb71051312e655879f03021f343aa8bc90dee1bd44c6882c8d3b175c08a814d0532312a277c119028e371c075815702e911f62cd839f09de0f8435c8c470d2e11f426e869c995737444164ca7889a372a064c11b019205d25e7c10719052ee61b5830c967f0b1414e47338e660acc1568b2e8e67291c1538a4283a7074c0f28aa68c87329c22f463f9ae61cca2abca8d14920ab459c44eb93420edc5b443a7874e0f621f3c3e7085511d62df85c51735105e14e89a701f605021d2cdfd074a0c1c6d38ee3026a0214076831f020a04046e08eb71a5e2f3a1d2cee3010a12cc5dc811b074a369c27543a5810a2ee408e849b021e3b0c20b8643147e12cc23a8ceb033e0e946ed8455063e0dcc191880d116e22b476c885a88eb021451f86431772046c08b8cab082e3b8c07680f3018a115472382c10aae11d40cf87270045105e31f8085147e190c0968bb91d8612cc77180f30896105a23ac20b04ee09b41bb8b3f048d105e0968dd71016045c08784db01e610b407680b7027e0c7c6da810506e634bc191841708ea21b220bc475029a21ac20b88488c7f3b8c04284b31b4e342c08d84eb81da37f418f81051dc231e223ac4eb029a3b4431f863d0d5213f423a88ab1a3622d2685c0850966)))) (q (q (ReplayFast.packedGroup 6 0x23ac17582b311c62ac41548902834f08140d342b388c2119c24984850076051c08641ad8a7238d20ccc4cf195902be1598905015e302456a40af920202bc48581990b8224420ccc0af121606642e4890c8333230c057890b0052079462b864b0c52118429e8cdf08c6064c00688fd008e01941d883b50dea2422057c8c30052079462b86470cc2192c3148645181606641d88c5b121a02bc470804500c606b466488fc835b04ac57c82270566241412d81ad052a0aec32c40af918606641ce83b10052079462b864b0c6202bc57c82270842115c1f680b511a10e76461819918b624341d88c5f12210666461802903ca315c325862915f20acc4828199158a23841238065008e23f4694839d121902be4618901015e1d444868c5b19dd34a64808af90332091c66e85bf1221316e57c819918b6091a677c8c3005224040f28c570c9618a43188af9044e2344483c065000a02aa3a8c901015e00a40f28c570c9618a43228c0b15f20acc4828199099a13042428d29158a238469589110a6e23f40ff854300aa07240e382cd1cb6241c69d8455048a33bc3a8832b0ead34ee62f89009a5707940148c570c9618a456288e10566241469588fd008e0192695c1ff072134a61d8890118be244429e8e5519bf2be40cc824699930acc48281ff0ac1317e01481e518ae191460582b3120a14dc47e81ff0a8630ac2dd890e8a6f097474440af8052079462b864b0c6219146058af9044e132c23084c1121617244868c5f07620ed4484852b072a0fb420488d11caa02bc29b85430a7a001447e891104ba06c262fc2b3120a00a40f28c570c9618a4562806511c2011c47e81ff0a860e444e689110b72243a62dc46107620edc48483ff1ba9315e57c822712cd3026230846715f704dc6074af992022be411a88d095f3118441f446388ca118c2948cde95ab133c2608160958b011403242b388ca0acc15388e31c6e240a561c4cf09820592558c46508ce0a8a552c4851c1918b631680ac94cb2c1c4f28233158927d673b89f504562b524eece7715f5270e4e18235047208ac53249c39386273c11489dc938708b411b89c291eb08d411c88f495472ffc6174a8188c2380a3bbc3b50eed05260a483568a7715ac133853a94c315ac133809b0a7714ec604818c84ef0b5c13b8e1a8ebf0a343af47a58f4a2a04535822b14c12a0611a822f158521161a28c7c8eb30edc1c3469d8b061d62240c7d110890cce199869c806700cc2404a6f804e35e252cc23d18190e3e11a8ec887030e041c742e588ce0b9235bc23f0d6d295e2b68c3094ab0b1414f4091806e02424cac1ff1b29260e13985b292fb0d44735496192c21aaa211c4230d551a2e1208e7c87d7029c1f5457d814e15f22bcc26d0346145c6b644ed8af21a2a23dc4ed08f525d61048de285cb124c172497180660e220e0c1c105cd042608c810918bd06be27484e7035d1206694818888b312c430b439184f612020fac4e5072107ae22c8c5b08b9077e5418239139107760ee81df03ea07c40f7897483bf07744b88aa303e62ac20eec1dd03be07640ed899483bf07744be81e115f107760eb81df03ba260a0eac1eb03aa2a040eb81df14dd07ae52a8c5703c607ac5524a5594ae29540f88a5883ab073c0ea8cc887bb0654695801d1b32087400b80db07b932d639b873a803b0654004801d01420f72634cd2b054530360d08bf10a1e002411141599da608740ac8178937726f415589ba8cc7073c14a86630c92259a40bc6350c551d4e60682948c1709d43a945f58a2231a224cc3550b52038424c860b0bea205a62cc3071969285e05c859f142d314e2a98c58986f0604378471f869a31ea290c48d186e054427c846309ce148238ec4ab1a711c6e08c8c528d571aac69d87228d5736c4391871f0e4e1c6c21c8b5509b61aac365896b0bd21c742bf84e51b5112f627683e10979352e0c286ec9a7b2b6c584822d16e534ee2558dc49a43053473c438186fa0e042748da0992b2e8c64a8bc49823056c6084d1f83de07745534b2b85320c945954d1b840e3b52661c5731ad9278e193885c80630edc01849d987ea27ea424c5691ac91e964f189c9045227621a2c345069221243d28349069a0c8c661885e8f4b0d243d28349143a21624c5c98b0acd342e0a88cf299db078c553451b8a36072c5e94ccf866a330e2eb8cc281171a9c359808a9993074457c4cc3987e1b5c3358c2582260a646124ca986063322645c4330b06322a25ec4bd12d532560678358991b0d5468f4c8b8b3617b436485e8983b1b5436585e88a97138460e41a98352152a63cc02b1ce5315e55881e71545313622884089827054c607c035021919a633482bc8abf14642af465589c61412328c17f0f4118de31b86548b0f0edc01585870ca100c601883868367011c29c81e103652c3e2728b0e980338dc7284be3807233523bbc3f10eed2efe0a88cec8c9b19340c44baf992a0582587c03f1a752c360678c729617020c0764a358b42323250ec4e7020e12b4607499f8d2a330a24ccd210931248e26f8448923f08e44cf48d399ae231600786108e033a8c13e8bb48dff349c3068d5106ed1bde65481468dcb13a40a88cb702c11b8e2748e7b08150996605865717c61424132460b86aa038430584d109aa10ac24d817c8d9b2fac2b98d4a8523) (ReplayFast.packedGroup 6 0xc9414c83690cf20c62177c0851b6d07460e881d482630cec0a68066822709341228e831c3104260848e6d1cb238cc73684df1a823964693859712e20cfc22688bb1162160c18d887705de229420c821300be266c04180ff0f8e129c178811302622d7431c8599133d10666938e6d1cb2137c19f84ef12e2108c6a083710d9e006c4c6884300da298c10781b704390bbe4588583114a20c42a982ef16b20dc45b6431b9a4e165c22688bb1cb222c41f08e6d114a0e7c26f833f12e210b4254846109e60c6c4188aa30aa6172c54b8599163a073c0f18abb16ba0d0616a82d303510c6e7368e5909be0cfc27789711a4e108c2cb844d095238cc180831b0426204435986a0867f137c254852b0d890c6e45d8837042616c442f80eb142d04267368e5909de137c4b88d270846165c2268d4109520c6c084833f113e22a440284dd0b060d0443683031952375c5518e411056154c6844341983a306219fc5971cda396418d842d0b360fdc44c839f068221ac2eb8c47097639642548d410b2e349c2118e6d09de04243fe833f00cd0d0662a831b8b2e10b472c8e6d097217b41fb88990f7a0e7c18d87fd161a1abc42880b7067228d218dc39f0b36044419d814d1a422b0420c88510daa1b5c05b83430ce61a4418d8a79042a190441440b9868202e451a45ed897239642cb844d115217b44b586c9183617c464b833b10aa2c3440245ed8b2e113472c88a90b0612e426f8e6d12e235042ce8855161a0d0c402833b029a25ac5b286c906e219c418f8733107912e672c8e6d0b2e113421684b90f7e333c43644b98b360fdc43588990f7a175c1cf84a7188e12e434f43f78b3613742c183e10bda1a4c1fb4ac18676372253cc4a700c2314a277c5150d890426084836f09dd25c62548e830d89193632689708be7065c0c885f29467268454681ed16dd1e7e51982b115cd0bde17c82f70f3d29d62698eba94d70aac15a8a6894bf297c59782b514f529a64e38a69047229e22afc5110abd29961838cb894bf0aac1578a8494bb351c52f44c785561e920f4c4c3098e02a20ebcadb045627ea0e8c1d703d2361c0e88afd039e2aca0e8c1d119d9075e5428a7303de075c4b68d8714b507a60f4899703c626120f4c1e919b127ce57989f304722d224fcc9fb151a08d458449db94ca276c52e822b13f1297656c89db847208b44ed4a378a3217846f74a2b97e200dc0764a2995ce29d411b8b2c8d87066c1478a6a823b047436181b51c960b9c07c8c628e670c6c18c82970e65270e5f88e8d09a108c64e18230941f08ac51882ab146527d601b81f917e1277611c8ac0937f26fc51582b1159526fe15b82ab145126e64dc822b046628da4dcc9b9045a26fa4eac61b0a2238da10fc21f043a143c60249c594e23ae460148f793ea2772399ca0f045a2cec1558b4c845308a411a89de8c5b29cc564822f13d108c6316823104762972118c9c504622752154c73305522892477c8f7047223ba55ac8f3156223c615588f0950f2744539822b14cd245611c891483bf077c5354a8384722a0a523ca47056a0adc5124a47948e0ae45424a718a1e144463f8222941f2bd41558aea93cf07ec5fd49ad806e2fc2488c29f053a147c00c8222921f2a6c11b8235140924366a08cd70219242e01d8e370a22159a268c077027d10ae268860108551f460a88c648f4f0d1463d462d938629c4563822f13cd12061768b2a866f2eb471442fd8fa2120419883370fb50bce31682fd05e61e9a482c905056a0aac534490985562782482ca6b055e2b9a481caed05562bda3a0c125069e32f2362cdad0d8a266a31fc63f0e8206140bf87488e831dc40c0874081cf09d4025842101d6039a40dc02f06f5039e05080e68c5b1e7c41082f51035188e31686228a9b009c2a6490189ca0b8247ec4e518d90b3e167849e8c0f1aac2d786070b5523ae0fd839091c714c4121861a91c309b407648d18bc617946148d3091872d9c4618b388cd30bbc14c866891870c5456d4669866206ac334487b826e0e12154ca85055229ea26cc43f09b225aa064c119019231aa41ccea709f920de1808ce28deb0c047384261966e2ba412b82610de914ae2958c2e904f313c0a04823895a2fd23a8c5311a651bd65078edf159919e6338867a82fb0494067817c8cc32ad457f81cf03b607645438b63133200dc0d3465d84e23b4a32cc3c71921191e2658461098232c45fe83c5081106b60ed81ac8c67076c72f81ac8ad709cc11e8d4888c70db44d641cb8a9209e40e543b583f235f21cec19f056735d432e419f84ae35c2057c2570ad6067a018c0af11d600c468d80af11d600c401b890109961194230846709822434159890911a20e74604820311c61864487840b07ea209c0ed82b111fa240c16382a0873b241455882ab12050ace23080af11d62ff401883c719622b0c26584c10812090c2bb4031815e23ac56182b3120a00c42968205034e2fec5f78e45004a234411382431212238c48783f518ba0a2633c8633016900c605788eb15862404486839d121a02bc47588c3091e12142bb890907b20edc1448e3b0062238a144c90911a2240426584c1121e102c11c88368063230c05788eb056624142bb8909076e24040f984610062208c41c8685025a07dc605887b11fa0a240c5439d8486171448742b3815e)) (q (ReplayFast.packedGroup 6 0x2dbc55b85291885081e4fd8b7307ea2c2411c802f016a07a6317868917c9072e29e820718c102f605e8b690396268458480bd16d22ffc54681e513f20df40f489fb004e09346b4864b0c6223240558a15012e026c56d815f072e065401e81031a5e087205ec9fb1612268418880bd16e62dac013800109f6115c20783a112de2b6c0eb809b015618ac32b8635033e2dd42108a15008a095405f43a1870627ec4d0802716122a344fc81e512ce192c31886290156001404d806515b613ac2b9898116dd0d7e6a180b4817b2dac013800109f608e41fa80b50c5e18ac34486250c6a31e42dd8b6f16ea115c2078421142a011404c80bd017e093c12d825f156e2d9c4ca8b4b03de060453743119a6e07a64d0800109f6141c40a89fb0eee07a2179c4c31cf50b761fa851c8587089c2ca41e996d2072e6ea816919a906ae2e18b6e830f0fcc1f88b7317c62da20bec58f13020f5a0bccb7501ce28520b5c861109606ac40f41239d1a057a048c421198901e62878e44800302440a88c9f000101262bd8ede8003024409180490622000403c859b021f033c0784079862232345b5807916120a34427843310a5030644b889d087a229a03cce8511050006048815100920c44000817d033a166a000c04908ae02441888bc90d56048c0a88001192a166c08f80cf0a4a0594076850500f6008c10d81e88003012404883110d560544646800113f6059458484e70a0a01e4427835f1a39000602483110122115c355812302d632bc03c83b105e6073404389a1000204bc34e40018002061a03ccbc902461c3416e4049812205443c68dfb01a2126c4bc842501221e34068815102f20c8c50a8dfb023e049408c810f1792103c091816b127a250422580490396093c215847d093a16742538b4716120a4c0608bc90e161c2440c898d02be03b403c810c8183175c61f86d70cd6120c16183a1074638d431b80c08b3b333c434449d8dd21b9c4c687c088fb1cac23e442b8e1a1c3c16ec98d111901262258a15093a126c207894308560b743018ab7083a012454083970a0a2da411389fb005e026405588170179072e1ac8b6710a2182c19c884a8247072c6e1812317b6166e2d88b75068b0d142ce859a868b22e42cf885c8247072c6e18bc9188a05440688df9159e25841a2812308fb1ca44c688be868b03446fd849b084a130c61041cb862216846228bdb03962dac65a871f0f1d072e5ed815108fa31143c7812316ce0ce438d4123868a16745ba8421142a05d409181cb156e096c584471f999e1d9a38dc335108d182e43a833110b916866228151127e31f442281190e3e0d243c68dfb0b622dd43058b6b0e3622bc2d088a68e3710cc2ce88b88c17046422b84b30e363164305431188b62dac034878085e70bcc1888b4a901b374445e469d861a2d2a2b2c57312ae26bc1124375979a135a048c09119ae057c08388bc86bf32c45b4802f07ea0e745b9409186be1a741ba809110190dd634e835f01220dd41a38323115a21cc0a6896b0d9219c460a45058b2a20ec5b940919a8231dc668848b012215945b98e171b3a39242988504902b117c5b5469d8d3a2e7c6a0880a8d3b1a740bf8825173d1a7640a8890879b1d2c0bf873c86bf0d7c1e6869d102a276464e87fd09ba20aa4ecc17f104b35043e148159a82223a34ec35f0cc735043c5450796e6198c5b98b090b8a16ec5b78b750a7a1564296824c8a0b024c519816e879b0d7c34e809196120de4084812d0a0e138c6688505079a2dbc0b781f303ce076c4d08a8d01222ada34ec35f0aca2dcc5848d411c9231dc1cb8e1701262dbc4d084eb03e62092331c5850d3915966a08e4918ee0e5c2b08b6916de2764675435f973e28d42ca83751612089c1b08dfd13f60d7c127866312de14c41ce8adb0b1e39140018565039a301a331c24f13f62c241138a8d048a00b41358663156d0d7e1bc8375161216541af8301059a38745458ab716de28540ed825b102928d65cf8b73146a20ea329c9570ca528d65848b731b7a1b3c6fe803b14690e762ca822712de14c456d8d5d01360e745ba4a35834e285e2e28b6e907716142c1883a92d314444b449e38af6179a00ec01d1c4d273e2548bb6933f076452d459b8b36214a468c235150517864d68bf1007604fa0e0c5e1038122ee4e782af13dd22c62b3824c915312b4237460b89f20d141a4836f1c622c2455b825b04a2097450a8adb0c162dd21fbc43307ed17be2d5842104fd11e623c85ef0d9122962c18884913f08ec592484f851a213a43bc1bb041d21b62308e2b1bca127a435c31307220b9a42fc4dd19150bce1b082f289bf0d1c26f481b87ea206a0bec34f02f9070e02a81c290ab139473a4067866a019a428c32b13c51bfe00786fe907b13cc2ec8bb7035114ae295853e907316ec5bf48378aee36b2418c3550b4520ae40887fd19162012413c119183e209a414c805073e1fd22d1c8d10b45022e230808a8aeb2f342ba47338baa17b237ec4611d06268a357c95b0b211a863558d2e8237046c03581468d3f03847544693869e1bf2293c58d0a4d0f5e29783d68103020410746798482382231cc1d71611045e009811719a517b62d486ab1851172e51c89a715e1037621b8a7881af035c06e80228317302c0c544df86062fa225ccdf308b5106626d88388637) (q (ReplayFast.packedGroup 6 0x6540e5422f89ee180427640fb81f60a72060c8950181088601b8566840f004467441ed80160a720e3cdfd182633ca00fc87d085e2222006c00d003e043204cc09914da25fc0f68b048163143428780b1038d08061c58be083e7013435241e7808e1a1a0f2c4c51935078e2748deb0b65075e17b82fb0f5d072e13985a283630edc10341a3888615620cfcc89178902d61e183cf093d02c60088220800702c400180b4831b124426686028313179461a8d31037a06e41ab40e786a2384205fc4e319ae057c0b28d410167054c0864099813225940f98a888133079c0f2899c81230ec41cc4029845e00a2047c0290b120622032c5690466196a022c0a519e500a6016895c80032c240328b6b07ae02fc4fc8a8d161200a45b7800107da0242014ca8d008a023c014822714ad00a65848001005201140478099156e073c1f689fb005a0d7a04cc53d0a5215b40c98201185a35f41c88bb50355023e0328b6b161217045ba4065805201940228037074601140328531005200dc00089fb07fe2da40178b0907da06345ba856d01322dbc0738adb013602cc144862f076218740478ab7035a285407584211932152c22e408f806e064402781f90a9235f40478279088e181a073c02900ca06345ba809916de01142988037000227ec1ff8b69005e2c2411f80e7034a28540fc88c90c662ada0c6c04500ca00a400089fb07fe2da40178b0907da02bc56d86d90b7e2dba057c09b015d0196022800113f22a344fd83ff16d200bc58483ed031a01945b7418d808a00044fc89fb07fe2da4017802916120fb41e886b5062101165848b73008a285a0bcc22717e1011602280bf9a3600a205dc04b074102661e881ca812327ec01680658d6a0e3a022cb731612068c5b98b09151a27ec1268045156e019450b4045805a2c2411b8029039e259c322864b0cae18c4424804480cb00a41e88a8d161208dc0278d870402204c0f18b4b058e00e42ab4045919216ec0bc8ada807304dc6aa4029961200041f689a1005202440328227008a2dac4fd81d70ae600e45b781f30772026450a86771ada2dd455b825d0a99026601380990c463b3a01cc9a1161200a40488065044e011401c8b6a808b089c298819100020fb41ff8b6913f6075c015857301762dd433b8a15008a0264056862f0c561a2431a8c7916de0dec29e8ab704b602fc207860704e616ba05dc5730b7e30c45b74065812200a44d08b0900ca2dac1eb80010052024458489a100ca27ec01383ed016a18bc30e862b0cae02ec0cf8adb031a14241bd8ab7008e076412881b086f714f42b68531032223ac0fd8c2d176a16bc0d5c2790c0d067e04886b7005102ee4fd89a116122dd429b8ab7033e2dd45b5823f198628540778ea908221d6a032c00107da0ffc5b489fb005602d4317862b0c62187434486250cae199463c8b6f01762adc02381d90a6e2dd40328adb031a094428481b081770ffc5b483ed0a8607ec61583b106f5024601489a1161200041f68b7313f6009c11c80b50c5e18ac31886250cae199405d8adb0122068e2e38b6a817708e42b4818d142d024611c85bb16ea285c032c635004e14f40488a15008a02640328ab703b2096c031829502fe02ea032c53d0a5a2f040fd8bb50ab900a64d08b0900020fb4546802903ca27ec4fc80b50c5e19246b440398b82295c5ba400585aa127a000c00516d200045558b6f00720f1c5b585c9161100060028b690356068c01f8b091c5a075c4fd8039035600145b481a3007e38b456d809b13422c2401383b100022dac1e28b6f0156019431740018356068c0028b69007e2c241d7800107af17245b743af839a1862000c9a113f600145b481a3007e009c0d58039076200041d7862f0c4a1a1c023861903f62ada1d7c43f0169068e4fd89a1004e00e41d88a8d161227e40f281a312ce2a320d5c00516d200e45b983af078e2aac0d58b6a875f2dcc0028b6900722c241d78b6b078a285a1d7c9a113f600e40028b6916e60ebc584823907ae2854299803f035e32c40c8802706fa0ec41f980b50c5e18942b38577039a092434380a1008637b45fc43f1844e15da1ebc00516d214cc01f89fb004e00e41d888c90c5e189476781cd0acd0ebe4d0802707622a3411d8b0903ca35a40d1c64b0c6218a44834005807227ec00283d7006e2c241f88b73074600e400283b107ae27ec58483f116e6068c1e88b6f000213ec1d7802f119218bc3448386834727ec5b581a307390fc61d8820687af00144fd802f00720ec400084fb151a2c244fc839d16d60f445b7838f0c9618c446483af8b7e28545ba80eb1a450e7601783f119b602d2144c02f075e0dea0d1c96f0c7101960f986250b7e01945628b75008e285466e8ab6800b27ec01c8b0907622684002820716e600bc1ce418d813635940c68ab7049e09542a181fb03462852103c02f04720fd4144881a800b27ec584802f151a27e40f2818909e2192c0028d74830f00ec0af40bd87e235aa01cc9fb161202f41038b6917fe324401c8aab151a27e46e88b6f005a0e3c32586311192061c50a8b6b01d632621d1c2271c0d0e86075808e833f2b6c04d819e86230c445464207840e27ec01780bd16120e744fd802f1612000427d8a8d13f20c443258631119228540c38d5916d5061e0c380b4862306241c781cd039e) (ReplayFast.packedGroup 6 0x349c66b878b10161f0c6938c771142327445a814d0caa10b4668848d0916044469088590696182437f85990dea11ec416868d01b9063e0268159029e349c45540c38b52039a026c04d111e012c66b804d0f860134103804d111e01343c5804b0caa33442468bc501d6030c0a7416d93d22c941fa8b12829f012c0ac814f1a82327446088ab10be22d20acc04b1a32053e0258662823f0d442d140b98fc6067202fc69101b901366a0804b809a017c02588c50f5d012e02f84e3009a047c647814f00962214452887f09ba10f44478e57067e25c4445896b029a1b2425e820d08f5012e02f804d0fda01340a780b9023e0564647804b09c625c419f812b00be063c633846317420c344528b5c82b3013402f804b029e047c647812b09c602e427987ed02a2063c6538c670bf22e8418681a902c1053e08f8e59009a017c447411f80be01343b9405f80be047c64784e3009a234c0ac814f0f361ef43db84dd0b0610f43e18e5712e20cfc76d87bf0d2e0e7c1f08413082a05b425e820d929a16fc492414f809a234c02f814f023d0566026861111a602e408f805f191e138c2798151031e329c63384630bf20c347638161029e06a44b8833f16ba160c3de414f9cb21f0a00bc151002e2f1202fc17f023e323c271804d0172017c3088159041a12a472b8dc51cb213bc2cb846f020610b407580ff06420dec76d868f0c761fd44148805029e129c65083bf0b3e1f842b187d718760d4410d8640841b0564103c17f1015056602686110256047c64784e3017213cc0a8818f194e323463385f9061a3b1c1908161134e05640d4897115020fac719824683532f246aa820d006a1aac0a88d0d021a067c2338d1301d6143c28b895b0ab22a7a0acc12b1d8e396450f8ae7053221c20a7c80510521ff476e86c6823f012c00783cd009602e4271800f002a12bc2ec804d18ce3b1c186815109e61e0c2c1876905321e2c5df86fd134e2cb2049c21b1bb902366c6828480970134308401782c2047c607401582a2005400b8bae802b05445d78207000e0054025819e809b023418f860d06e202e404988c102120132049cdd11181023604980b906da02340c78109191e0c7c41f8585029e388467c85e90d921a540ac418f959e03ac12e41598b0a22ac450880b087a1ae419d88b5089a2dda0a7c60d084604241b8836d0172114c61e80f100961f0c3908ccf18ea21c463882e3026700d467d4093811a0c7c30683710172020c6b089c31c4228840418e410846042441f8a21089a01ac25880770106323c27184f30b0a08c418d819517d605bc6e98bbb09ae075409989e30b9e06a2046c371065e0c7c05c878b009b138c27984a90b2e20dc02683c71b590136359846101260234651804d0a5502e617d82e7191e02e40ac814f11a61ebc4428bd5087a0ccc226812f031d0cce4428c8f06bd0bee18882e7867202e6306831f01720424460831119f220fc2c285e90d9203cc076842d089a02dc65288b4817302e430684e305ce11243c187870f220fdc3c542e782b20bac18f80b9028e0bec3c58755106e0cfc1094147865e1cf205cc60d0f220db4306831f02b20bac0a38333105e138c173878b0b2e10b441b85d905f61d2c3be87870eaa0e7c05c8e970ec10cce0ac860d063e051c1788768828f0bac0a3873c85cf13cc5db8445090a1224245848d05c62f1c17385750a9209ec2d641478bb2138c27984b114423a6409f8147176e056c08284930d560ccc5f583fb07ca1bdc0c882310dbd0cce26b8e3907361abc2054159866605640a783911cb222146478e5706bf25ac364869510fe0d7c445439182b2053c4474339829e1dca199c14f02b21dca192c33b06721f4a136ce391a25038e13680e2857f028413682be8637249c47a88da85f3056c37e419d833a3624432419d867606720acc36d06e2183418f815902120be441b899b02160f743d2875c85f30c7c0ac82f9106e042418d879085f320dc2cb82f91b590c6e18d833b0eaa29fc3ae431b8f9e1b0c3e64159863e1e2c18d8dc304ba05642298e2111ee20fa18dc31b0f16323c18f8325101620fc4608585067628f45a6828b051e32ac42c8eb302dd0c9643887c3199e230218dc13f020e12c46548c7d101621c419988c085f3084c10583c50a862f820cec3350fb5053e1b0839106361844061c31106c2234c0a8819d061a3b1c6468ca7191e138c190822702c2269c06188ab0f86053c219843d1135053e4388859116a228414682990b9a0be40a740c382a2138c0b08ca70d562f2464780c286371e2c1c883610c22234c0a8819d0636138c0b089a7061a165c0a8819d09e636b41fc8a810bf212043b4431b8f160d841c8861111a605440ce8ec7061a138c27984a90dfa2efc4d387830b062cb414c876885f30edc4c3414f864a0a64253839f05f20c6c1b484bb029e19ec33f86670ce21a5434882bd062e104c06e853b07790e461b088d3079a0c4464783910f6e1ef44b586c90d2a0d7c3df8e570f850e46647817f01e611341bd8829100a25ac1f086c90d2a3a2a1c7c6d50d961a0a1bdc17f0ff90b3e16882ce818713bc061435f87c20e7c745431188a603ca12ec4e31746123428040618efa018439e425b887e1db2002c2d30009007e00f843b086221e2015c02b0eb106ae2a481930b5206aa0e5c5a90d56))))) (q (q (q (ReplayFast.packedGroup 6 0x92e687810884933604069827e842f06fc0ca8ce684273514098420b84223ad4105420d837e29940418101020a3a820e3cc3f0daa19cc19a801b02120a6403383170296085c3d341bf8e4636bc393837d1b661bb40df8717186e1c8c2908dc4837f1c8c1be8daf0e4e36cc6a5417395922c9c1348b1082af05b4455413193b6092408441298496298c084411586520c9c3ec41098eba20fc6e88109107e04543e88129106a210c0988c4502a2358c1a68d3f0df6098c37c413182a204543558df90e0504a641f8361064234d2084cd010211049e02880ec822b049c09488350262054461181148263042409381810f9d04a60848185024f1e846e8883e822b333c41941099082045441a875d021220fa08ac11506c221044698650822b1f3c07488408227012c64f411185320bc433386710d2a309415e831708fe099c20d84bb063103de5e4898c81d3138c0258c20816b138c025833c80f701ec04a409981322c5458e85b9163d026604c85c30b7a2c8a04cc157162d02565c585c10b8e2e5203dc5bf0b922e3a037c2c7039d017e1198ac880af139419f82e70b5d006e18f801a804313944b1401b8042006c1b9834d06f205446dd405181a61a8200dc0f700de00841b98dfd1c460de430784f7068e0d2c2ff85fd00f6017c05a846109ce05a400d810302ca01444d380e9013237b461d80ed01e6014c02b8055085a127c5e984a108d2145c37181bf012902d602f8cf6811706043e1405f80f601bc010837306f2183c1a583471c4637f47668db50202041c02f808b01062c2c07980c708ad022e045814d1015022e42c882d0cd221c202fc06f1bfa00841b983790c1e0d1c4d381071b6a3b3403d85ff06960c8c71184e900be33cc6f58c411616052c5dd86f71a6e02dc02a84a117a6145c04a808b1015025651d826110b5022e26d84fd0d5218f40b9811510e101ee037802106e60de430785fd06960d1c27b8dfd074a01ec0458c6f1a1a02d203dc06f00420dcc1a5807b06f217f41a384f71c4637f4230801b0129022e5618c6f0252022a07bc02100de37f471183790c1a108c271816509a6135408880f7191e04241b9810d007600d4367831106f6385c109411189c612c46208eac81d303a407680f308ae033428d80c681d3134c696837f1ab61aaa04cc37d18661aaa028c09915160dec75b80f11aaa089422b805107cd025608184ab12e637144638ded1926025407640b5810e03a2045ca8b06f603c405a8d5480df01bc0458c450e9501be093808b063e00840378d8b06e60d1c08887910ec2044c3c141118bb204443b0877d1a421e2c4e78786824f022c39e8c550f15044e34d8c26813313a4679815f00be133c26484d5007a00ec10686e281171da4037832f0e7a022c18f860d0131038e4b5847909b10266010837880df0c7c3c584e7184201ba045cccf0f2101be67a878b063e1aea030c34b0c1d017e2748cf31bd63adc26982250ae63a94458404f8ca6089201cc0f5093d008618f8021009e311401c8307143a20b2027cc45039a0c3c63e836f000100e669a8d50804304c4180816f009e04c41808303063e017c18f84e31bd637f40848c8f1c4605940108c6f0ac22eec01c803b01da03cc12280e30709017e3c58ac309c61d2c6a0836f1a4e12a4279830106061e4419d866105a60b5441e808b07a226644918060809f04c4180816f02620c04181831f19ea37f456181c700de139c0b4801b02ca3adc089814b0992135410a81270ac21b3c04c857f0aca00e402783430196000414380f10c1e17ec2d4842d12fa1a9c14b84a1063a106433a88a300be22da037c3031a0e01bc45e84d91155071e09883031bfa0c7c71183010f8a1f0c0b4801b02063adc08983bf024e1edc36784a3037f15fc20c412782060c045f78e450a26242c69c850f024e122c1128343037d044e2738e23070212ac0898bef0e3901be1818dfd18de008418f8e2315860c0467981c700de13245dd80f3096a158401d844706820e12098c31f07720f0c0988dfd02d2006c0848e2301fe040c4d38d05061e0a641d7836f18922cc4378833118763a843eb41318ed20f0c1dc83cd0262349c1de8ccf10210ef66a0836f09ce0c7c1de8c4887a31e0c3c883f70f0d04c6693879b02621f1a1e6c3b919e90f0e1dc8d5080df13a4228806e877f1bb421c8e91018e1efa1dcc31f0d760ee21dec9a71a220a721dcc307063e1e2c6fe89a7026e0dec4388c49101507b60f6898a875f2ce44d38a4883a7382c14f407b80f603b4079844b1b2d073e0e783af03a6267a0e7c3af12da073c4bb43af930a074c53943a187fe09321ccc1631d6e00ec1224391923e25fa0e0c1c11afd045e08b882682af16dc58c4117823213e40ab80fd02ea0a7c06885190ba2045a1bdca8b01d90d7e2458bf4867f11844804339887211043d9422f84e608ba0ebc1cd03ad02be11580ae866738bc32c405d824e0172192c04b0c2d0c6e0738ebe85f7012c0af4261849e098208bc467022d0476182811c85cf2ac42ba42e383c2153212ec0e10d5632ea114cd0f1c4e272a106c5650489081e4f184d6835305fc3fd419d823232520c7c90f1536227c4f441598c5a08a4543411f86560c92061c11f01861aaa0a7c4e905c22f6206ec04b0c7d01361158ae4809701340ac814f1a4e012c0c78cf91872) (ReplayFast.packedGroup 6 0x874098801b0212381c114406b837e068403580110246003408281010036042448d80ed043a01541058e8d012e08c20d0c04d037e048c0068c1707ca048c0ae8105020e006c0848097189a102c5fe839b046229c41234123837e134409f806b02be01340068c50823b272c09885e1042e2c2a058c01b024501de00d859480c3006c03081cd023a35141818077009a0dc4058810902b215cc345859118e2072443d411d80c201dc1b8801b0212063c030830300ee006c0268371016207340848a2b135a06842868e87051e261455381e1164102c60e68c870ac101de0e6801b00ee158404280b1147e164a058c1cd00ee006c5fd833c80ef073400d834700ee01840e6801b0d320e142bc80ec80ef073400d8213049501860e6801b0bc201dc00d8109139601dc0e6801b195616546b080610162075470f81c4816332ac4e64061803616546b0807706e601841bc4077837e0d341b6800d039a006c4e1811d0212331c27482bd04622fac32e840b189a03b403b83cb0736075413580b0869b06fc00681cd0036270c08e804b02120ddc04b834d03aa331c274823117d615e42058c4d01da01dc1cd81c914e2137c307434d812e073400d89c3023a006c08484e904622fac6268560868f3b345f841c98a1a143c111801103910d0600d833d9396042219dc0ed020a0404028433580961852199c11f109a1fba10cc2190f910cc674e887d086e2222194c04b09ee185410642f785ee2082106c20d12750c7e3b5877080672a140198b5085cf0b9c47982af12590b9e15a88f0854f025c0258260841b0ad447d419d856a2a520cbca73056a2bf204bc01b12d201342748c01012e30c42b98109033a065a04bc01b12d20134084809709d230040cb801b12d201342748c01012e04240cec8e3137e067417340ad809622f204bc01b0ae61644297868b0d6e0af402683ed0212012c30784f71c4e2fac5388097041a2a042fb8905063e08d4153802f015a2fb41c442a7952216fc549420d803601342b985911c4e0af434584e902c229c433c836d0096183c35b8cab021200346868be9054e08343c5431f863e271c15589c8863f0ad415789ea854f389c00884f70ae6072470085f70d9a241455a823511ae0a9c46a431789ae0b8427b85aa85c723ec46f823512550af6026801b09d20af44b4810902b21a2c18b8160857b006c4b4804d0d6e14c447185910ade15c400d8109122613a41718d4d057a08ac0ce89c0863b00c4494822b11b90c6652f8e37148d0c5e71b8a5e86231394239419d856e0ac40ce42e7941e26ea171c4e905a72ac41ba42bd8062135c6088bdf137d0a6e27a845b00d2252a119c8f7053608b41198908809b0b4c026429b93ba275a11bc3b705c5066e17388f6809b006c08e85771c42066c5c2829b16be0dac5928b7f009a0814101823683370dc408e8e2100360af40cd89c50243048418882b11659066e1b8801b1c42042447b82bd0036388408482b703350c4615b8120857b0474710801b0212275418882bd05cf0aac57789ef04562b4215ec11d00363ad45ce89d506e238840258beb043e088c05082bd05ce37cc25c8069171e240c2df8b8885cf012c307804b09ee16a42fb845b00d2252460842bd803604745ce82230142087c75a8e8d06da0dc402582e701e2380471f82bd08ad0c4608e801b1d6a05745ce861b06e238840848939126e23dc19b8e390bee2d72173c9f511c10af62d4860e85370adc1558a5113aa2d0a026c01b02123034026423783ee28144d98b97157e0edc12c82e2809b0134502419b937228b2090ca410556291208ec23700360b9c640801b046e0b9c488829b0242388400d89110536047400d8911188a04240cd8a7117d6012c15a82b9061e38dc0ad815d057a147c2e98aa5020e30bc111872f014203b419980f0861f34944db42bd803624445f58ab1021238dc0ad815d0a3e174c26b82231a1a0c0c11dc91711b104760df801b001a042418081b519c63a5c2068aab047603e401a811d1a72392c68686a284770ad415c82bd047626f215ec2b50572291214dc01b06863202134c4bf099205820e0cc1111de233a090c1bf046e006c1738a7112223884006804b02120af41b8860f03be09a400c81210536070410e426989ee006c5f58ab11762304415b826914350b9e71082d5803608c408442d38036161408442bd803638840c7810884d3006c0848249944608e44db4237803638840848247046e0922131c8ed11ea2332124ce21003604241b88a9a846f006c0848e21046e08d411d82af15dd08de45d82af046e2782123c90514d628a446882af139106766a78ae6832f131c52e406980d2065c21c8780832f01a43bf4195837e2f2460f8dec8327091c084400d84921c4c00681850dd63744390400d8e4a064c025800f032a09240c88197001a29dc186800f033a05fc375419d8a2a319c36e8e6d1cb21b120cac2490e25003600685f2832709240ca8263057a1bcc394870d0c2a0b4c14686e10e0a064c134870906b6333c0ce86e685a706440cb8296857b1c340c881970c2a0a4c14bca73055e2bc2134c3051b9a1b9c0bf86ee84cf0ac41578a2484c7098c0cac04b0329098e1248191032e09863098a5e832b06540c88e23049509262918515003616441304193832a064c1244261803604240ca81910461)) (q (ReplayFast.packedGroup 6 0x2640ea8099003e012c0348099017a007c006843909d205440c28739018332bc06d80d508850266019842d013203842138a750851026604680bd089a007c019838d1d461d12046c0bd089a007c019842d001a0304077808d1786332c5d980df0986134c0c2872d1c9e0582046c0ef086202f4226801f085a15fc3a381850e72187c6e6808d01321d92077c0c107da007c019842d0096006c23c8bb300d1030600f80bd009603042268033085a090400d84790ef610bc0a88785093203841948285195e0d3c38f873a81831134218843b0ef21d0c0708caf030a1cd205ec01b009600cc00f8093817a024c18f40bd887e1dc2049c09305da3a8c12d409391063a8c176401f8066012c00d8093003e02f44418eab0662006c025800d0702223205ec093003e00cc216800d0096006c226810f0ff63aac0e883811011007e0498033085a006c1f6801f089a10f4087842d0096030466087f2803f10b4025801b017a2fdc00f40bd812600cc216804b003610cc660888881270034216810f003610e407880d303a2024c22680ef0702221a049c439001a10b4087801b02fa0e044004033817a00cc00d837b06220cd42d3842d0486003411483e306ea13a42028bf701ea1dac226809302c205441c6c4410e85024e27483e3007a32fc081837d0126390c21240f588ca13a41f1800d176a1c0442a838d04f6037c1be806105c2173c2e98a5f02c203d408082e91aa108a62cc842d04522fdc12d42298afe11341e482290ffd0f26216854101c232bc0c2873686f70c4400d8033085a012c1bd847b0a821e021bdc01b085a00cc025889107c60d8407081511d790c4605e842d087e1664025801b06222242114c2291d5d02363c4810f100d00ce05e803301190c462bf844d06220ca6025880f021e1e3a188c68304531b2460d832b0be102362b68dab0b5500ce05e856d0b5614642f380bd0ada16ac025801b0c2a10b4121803304fa03c413e851903aa0d3c14f8caf1772297a019c0bd0ada006c120800d011a00cc0ea84f901b603540a8878b08c20724201831083ab012c176844d08f210e43a34033848202f42b6808d0b5615242a3853d0a8a012c00d861507da10b412180cf03a208a407984b3091a0ec400d8087079221ac1898ba103aa00ca114c0cb001a0f4c1ed838d010e0214028831308ce0ca41148402817b006c19280bc8633012c45942ed8ee210e43b7417d8ff20302077c881018311ec219847c817b16a42b6842d0486012c00d80bd0a220c1c0be80c100d2021c0428313063102f62d4800d0096006c1bd834d04fa074405e82ed085a03bc078847881df10b421c876f01de02143d542ed8fd610e43f340bd803616a4006837b03a20d3413e80c3085a012c226847f0fbe0bb423c80bd01de0214043830888ff10b421c874701de02140c2879683a3012c198844d0096074423e84370fe5074622084390fe102f62d4856d0482090c006804b13ee2b5c04d81d1060e14bc0608b51076202f20e8ca85005a030c1a681ab03a209f45598a1304ca18ac464417d860e05f4060447d8096200c226888888f7012c3fd844d110511e60258749089a1dc2237ce81110511260da828286c30d840258449173d118e166828283c337740f0444d830611240258ba48893012c40640838106049a143c35b050d11161f8840a8887048c0b0442b86fe102a00bc01701d907d608581f4871f37444054099871e30fa04ace9b081501ee04c807b0b8a0252211c9f105622702113ca3905622bc2109c2270425042611389c48127024c084441b9a3a04221ccc39902110e861d081088037006c0844415844e25a2209c227106d0dd61ba81088823089c35e440f844e26b2206c22714e10fe61138eb487ef089c4ea421f844e087a1f9c22713cd09be113826e87d7089c4884337844e0cda1f3c2270d990f96113865c87c3089c71343dd844e3a321ebc22717f50f461138ec4879b089c76943cb951604221e1c2270af90efe1138e3a877b089c6f443b9844e364a1d7c2270ced0eb61138d44874b089c6404389844e186a1bfc22717d50dbe2c581088487090c0844321844e300a120c241021108fe11f8108847b08f4084421b843604220d2c22703490876113821c8447089c111424d849a0422183c58d0211091612281088603089c190411782de045a147c3510da509664698616822f0a3c08b418b840a080c0fb8227060e04b4180857717ce0dfc1b7818b09ce3084113883714760a646818aa083172ba45988b3313122aa459a802b04b2062c342437f82be089c71d803b09ce34f46f480a502c9007600d801d069219e2109c79d042506fe00d8109061e289207bc1bf01ed0df60df8dfe819306fc0644117837e045a0c4c1bf0311067e0df819e86f706fc4184379837e246a1bac1bf0a4d035e0df80d686db06fc3a0434d837e168a1a3c1bf18750cf60df86f6818f06fc06342bd837e1b92147c1bf0da1092e0df8eac845306fc63a420b837e38520f0c1bf075907260df8dec838b06fc4c641a1837e33820b7c1bf196d048e0df8c16823b06fc2ee411b837e30d2035c1bf17ad01860df8bba804706fc011401180c20c1c008406180c205ba008c1bf0036048c0808105001a01ac0088bbb19e6165400d811d02110046035837306f2046c25880110246041400d860f0696) (q (ReplayFast.packedGroup 6 0x8409d800500fa00e400f83fb08020ffc1208243001a012c00d809f0202041404c8417024e03141ba846501a611741ec84951822178c0be40d3820a0404702837d1bba048a062c00d00960e9c22e83ab06fa32ca04fc241000a01640108041001a0364080810500a21e2a010c05900360c3403e80590486006c069400580b2006c0628313048601f40628005070a016402081350276006c01c830706de007c04f833507fe0034185802106ea16ac23285db01c9008600d85a7074e00840f58b0d04c1043e47d864d128d039627a8e68813f0fec00684f70bda169408d84651821001602c80410276007c01c836f060e003400d82790a920dd404f846509ea107c002830a818b01f400f8059008200e41b7830704860034025801b1cba083c13c854904f60dd423280c5027604d430b817b0356181c27a841f093e17440e940c580b2006c18640299a8600a203ec03900360c1c1b7804100b20c94062801f0482043c03e811d134d01f601c830706de007c00d804100b20c94062810f00960904006807d061a0c4c06c81ff05020d3c11481030216014431f407d8486006c01c8059064a0c1c1b78041018a007c08783ff048204dc09d802101ca0c1406c855b00fa150c0e78260828324d415788fa821f14f40d185aa81cb016400d830b03fe00e4192830706de0104062813b04820a0c140807d06b5031600684f70186269c185830d027604d439985d5031a068429f401f819e031400f824313d9033e00d8324818b010407c805900720dbc1838241001a006c274815b156238dc4d38b3f0a32174c08e82e1013f0c9430340598072010400f82430036027c19a805914bd027e01c8041060e090c00d8325001a030c4d38a5e80b3056c5588e37134e174c04f8335041a016406f409f8096394a020c01b064a010202cc4010d81010601c836f060e0904121800d031210041fd8041017a291c02c851908ca174c04f8cf1062d027e16380c3058a17ba02cc039031210041ff801b0486090402080bd08e6291c006804b06ea29542a285490a7a169c2a3827f00b213e4067845d053e0b2404f8313021e020424f846704b9027e006809880b30a7c239804b0592016404f8313018a397204fc14101d6039404f816080b3043c09e8058821f012c18984b5079e397202cc20f00b1010612180bd007206241fd840107fe0904121801b021e146423285d30ba2180c523811d033a0a0414280551d0e0c340fe80411b36345426b419d86b613e46d1410f80720904121800d00360dd4523811d14aa043c1404189803e090c54a82b91499047616382c50501043e0dc830a81bf06745ab40d988c60a12060c0eb050a0a0c22480c106b5034e72e8312818b03ac31f40c1823a062430140398036090c00f80d300720c944f640b9866a27b202cc38504c100e60698243003601644c0856f0ae200e40fa82a709ee0b9c60840398172016401c824100360304142828303fe0752060c05901720304025810f078a1c7411440b980b226042b8803901a6090c025801b0172116c25c80df01b20c940068123017902e600d805901a6090c19285291b560bbc006833b017901660698243001a012c00d80590172185c52f8dd1017a04ec09b8df7041e06dc32180ed018a048a05cc0590072034c06082410486012c00d832504fa297c05e815b0216040c05c84ab061a043c22440b989ce012c00686fd09ee0a6c05c8051089102e61ad80b909ce398c4a282f884fb0304114c01b01df08a43f48799030a096a02cc03901a60904121801b01de0a14141805903aa0c9452f41d5859a0c2202cc039048203bc141828501a6006c0ea84591b56012c19a85fd09ee0d4402c8d850996099e07684b883ab090c00d8a5f059a0752077c0d30486012c00d80ef0c2e02f2130c7cb089a20720fac325055103be07780d30486006c0fa425b80962022114c04b089a1eb40c0888c83eb012c30b831314bd03be006804b02020414028837d08b500e66d580d30482090c025801b0ada35744c0852f0072337413e810f0842348c07585ab01de0b0404481d58096185c1858a5e8113177c17440399b56034c06082410486012c00d803903a616a422b845b011217fc13f80ed010e3612044ca5f06160c3404480ec83a7090c00d817d866a05f205ec267017900e606982430036074c01c832504cd00e62b68dab1c16012c0ad803904c216ac2f384f5083a30445408c091909074e2b68dab1c16074c01c83350b56179c49a8933083a304201cc15b1b56012c27b85df0b52115c22d808d01da312c01a8085079e0434233803883a70c9405ec0bd14f505f605c835b02872a3c1578b3c821f393422f40d383a60904121801b1c1636ac71b8bdf17ba193c0878325051e291c163827f050215b42d580d30f15043e1a882c5066a291a07eca8f0572292a077c2810ea23572060c0c11c16373414f40c180360c94060801f048603ba07acdcd061a297a03ec0d501b6003408c8dcd024603f40a1814100fa0972077c0e1019e012c22d89ec8183006c1218c73195e2b3c1aa804b061a098205ec2b9148501f603e830a81330544060408d89ce12ac37e40338096223200fc08d0132007c019842d0096006c3c084790d3e012c00d8479085a1e1421b877b0f16003425581f5071618841a9810304ba067a04cc01f0036) (ReplayFast.packedGroup 6 0xb4c19b40fb96860ac452840f595a60ac4517406780ce1dd2078c0670e99038648681530225036e074874a81ab319c31f407d899e07cc030406780fa03c406a814d00ce0604197873081ab03c43b48ccf01aa0cbc39640d581aa036c667873c81b7071c18040d5999e1cf400d8c3f0db61ac403384b701e201f400685eb023231f4657835901c2036c06a81231bb21e1c21a877c81e303c40a3807d030a1dca078cc450f16315403e874b03021cf203ec04b0f1900c6018807d07e20014323801b0096185c4a789510b8a24a203ec03108c232c42678cf2806303d4078803700620e8c034807d01fa03ec15b88ca815302a401140f1890a123c1ec852d07aa03d407884cf092613040b3803106420f5c1f98975028a0134084807d05ca2e82084c04d12de0c9418e40fd80fa0adc47440fb8afe08e403e82b711c900c626084cf01ea059c1d8846508ce001411e82a3006203ec07e810901363392084c8cb0562235207ec8e9056224c207dc8e7056224ba07ac191099a132c2308467091e1304242803b021a03d41ec81a7049503d623384610076043404284610f1503c607a80f1089e132c24784c1090a102c1d183bf075a00dc1ec89750332025c35b8617063903d60c884cf099613042058005047e0dbc0b1803b099e058c232846108ce123c2428399021a06845d540f18996130420240ef851608da045cd51188a022a072c2d5015b0dc404b408b9016022c05640df99e6055410e40dd830e069206cc15f19e6035e01a806081a70874052811281a30f0c1e889af0439033e1df815e8193028420840c79dae024a062c18b0035030e00d8d768183174c4f140b9821208f205bc26f003502be1188192813f088c00d40939a1e0912047c06102c902364e5824c80e700340a880731a1a067a043c131077e343a040c48b1d6101f646b8915126d01be502822d13bd01a6101840e8093056c0928dcd02ea255c0248c1080b3075c17b405780ae17042e38b9a80af2e442dd8b928067049407d402d85ae386a014c6451acd005e1d9839c802b0ccc08f8327089a1f62002c01b064a090c00280150179001600a802d000a090c00d8ab1019e005c01482c514aa0d6467e85190ba2174c705814f0c0500a600b80fd005231f418682c902ed00a600b82fd059600a40b0401789aa054c0a88cf1167e0b2c00b4029898a005e302801701fa0d94199401f94aa31a200bca73057228e200ac017019e007c4d38015005a0014121800d003604ec3c5811705fa0d5c0a14017803e00540ae802d05d600142bf801b0f1600a402580170f821e8c193828d06d219f47574017889a012c0c2825b10de215c00b832d051a02dc06883690632044433d402980661eb4252818108321fa421684390a82221a00fc01f002a1e2a010cab100b1007e00a815d02b600b4121804b0036185c010810101f20c4c00f80f313da021c07785410662015c056401f88ce090c00d804b0c2e05044ad802d003e08a44d18c67002e03441364021802a006c025861702b600b41218afb01e603b400f80211c1638dc0a08029020a0c4c077812501a22e8c22b82d1059a02041e0805992660abc47c4029801a043418280c904c10056016824104860034025801b020e042c0818617061a0c4c034806f002a01f401484f70206042c0ad804b1c16023422b8e3700b227b203ec0c703c10056006801b020e00b4186806900de0c4c02586170206042c002824300fa00a47058e37001a01bc081810b02ba056c0258141011a1bf402c848b0172005422b80c701d900a60e6801b0096185c0168241048600341f68381003e016454a8a0100522b8203ec00d0036041c016830d00d201bc02586170206042c0ae815b0486123424b82c90dfa0e0400f8059017101be092819480d300b400d8107061a012c30b810302160014121800d00de319c0928ba3178a035c16285b1052202e4049806908d6015c3af8345164d01be00d80dc80b713e427b8d6f06ba251202cc00d085a074406380f080af061419c4039820a048c68b833c805b0014121801b005a00e2020c5d11c6d00e600d804b0c2e00141218041032d00b60258617005a291c0ad8a5f032e083471b85d3150214647058057067e0fec72a80df1c1e0d9c198402d89ce012c30b802d1802297a016c46b1c1500a60168028803f0ffc1f680050482090c00d801f004200e4020ca1f111d00e653989e91592023c5894021839a0c4c185802114e60ae41578a3915e204dc03740218526223a00fc40107fe007c2438c2e803f118400d840107fe0014121801f039a0c4c256846d00b604dc0e7401f87fe006c00f8db30625007e20083ff08e6040c230801b07f610041ff830707da0904121800d020e30441868c2f0912122c2468021023606f451b86010a9e082400f864d14ce274454e8a5b14c225b2010c3ff080230bc246848b08d6006c083830d00960dbc0028243001a179c28c85d31caa005410782cd17462e7a00fc95516262b7c5c380af13fd005608381fd05d20d740ca8014800b0904121800d0096006c01c83ed060e0dbc0208059003e0ffc20083fb000a00d409b8c0902b60084192830d06260db406181cd021e30442f385190c7e30cc5de80c08043006c192804100b2001409b824301f2006c07a81030451001601c801f07fe00846d980590082)))) (q (q (ReplayFast.packedGroup 6 0x7402482d9043609c41a8803900cd020e004823d0036016c00c804f015a0084162814100920042027c0ad148e0b1405e401980b6002400d823d015a049402780bd053a295415280190a22147c2e985d11306089408e827101c20a1a027c009003608f4092830b1aa202b4010815b02ba269c0a0808314fa02840274083820a04040ae800900360034025809501062ea202dc009047a006c056805b04e6022c0738099020e0c345d080b902150266004801b047a02b41af86030bc60a7c411830d0551022e004801b00b6034413884e7047a02e404a80670412022a04ac00d01320d3c5dc405b89ce1184004823d0036025402d835906ba0544024801d023d016e2738461045e016c0048005015a025e06f8b99172e16ec590409589f213dc1ae405b8012006c056805b001208f405c84610036022c08d82c5012a0d74024811e812b002411e80b90036082408d830509ce1184056822f0636028407680d4811737441894081805e2f945f680aa809b02940a2401d92ae030402784d70bc631fa008c88f089a202a004c301009a01dc34584e907c205840048d0d00221e2a004c01d009a1a2c03b84e907c2002471680ad08c20b8c20a8108803b01341f0808b0d1601dc27481610cf20dac056800d069a10342978081003a002471680a1052e025404b8a8f141205c45504097815a08d46f0409593e208d453d408186d602b41818e111a1a09bc0408d388117025c026c08b06d602541a183eb048e04841f880e5009902561d2821f048d022e045815d012a04a40264095815a063a045c0ad06ee022c1f88a59012a1a04096408b84d2193c05681bf026a0ac41318a6907d603f418184e7011504a61bf8444824b02b452f89a7148d046e273830d020e22a2085c005015a03ee57e8b5b0b8a2d7a068c00d015a08f4139827104360344081810b0392041c0cf835b0236338c07d411b801a012c18981390c7d0346002827304e208f427380e106b6046c16280ad01a2037c5a082ad1531046e0568ce3115203ee02c8e0e81c302b4657834f1772291a06fc475164a16dc2e28b2681bb17145a040d38076069a068ca5114a616dc52740bf809602342098087810e012c46984e3030e02ce0af80b302c9021e043801b009602fc1c4815e817f01ec0258cff0096006c05f8077082a138408d40bf80960d02043c07b010e0bec01d80e0810f02fc04380770a221384025811a817f01ec0258cfe810f01ec05f84e300962b0c0438534817f3504271850300960e5c1c980be810f01ec6a08503009613cc2b0812d06e6021c09440c580de2c2205bca050b8a280a058cb850b8a2e0a053c0ad01f5027e03d8612810f143c04f80a5014e006c06884d7069638e203dc07b015a021c058808c80f701ec0568087016e080c04640b7815a0dcc09980c504e601ec05b801b0772021c056801b0b0a0492062c01b0266087c05bc0ad010e023203dc0ad010e023403d801b07ba02b40af407b815a031409980ad00360dcc03d83e501d901ee056801b010e02dc39e813f07f201ea05bc9f3025e0e444a9407b80f602b41b983230266085410881dd016e0d2c1a183490e7e1d5c3a7814d1d2a30fa05bc01b015a084a03dc01b015a01ec29681fb01b901ee09980ad06e609ac00d80df026602b41b9826b0036034c0998087016e01ec09980ad06e6053c00d826b078602dc133414f87ca006a099c0ad010e04c2092cb0716da16fc5b84087815a01dc00d815f19e613a426784c909aa0f9c043411b97be0592072c01b02ba10aa056c125064a0dc400d815d015a0fc4471803b07ee04cc1de8ccd009902b6192801b01ca0dc412380ad064903961928371003603941bf8097023504961928371012e013400d8125064a0dc40a7801a824b0fc404a407f80fe04942e285bb16f504960928b7881832ac406041439ba2050a0a2cbcd044904e61a388768267066c11982ab11ed04962df8b7c81fb0dfc07e40b9824a02e452f4125828a0574002801b0172003402589a7008238dc55885d3041a04cc6e88193024a01240e4820b0c7e38942af4133828a38dc2e98ab10082269c0ae815b0172083426b814712ae029c01c8e970be900e60068133027200e20a3c0050325051605c8a4681ab012c06a830c81730c9405c801b06e202b412380ad028a006a05cc32500360dc4056814701720dfc08dcab1029e38dc2e98c1102360ad411d414f826a077c15b82491435051e19280ad003602bc0a2c3f907e2013404ac4e90129050e1c7844d111d04ee0308160826b0ae4187412597a2064a031c02700c5048e01380aa824304840918239024a1e7a091c123137503be274840a80df243c077806f140a050c50389fb075e15ac4da89fd07e204ec09a825f13fe0c84288852d1d96280c4f882ab13ee01a40fb89590b0e274a077c23904562dcc57280ef00763ae407d40ef84722dcc1f88b8504562b9419081790a2214b47658b9716860aac5af806903ee26cc0778abe828716ec5024135807604d209dc17907ba04d675c8422824b0adc1558a3082470adc15889ea823f012c30a80bc823b072c301411b84c6070208ccb8110722c42078c057164a2c9c2dc8b1a80cf03b4033844d01e1045e23787e4817f012c05f411186463b0417e410f848a159404640c18182135a086c1f91b0904261bf820681fb) (q (ReplayFast.packedGroup 6 0x14005822b00390026024800300360024008c01900ae005c1d640098092000c00d80090071000e1808002801702b40028a39045600e2004c03b00ad001600480ad15ae0adc15a82ab145e299c1fb8ad28007000c0088009015a00144bd8ad713be0adc15a82ab145e299c56989a701f2242c15d8bb1039a2b240978367001600a4313866f05fd002e02089a7001202b416b82db036a2b745d18020800b000c0028011015a002c4cb895913660adc15a82ab013615a44af896d131e242c0e6898506ce301c127825304a2269401689768017000c0058005015a0054012809b004e02ac317862b0c4a195c00f80299562012405682b71a3e04bc0318a6f0086011c50588ff144e00ec0ae80f900d62ec40514025802a02b44fb803913d2274c68f89a706ce011c12882bb0ea50056056801513ee0aac4f84015800a02b404d8027015618bc31586250cae005400fcafd156621245af4015815a347c155812f155a011c031400b800a000c056801f004a15a400589f7007227a41b381ef0556057404e89f1180226d44d3890b0082174c13b81b50c0a20bc00a89fc804b000c0568b5f056e0aac5288b43134e03e4485804105ae2ec40da882f16fe00863028014803f000c0568a4714be269c16b882f003d002e013809b0092002c1598d828017026c0018009001a02b4127800b125624a457e82b70556019c51c8af10b9600fc5f780f91c6e010401681bb037a2ec4011851f02e6304430283e90b69002e1278003015a002c12b825504a618bc33680211c3600b415d8b4f06ce07bc09782fe804302b40108a1305562842010c0ad00422d1447580dc804302b41558b6111d60082005c09b0245000e024800b11c60064024800b01a6238c056800317de07dc01280ff002200240568029159226145908aa70136009c055862f0c3a06cc15d82990b9500a600880ad005226c42e289b28053073400480ad004e00a45728b97157e026c023853904a23982014c027001202b42e28ae300522af2001c0490016034c47180ad0056000c0588b128057002c02488e301a602b4012c0b713d1000e005804911c6034c02d809b002202b40018985164a0b7459040038016012447180d300b6026c01780ab0c5e1a2400880ad000626cc0158b96801701240088009015a0c04002801f02a2320c35f8cb1004a00cc0ab8ba302ea2cfc16281c3001607b40d381cd006e2b944bd89df15be06c45714037800a00440568037016e001400880ad013600bc055862f0c4a000c4d98b97157e0edc0f3403793522ae44ff8b85004e00a6424809b056500960248301003e320c35f8cb102a2001400480ad01ea029c2118227013600a40d38205000e009418580ab0d2618bc3158d7b0d12195c4248be5157100a600280a7015a108c004806501e9007e0258143173d005e03b8b0f0259004600b80ad002200dc68d89e900ae001405b4011802e004405689f7056a2742008c069002e02b4027805f00de00a45f7851108460c4c09e801f08e20042037c01700d202b44e082b913a1012600480ad0091017e00480ad00bd01a600480ad026e013c189805f803601a40ac404f801202b4101804982b2051a00bc009002e051c00b8009015a056200bc01700be026c01b804f0ace14345f78057000a346c056809700ca2c945cb8b850b9200bc5c880ab01d618bc3188a190c3a199412a81ad157e04341da827916fe0d9418a8295168607c4163804880cb026c00280ad00ca019a001c3f50005019e05680811625005e02f809b006e013c5f78057000a346c0568067164a2e5c5c2802f002e02ac5c8862f0c561a2403783b1070d01be6fa80bb157e28640ed826480cf017c0278bef006e015c00280ad00ce05b4589802f03d22fca033c0ad1a3600dc02b8005009e2fbc032c00307ea02c2001c005015a000c317868917ca02c202fc03700ae001468d805b801202b402d404f806e015c0028d1b001202b4027805b95c62b942e28ac8809f00dc027805787460062027c1f9015a013c5538d1b164214e404d81cd00960014592809700ca170c5068b1b01d61084691845d07da0ec41e382891625013e1018049039a346c056822b00360014027825106ce015c2e285c917220a5432f8265143203ac3b9405784a208ac002809b015a2e5c2b48c06809f08ac00281f91a3602b455e85c5157d012600480ad15fa2b5c115800503262d7c68d8020807302b44e082b713ed00a61018220803b0adc57e4019801202b40378b2500be27a2004c019003a00e463e80490012006c0568028809300644178039807200742268009003606140a1879a80730d8400e40299d8e0c3457e8365169d00760248039003a0024002801b015a218c02780570052221426c84a51ba21eba014c4db0012001400d80ad0052079407783df12ae0f8c147888b08ee224a014c0090036001402787150e2208f40568383071621fc5aa84a30d5a1064348858100b617142a8855313d229cc285802880b70eec1cf8773088e222a02bcb1b1722015c2e288a5171a101c29e8200809f10b421f8439110a23f444540498012006c44740398012006c0258890803b0074178812b0576002411e8005003602b418680b901f500862e28b5a803b002400d87af0012006c038401980b6002411e801b015a008400c804f02b60574041820d14be) (ReplayFast.packedGroup 6 0xc012808b000a027400680b1002a0074025803b09c6021c08984ff010200d400580bb1cb5006e012801b002900a60128015011a007e0018017802e36b200cc019003d009e00c88aa804300643de401b801a00040028113012601cc06b40198032023c04a4019801a0004049807300ed005e2cb800f802e01a4037800f0022006403580268033005c038806f001e083c0004017801e018c00c852f0122020c03c40138bbe00ea007c533007e005c048800f00e22aac049400f8052006c00b896f032200fc29981af1962004c048802117de00c470583fd0056003c01b805700ea0174150801100b600f201bc0610151003e0158e0b008a016402b807500a6003c01b8c010992054443680a3007b0054027402b802600ac12e803d016900ae6ae8283050a06dc0da80610186268a014c017196214cc01f80910051006e299803f002e0244658802917de006c0218191007e14cc0d780171962004c04880590062012410b808500fa015c0298055005601940388015124203c2015c01b01420044108802b006e01fc27b804d059e0222024c043001500ae04f802a8027004c081813a8087005c6588533007e02445f78191007b01d40224017802e0012015c5b1012d005e01580130a6600fc0d7802117de00c463784690086005c0458067099201ec1ff803d00da026400d800b00be26ac02480a3002a046203dc02b17de01ce0368092804300fc2998dd1196201cc0104035806a01ea03fc05b014a16cc03f406b857e002a010c02100d6024a028c4e300a100a60148596813302140054023806a01b4011403d811e165c2808409080a02f4183803d00e5024e079809880d701ac04c406980d20262010c0210131023e229809880db01b404c40858196026203ec0cd01310046008809880f7132403e407987620e52039c3b10735003e1ed800e80e30f14007406f878e003a035c451001d01a6225800e80cb155400740598956003a02bc3a9001d01460078bcb013100a6014800e809302e4024401180a20644002805702de319c01d8151006e139c089801500220232028c05100ae323400b806505860f34057405180b2019c5e2849b084a0144005405982a2044c00b8dbf0001015e0a88113015501460a8803709ce001401a80eb00e50126056832b022900ae0c884e9001201ea014c4550131007e02480b30109000e00f80bf000601bc013400380520b0a000c001000a000c00a80110056041c046402b80020164015404981361eea000c00100e201a2003c0191c7a009a000c00b001a00140008101020a024c050800706f20262003c00b000a024c024806500f23b7a000c0690002002c00280070125012603580c90031001e1f28048800300040068045008e0232000c09900160014003801317920004065805100ae01340214051808e3a6404640018132002c02a82df008e004c0038003001a014405280011ba20232000c2df011e264457a8aaf03b2000405340b5801a049c67a400b81da0262001c0030016026405a80c08017000c00285111c6e02dc034800a800700242b38009016e138c2998dad0005026e0d4809a816713ec0c280b2810b1e540c180848183006470c802680eb01d400740bd895e003a04cc0bd01b602f405b873d02fe026205ec78d01322e9c0c281510e7a2d4c3c540bb84ea009a000c001043102e60008110816f000446940b38002045a02cc00100b102c60008258815b000419940a7800205aa052c00105f9028e0008148813b00046c7409b8002220a04cc0010ee50236000888e810b00043d4406980020c4a02dc00106ad00ee000830c806311840188bfc80430214007401f8002185c02d801f0d6e0082007c0ad014e01a4451800f00760264051403b811a01a44518bbf014e02b404d809d134e0a6401d409d8002003c18640698146023403481850e6a2f3c3c5408d80d202943a14069814a1fd400680a300d203a404e406980d202343da40ad814a026c3ee8707015a01a443340ad81361d8a052c0a30306029c05288a2814f000405380ac81370004053809b015b028c05588d30f7205fc07487f68157000430a80248137026c63387f48137026c052c00f0149026e04d80a2814f02ac05340a5814a1eda053c001014e234c3db80a50fe902ae07480a78146228c0c180a70e321df43fa832b01c60af444c40a78146228c0c181850f260cac07180170f6102960bf80a3800221fa04ec1851145026e0c188a281330bd43db40958002185c012409380ae0024013408f80022e82046c16f0009022e26284d5006d000e00180b28107000c0b440818006043a03dc003011d01de00180d880e3000c34c406f8006033a035c003042501a600180f680cf000c17940658006106a031c0030741017e00181e280b7000c31c40578006031a027c0031185012e0018ac28093000c1e5404780060d8a022c0030389010e00189928083000c580403b80062ca201cc003123100de00181648067000c581402f80062792016c003123900ae0018b4a8053000c0144001800601ec0004029808a0f82013c0030125009600180008043000c4fc401f8006031200ec07b0c21006e00181308033000c04640178006342a00ac07b0c2d00460018db88017000c53b40098006061a002c15f00070124001801b0022000c00d8019077e0024001801b015a))) (q (ReplayFast.packedGroup 2 0x2540068001002a0264005801300c2011c00480068023025405b80110b2e2162008c029012a0044001800f1b5a1e8c0bf87d4802b044c04a4005800a04ac00a80110031005600f8026800b00140108107004d00060898005000205540a9802280270094009801b0006005c00a40138162004c00e401b8036) (q (ReplayFast.packedGroup 1 0x414684dd000600544b5814b000e1b22001c029001200041468003001e00ca004c005012a10f40284007800a010401c802d07de00ba000c0290022) (ReplayFast.packedGroup 0 0x50052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20310 : (runProg 6 (evenMask 217) (s20310,get4 s20310 0) p20310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h29 h56 h58 h62 h64 h70 h78 h88 h90 h93 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u30 := (R u62 (R u29 (R u26 Z1526 26) 29) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u58 Z2946 58)
  have u57 := (R u62 (R u58 (R u26 Z2953 26) 58) 62)
  have u60 := (R u62 (R u58 (R u26 Z2959 26) 58) 62)
  have u50 := (R u62 (R u58 (R u26 Z2964 26) 58) 62)
  have u42 := (R u62 (R u58 (R u26 Z2965 26) 58) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s20310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5292 u42 42),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,(R (R Z7026 u64 64) u70 70),Z1025,Z1025⟩,Z1983,Z3252⟩,⟨⟨Z183,Z5761,Z183,Z183⟩,⟨(R Z1196 u88 88),Z7448,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u43 Z2224 43),Z3617⟩,⟨⟨(R u78 Z486 78),(R Z6402 u88 88),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1444,(R (R Z7653 u30 30) u88 88),Z1444,Z1444⟩,(R Z2483 u80 80),(R (R Z4360 u60 60) u124 124)⟩,⟨⟨(R u16 Z784 16),(R Z6823 u88 88),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7816 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u62 (R u56 Z2736 56) 62),(R Z4878 u8 8)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5379 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1091,(R Z7193 u30 30),Z1091,Z1091⟩,Z2032,Z3351⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5804 u42 42) u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1304 u90 90),(R Z7501 u88 88),(R Z1304 u90 90),(R Z1304 u90 90)⟩,Z2242,Z3733⟩,⟨⟨(R u107 Z554 107),(R Z6468 u88 88),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R Z7681 u64 64) u88 88),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,(R u113 Z2516 113),(R (R (R Z4682 u42 42) u60 60) u124 124)⟩,⟨⟨(R Z930 u90 90),(R (R Z6855 u30 30) u64 64),(R Z930 u90 90),(R Z930 u90 90)⟩,(R u43 Z1792 43),Z2807,(R (R Z4963 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z5500 u60 60) u124 124),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1130,Z7244,Z1130,Z1130⟩,(R u56 Z2066 56),Z3464⟩,⟨⟨(R Z325 u8 8),(R (R (R Z5861 u42 42) u60 60) u124 124),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1383,(R Z7567 u88 88),Z1383,Z1383⟩,(R u109 Z2314 109),Z3854⟩,⟨⟨(R Z613 u80 80),(R (R Z6599 u30 30) u64 64),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1592,(R Z7726 u64 64),Z1592,Z1592⟩,(R u113 Z2604 113),(R Z4774 u8 8)⟩,⟨⟨Z980,(R (R Z6916 u64 64) u70 70),Z980,Z980⟩,Z1869,(R u56 Z2850 56),(R Z5042 u42 42)⟩⟩,⟨⟨⟨Z161,Z5667,Z161,Z161⟩,⟨Z1158,Z7413,Z1158,Z1158⟩,(R u109 (R u107 Z2129 107) 109),Z3546⟩,⟨⟨Z346,Z6118,Z346,Z346⟩,⟨Z1408,(R Z7622 u64 64),Z1408,Z1408⟩,(R u109 Z2357 109),(R Z4030 u8 8)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z6779,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1625,(R Z7767 u64 64),Z1625,Z1625⟩,(R (R Z2679 u120 120) u124 124),(R (R (R Z4823 u8 8) u60 60) u124 124)⟩,⟨⟨Z999,(R (R Z6971 u70 70) u88 88),Z999,Z999⟩,(R u45 Z1892 45),(R u107 Z3045 107),(R (R Z5255 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5298 u42 42),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,(R Z7081 u64 64),Z1035,Z1035⟩,(R Z1993 u70 70),Z3262⟩,⟨⟨Z187,Z5769,Z187,Z187⟩,⟨Z1203,(R Z7456 u30 30),Z1203,Z1203⟩,(R u107 Z2228 107),Z3635⟩,⟨⟨Z500,Z6422,Z500,Z500⟩,⟨(R Z1460 u90 90),(R (R (R Z7659 u30 30) u64 64) u88 88),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u49 Z2495 49),Z4494⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6830 u30 30),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1756 u42 42) u50 50),Z7833,(R (R Z1756 u42 42) u50 50),(R (R Z1756 u42 42) u50 50)⟩,(R u62 Z2754 62),(R Z4888 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5394 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1096,Z7216,Z1096,Z1096⟩,Z2047,Z3357⟩,⟨⟨(R Z244 u70 70),(R (R Z5820 u60 60) u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1310 26),(R Z7513 u30 30),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u107 Z2269 107),Z3758⟩,⟨⟨Z559,(R (R Z6490 u64 64) u88 88),Z559,Z559⟩,⟨(R u29 Z1575 29),(R Z7688 u30 30),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u113 Z2549 113),Z4706⟩,⟨⟨(R Z934 u90 90),(R Z6868 u64 64),(R Z934 u90 90),(R Z934 u90 90)⟩,(R u107 Z1819 107),Z2833,Z5013⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5529 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z7264 u30 30) u64 64),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,Z2080,Z3491⟩,⟨⟨Z331,Z6008,Z331,Z331⟩,⟨Z1389,(R (R Z7577 u64 64) u88 88),Z1389,Z1389⟩,(R u109 Z2321 109),Z3873⟩,⟨⟨(R Z617 u80 80),Z6658,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1606,(R Z7737 u30 30),Z1606,Z1606⟩,(R u113 Z2614 113),(R Z4779 u8 8)⟩,⟨⟨Z986,(R Z6936 u70 70),Z986,Z986⟩,Z1878,(R u56 Z2859 56),Z5198⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5675,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1163,(R Z7423 u88 88),Z1163,Z1163⟩,Z2196,Z3574⟩,⟨⟨Z352,Z6218,Z352,Z352⟩,⟨Z1412,(R (R Z7634 u30 30) u88 88),Z1412,Z1412⟩,(R u109 (R u78 Z2364 78) 109),Z4104⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z6787,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z7781 u30 30) u64 64),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u49 Z2688 49),(R (R (R Z4846 u8 8) u60 60) u124 124)⟩,⟨⟨Z1003,(R (R (R Z6981 u64 64) u70 70) u88 88),Z1003,Z1003⟩,(R u109 Z1931 109),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R Z5271 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5311 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),(R Z7127 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2006,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z191,(R (R Z5780 u60 60) u124 124),Z191,Z191⟩,⟨(R u56 Z1216 56),Z7469,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u107 Z2233 107),Z3654⟩,⟨⟨(R u43 Z519 43),Z6438,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1464 u124 124),(R (R Z7666 u64 64) u88 88),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2508 113),(R (R Z4577 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6840,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1775,(R Z7839 u64 64),Z1775,Z1775⟩,(R (R Z2782 u120 120) u126 126),(R (R (R Z4902 u8 8) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5416 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,(R Z7227 u88 88),Z1102,Z1102⟩,Z2051,Z3378⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z5836 u60 60) u124 124),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u58 (R u26 Z1317 26) 58),Z7526,(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,(R u107 Z2275 107),Z3762⟩,⟨⟨Z589,Z6518,Z589,Z589⟩,⟨(R u29 Z1583 29),(R Z7697 u30 30),(R u29 Z1583 29),(R u29 Z1583 29)⟩,(R u113 Z2555 113),(R Z4739 u8 8)⟩,⟨⟨Z959,(R Z6877 u64 64),Z959,Z959⟩,Z1837,(R Z2837 u120 120),Z5021⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5563 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1149,(R Z7289 u64 64),Z1149,Z1149⟩,Z2088,Z3500⟩,⟨⟨Z335,(R Z6050 u70 70),Z335,Z335⟩,⟨Z1393,Z7584,Z1393,Z1393⟩,(R u109 Z2325 109),Z3880⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z6698 u64 64),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1616,(R Z7753 u64 64),Z1616,Z1616⟩,(R u56 Z2634 56),(R Z4789 u8 8)⟩,⟨⟨Z991,(R (R Z6945 u64 64) u70 70),Z991,Z991⟩,Z1882,(R u113 Z2934 113),Z5223⟩⟩,⟨⟨⟨Z175,(R (R (R Z5695 u42 42) u60 60) u124 124),Z175,Z175⟩,⟨Z1188,(R Z7430 u88 88),Z1188,Z1188⟩,(R Z2205 u122 122),Z3589⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z6306,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1416 26),(R (R Z7642 u64 64) u88 88),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u45 (R u43 Z2395 43) 45),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨(R u16 Z732 16),Z6796,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1664,(R Z7791 u30 30),Z1664,Z1664⟩,(R u113 Z2713 113),(R Z4863 u8 8)⟩,⟨⟨Z1007,(R (R Z6991 u64 64) u70 70),Z1007,Z1007⟩,Z1956,(R (R Z3235 u61 61) u64 64),Z5278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5358,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,(R Z7169 u64 64),Z1065,Z1065⟩,Z2021,Z3318⟩,⟨⟨(R u1 Z195 1),(R (R Z5793 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z7482 u64 64),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,(R u107 Z2238 107),Z3684⟩,⟨⟨(R u107 Z545 107),(R (R Z6457 u30 30) u88 88),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u61 61),(R Z7675 u88 88),(R (R (R u29 Z1489 29) u30 30) u61 61),(R (R (R u29 Z1489 29) u30 30) u61 61)⟩,(R u113 Z2512 113),(R (R Z4610 u60 60) u124 124)⟩,⟨⟨Z883,(R Z6848 u30 30),Z883,Z883⟩,⟨Z1780,(R Z7847 u64 64),Z1780,Z1780⟩,Z2787,(R Z4931 u42 42)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5475 u42 42),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,(R (R Z7237 u64 64) u88 88),Z1111,Z1111⟩,(R u56 Z2057 56),Z3432⟩,⟨⟨Z320,Z5846,Z320,Z320⟩,⟨(R u58 (R u26 Z1327 26) 58),(R Z7551 u64 64),(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,(R u45 Z2306 45),Z3823⟩,⟨⟨Z606,Z6556,Z606,Z606⟩,⟨(R u29 Z1587 29),(R (R Z7704 u30 30) u64 64),(R u29 Z1587 29),(R u29 Z1587 29)⟩,(R u49 Z2579 49),(R Z4744 u8 8)⟩,⟨⟨Z969,(R (R Z6905 u70 70) u88 88),Z969,Z969⟩,Z1856,(R u56 Z2843 56),Z5028⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5574 u42 42) u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1153,Z7406,Z1153,Z1153⟩,(R Z2098 u120 120),Z3519⟩,⟨⟨Z342,(R Z6064 u70 70),Z342,Z342⟩,⟨Z1399,(R Z7601 u30 30),Z1399,Z1399⟩,(R u45 Z2331 45),Z3884⟩,⟨⟨(R u109 Z659 109),(R (R Z6730 u64 64) u70 70),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1620 u93 93),Z7759,(R Z1620 u93 93),(R Z1620 u93 93)⟩,(R (R Z2675 u120 120) u124 124),(R Z4805 u8 8)⟩,⟨⟨Z995,(R Z6961 u70 70),Z995,Z995⟩,Z1887,(R u107 Z3037 107),Z5234⟩⟩,⟨⟨⟨Z179,Z5754,Z179,Z179⟩,⟨Z1192,Z7440,Z1192,Z1192⟩,(R u43 Z2213 43),Z3613⟩,⟨⟨(R u65 Z440 65),(R Z6346 u64 64),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1425 26),(R Z7647 u88 88),(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R u109 (R u107 Z2421 107) 109),Z4314⟩,⟨⟨(R Z774 u80 80),Z6812,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1677 u80 80) u88 88),Z7808,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,(R u113 Z2720 113),(R Z4869 u8 8)⟩,⟨⟨Z1018,(R (R Z7005 u30 30) u70 70),Z1018,Z1018⟩,Z1970,Z3241,Z5285⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5293,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1029,(R (R Z7030 u64 64) u70 70),Z1029,Z1029⟩,Z1986,Z3258⟩,⟨⟨Z184,Z5763,Z184,Z184⟩,⟨(R Z1197 u88 88),Z7449,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u43 Z2225 43),Z3618⟩,⟨⟨(R u78 Z492 78),Z6406,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1445,(R (R Z7654 u30 30) u88 88),Z1445,Z1445⟩,(R Z2484 u80 80),Z4368⟩,⟨⟨(R u16 Z787 16),(R Z6824 u88 88),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1731,(R Z7826 u64 64),Z1731,Z1731⟩,(R u62 (R u56 Z2748 56) 62),(R (R (R Z4880 u8 8) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5384 u42 42),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1093 u93 93),Z7198,(R Z1093 u93 93),(R Z1093 u93 93)⟩,Z2043,Z3352⟩,⟨⟨(R u65 Z233 65),(R (R Z5808 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z7502 u88 88),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,(R u43 Z2247 43),Z3735⟩,⟨⟨(R u107 Z556 107),(R Z6474 u88 88),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R Z7682 u88 88),Z1572,Z1572⟩,(R u113 Z2517 113),(R (R (R Z4684 u42 42) u60 60) u124 124)⟩,⟨⟨(R Z931 u90 90),Z6857,(R Z931 u90 90),(R Z931 u90 90)⟩,(R u43 Z1793 43),Z2828,(R Z4973 u42 42)⟩⟩,⟨⟨⟨Z88,(R (R Z5507 u60 60) u124 124),Z88,Z88⟩,⟨Z1139,(R Z7247 u64 64),Z1139,Z1139⟩,Z2076,Z3471⟩,⟨⟨Z328,Z5978,Z328,Z328⟩,⟨Z1385,(R Z7568 u88 88),Z1385,Z1385⟩,(R u109 Z2315 109),Z3861⟩,⟨⟨(R Z614 u80 80),(R (R Z6600 u30 30) u64 64),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1603,(R Z7729 u64 64),Z1603,Z1603⟩,(R u113 Z2605 113),(R Z4775 u8 8)⟩,⟨⟨Z983,(R Z6933 u70 70),Z983,Z983⟩,Z1870,(R u56 Z2852 56),(R (R (R Z5044 u42 42) u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5669 u60 60) u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1159,(R Z7414 u30 30),Z1159,Z1159⟩,(R u109 (R u107 Z2139 107) 109),Z3547⟩,⟨⟨Z347,Z6182,Z347,Z347⟩,⟨Z1409,(R Z7626 u64 64),Z1409,Z1409⟩,(R u109 (R u78 Z2359 78) 109),(R (R (R Z4038 u8 8) u60 60) u124 124)⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z6781 u88 88),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u16 Z1631 16),(R Z7771 u30 30),(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R (R Z2680 u120 120) u124 124),(R Z4840 u8 8)⟩,⟨⟨Z1000,(R (R Z6972 u70 70) u88 88),Z1000,Z1000⟩,(R u109 Z1918 109),(R u109 Z3143 109),Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5300 u42 42) u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),(R Z7094 u64 64),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z1994 u70 70),Z3263⟩,⟨⟨Z188,(R (R Z5771 u60 60) u124 124),Z188,Z188⟩,⟨(R u56 Z1205 56),(R Z7457 u30 30),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u107 Z2229 107),Z3641⟩,⟨⟨(R u78 Z503 78),Z6426,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z7662 u88 88),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R (R (R u49 Z2505 49) u50 50) u57 57),Z4496⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6831,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,Z7834,Z1768,Z1768⟩,Z2770,(R (R (R (R Z4891 u8 8) u42 42) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5400 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1098,Z7217,Z1098,Z1098⟩,Z2048,Z3372⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z5825 u42 42) u60 60) u124 124),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u58 (R u26 Z1311 26) 58),Z7514,(R u58 (R u26 Z1311 26) 58),(R u58 (R u26 Z1311 26) 58)⟩,(R u107 Z2270 107),Z3759⟩,⟨⟨Z565,(R (R Z6492 u64 64) u88 88),Z565,Z565⟩,⟨(R u29 Z1576 29),Z7689,(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R u113 Z2551 113),Z4708⟩,⟨⟨Z941,Z6869,Z941,Z941⟩,(R u107 Z1827 107),(R Z2834 u120 120),Z5014⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5546,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1146 u70 70),(R Z7271 u64 64),(R Z1146 u70 70),(R Z1146 u70 70)⟩,Z2082,Z3495⟩,⟨⟨Z332,(R Z6034 u70 70),Z332,Z332⟩,⟨Z1390,Z7578,Z1390,Z1390⟩,(R u109 Z2322 109),Z3874⟩,⟨⟨Z618,(R Z6672 u64 64),Z618,Z618⟩,⟨Z1607,(R (R Z7740 u30 30) u64 64),Z1607,Z1607⟩,(R u113 Z2616 113),(R (R (R Z4781 u8 8) u60 60) u124 124)⟩,⟨⟨Z988,(R (R Z6937 u30 30) u70 70),Z988,Z988⟩,Z1879,(R (R u56 Z2861 56) u64 64),(R Z5202 u42 42)⟩⟩,⟨⟨⟨Z172,(R (R Z5684 u60 60) u124 124),Z172,Z172⟩,⟨Z1185,(R Z7424 u88 88),Z1185,Z1185⟩,(R Z2202 u122 122),Z3575⟩,⟨⟨Z386,Z6298,Z386,Z386⟩,⟨Z1413,(R Z7635 u88 88),Z1413,Z1413⟩,(R u45 (R u43 Z2383 43) 45),(R (R Z4110 u60 60) u124 124)⟩,⟨⟨Z724,Z6788,Z724,Z724⟩,⟨Z1652,(R (R Z7786 u30 30) u64 64),Z1652,Z1652⟩,(R u49 Z2694 49),(R Z4859 u8 8)⟩,⟨⟨Z1004,(R Z6982 u70 70),Z1004,Z1004⟩,Z1939,Z3211,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5324 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),(R Z7136 u64 64),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2017,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z192,(R (R Z5787 u60 60) u124 124),Z192,Z192⟩,⟨(R u56 Z1219 56),Z7471,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u107 Z2234 107),Z3671⟩,⟨⟨(R u43 Z522 43),(R Z6448 u64 64),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z7672 u64 64) u88 88),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u113 Z2509 113),(R (R Z4578 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6842,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1776,(R Z7841 u64 64),Z1776,Z1776⟩,(R Z2783 u120 120),Z4928⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5451 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R Z7228 u88 88),Z1105,Z1105⟩,(R u56 Z2052 56),Z3380⟩,⟨⟨(R Z272 u14 14),(R Z5838 u42 42),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1321 26),(R Z7530 u64 64),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u107 Z2277 107),Z3763⟩,⟨⟨Z593,(R Z6530 u64 64),Z593,Z593⟩,⟨(R u29 Z1584 29),(R Z7698 u30 30),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u113 Z2558 113),(R Z4741 u8 8)⟩,⟨⟨Z960,(R Z6880 u64 64),Z960,Z960⟩,Z1849,(R Z2838 u120 120),Z5022⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5567,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1150,(R Z7291 u64 64),Z1150,Z1150⟩,Z2090,Z3501⟩,⟨⟨Z336,(R (R Z6054 u70 70) u88 88),Z336,Z336⟩,⟨Z1394,(R Z7587 u64 64),Z1394,Z1394⟩,(R u109 Z2326 109),Z3881⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z6722 u30 30) u70 70),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1617,Z7754,Z1617,Z1617⟩,(R u56 Z2647 56),(R Z4794 u8 8)⟩,⟨⟨Z992,(R (R Z6958 u64 64) u70 70),Z992,Z992⟩,Z1884,(R u113 Z2937 113),Z5225⟩⟩,⟨⟨⟨Z176,(R (R Z5699 u60 60) u124 124),Z176,Z176⟩,⟨Z1189,(R (R Z7433 u64 64) u88 88),Z1189,Z1189⟩,(R Z2206 u122 122),Z3591⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z6310,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1418,(R (R Z7643 u30 30) u88 88),Z1418,Z1418⟩,(R u109 (R u107 Z2409 107) 109),Z4294⟩,⟨⟨Z750,Z6800,Z750,Z750⟩,⟨(R (R Z1672 u80 80) u88 88),(R (R Z7793 u30 30) u64 64),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,(R u113 Z2714 113),(R (R (R Z4865 u8 8) u60 60) u124 124)⟩,⟨⟨Z1008,(R (R Z6992 u30 30) u70 70),Z1008,Z1008⟩,Z1959,(R Z3236 u64 64),Z5280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5360 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1071,(R Z7190 u88 88),Z1071,Z1071⟩,Z2022,Z3320⟩,⟨⟨(R u1 Z200 1),(R Z5796 u42 42),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1296,(R Z7485 u64 64),Z1296,Z1296⟩,(R u107 Z2239 107),Z3686⟩,⟨⟨(R u107 Z547 107),(R (R Z6458 u30 30) u88 88),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u61 61),(R (R Z7677 u64 64) u88 88),(R (R (R u29 Z1490 29) u30 30) u61 61),(R (R (R u29 Z1490 29) u30 30) u61 61)⟩,(R u113 Z2513 113),(R (R Z4612 u60 60) u124 124)⟩,⟨⟨(R u26 Z894 26),(R Z6850 u30 30),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1781,(R Z7850 u64 64),Z1781,Z1781⟩,(R u56 Z2795 56),(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5483,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z7238,Z1114,Z1114⟩,Z2060,Z3433⟩,⟨⟨(R Z321 u8 8),(R (R Z5851 u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1360,Z7557,Z1360,Z1360⟩,(R u45 Z2310 45),Z3829⟩,⟨⟨Z607,(R Z6568 u64 64),Z607,Z607⟩,⟨(R u29 Z1588 29),Z7708,(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u49 Z2588 49),(R Z4746 u8 8)⟩,⟨⟨Z970,(R Z6906 u70 70),Z970,Z970⟩,Z1858,(R u56 Z2844 56),Z5031⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5578 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,(R Z7410 u64 64),Z1154,Z1154⟩,(R Z2099 u120 120),Z3521⟩,⟨⟨Z343,(R Z6086 u70 70),Z343,Z343⟩,⟨Z1400,(R (R Z7604 u30 30) u64 64),Z1400,Z1400⟩,(R u62 (R u45 Z2332 45) 62),Z3885⟩,⟨⟨(R u78 Z703 78),Z6742,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1621 u93 93),(R Z7762 u64 64),(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R (R Z2676 u120 120) u124 124),(R Z4806 u8 8)⟩,⟨⟨Z996,(R (R Z6962 u30 30) u70 70),Z996,Z996⟩,Z1888,(R u107 Z3041 107),Z5248⟩⟩,⟨⟨⟨Z180,(R Z5755 u42 42),Z180,Z180⟩,⟨Z1193,(R Z7443 u64 64),Z1193,Z1193⟩,(R u43 Z2216 43),Z3614⟩,⟨⟨(R u65 Z446 65),(R Z6348 u64 64),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1427 26),(R Z7648 u88 88),(R u26 Z1427 26),(R u26 Z1427 26)⟩,Z2435,Z4322⟩,⟨⟨(R Z775 u80 80),(R Z6817 u64 64),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7809,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2725 113),(R Z4871 u8 8)⟩,⟨⟨Z1019,(R (R (R Z7008 u30 30) u64 64) u70 70),Z1019,Z1019⟩,Z1972,Z3242,Z5287⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5295 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1030,(R (R Z7033 u64 64) u70 70),Z1030,Z1030⟩,(R Z1991 u70 70),Z3260⟩,⟨⟨Z185,(R (R Z5765 u60 60) u124 124),Z185,Z185⟩,⟨(R Z1198 u88 88),(R Z7452 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u107 Z2226 107),Z3632⟩,⟨⟨(R u78 Z496 78),Z6410,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1447,(R (R Z7655 u30 30) u88 88),Z1447,Z1447⟩,(R Z2485 u80 80),Z4402⟩,⟨⟨(R u16 Z796 16),(R (R Z6828 u64 64) u88 88),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1754 u50 50),(R Z7829 u64 64),(R Z1754 u50 50),(R Z1754 u50 50)⟩,(R u62 (R u56 Z2749 56) 62),(R Z4884 u8 8)⟩⟩,⟨⟨⟨Z35,(R (R Z5387 u60 60) u124 124),Z35,Z35⟩,⟨(R Z1094 u93 93),(R Z7201 u64 64),(R Z1094 u93 93),(R Z1094 u93 93)⟩,Z2044,Z3353⟩,⟨⟨(R u65 Z237 65),(R (R Z5815 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1306 u93 93),(R Z7507 u88 88),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u43 Z2249 43),Z3739⟩,⟨⟨(R u107 Z557 107),(R Z6477 u88 88),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1573 29),(R (R Z7684 u64 64) u88 88),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u113 Z2518 113),(R (R Z4698 u60 60) u124 124)⟩,⟨⟨Z932,(R Z6862 u64 64),Z932,Z932⟩,(R u107 Z1815 107),Z2831,(R (R Z4976 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5522,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1142 u70 70) u88 88),Z7253,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,Z2077,Z3488⟩,⟨⟨Z329,(R Z5982 u88 88),Z329,Z329⟩,⟨Z1387,(R (R Z7569 u30 30) u88 88),Z1387,Z1387⟩,(R u109 Z2316 109),Z3866⟩,⟨⟨Z615,(R Z6628 u64 64),Z615,Z615⟩,⟨Z1604,(R Z7731 u64 64),Z1604,Z1604⟩,(R u113 Z2612 113),(R Z4776 u8 8)⟩,⟨⟨Z984,(R (R Z6934 u70 70) u88 88),Z984,Z984⟩,Z1875,(R u56 Z2853 56),(R (R Z5048 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5671,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1160,Z7419,Z1160,Z1160⟩,(R u109 (R u107 Z2140 107) 109),Z3550⟩,⟨⟨Z348,(R Z6186 u88 88),Z348,Z348⟩,⟨Z1410,(R Z7629 u64 64),Z1410,Z1410⟩,(R u109 Z2360 109),(R (R (R Z4040 u8 8) u60 60) u124 124)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z6784 u30 30),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u16 Z1633 16),(R Z7772 u30 30),(R u16 Z1633 16),(R u16 Z1633 16)⟩,Z2681,(R Z4842 u8 8)⟩,⟨⟨Z1001,(R (R (R Z6973 u30 30) u70 70) u88 88),Z1001,Z1001⟩,(R u109 Z1925 109),(R u109 Z3145 109),Z5269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5304 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1037 u88 88),(R (R Z7117 u64 64) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R Z1995 u70 70),Z3300⟩,⟨⟨Z189,(R Z5774 u42 42),Z189,Z189⟩,⟨(R u56 Z1210 56),(R (R Z7460 u30 30) u64 64),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u107 Z2230 107),Z3652⟩,⟨⟨(R Z509 u90 90),Z6430,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z7663 u88 88),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u113 Z2506 113),Z4570⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6833,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,(R Z7836 u64 64),Z1770,Z1770⟩,Z2779,(R (R (R Z4895 u8 8) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5405 u42 42) u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1099,Z7223,Z1099,Z1099⟩,Z2049,Z3373⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z5829 u60 60) u124 124),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1315 26),(R Z7521 u64 64),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u107 Z2272 107),Z3760⟩,⟨⟨(R u16 Z576 16),Z6494,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1577,Z7693,Z1577,Z1577⟩,(R u113 Z2552 113),(R Z4734 u8 8)⟩,⟨⟨Z957,Z6870,Z957,Z957⟩,(R u107 Z1828 107),(R Z2835 u120 120),(R Z5015 u42 42)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5550,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z7282 u64 64),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,Z2084,Z3496⟩,⟨⟨Z333,(R Z6042 u70 70),Z333,Z333⟩,⟨Z1391,(R Z7579 u30 30),Z1391,Z1391⟩,(R u109 Z2323 109),Z3875⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6673,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1608,Z7744,Z1608,Z1608⟩,(R u113 Z2617 113),(R Z4783 u8 8)⟩,⟨⟨Z989,(R Z6939 u70 70),Z989,Z989⟩,Z1880,(R (R u56 Z2865 56) u64 64),(R (R Z5205 u60 60) u124 124)⟩⟩,⟨⟨⟨Z173,(R (R Z5690 u60 60) u124 124),Z173,Z173⟩,⟨Z1186,(R (R Z7425 u30 30) u88 88),Z1186,Z1186⟩,Z2203,Z3583⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z6302 u88 88),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1414 26),(R Z7637 u88 88),(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u45 (R u43 Z2393 43) 45),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R u16 Z726 16),(R Z6792 u64 64),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1655,(R Z7787 u30 30),Z1655,Z1655⟩,(R u113 Z2708 113),(R Z4860 u8 8)⟩,⟨⟨Z1005,(R (R Z6983 u30 30) u70 70),Z1005,Z1005⟩,Z1943,(R (R Z3232 u61 61) u64 64),(R (R Z5274 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5335,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z7144 u30 30) u64 64),Z1042,Z1042⟩,Z2018,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z193,Z5789,Z193,Z193⟩,⟨(R Z1222 u8 8),(R Z7478 u64 64),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u107 Z2235 107),Z3680⟩,⟨⟨(R u43 Z531 43),(R Z6454 u88 88),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1477 29),(R Z7673 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2510 113),(R (R Z4579 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6843,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,Z7843,Z1778,Z1778⟩,(R (R Z2784 u120 120) u126 126),Z4929⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5470 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,(R Z7233 u88 88),Z1107,Z1107⟩,Z2054,Z3382⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R (R Z5840 u42 42) u60 60) u124 124),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u58 (R u26 Z1322 26) 58),(R Z7531 u30 30),(R u58 (R u26 Z1322 26) 58),(R u58 (R u26 Z1322 26) 58)⟩,(R Z2294 u124 124),Z3765⟩,⟨⟨Z594,(R Z6532 u64 64),Z594,Z594⟩,⟨(R u29 Z1585 29),(R Z7700 u30 30),(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R Z2574 u122 122),(R Z4742 u8 8)⟩,⟨⟨Z967,(R (R Z6900 u64 64) u70 70),Z967,Z967⟩,Z1850,Z2839,(R Z5023 u42 42)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5569 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1151,(R Z7399 u88 88),Z1151,Z1151⟩,Z2093,Z3505⟩,⟨⟨Z340,(R Z6058 u70 70),Z340,Z340⟩,⟨Z1395,Z7593,Z1395,Z1395⟩,(R u109 Z2327 109),Z3882⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z6724 u70 70),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1618,Z7755,Z1618,Z1618⟩,Z2664,(R (R (R Z4796 u8 8) u60 60) u124 124)⟩,⟨⟨Z993,(R (R Z6959 u70 70) u88 88),Z993,Z993⟩,Z1885,(R Z2942 u122 122),(R Z5229 u42 42)⟩⟩,⟨⟨⟨Z177,Z5701,Z177,Z177⟩,⟨Z1190,Z7434,Z1190,Z1190⟩,(R u43 Z2210 43),Z3593⟩,⟨⟨(R u65 Z434 65),Z6334,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,(R Z7644 u88 88),Z1419,Z1419⟩,(R u109 (R u107 Z2419 107) 109),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R Z772 u80 80),Z6801,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z7795 u30 30) u64 64),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,(R u113 Z2718 113),(R Z4867 u8 8)⟩,⟨⟨Z1009,(R Z6997 u70 70),Z1009,Z1009⟩,Z1962,Z3238,(R (R Z5282 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5376 u42 42),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1089 u93 93),Z7191,(R Z1089 u93 93),(R Z1089 u93 93)⟩,Z2025,Z3322⟩,⟨⟨(R u1 Z206 1),Z5797,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z7487 u64 64),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,(R u107 Z2240 107),Z3719⟩,⟨⟨(R u107 Z548 107),(R (R Z6459 u30 30) u88 88),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R u29 Z1491 29) u30 30) u61 61),(R Z7678 u88 88),(R (R (R u29 Z1491 29) u30 30) u61 61),(R (R (R u29 Z1491 29) u30 30) u61 61)⟩,(R u113 Z2514 113),(R (R Z4640 u60 60) u124 124)⟩,⟨⟨(R Z906 u50 50),(R Z6851 u30 30),(R Z906 u50 50),(R Z906 u50 50)⟩,Z1782,(R u56 Z2796 56),Z4942⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5491 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,(R Z7239 u30 30),Z1126,Z1126⟩,(R u56 Z2061 56),Z3460⟩,⟨⟨(R Z322 u8 8),(R (R (R Z5854 u42 42) u60 60) u124 124),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1381,(R Z7560 u64 64),Z1381,Z1381⟩,(R (R u45 Z2312 45) u61 61),Z3830⟩,⟨⟨Z611,(R (R Z6597 u30 30) u64 64),Z611,Z611⟩,⟨Z1590,(R Z7711 u64 64),Z1590,Z1590⟩,(R u113 Z2602 113),(R (R (R Z4748 u8 8) u60 60) u124 124)⟩,⟨⟨Z971,(R Z6907 u70 70),Z971,Z971⟩,Z1859,(R u56 Z2846 56),(R (R Z5033 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,Z5580,Z139,Z139⟩,⟨Z1155,(R Z7411 u88 88),Z1155,Z1155⟩,(R Z2100 u120 120),Z3524⟩,⟨⟨Z344,(R (R Z6098 u64 64) u70 70),Z344,Z344⟩,⟨Z1403,(R Z7611 u64 64),Z1403,Z1403⟩,(R u62 (R u45 Z2337 45) 62),(R Z3982 u8 8)⟩,⟨⟨(R u78 Z716 78),Z6758,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R Z1622 u93 93),Z7763,(R Z1622 u93 93),(R Z1622 u93 93)⟩,(R Z2677 u120 120),(R (R (R Z4810 u8 8) u60 60) u124 124)⟩,⟨⟨Z997,(R Z6967 u70 70),Z997,Z997⟩,Z1889,(R u107 Z3042 107),Z5249⟩⟩,⟨⟨⟨Z181,Z5756,Z181,Z181⟩,⟨Z1194,(R Z7444 u30 30),Z1194,Z1194⟩,(R u43 Z2217 43),Z3615⟩,⟨⟨Z455,Z6350,Z455,Z455⟩,⟨Z1430,(R (R Z7651 u64 64) u88 88),Z1430,Z1430⟩,(R Z2456 u64 64),Z4338⟩,⟨⟨Z776,(R Z6819 u88 88),Z776,Z776⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7812,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2726 113),(R (R (R Z4873 u8 8) u60 60) u124 124)⟩,⟨⟨Z1023,(R (R Z7015 u64 64) u70 70),Z1023,Z1023⟩,Z1975,Z3244,(R (R Z5289 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5297,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,(R (R Z7035 u64 64) u70 70),Z1031,Z1031⟩,(R Z1992 u70 70),Z3261⟩,⟨⟨Z186,(R Z5768 u42 42),Z186,Z186⟩,⟨(R Z1199 u88 88),(R Z7453 u30 30),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u107 Z2227 107),Z3633⟩,⟨⟨(R u78 Z498 78),Z6418,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1456,(R (R Z7656 u30 30) u88 88),Z1456,Z1456⟩,(R Z2486 u80 80),Z4478⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z6829,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R (R Z1755 u42 42) u50 50),(R Z7831 u64 64),(R (R Z1755 u42 42) u50 50),(R (R Z1755 u42 42) u50 50)⟩,(R u56 Z2750 56),(R (R (R Z4886 u8 8) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5391 u42 42),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R Z7214 u64 64),Z1095,Z1095⟩,Z2046,Z3355⟩,⟨⟨(R u65 Z239 65),Z5818,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1309 26),(R (R Z7511 u64 64) u88 88),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u43 Z2251 43),Z3756⟩,⟨⟨(R u107 Z558 107),(R Z6478 u88 88),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1574 29),(R (R Z7686 u64 64) u88 88),(R u29 Z1574 29),(R u29 Z1574 29)⟩,(R u113 Z2521 113),(R (R Z4700 u60 60) u124 124)⟩,⟨⟨(R Z933 u90 90),Z6863,(R Z933 u90 90),(R Z933 u90 90)⟩,(R u107 Z1818 107),Z2832,(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5527,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z7256 u64 64),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,Z2079,Z3489⟩,⟨⟨Z330,Z6006,Z330,Z330⟩,⟨Z1388,(R Z7574 u88 88),Z1388,Z1388⟩,(R u109 Z2317 109),Z3868⟩,⟨⟨(R Z616 u80 80),(R Z6652 u64 64),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1605,(R Z7733 u30 30),Z1605,Z1605⟩,(R u113 Z2613 113),(R Z4777 u8 8)⟩,⟨⟨Z985,(R Z6935 u70 70),Z985,Z985⟩,Z1876,(R u56 Z2856 56),(R (R Z5055 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5674 u42 42),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1161,(R Z7422 u64 64),Z1161,Z1161⟩,(R u109 (R u107 Z2141 107) 109),Z3572⟩,⟨⟨Z349,Z6206,Z349,Z349⟩,⟨Z1411,(R Z7633 u88 88),Z1411,Z1411⟩,(R u109 (R u78 Z2362 78) 109),Z4102⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z6786,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u16 Z1642 16),(R (R Z7775 u30 30) u64 64),(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R u49 Z2682 49),(R Z4844 u8 8)⟩,⟨⟨Z1002,(R (R Z6978 u70 70) u88 88),Z1002,Z1002⟩,(R u109 Z1930 109),(R (R Z3153 u93 93) u126 126),Z5270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5306,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1038 u88 88),(R Z7119 u30 30),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z1996,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z190,(R (R (R Z5776 u42 42) u60 60) u124 124),Z190,Z190⟩,⟨(R u56 Z1214 56),(R Z7467 u64 64),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u107 Z2232 107),Z3653⟩,⟨⟨Z512,Z6434,Z512,Z512⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z7664 u88 88),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u113 Z2507 113),Z4572⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6838 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z7837,Z1772,Z1772⟩,(R (R Z2781 u120 120) u126 126),(R Z4897 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5409 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,(R Z7226 u64 64),Z1101,Z1101⟩,Z2050,Z3375⟩,⟨⟨(R Z270 u8 8),Z5831,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u58 (R u26 Z1316 26) 58),Z7523,(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,(R u107 Z2273 107),Z3761⟩,⟨⟨(R u16 Z582 16),Z6506,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1578,(R Z7696 u64 64),Z1578,Z1578⟩,(R u113 Z2554 113),(R Z4735 u8 8)⟩,⟨⟨Z958,Z6871,Z958,Z958⟩,Z1833,(R Z2836 u120 120),(R (R Z5018 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5561,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R Z7286 u64 64),Z1148,Z1148⟩,Z2086,Z3498⟩,⟨⟨Z334,(R Z6044 u70 70),Z334,Z334⟩,⟨Z1392,Z7580,Z1392,Z1392⟩,(R u109 Z2324 109),Z3878⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z6686 u64 64),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1615,(R Z7747 u64 64),Z1615,Z1615⟩,Z2626,(R Z4787 u8 8)⟩,⟨⟨Z990,(R Z6942 u70 70),Z990,Z990⟩,Z1881,(R u113 Z2930 113),(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨Z174,(R Z5693 u42 42),Z174,Z174⟩,⟨Z1187,(R Z7429 u88 88),Z1187,Z1187⟩,(R Z2204 u122 122),Z3585⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z6304 u88 88),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1415 26),(R Z7639 u88 88),(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u45 (R u43 Z2394 43) 45),Z4234⟩,⟨⟨(R u16 Z727 16),(R Z6794 u88 88),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1658,(R (R Z7790 u30 30) u64 64),Z1658,Z1658⟩,(R u113 Z2712 113),(R Z4861 u8 8)⟩,⟨⟨Z1006,(R Z6988 u70 70),Z1006,Z1006⟩,Z1950,(R (R Z3234 u61 61) u64 64),Z5276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5337 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),Z7167,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2020,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z194,Z5791,Z194,Z194⟩,⟨Z1254,Z7479,Z1254,Z1254⟩,(R u107 Z2237 107),Z3682⟩,⟨⟨(R u107 Z542 107),(R Z6456 u88 88),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u61 61),(R Z7674 u88 88),(R (R (R u29 Z1488 29) u30 30) u61 61),(R (R (R u29 Z1488 29) u30 30) u61 61)⟩,(R u113 Z2511 113),(R (R Z4580 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6847 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R Z7845 u64 64),Z1779,Z1779⟩,(R (R Z2786 u120 120) u126 126),Z4930⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5473,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z7234 u88 88),Z1108,Z1108⟩,(R u56 Z2055 56),Z3388⟩,⟨⟨Z300,(R (R Z5844 u60 60) u124 124),Z300,Z300⟩,⟨(R u58 (R u26 Z1323 26) 58),(R (R Z7538 u30 30) u64 64),(R u58 (R u26 Z1323 26) 58),(R u58 (R u26 Z1323 26) 58)⟩,(R u45 Z2301 45),Z3767⟩,⟨⟨Z605,Z6554,Z605,Z605⟩,⟨(R u29 Z1586 29),(R Z7702 u30 30),(R u29 Z1586 29),(R u29 Z1586 29)⟩,Z2575,(R Z4743 u8 8)⟩,⟨⟨Z968,(R Z6902 u70 70),Z968,Z968⟩,Z1853,(R u56 Z2841 56),(R (R Z5026 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5572 u42 42),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1152,Z7401,Z1152,Z1152⟩,(R Z2096 u120 120),Z3517⟩,⟨⟨Z341,(R Z6062 u70 70),Z341,Z341⟩,⟨Z1397,(R Z7596 u64 64),Z1397,Z1397⟩,(R u109 Z2328 109),Z3883⟩,⟨⟨(R u109 Z657 109),(R Z6725 u70 70),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1619 u93 93),(R Z7758 u64 64),(R Z1619 u93 93),(R Z1619 u93 93)⟩,Z2670,(R Z4798 u8 8)⟩,⟨⟨Z994,(R Z6960 u70 70),Z994,Z994⟩,Z1886,(R u43 Z3018 43),(R (R Z5232 u60 60) u124 124)⟩⟩,⟨⟨⟨Z178,(R (R Z5706 u60 60) u124 124),Z178,Z178⟩,⟨Z1191,(R Z7435 u30 30),Z1191,Z1191⟩,(R u43 Z2212 43),Z3595⟩,⟨⟨(R u65 Z437 65),Z6336,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1424 26),(R Z7646 u88 88),(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R u109 (R u107 Z2420 107) 109),(R (R Z4304 u60 60) u124 124)⟩,⟨⟨(R Z773 u80 80),(R Z6805 u64 64),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1676 u80 80) u88 88),Z7804,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,(R u113 Z2719 113),(R Z4868 u8 8)⟩,⟨⟨Z1017,(R (R Z7000 u64 64) u70 70),Z1017,Z1017⟩,Z1964,Z3239,Z5284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5377,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1090 u93 93),Z7192,(R Z1090 u93 93),(R Z1090 u93 93)⟩,Z2028,Z3337⟩,⟨⟨(R u65 Z231 65),(R (R Z5799 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1302 u90 90) u93 93),Z7490,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,(R u107 Z2241 107),Z3722⟩,⟨⟨(R u107 Z551 107),(R Z6466 u88 88),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u78 Z1559 78),(R Z7679 u88 88),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2515 113),(R (R Z4664 u60 60) u124 124)⟩,⟨⟨Z921,(R Z6852 u30 30),Z921,Z921⟩,(R u43 Z1789 43),(R u56 Z2797 56),(R (R Z4949 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5496 u42 42) u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,Z7240,Z1128,Z1128⟩,(R u56 Z2063 56),Z3462⟩,⟨⟨(R Z323 u8 8),(R Z5856 u42 42),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1382,(R Z7563 u64 64),Z1382,Z1382⟩,(R u109 Z2313 109),Z3831⟩,⟨⟨(R Z612 u80 80),(R (R Z6598 u30 30) u64 64),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1591,(R Z7722 u64 64),Z1591,Z1591⟩,(R u113 Z2603 113),(R Z4768 u8 8)⟩,⟨⟨Z979,(R Z6913 u70 70),Z979,Z979⟩,Z1862,(R u56 Z2847 56),(R (R Z5039 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5585 u60 60) u124 124),Z141,Z141⟩,⟨Z1156,Z7412,Z1156,Z1156⟩,(R Z2101 u120 120),Z3545⟩,⟨⟨Z345,(R (R Z6100 u64 64) u70 70),Z345,Z345⟩,⟨Z1407,(R Z7617 u64 64),Z1407,Z1407⟩,(R u109 Z2356 109),(R Z3990 u8 8)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z6763 u64 64),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R Z1624 u93 93),(R Z7765 u64 64),(R Z1624 u93 93),(R Z1624 u93 93)⟩,(R Z2678 u124 124),(R Z4821 u8 8)⟩,⟨⟨Z998,(R (R Z6970 u64 64) u70 70),Z998,Z998⟩,Z1890,(R u107 Z3044 107),Z5253⟩⟩,⟨⟨⟨Z182,(R (R Z5758 u60 60) u124 124),Z182,Z182⟩,⟨(R Z1195 u88 88),Z7445,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u43 Z2222 43),Z3616⟩,⟨⟨Z459,(R Z6400 u64 64),Z459,Z459⟩,⟨(R Z1438 u60 60),(R (R Z7652 u30 30) u88 88),(R Z1438 u60 60),(R Z1438 u60 60)⟩,Z2478,(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R u16 Z783 16),(R (R Z6820 u30 30) u88 88),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7814 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2734,(R Z4876 u8 8)⟩,⟨⟨Z1024,(R (R Z7021 u64 64) u70 70),Z1024,Z1024⟩,Z1981,Z3246,Z5291⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20310 ok20310)
