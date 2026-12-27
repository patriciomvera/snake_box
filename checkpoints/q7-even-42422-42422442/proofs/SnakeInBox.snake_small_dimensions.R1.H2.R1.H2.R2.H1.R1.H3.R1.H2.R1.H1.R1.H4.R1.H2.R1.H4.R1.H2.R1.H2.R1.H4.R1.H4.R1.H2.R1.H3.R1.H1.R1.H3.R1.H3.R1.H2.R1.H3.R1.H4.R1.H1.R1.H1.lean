import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s40514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 1098968479770247204) (lf 57349)) (node (lf 7969822190145161576596) (lf 918813493921284112) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1423172670513905708) (lf 9371846808334429126708) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1007699) (lf 1071979319209607224) (lf 1007699) (lf 1007699))) (node (node (lf 4899151881) (lf 3490135) (lf 130852622024812) (lf 4899151881)) (node (lf 125906229436549) (lf 9371657641756916432920) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 8265060189303468556360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 6272631650169745866760) (lf 1876163) (lf 1876163))) (node (node (lf 9731956875) (lf 1008913528579162128) (lf 828753598149492774) (lf 9731956875)) (node (lf 12819243179) (lf 837768490630152220) (lf 12819243179) (lf 12819243179)) (node (lf 100344827939109294114947084) (lf 127557509955598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485263) (lf 828750301762093068) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 1144013272338382900) (lf 1044939579100479538) (lf 1220629)) (node (lf 3557072917) (lf 139648580960286) (lf 3557072917) (lf 3557072917)) (node (lf 679955) (lf 140751649669156) (lf 679955) (lf 679955)) (node (lf 140754267570396) (lf 140748226936846) (lf 140754267570396) (lf 140754267570396)))) (node (node (node (lf 1597575) (lf 3227943) (lf 855777398426681386) (lf 1597575)) (node (lf 1946378261) (lf 9371756716550672252944) (lf 1946378261) (lf 1946378261)) (node (lf 12819325087) (lf 139650862661696) (lf 12819325087) (lf 12819325087)) (node (lf 1728667) (lf 116012436258896) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 3309923) (lf 1044928583044513828) (lf 1006739467)) (node (lf 3288637449) (lf 109961363914776) (lf 3288637449) (lf 3288637449)) (node (lf 12101460473106039095364) (lf 950352988990685192) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7852564549) (lf 765686710691774472) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898509) (lf 918841536568459288) (lf 1153019372550635562) (lf 44531361898509)) (node (lf 16040583335) (lf 864793387331960860) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465414) (lf 950367283447365652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 1153011673955860492) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235091) (lf 17046683683) (lf 127556100390974) (lf 117108257235091)) (node (lf 1098979476296319124) (lf 9371864810638310735902) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8117540287063797563540) (lf 1071979318001647654) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445881521099734106334) (lf 738678309751390228) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 936846589766008882) (lf 4630683653)) (node (lf 8191210140627843104918) (lf 8265006115321614434320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288670369) (lf 7600923351756606799930) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810645) (lf 17181696108) (lf 1810645) (lf 1810645))) (node (node (lf 24740957921293) (lf 3252619) (lf 9002812838871671652388) (lf 24740957921293)) (node (lf 15772115115) (lf 7822284261949826400280) (lf 15772115115) (lf 15772115115)) (node (lf 128106595131529) (lf 140752454746120) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 8781478916191355863048) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697059469) (lf 112163272884252) (lf 140748897746986) (lf 114908697059469)) (node (lf 532529) (lf 1008916274136809500) (lf 532529) (lf 532529)) (node (lf 53331750412361) (lf 116010826072120) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443547829) (lf 792710507479302156) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080563207) (lf 954870336271843392) (lf 140753462165614) (lf 2080563207)) (node (lf 105565532881048) (lf 8264979109117012951084) (lf 105565532881048) (lf 105565532881048)) (node (lf 2023641) (lf 140751649718314) (lf 2023641) (lf 2023641)) (node (lf 3318163) (lf 9002749779680795328532) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3244363) (lf 104464342941758) (lf 2617368583)) (node (lf 1008911880453079192) (lf 864774695634042904) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042086981) (lf 7527172407557188288576) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441489) (lf 7010402333927667777544) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112711552868493) (lf 3506559) (lf 1153035864822644772) (lf 112711552868493)) (node (lf 7315267629) (lf 864777994168942620) (lf 7315267629) (lf 7315267629)) (node (lf 13893214411) (lf 127557509939212) (lf 13893214411) (lf 13893214411)) (node (lf 8255299691) (lf 720654015100207116) (lf 8255299691) (lf 8255299691))) (node (node (lf 114910844690577) (lf 1144003926154002462) (lf 1044942877501194288) (lf 114910844690577)) (node (lf 1089970077883973778) (lf 9371720695450234617886) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912858317001) (lf 950352990869733412) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056315) (lf 882782500026875916) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462613) (lf 1144030866671910996) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126004372998078634) (lf 123157382692916) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288969) (lf 950363986925699122) (lf 6510288969) (lf 6510288969)) (node (lf 3522833) (lf 1153025968144105492) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 90119) (lf 3440927) (lf 801732003874881574) (lf 90119)) (node (lf 1269787) (lf 6641539514444890226704) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 105565599039546) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 950373883335802942) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187370119) (lf 3473755) (lf 6272640672762163413028) (lf 110511187370119)) (node (lf 1026919682161262724) (lf 7379472332187444281368) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4899528711) (lf 8265096221399022469198) (lf 4899528711) (lf 4899528711)) (node (lf 1892547) (lf 1044925282630533128) (lf 1892547) (lf 1892547))) (node (node (lf 10671497359) (lf 734173610880778264) (lf 1044949473899970598) (lf 10671497359)) (node (lf 11879637135) (lf 927840484519739420) (lf 11879637135) (lf 11879637135)) (node (lf 112713566560397) (lf 140752454795278) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 87970326347788) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801122323) (lf 12885426211) (lf 1044939579503132728) (lf 46732801122323)) (node (lf 101716973740197) (lf 7600896314765679738910) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 950357389050527782) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 6789194530728616263694) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3162411) (lf 140748898172970) (lf 1335443)) (node (lf 34636696838159) (lf 112159850332176) (lf 34636696838159) (lf 34636696838159)) (node (lf 1144019871287689374) (lf 139651399532616) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9224371956932425629850) (lf 1098994321514725456) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9597722763) (lf 3309933) (lf 7010555471708161441828) (lf 9597722763)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039078920) (lf 828737103797354504) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15638241477) (lf 1044931879700398088) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175837705) (lf 107212987154460) (lf 8781478934883053535274) (lf 26939175837705)) (node (lf 1071961176731369638) (lf 954865381221548060) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644899552838074382) (lf 1071972719723921428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 6494019602851450667020) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136316053) (lf 878307492936286266) (lf 127556503044164) (lf 117110136316053)) (node (lf 4362543157) (lf 102266124582956) (lf 4362543157) (lf 4362543157)) (node (lf 729159) (lf 1004399485335765034) (lf 729159) (lf 729159)) (node (lf 9408965512754617893054) (lf 828750302298963988) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 1098976176351641650) (lf 11074084997)) (node (lf 88521357598865) (lf 7822320286348798918672) (lf 88521357598865) (lf 88521357598865)) (node (lf 869299194036617376) (lf 7527172404258653405242) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1040479) (lf 720652915320127496) (lf 1040479) (lf 1040479))) (node (node (lf 42334217805837) (lf 3449251) (lf 828752498637864996) (lf 42334217805837)) (node (lf 3288703019) (lf 7822320290746845429784) (lf 3288703019) (lf 3288703019)) (node (lf 128107668906121) (lf 950350790235832332) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 1044939576281907208) (lf 15503777959) (lf 15503777959))) (node (node (lf 97317584773263) (lf 123156241842204) (lf 801737497943359536) (lf 97317584773263)) (node (lf 11879686289) (lf 1008918473160097820) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412305) (lf 116012436684880) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 1044932979480477708) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 1008913531800387648) (lf 10671546515) (lf 10671546515)) (node (lf 8254906427) (lf 7822320301741961707564) (lf 8254906427) (lf 8254906427)) (node (lf 1728663) (lf 950360688256548912) (lf 1728663) (lf 1728663)) (node (lf 3178761) (lf 6567833605142233874452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3539277) (lf 107762877825092) (lf 13355786375)) (node (lf 303139) (lf 954846689523630104) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 9371846814931498893376) (lf 117111747322053) (lf 117111747322053)) (node (lf 8302034753247350751392) (lf 7674512142180183867400) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7527046280383705464964) (lf 107212047613968) (lf 140753058955300) (lf 7527046280383705464964)) (node (lf 59926403915789) (lf 1008893184392282140) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 140751649472524) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 7674485122781442850828) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638256168252850316) (lf 11543273516) (lf 1153035865627951152) (lf 7674638256168252850316)) (node (lf 3825639475) (lf 7379508364282998194206) (lf 3825639475) (lf 3825639475)) (node (lf 114912858284177) (lf 950360687451242532) (lf 114912858284177) (lf 114912858284177)) (node (lf 2056435) (lf 1153035863212032012) (lf 2056435) (lf 2056435))) (node (node (lf 88520954912905) (lf 6641512492847125954576) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 7527109350565335220276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973286937) (lf 116010422992946) (lf 5973286937) (lf 5973286937)) (node (lf 3277077) (lf 140753058824212) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 127554490204198) (lf 1106053)) (node (lf 3959660571) (lf 94567664025616) (lf 3959660571) (lf 3959660571)) (node (lf 69823216705567) (lf 116560715481146) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056413) (lf 1071972722542493758) (lf 2056413) (lf 2056413))) (node (node (lf 110511187435657) (lf 3408225) (lf 747687705345048612) (lf 110511187435657)) (node (lf 126455045701766) (lf 6862999526919656341528) (lf 126455045701766) (lf 126455045701766)) (node (lf 13490512007) (lf 1004379691844468744) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 7674593206973476683784) (lf 1925283) (lf 1925283))) (node (node (lf 13892706443) (lf 10201096216) (lf 140753058971686) (lf 13892706443)) (node (lf 16040468623) (lf 12482723868) (lf 16040468623) (lf 16040468623)) (node (lf 990906280989769924) (lf 1004393986301149204) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449976913) (lf 6272631652368769122316) (lf 7449976913) (lf 7449976913))) (node (node (lf 46732801155093) (lf 13423370312) (lf 8781587028970692018232) (lf 46732801155093)) (node (lf 134702322573477) (lf 7379562407478526738462) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 950367284655325222) (lf 64327135043605) (lf 64327135043605)) (node (lf 14093884494345342271550) (lf 7674674275065304383502) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 872488965) (lf 3309867) (lf 882802294725836848) (lf 872488965)) (node (lf 10551960982613777367054) (lf 139647641436176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362543153) (lf 116562057658446) (lf 4362543153) (lf 4362543153)) (node (lf 6510321693) (lf 130857453862995) (lf 6510321693) (lf 6510321693))) (node (node (lf 10403045515) (lf 3441009) (lf 792723701618835492) (lf 10403045515)) (node (lf 90068884532266470469812234) (lf 7527109335172172431384) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035271) (lf 950363984107126792) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 7674647250169005228040) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389073414974177288) (lf 1335324) (lf 1153025969620500522) (lf 10035389073414974177288)) (node (lf 1071961176328683662) (lf 918839882200645660) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297806) (lf 122606553661476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 7674611223571009454092) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813074) (lf 1008913531397734458) (lf 1071984268622544976) (lf 954862087250813074)) (node (lf 532537) (lf 113261241024556) (lf 532537) (lf 532537)) (node (lf 679959) (lf 950367284923760682) (lf 679959) (lf 679959)) (node (lf 17248821441) (lf 1071944682177413140) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 936849888300892216) (lf 13221601413)) (node (lf 123705863954577) (lf 8265060158517142978576) (lf 123705863954577) (lf 123705863954577)) (node (lf 1153027619828400288) (lf 9371846811632964010042) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 2089183) (lf 7010393326728413020168) (lf 2089183) (lf 2089183))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 1044939578160955428) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 7822347312344609701912) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 950356287794053132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 8781587002582412951560) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316510998665) (lf 10940039198) (lf 828759095707631664) (lf 97316510998665)) (node (lf 1466419) (lf 1144027563506122780) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 14161281132) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114783975) (lf 828739304498331660) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759285257) (lf 1008916280780783688) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576115755) (lf 9371900847131911159852) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 950373882396278832) (lf 1630359) (lf 1630359)) (node (lf 3260685) (lf 6789203541226405904404) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 114359947591760) (lf 11208417415)) (node (lf 1351843) (lf 6641539518842936737816) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 9371864829330008408128) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 765699906710355976) (lf 876645) (lf 876645))) (node (node (lf 1171471) (lf 9664225296) (lf 1153052357497307172) (lf 1171471)) (node (lf 95119232770189) (lf 837764092583575580) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 122606285078542) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 6493920523659648335884) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422724115) (lf 954870334929666092) (lf 140753059053616) (lf 3422724115)) (node (lf 3557187605) (lf 9371756724247253647390) (lf 3557187605) (lf 3557187605)) (node (lf 123709085556881) (lf 950367284521107492) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114816747) (lf 140753058758668) (lf 17114816747) (lf 17114816747))) (node (node (lf 119307280490633) (lf 7822104113566684741648) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857197) (lf 9371783757939645825076) (lf 3959857197) (lf 3959857197)) (node (lf 14564368537) (lf 950367285863284792) (lf 14564368537) (lf 14564368537)) (node (lf 3408153) (lf 792723705108496420) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 140748629737510) (lf 1597573)) (node (lf 12550660251) (lf 6862999522521609830416) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117051) (lf 112163071557696) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056415) (lf 116011630952516) (lf 2056415) (lf 2056415))) (node (node (lf 900803497552822404) (lf 3514795) (lf 6567806592340562624548) (lf 900803497552822404)) (node (lf 3825606695) (lf 8264952076524132401176) (lf 3825606695) (lf 3825606695)) (node (lf 8486430125394151096454) (lf 950349690455752712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 1153012773199069192) (lf 1876069) (lf 1876069))) (node (node (lf 7600770206283894702214) (lf 837753098071392280) (lf 8781442906086034505770) (lf 7600770206283894702214)) (node (lf 12819193999) (lf 13825064988) (lf 12819193999) (lf 12819193999)) (node (lf 990904631520952460) (lf 950357387842568212) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 202317522370640) (lf 7010501415318493364236) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 83418980840614172431630340) (lf 14228676692) (lf 140753059119160) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 8265006123018195828766) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 127558315458598) (lf 134704738771141) (lf 134704738771141)) (node (lf 141304358953199) (lf 1044949472289357838) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 1071953479075741744) (lf 1409392645)) (node (lf 88521357582479) (lf 9371783738148436525072) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744825) (lf 139652204838996) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305045) (lf 17181769951) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624500363) (lf 3539313) (lf 7674647265562168016932) (lf 13624500363)) (node (lf 15772000427) (lf 9371783742546483036184) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 1004417075240370184) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 7231952413996934955016) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605734408) (lf 107214866432028) (lf 1044949474168406058) (lf 10035389090457605734408)) (node (lf 35737416605713) (lf 1144019866924613660) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523156041) (lf 122606956314666) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724904574675183108148) (lf 6789194529629104635916) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237015) (lf 918839888039215168) (lf 1153052360450097232) (lf 1237015)) (node (lf 12886417588) (lf 7379535393577343860780) (lf 12886417588) (lf 12886417588)) (node (lf 103367511432038938879508502) (lf 116009886122026) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3195139) (lf 6567779561946705330196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 1098979474886524984) (lf 7231862348606289805445)) (node (lf 123708011454617) (lf 774702701744455704) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630403) (lf 9371873833230728282170) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1152998479547695112) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787531) (lf 3383707) (lf 882795694166409252) (lf 112709673787531)) (node (lf 59926403964941) (lf 774706000279355420) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 1004403881369075724) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 1071984263790706696) (lf 1925227) (lf 1925227))) (node (node (lf 114910844559501) (lf 918821190502735902) (lf 1044939578966261808) (lf 114910844559501)) (node (lf 102816485367955) (lf 94568603549726) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223433) (lf 17181179987) (lf 6510223433) (lf 6510223433)) (node (lf 206716105818168) (lf 855760902262603788) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 10330573028832560988168) (lf 1144026468625399884) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001528610987) (lf 109963242962996) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 1071972721602969648) (lf 6510288981) (lf 6510288981)) (node (lf 3375377) (lf 1044936278552281108) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899020805) (lf 3473749) (lf 15570567276) (lf 4899020805)) (node (lf 1351717) (lf 7379409281792660979736) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 8265096213702441074752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 127554087354376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789794827) (lf 878307490117713936) (lf 1153018272770555942) (lf 43432789794827)) (node (lf 96768634470540) (lf 927836086473162780) (lf 96768634470540) (lf 96768634470540)) (node (lf 59929625468997) (lf 1004396184921784334) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960527) (lf 738678309214519308) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 13087703092) (lf 1044936280565547058) (lf 12013707411)) (node (lf 3825639461) (lf 112160789856286) (lf 3825639461) (lf 3825639461)) (node (lf 1008921229322190992) (lf 116009483468836) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249034485) (lf 828750301896310798) (lf 17249034485) (lf 17249034485))) (node (node (lf 119309428072601) (lf 9663905808) (lf 119309428072601) (lf 119309428072601)) (node (lf 4362510365) (lf 7822284277342989189172) (lf 4362510365) (lf 4362510365)) (node (lf 761931) (lf 127558315606072) (lf 761931) (lf 761931)) (node (lf 3522841) (lf 936838893184614436) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 140748495519780) (lf 90117)) (node (lf 7969822186296669536392) (lf 927820693310242832) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1423172670513905692) (lf 8265096207105371308084) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1007691) (lf 1098994319904112696) (lf 1007691) (lf 1007691))) (node (node (lf 79791760533807327459983364) (lf 3539287) (lf 134151156957292) (lf 79791760533807327459983364)) (node (lf 810742502000967812) (lf 6641602569237720039448) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 8265069196502723313736) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 6493992579054663139336) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365063) (lf 1144003925214478352) (lf 8781478932684030279718) (lf 87420906365063)) (node (lf 11879669903) (lf 864790088797028380) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114897932) (lf 116008007073806) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718443) (lf 882793497290637324) (lf 17114718443) (lf 17114718443))) (node (node (lf 15944596496403) (lf 1144021519816441908) (lf 1153025970157371442) (lf 15944596496403)) (node (lf 7852171301) (lf 7084387480700872769566) (lf 7852171301) (lf 7852171301)) (node (lf 1745107) (lf 140752454975524) (lf 1745107) (lf 1745107)) (node (lf 17181917404) (lf 6493992582353198022670) (lf 17181917404) (lf 17181917404)))) (node (node (node (lf 1204363) (lf 3260711) (lf 936842191719497770) (lf 1204363)) (node (lf 1946329101) (lf 102264245534736) (lf 1946329101) (lf 1946329101)) (node (lf 17114325179) (lf 113263120072776) (lf 17114325179) (lf 17114325179)) (node (lf 2056395) (lf 122609506025552) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 3342691) (lf 765702103854563364) (lf 2885787659)) (node (lf 3825508361) (lf 112160387203096) (lf 3825508361) (lf 3825508361)) (node (lf 12101424440460528091144) (lf 950356287525617672) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7852564517) (lf 1153014972222357512) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854089) (lf 954870333587488792) (lf 7010591503803715354666) (lf 26939175854089)) (node (lf 16040386703) (lf 900822184887795740) (lf 16040386703) (lf 16040386703)) (node (lf 100948774286038799349235726) (lf 950373880517230612) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679219) (lf 6494001588452941152268) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136283283) (lf 17046986878) (lf 140750239924286) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 8265096195010743402526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406036) (lf 1098994318696153126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445881521099733975230) (lf 747685509006147604) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630814725) (lf 3211583) (lf 127555295510578) (lf 4630814725)) (node (lf 8191210140627843104910) (lf 9371810759746200797200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197695665) (lf 7822284280641524072506) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810637) (lf 140753462091886) (lf 1810637) (lf 1810637))) (node (node (lf 42333143965709) (lf 3375481) (lf 1153019372147982372) (lf 42333143965709)) (node (lf 8633913990596238000266) (lf 8265006119719660945432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668971721) (lf 950340894631034892) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 9002839845076273135624) (lf 16040911047) (lf 16040911047))) (node (node (lf 88520417992841) (lf 113260637044764) (lf 1153052357899960362) (lf 88520417992841)) (node (lf 401425) (lf 1144024264971190300) (lf 401425) (lf 401425)) (node (lf 5436465225) (lf 122607895838776) (lf 5436465225) (lf 5436465225)) (node (lf 16443416757) (lf 8781442889593360089100) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893331) (lf 1008911876090232867) (lf 140753461166188) (lf 10268893331)) (node (lf 1531963) (lf 9371783753541599313964) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 140752455024682) (lf 1777815) (lf 1777815)) (node (lf 3326211) (lf 1153011674492731412) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 140750240350270) (lf 9597689991)) (node (lf 1008911880453079184) (lf 900803493189877784) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681079912863791333380) (lf 7600959383852160712768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441441) (lf 7674485120582419595272) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 112711552835717) (lf 3539327) (lf 127554355560484) (lf 112711552835717)) (node (lf 59926672416781) (lf 918821190502694940) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 116007872856076) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 6493893502061884063756) (lf 7449960491) (lf 7449960491))) (node (node (lf 6493974569610265067656) (lf 1144021518340046878) (lf 882802291236175920) (lf 6493974569610265067656)) (node (lf 8929061900174174208146) (lf 98966650126366) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573325) (lf 950356289404665892) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523833451) (lf 1044949472155140108) (lf 8523833451) (lf 8523833451))) (node (node (lf 88520954929289) (lf 1144037463741677664) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126004372998078618) (lf 139650057355316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794713) (lf 950367285460631602) (lf 794713) (lf 794713)) (node (lf 3358995) (lf 1044949472692011028) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 155655) (lf 3473695) (lf 828753601639153702) (lf 155655)) (node (lf 2080612379) (lf 86871082516496) (lf 2080612379) (lf 2080612379)) (node (lf 35738356244511) (lf 109963645616186) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827037) (lf 127557510348862) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432581) (lf 3490139) (lf 6494001601647080685604) (lf 84122371432581)) (node (lf 8412526040113556504708) (lf 7600833261072361553944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6912860231) (lf 9371900865823608832078) (lf 6912860231) (lf 6912860231)) (node (lf 1892515) (lf 738665112927502344) (lf 1892515) (lf 1892515))) (node (node (lf 113810124972175) (lf 878288798956634136) (lf 1153035864956862502) (lf 113810124972175)) (node (lf 16040468647) (lf 954862082686615580) (lf 16040468647) (lf 16040468647)) (node (lf 114912724033677) (lf 116009215361044) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 1098966279404814348) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944596496389) (lf 12886237248) (lf 1044942878038065208) (lf 15944596496389)) (node (lf 101716973740181) (lf 7822257243650597011486) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 950360687585460262) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529118) (lf 7674638246268285353998) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3195179) (lf 801737501433020464) (lf 1597587)) (node (lf 10551960965571011592206) (lf 113259361976336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 116561923440716) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 140751650029648) (lf 1810525) (lf 1810525))) (node (node (lf 10403029131) (lf 3342701) (lf 7231916400593078714404) (lf 10403029131)) (node (lf 10994520700901422022666) (lf 139648178307096) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912455614661) (lf 950360685572194312) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 792708308456046600) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361882121) (lf 94562496643100) (lf 1153022671085568042) (lf 44531361882121)) (node (lf 1071953479747289230) (lf 1008908577555300380) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405532717199) (lf 1098994317488193556) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 6567806579146423091212) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 900822190994817082) (lf 140753059217476) (lf 117110136283269)) (node (lf 466997) (lf 105564659515436) (lf 466997) (lf 466997)) (node (lf 974937) (lf 950357389318963242) (lf 974937) (lf 974937)) (node (lf 17249067233) (lf 936836693356052500) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 140749435043890) (lf 13221568645)) (node (lf 106113677910169) (lf 8265042144118633463824) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231119024) (lf 7600959380553625829434) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 778271) (lf 6051162634893771505672) (lf 778271) (lf 778271))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 8781478931584518651940) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 8265042148516679974936) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 1004393985764278284) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114909770817679) (lf 123158389325852) (lf 8781451916583824146480) (lf 114909770817679)) (node (lf 12953460881) (lf 1144026463994478620) (lf 12953460881) (lf 12953460881)) (node (lf 5436465169) (lf 122609506451536) (lf 5436465169) (lf 5436465169)) (node (lf 1040503) (lf 801717706734059532) (lf 1040503) (lf 1040503))) (node (node (lf 10671546503) (lf 1144019869408149568) (lf 10671546503) (lf 10671546503)) (node (lf 3959840811) (lf 9371846803936382615596) (lf 3959840811) (lf 3959840811)) (node (lf 1827015) (lf 1004403883784994864) (lf 1827015) (lf 1827015)) (node (lf 3326217) (lf 6789194534027151147028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3359055) (lf 1071964474192019524) (lf 10134610055)) (node (lf 319523) (lf 1008889885857382424) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 7600977398250670227520) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191840) (lf 1153002877594271752) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 918828891648401546) (lf 810737552788455440) (lf 1071946878650515492) (lf 918828891648401546)) (node (lf 7315234829) (lf 1144001175226662940) (lf 7315234829) (lf 7315234829)) (node (lf 8634004080183119200394) (lf 140752454778892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 1044913188270882828) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638256168252850312) (lf 13087637548) (lf 127555160866864) (lf 7674638256168252850312)) (node (lf 31339638579221) (lf 7527082316872943042590) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573265) (lf 1004403882979688484) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056427) (lf 127552744947724) (lf 2056427) (lf 2056427))) (node (node (lf 101715631349909) (lf 83572547584016) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362559541) (lf 7600896326860307644468) (lf 4362559541) (lf 4362559541)) (node (lf 729113) (lf 1071972721737187378) (lf 729113) (lf 729113)) (node (lf 3293461) (lf 1153052356423565332) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 91270203408422) (lf 1138821)) (node (lf 3959676955) (lf 6862963493724590800912) (lf 3959676955) (lf 3959676955)) (node (lf 1432213955031851066) (lf 123157785346106) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1810587) (lf 1098994320306765886) (lf 1810587) (lf 1810587))) (node (node (lf 684626317392527492) (lf 3440993) (lf 8781397866791225835556) (lf 684626317392527492)) (node (lf 3288653861) (lf 7084360455804573614104) (lf 3288653861) (lf 3288653861)) (node (lf 15503843527) (lf 950340894362599432) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 1044926382142177288) (lf 1990851) (lf 1990851))) (node (node (lf 10671480967) (lf 13087473688) (lf 7674638261661448142890) (lf 10671480967)) (node (lf 12819194023) (lf 12885426204) (lf 12819194023) (lf 12819194023)) (node (lf 8117504253868195217548) (lf 950352989795991572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976881) (lf 6493992581253686394892) (lf 7449976881) (lf 7449976881))) (node (node (lf 46731190509573) (lf 13691805772) (lf 1153035866164822072) (lf 46731190509573)) (node (lf 134702322573461) (lf 7527136360068471586846) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 1004410480183771174) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 115457101795695841518534718) (lf 1044936278149627918) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 936845490254381104) (lf 1409359877)) (node (lf 88521357615255) (lf 7084387473004291375120) (lf 88521357615255) (lf 88521357615255)) (node (lf 1441187619047669808) (lf 123159127523406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820749) (lf 130857454788718) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476787339) (lf 3457393) (lf 9002803831672416895012) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 7600896311467144855576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455614601) (lf 1004407179635572744) (lf 114912455614601) (lf 114912455614601)) (node (lf 1099005867796758692) (lf 1044932979212042248) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 82209907429028706310520840) (lf 548892) (lf 1044942877098541098) (lf 82209907429028706310520840)) (node (lf 1450033) (lf 927847081589604380) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 116009618112550) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679253) (lf 1044928581433901068) (lf 7852679253) (lf 7852679253))) (node (node (lf 7822230218758660702340) (lf 1144016570873266234) (lf 1099005866386817104) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 116559775957036) (lf 4362543129) (lf 4362543129)) (node (lf 974919) (lf 950373881993625642) (lf 974919) (lf 974919)) (node (lf 141304291655872) (lf 1098966279941685268) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 127555698163768) (lf 11074183301)) (node (lf 123708011454623) (lf 8265069165716397735952) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 7600977394952135344186) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 7674476113383164837896) (lf 1826975) (lf 1826975))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 855774096402137124) (lf 81000834017453136196747268)) (node (lf 59926403964965) (lf 9371873814539030609944) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 1004399483322499084) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541542600) (lf 9002947931467330224136) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697043081) (lf 13087522846) (lf 8781478938181588418608) (lf 114908697043081)) (node (lf 11289668610479358230546) (lf 1008922871206674460) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 6510223437) (lf 14966587500) (lf 6510223437) (lf 6510223437)) (node (lf 139654554599654) (lf 1153022669072302092) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10330428896601853558792) (lf 1144024269602144328) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015911276715) (lf 9371954890327439704108) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023575) (lf 127558315540528) (lf 2023575) (lf 2023575)) (node (lf 3293453) (lf 7674647256766074994708) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 1071971071261786192) (lf 13356032135)) (node (lf 1368227) (lf 86871619387416) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 7822347334334842257472) (lf 125907571875973) (lf 125907571875973)) (node (lf 876647) (lf 792721504474628104) (lf 876647) (lf 876647))) (node (node (lf 17043571204107) (lf 13087408144) (lf 6789194543922755797030) (lf 17043571204107)) (node (lf 97318390243469) (lf 864785690750451740) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 950349690858405902) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 7674512144379207122956) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 82814444134824463330082835) (lf 1144008871808172067) (lf 1098975073887158320) (lf 82814444134824463330082835)) (node (lf 7852171315) (lf 102265185058846) (lf 7852171315) (lf 7852171315)) (node (lf 123709085524113) (lf 950373881590972452) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114816699) (lf 1098955282677858316) (lf 17114816699) (lf 17114816699))) (node (node (lf 119309428007061) (lf 9371630615761105649680) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959857181) (lf 7379562419573154644020) (lf 3959857181) (lf 3959857181)) (node (lf 15101272265) (lf 1004410481391730744) (lf 15101272265) (lf 15101272265)) (node (lf 3424537) (lf 801730904363253796) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 792727003643379754) (lf 1138823)) (node (lf 12550627475) (lf 7084360451406527102992) (lf 12550627475) (lf 12550627475)) (node (lf 12953575583) (lf 113262583201856) (lf 12953575583) (lf 12953575583)) (node (lf 1826971) (lf 140751649931332) (lf 1826971) (lf 1826971))) (node (node (lf 900803498022609030) (lf 3539297) (lf 6789167521225479897124) (lf 900803498022609030)) (node (lf 3288653833) (lf 9371756720948718764056) (lf 3288653833) (lf 3288653833)) (node (lf 1646665) (lf 1004392885984198664) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 6789167505832317108232) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187857) (lf 864780748853870616) (lf 1153018273038991402) (lf 1187857)) (node (lf 16040583339) (lf 14227767324) (lf 16040583339) (lf 16040583339)) (node (lf 990906280989720716) (lf 950360686377500692) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1657385143260282928) (lf 7674584201973245181964) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 83418980840616371454885892) (lf 15033172003) (lf 1071957873766793272) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 9371810767442782191646) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 116009617686566) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304358953151) (lf 140753058775054) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 140749300826160) (lf 2483134469)) (node (lf 105014166282391) (lf 7379562399781945344016) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691323553) (lf 139653010145376) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 130856044576876) (lf 15101305037) (lf 15101305037))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 1044932981091090468) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 7379562404179991855128) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455598217) (lf 127558315212808) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 7674674271766769500168) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724190736521) (lf 107215269134364) (lf 936842188229836842) (lf 79724190736521)) (node (lf 4362477613) (lf 918844280247222300) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 116010289201200) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662549) (lf 7231916387398939181068) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080579607) (lf 918841539252813888) (lf 1153055658985029712) (lf 2080579607)) (node (lf 105565532881048) (lf 7527109346167288709164) (lf 105565532881048) (lf 105565532881048)) (node (lf 1777875) (lf 1071972721200316458) (lf 1777875) (lf 1777875)) (node (lf 3227907) (lf 6789140490831622602772) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3408201) (lf 140749837697080) (lf 1105927)) (node (lf 123708011454609) (lf 810731499300290584) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663171) (lf 8265096210403906191418) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 720654014831771656) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552835723) (lf 3408255) (lf 1153029267752779812) (lf 112711552835723)) (node (lf 3288703013) (lf 810734797835190300) (lf 3288703013) (lf 3288703013)) (node (lf 7181279307) (lf 950367282910494732) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 1099005861554978824) (lf 7449976939) (lf 7449976939))) (node (node (lf 97317584773257) (lf 918841536971112478) (lf 855780693471903792) (lf 97317584773257)) (node (lf 133603213615283) (lf 6862963501421172195358) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750363153) (lf 17181696160) (lf 53331750363153) (lf 53331750363153)) (node (lf 1693418338862694456) (lf 1153025967607234572) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330573028832560971784) (lf 1008919579315667022) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 102816351084699) (lf 112162266251316) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 140751649767472) (lf 5973385289) (lf 5973385289)) (node (lf 3440913) (lf 9002839851673342902292) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1677860873) (lf 3539285) (lf 130857454272622) (lf 1677860873)) (node (lf 88255274414894044026257412) (lf 7526983234382605828120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 9371900858127027437632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 87970057912328) (lf 1892581) (lf 1892581))) (node (node (lf 43432789794823) (lf 900827137522073616) (lf 1044932981225308198) (lf 43432789794823)) (node (lf 95119165653132) (lf 954857684640038940) (lf 95119165653132) (lf 95119165653132)) (node (lf 59928551661581) (lf 950356287928270862) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735143) (lf 747685508469276684) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 837768497676632116) (lf 8781478939281100046386) (lf 12013723795)) (node (lf 3825639445) (lf 113260301500446) (lf 3825639445) (lf 3825639445)) (node (lf 1008921229322158224) (lf 122606553235492) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248985309) (lf 936836692953399310) (lf 17248985309) (lf 17248985309))) (node (node (lf 119309428007049) (lf 837748699420655632) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362444829) (lf 8265006135112823734324) (lf 4362444829) (lf 4362444829)) (node (lf 1007709) (lf 116010825646136) (lf 1007709) (lf 1007709)) (node (lf 3375389) (lf 127554355986468) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 765703206855852070) (lf 155653)) (node (lf 7969822190145161576584) (lf 1008885487810871312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1423169371576303644) (lf 9371900851529957670964) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 614427) (lf 140752455139384) (lf 614427) (lf 614427))) (node (node (lf 84122371432583) (lf 3359067) (lf 17181180012) (lf 84122371432583)) (node (lf 1026919682631049378) (lf 94568200896536) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5302198343) (lf 8265096218100487585864) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 6789140484234552836104) (lf 1925351) (lf 1925351))) (node (node (lf 9731956871) (lf 1144021517400522768) (lf 1153022670817132582) (lf 9731956871)) (node (lf 16040468651) (lf 900818886352863260) (lf 16040468651) (lf 16040468651)) (node (lf 114912724082885) (lf 1071972719321268238) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943823) (lf 936836692819181580) (lf 16040943823) (lf 16040943823))) (node (node (lf 46730922074131) (lf 12483584058) (lf 1044949474705276978) (lf 46730922074131)) (node (lf 7852171285) (lf 7379535385880762466334) (lf 7852171285) (lf 7852171285)) (node (lf 1728707) (lf 950352991003951142) (lf 1728707) (lf 1728707)) (node (lf 16779215068) (lf 1153011674090078222) (lf 16779215068) (lf 16779215068)))) (node (node (node (lf 1335435) (lf 3457321) (lf 127554758639658) (lf 1335435)) (node (lf 10478164980977407000588) (lf 105562780467216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551866527) (lf 116561655005256) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663131) (lf 1071972723750453328) (lf 1663131) (lf 1663131))) (node (node (lf 5033271307) (lf 3178861) (lf 1153014974101405732) (lf 5033271307)) (node (lf 3825606665) (lf 113259898847256) (lf 3825606665) (lf 3825606665)) (node (lf 12101460469257547055112) (lf 1004399483054063624) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6778560549) (lf 6789194527430081380360) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898505) (lf 1008913529116033048) (lf 1044936280028676138) (lf 44531361898505)) (node (lf 16040583311) (lf 918836583665713180) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929465358) (lf 127557510004756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 1044926382410612748) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 17046683715) (lf 1044949475913236548) (lf 99516071190661)) (node (lf 1098979476296204436) (lf 9371900839435329765406) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9002984002601856041108) (lf 140752454991910) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445881521099197104318) (lf 792721505279934484) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 97867273175090) (lf 9463472261)) (node (lf 8191210140627843072142) (lf 7527172381168909221904) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197695649) (lf 8265006138411358617658) (lf 141300197695649) (lf 141300197695649)) (node (lf 794719) (lf 140753864745076) (lf 794719) (lf 794719))) (node (node (lf 42334217707533) (lf 3408249) (lf 7674674287159932289060) (lf 42334217707533)) (node (lf 1417261) (lf 9371810764144247308312) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 116009215295500) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 1153022668803866632) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015049) (lf 116559171977244) (lf 6789203556619568693296) (lf 97316511015049)) (node (lf 4362477585) (lf 927853678659469340) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 122608298491966) (lf 44535523123217) (lf 44535523123217)) (node (lf 134705544077493) (lf 9002803818478277361676) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671562903) (lf 1008911880586788928) (lf 10671562903) (lf 10671562903)) (node (lf 4228341811) (lf 7527172396562072010796) (lf 4228341811) (lf 4228341811)) (node (lf 1728711) (lf 950357389721616432) (lf 1728711) (lf 1728711)) (node (lf 3350935) (lf 1153012774004375572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 936856485370658884) (lf 10134560903)) (node (lf 8265006124671624741008) (lf 918817891967795224) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926681115941660810297348) (lf 7822320312737077985344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345375905) (lf 1152999579059339272) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 774698310208405636) (lf 878285499884830736) (lf 1071984265669754916) (lf 774698310208405636)) (node (lf 3020201997) (lf 927828389891653660) (lf 3020201997) (lf 3020201997)) (node (lf 13758980235) (lf 1071972719187050508) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 6789041407241773760524) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674566190327676371080) (lf 11543085091) (lf 1044949474571059248) (lf 7674566190327676371080)) (node (lf 1089973376418857106) (lf 6862999530218191224862) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858316945) (lf 1004399484933111844) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523833403) (lf 936825695555420172) (lf 8523833403) (lf 8523833403))) (node (node (lf 101715631349911) (lf 5829855753602429288464) (lf 101715631349911) (lf 101715631349911)) (node (lf 1126004372998013082) (lf 7084387492795500675124) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288921) (lf 950373882530496562) (lf 6510288921) (lf 6510288921)) (node (lf 3178773) (lf 1153035863748902932) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 882796797167697958) (lf 155659)) (node (lf 1946378259) (lf 6862900443329807499280) (lf 1946378259) (lf 1946378259)) (node (lf 69823350956091) (lf 112162668904506) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810643) (lf 127558315655230) (lf 1810643) (lf 1810643))) (node (node (lf 110510650499205) (lf 3318163) (lf 7674593222366639472676) (lf 110510650499205)) (node (lf 1324114368157466630) (lf 9371720692151699734552) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13893181639) (lf 9371954912317672259668) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 8781388844198808289288) (lf 1990891) (lf 1990891))) (node (node (lf 13892722831) (lf 878296495538143256) (lf 127554489778214) (lf 13892722831)) (node (lf 12819243151) (lf 1008905279020367900) (lf 12819243151) (lf 12819243151)) (node (lf 121510062301325) (lf 950349691261059092) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718415) (lf 140748226920460) (lf 17114718415) (lf 17114718415))) (node (node (lf 29139004497941) (lf 12885450816) (lf 1044949475107930168) (lf 29139004497941)) (node (lf 134702591025331) (lf 8264979101420431556638) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 1004403883113906214) (lf 64327403610181) (lf 64327403610181)) (node (lf 14093884496544902398014) (lf 792711606990929934) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 828759099197292592) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 116557896908816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592313) (lf 123158993305676) (lf 4362592313) (lf 4362592313)) (node (lf 6510321749) (lf 140752455336016) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476770955) (lf 3285391) (lf 7674638258362913259556) (lf 11476770955)) (node (lf 10994736881380184383522) (lf 7084387477402337886232) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128106595147973) (lf 828737104602660872) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1153018270757289992) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398541) (lf 107213926793244) (lf 1044939578563608618) (lf 44533509398541)) (node (lf 1071961176731369614) (lf 1144016568389681180) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125297862) (lf 140752454844436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 6789167508031340363788) (lf 16846315699) (lf 16846315699))) (node (node (lf 810731505810817156) (lf 900827140340645946) (lf 140750642577476) (lf 810731505810817156)) (node (lf 3825639449) (lf 109962706092076) (lf 3825639449) (lf 3825639449)) (node (lf 729111) (lf 950360687853895722) (lf 729111) (lf 729111)) (node (lf 17249067201) (lf 127554087452692) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 855785095008075832) (lf 10000375941)) (node (lf 123705863954585) (lf 9371846788543219826704) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231119008) (lf 7822320309438543102010) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843423) (lf 6493884492663606050824) (lf 1843423) (lf 1843423))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 9002839860469435924516) (lf 81000833945388945089052676)) (node (lf 59926672416811) (lf 9371846792941266337816) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 950352989259120652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541542600) (lf 1044949471886704648) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844559503) (lf 139648916504604) (lf 7674674293757002055728) (lf 114910844559503)) (node (lf 106114751766673) (lf 954876376337989660) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 15570985120) (lf 53331750395977) (lf 53331750395977)) (node (lf 974951) (lf 7674674273965792755724) (lf 974951) (lf 974951))) (node (node (lf 1253401) (lf 1144021520621748288) (lf 1253401) (lf 1253401)) (node (lf 3959775259) (lf 9371864818334892130348) (lf 3959775259) (lf 3959775259)) (node (lf 1826967) (lf 1004407182319927344) (lf 1826967) (lf 1826967)) (node (lf 3178765) (lf 1044931880505704468) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 140750643003460) (lf 11208351879)) (node (lf 352291) (lf 1143997876691763224) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 7822338327135587500096) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005126304) (lf 738678308946083848) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 918828891447050372) (lf 9663963152) (lf 1098968476817391652) (lf 918828891447050372)) (node (lf 97318390292645) (lf 810742494416699420) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 950340894765252622) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1152999579327774732) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638256168252833928) (lf 837764099630121004) (lf 1071984266475061296) (lf 7674638256168252833928)) (node (lf 64325255864371) (lf 7600869293167915466782) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085556937) (lf 950363985986175012) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056379) (lf 1071984264059142156) (lf 2056379) (lf 2056379))) (node (node (lf 119307817394325) (lf 6862873421732043227152) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362559533) (lf 7822257255745224917044) (lf 4362559533) (lf 4362559533)) (node (lf 15101272277) (lf 950363987328352312) (lf 15101272277) (lf 15101272277)) (node (lf 3326229) (lf 747687708834709540) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1071947981517602854) (lf 1204357)) (node (lf 10671579283) (lf 7379472327789397770256) (lf 10671579283) (lf 10671579283)) (node (lf 12953575611) (lf 139650460008506) (lf 12953575611) (lf 12953575611)) (node (lf 1827027) (lf 140752455188542) (lf 1827027) (lf 1827027))) (node (node (lf 7379382255801213173892) (lf 3473761) (lf 1153012775078117412) (lf 7379382255801213173892)) (node (lf 3825524773) (lf 7379508360984463310872) (lf 3825524773) (lf 3825524773)) (node (lf 13893165191) (lf 116009215262728) (lf 13893165191) (lf 13893165191)) (node (lf 1597603) (lf 747672312182259720) (lf 1597603) (lf 1597603))) (node (node (lf 13892706439) (lf 837753097467224088) (lf 1044931881982099498) (lf 13892706439)) (node (lf 11476983951) (lf 13422362652) (lf 11476983951) (lf 11476983951)) (node (lf 936861435992506508) (lf 950356288330924052) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449747505) (lf 6567779557548658819084) (lf 7449747505) (lf 7449747505))) (node (node (lf 46732801187861) (lf 13826023502) (lf 127555697737784) (lf 46732801187861)) (node (lf 101716973625493) (lf 7600923336363444011038) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 950373881725190182) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141304358985975) (lf 1153022669206519822) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 127555161292848) (lf 2483101701)) (node (lf 88521357615247) (lf 7527109330774125920272) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691389105) (lf 139651802185806) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820701) (lf 17181769811) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3482023) (lf 1153018272636338212) (lf 13624270987)) (node (lf 12550774955) (lf 7822257240352062128152) (lf 12550774955) (lf 12550774955)) (node (lf 128106595147913) (lf 950367282642059272) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 1153019370268934152) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605750796) (lf 1597468) (lf 882798992701292586) (lf 10035389090457605750796)) (node (lf 3288702993) (lf 954868679756480540) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 122606687879206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852564565) (lf 765688909715030028) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087049461892) (lf 900825489529700416) (lf 140753059315792) (lf 954862087049461892)) (node (lf 466969) (lf 123156845821996) (lf 466969) (lf 466969)) (node (lf 581655) (lf 1004417077522071594) (lf 581655) (lf 581655)) (node (lf 3162371) (lf 140748226986004) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 101165808058424) (lf 13221666949)) (node (lf 106113677861009) (lf 9371954874934276915216) (lf 106113677861009) (lf 106113677861009)) (node (lf 614467) (lf 9371864826031473524794) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1044912088490803208) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017453136398098436) (lf 3416479) (lf 1153025969217847332) (lf 81000834017453136398098436)) (node (lf 3020251149) (lf 8265096191712208519192) (lf 3020251149) (lf 3020251149)) (node (lf 8560262142083443753096) (lf 950357387305697292) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638249672) (lf 1153035862943596552) (lf 15638249672) (lf 15638249672))) (node (node (lf 97317584773261) (lf 864780749256523806) (lf 1153022671488221232) (lf 97317584773261)) (node (lf 11289920815357093109794) (lf 1144030862041055260) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 53331750395921) (lf 130856044986478) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913337) (lf 7674701295563557027852) (lf 7986913337) (lf 7986913337))) (node (node (lf 10330573011789929414664) (lf 1008918479804039244) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911276699) (lf 102266661453876) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002143725928598) (lf 116010288775216) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3326221) (lf 9002812830075578630164) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 1098992669026058320) (lf 7305658333200028598407)) (node (lf 1400995) (lf 6862900447727854010392) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 8265069192104676802624) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 828750301493657608) (lf 942183) (lf 942183))) (node (node (lf 17043571204103) (lf 837759150552727568) (lf 7674638259462424887334) (lf 17043571204103)) (node (lf 792728653582860428) (lf 900814488306286620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 950350790370050062) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1044916486805815308) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 1144021519279570988) (lf 140749300400176) (lf 10134659219)) (node (lf 64324987412517) (lf 105563719991326) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229322191048) (lf 127557510135844) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16846315707) (lf 140746884481036) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715631349897) (lf 711647907975233552) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959791645) (lf 7527136372163099492404) (lf 3959791645) (lf 3959791645)) (node (lf 15101272217) (lf 950373882933149752) (lf 15101272217) (lf 15101272217)) (node (lf 3473689) (lf 828752502127525924) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 801734202898137130) (lf 1204359)) (node (lf 12550627467) (lf 7600869285471334072336) (lf 12550627467) (lf 12550627467)) (node (lf 17114341567) (lf 116561118134336) (lf 17114341567) (lf 17114341567)) (node (lf 1728715) (lf 140752455237700) (lf 1728715) (lf 1728715))) (node (node (lf 900803498022609028) (lf 3228003) (lf 7231889378995314442276) (lf 900803498022609028)) (node (lf 3825524745) (lf 102264782405656) (lf 3825524745) (lf 3825524745)) (node (lf 40136939708425) (lf 950350789967396872) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 7674611221371986198536) (lf 7315693637) (lf 7315693637))) (node (node (lf 9346855575561) (lf 878307490654584856) (lf 1044932981493743658) (lf 9346855575561)) (node (lf 16040419471) (lf 15033171996) (lf 16040419471) (lf 16040419471)) (node (lf 61028331806735) (lf 1004403881905946644) (lf 61028331806735) (lf 61028331806735)) (node (lf 202317522141232) (lf 1044925282898968588) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 83418980840616371656237060) (lf 15033172035) (lf 1044949475510583358) (lf 83418980840616371656237060)) (node (lf 828761849185206420) (lf 9371846796239801221150) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134704470204565) (lf 122606687453222) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358887615) (lf 140747018698766) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630618117) (lf 3178813) (lf 828760198708920370) (lf 4630618117)) (node (lf 105014166282383) (lf 7527136352371890192400) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197744817) (lf 7379562422871689527354) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843421) (lf 134154579509356) (lf 1843421) (lf 1843421))) (node (node (lf 1155085) (lf 3277173) (lf 801730900873592868) (lf 1155085)) (node (lf 129205167038635) (lf 7527136356769936703512) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906181) (lf 116007604420616) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 1044936277746974728) (lf 15638257863) (lf 15638257863))) (node (node (lf 88520417992845) (lf 109964249595932) (lf 1153035865225297962) (lf 88520417992845)) (node (lf 3288702993) (lf 927851479636181020) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 122607358967856) (lf 5436465229) (lf 5436465229)) (node (lf 16443662517) (lf 7674638245168773726220) (lf 16443662517) (lf 16443662517))) (node (node (lf 1677910023) (lf 927847087293972544) (lf 130857453863020) (lf 1677910023)) (node (lf 12416614552) (lf 7600896322462261133356) (lf 12416614552) (lf 12416614552)) (node (lf 1827033) (lf 1071979318270083114) (lf 1827033) (lf 1827033)) (node (lf 3252619) (lf 7674584206371291693076) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 936853186835775550) (lf 1006706695)) (node (lf 864779649745617040) (lf 10200776728) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1613893) (lf 9371900854828492554298) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 6493893499862860808200) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95117487743109) (lf 3441023) (lf 1044949473765752868) (lf 95117487743109)) (node (lf 26941055082509) (lf 10603446300) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 950373879980359692) (lf 5167996939) (lf 5167996939)) (node (lf 7315742795) (lf 140753058725896) (lf 7315742795) (lf 7315742795))) (node (node (lf 114909770817673) (lf 927831144039825438) (lf 1153025970023153712) (lf 114909770817673)) (node (lf 837768498751226002) (lf 7379472335485979164702) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5436416017) (lf 950350791846445092) (lf 5436416017) (lf 5436416017)) (node (lf 206716105588792) (lf 7674728317161321299980) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 88520954929301) (lf 1008922875703066708) (lf 88520954929301) (lf 88520954929301)) (node (lf 138001260109995) (lf 113261777895476) (lf 138001260109995) (lf 138001260109995)) (node (lf 729173) (lf 140752455073840) (lf 729173) (lf 729173)) (node (lf 3457297) (lf 1153022669609173012) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 134155989155956) (lf 40133852274697)) (node (lf 99517413499013) (lf 7600770210677578252312) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 9371954901322555981888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 1071944681372106760) (lf 1925349) (lf 1925349))) (node (node (lf 9961593097067773902854) (lf 918841536031588368) (lf 7674674288259443916838) (lf 9961593097067773902854)) (node (lf 96768634421388) (lf 1144008871808172060) (lf 96768634421388) (lf 96768634421388)) (node (lf 100344237589254090412032012) (lf 950357387439915022) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927759) (lf 765699906978791436) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 864790088797028387) (lf 9002839868166017318962) (lf 12013756563)) (node (lf 7852204085) (lf 116558836432926) (lf 7852204085) (lf 7852204085)) (node (lf 1008921229187940496) (lf 1071972720797663268) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140754267570396) (lf 127554087403534) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 6789122479188201341064) (lf 864770297587531792) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557138461) (lf 9371810779537410097204) (lf 3557138461) (lf 3557138461)) (node (lf 761883) (lf 122607895412792) (lf 761883) (lf 761883)) (node (lf 3391773) (lf 90170691780644) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548869) (lf 3408159) (lf 792724804620124198) (lf 548869)) (node (lf 7969822190145161560200) (lf 1143993478645252112) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1423172670111186972) (lf 9371954894725486215220) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1007643) (lf 950367286265937982) (lf 1007643) (lf 1007643))) (node (node (lf 110510650499207) (lf 3391835) (lf 140753461575790) (lf 110510650499207)) (node (lf 1026915284114751620) (lf 6862963498122637312024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912811079) (lf 8265069198701746569292) (lf 6912811079) (lf 6912811079)) (node (lf 1990887) (lf 7674584199774221926408) (lf 1990887) (lf 1990887))) (node (node (lf 113809185431687) (lf 107212584484888) (lf 1044939578295173158) (lf 113809185431687)) (node (lf 12819243175) (lf 918833285130780700) (lf 12819243175) (lf 12819243175)) (node (lf 114912724082829) (lf 1071979316391034894) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452495) (lf 127554087387148) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190509587) (lf 13087752250) (lf 7674701319752812838968) (lf 46731190509587)) (node (lf 64324987297813) (lf 7527109338470707314718) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 1004399485067329574) (lf 1990867) (lf 1990867)) (node (lf 17181868252) (lf 1153012773601722382) (lf 17181868252) (lf 17181868252)))) (node (node (node (lf 1597579) (lf 3522857) (lf 93469226663978) (lf 1597579)) (node (lf 1302559) (lf 109960827043856) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 123158724870216) (lf 17114325151) (lf 17114325151)) (node (lf 2056347) (lf 1071979320820219984) (lf 2056347) (lf 2056347))) (node (node (lf 2885804043) (lf 3244397) (lf 6789194542823244169252) (lf 2885804043)) (node (lf 1333096279248764936) (lf 116558433779736) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 12101460473106039095304) (lf 950357387037261832) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16443580645) (lf 7674638242969750470664) (lf 16443580645) (lf 16443580645))) (node (node (lf 44533509398543) (lf 1144021517937393688) (lf 828755797172748330) (lf 44533509398543)) (node (lf 855780697633505422) (lf 927843783054671900) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929432590) (lf 116008409726996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 1153012773467504652) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235077) (lf 17047249022) (lf 936856481880997956) (lf 117108257235077)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 950356289807319082) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445881518900173848766) (lf 801728704534691860) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 1071954578587369522) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 7600959357463881646096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197630113) (lf 9371810782835944980538) (lf 141300197630113) (lf 141300197630113)) (node (lf 778319) (lf 5239505895649074839560) (lf 778319) (lf 778319))) (node (node (lf 42333143932933) (lf 3424633) (lf 1044936279626022948) (lf 42333143932933)) (node (lf 26941055131685) (lf 7600959361861928157208) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 122606285062156) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 7674701293364533772296) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 116561319460892) (lf 1044932981896396848) (lf 114908697059465)) (node (lf 12953460909) (lf 954875276826345500) (lf 12953460909) (lf 12953460909)) (node (lf 6510223439) (lf 116011631378500) (lf 6510223439) (lf 6510223439)) (node (lf 1103514964915290292) (lf 1153018271025725452) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893319) (lf 1008911876090257472) (lf 10268893319) (lf 10268893319)) (node (lf 4228341803) (lf 7600959372857044434988) (lf 4228341803) (lf 4228341803)) (node (lf 2023635) (lf 1004400585250062384) (lf 2023635) (lf 2023635)) (node (lf 3547567) (lf 1153014973027663892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 127556503470148) (lf 11208302727)) (node (lf 1008911880453030032) (lf 927825091356753944) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115943859833552900) (lf 8265042170506912530496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005191888) (lf 6789068426640514777096) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 918813498284261508) (lf 79169333723152) (lf 1099005863434027044) (lf 918813498284261508)) (node (lf 7315234853) (lf 954849988058529820) (lf 7315234853) (lf 7315234853)) (node (lf 15772278987) (lf 1098994316951322636) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 7010402336126691033100) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638247921714299016) (lf 11544059948) (lf 936845486764720176) (lf 7674638247921714299016)) (node (lf 1482805) (lf 7084360459103108497438) (lf 1482805) (lf 1482805)) (node (lf 123709085573321) (lf 950357388916310052) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089211) (lf 9002947933666353479692) (lf 2089211) (lf 2089211))) (node (node (lf 101715094462601) (lf 6346364587667236257808) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126002723126591642) (lf 7379535397975390371892) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 729161) (lf 127557510250546) (lf 729161) (lf 729161)) (node (lf 3227925) (lf 1099005862360285204) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 936839992696242214) (lf 77978150488493595035746308)) (node (lf 1946378251) (lf 7084261372214724771856) (lf 1946378251) (lf 1946378251)) (node (lf 69823350956063) (lf 113262180548666) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810635) (lf 116011228299326) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370117) (lf 3375457) (lf 1044926384021225508) (lf 110511187370117)) (node (lf 15503515783) (lf 98966247473176) (lf 15503515783) (lf 15503515783)) (node (lf 15503794375) (lf 950336496316022792) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 1153011673687425032) (lf 1925315) (lf 1925315))) (node (node (lf 10671480971) (lf 10200834072) (lf 1071984265803972646) (lf 10671480971)) (node (lf 16040583345) (lf 1144013269854748700) (lf 16040583345) (lf 16040583345)) (node (lf 121509793800333) (lf 950350790772703252) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983758) (lf 6125057699778824273932) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46731190542357) (lf 13087801408) (lf 936849884811231288) (lf 46731190542357)) (node (lf 99517816152213) (lf 9371783745845017919518) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995510293) (lf 1004407181648838694) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093884496544365527102) (lf 1153018271159943182) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1089541) (lf 3260715) (lf 855780696961564720) (lf 1089541)) (node (lf 10551960982613777399822) (lf 123154966773776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592305) (lf 139651667968076) (lf 4362592305) (lf 4362592305)) (node (lf 6510321741) (lf 15570985068) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624254603) (lf 3375473) (lf 1044931881579446308) (lf 13624254603)) (node (lf 10994736873683535806474) (lf 7379535382582227583000) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 110514274869385) (lf 1004403881100640264) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 6789203534629336137736) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398537) (lf 98966985670684) (lf 855777394937020458) (lf 44533509398537)) (node (lf 1071961176731336846) (lf 900825483422728220) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8191291231262545068174) (lf 116009483894820) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 7010528436916257636364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954846693886673028) (lf 927843788759089210) (lf 127557308350544) (lf 954846693886673028)) (node (lf 4362543129) (lf 112161729380396) (lf 4362543129) (lf 4362543129)) (node (lf 680007) (lf 950363986388828202) (lf 680007) (lf 680007)) (node (lf 141304358772929) (lf 87970863218708) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 882806692772347960) (lf 11074117765)) (node (lf 106113677910161) (lf 7600977371862391160848) (lf 106113677910161) (lf 106113677910161)) (node (lf 1153027620231053472) (lf 8265042167208377647162) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1827023) (lf 6789032397843495747592) (lf 1827023) (lf 1827023))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 1153022670682914852) (lf 81000834017446539126980612)) (node (lf 3020251173) (lf 9371864807339775852568) (lf 3020251173) (lf 3020251173)) (node (lf 8560226109437932765320) (lf 1004396184787566604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638249700) (lf 936823496532164616) (lf 15638249700) (lf 15638249700))) (node (node (lf 88520417976457) (lf 139651063988252) (lf 1044936280431329328) (lf 88520417976457)) (node (lf 105564995944592) (lf 1008919572671741980) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436448841) (lf 15571083424) (lf 5436448841) (lf 5436448841)) (node (lf 17114783987) (lf 1044936278015410188) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759301641) (lf 918844288233209928) (lf 31337759301641) (lf 31337759301641)) (node (lf 8254873643) (lf 8265096202707324796972) (lf 8254873643) (lf 8254873643)) (node (lf 2023623) (lf 950367285326413872) (lf 2023623) (lf 2023623)) (node (lf 3244301) (lf 792714905525813268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 127557308776528) (lf 13355835527)) (node (lf 417827) (lf 6346391613663047041048) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 8265060184905422045248) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397715736690848) (lf 747685508200841224) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 918828891648401540) (lf 10939924496) (lf 140748495093796) (lf 918828891648401540)) (node (lf 97318390292621) (lf 11543085084) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 116009215311886) (lf 59928551710789) (lf 59928551710789)) (node (lf 1126030764498567338) (lf 720657313635139596) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1204243) (lf 918841537910636588) (lf 1099005864239333424) (lf 1204243)) (node (lf 3557187621) (lf 8264952079822667284510) (lf 3557187621) (lf 3557187621)) (node (lf 114912724066449) (lf 1004407181514620964) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114816755) (lf 1099005861823414284) (lf 17114816755) (lf 17114816755))) (node (node (lf 101715094446217) (lf 7084234350616960499728) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362559517) (lf 8264979113515059462196) (lf 4362559517) (lf 4362559517)) (node (lf 14564368585) (lf 1004407182856798264) (lf 14564368585) (lf 14564368585)) (node (lf 3375385) (lf 765702107344224292) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1098969579281874982) (lf 1335429)) (node (lf 10671579275) (lf 98965710602256) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405471) (lf 109964048269376) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827019) (lf 950373883738456132) (lf 1827019) (lf 1827019))) (node (node (lf 900799099506311300) (lf 3490145) (lf 6494019616045590200356) (lf 900799099506311300)) (node (lf 2617548809) (lf 7527082313574408159256) (lf 2617548809) (lf 2617548809)) (node (lf 15503777927) (lf 122606285029384) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 8781397851398063046664) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892837519) (lf 837759151089598488) (lf 792727000153718826) (lf 13892837519)) (node (lf 16040419495) (lf 13690830876) (lf 16040419495) (lf 16040419495)) (node (lf 990906280989769868) (lf 1004399483859370004) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315529777) (lf 6789140486433576091660) (lf 7315529777) (lf 7315529777))) (node (node (lf 83417800140907063963435012) (lf 14228414548) (lf 1071984267011932216) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 7822284265248361283614) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 127557510152230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141304358985919) (lf 7674701296663068655630) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4630585349) (lf 3195187) (lf 96767761547312) (lf 4630585349)) (node (lf 105014166282395) (lf 7600896307069098344464) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691389089) (lf 123159530176596) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241755165) (lf 17181769939) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476885643) (lf 3506545) (lf 6789203550022498926628) (lf 11476885643)) (node (lf 11611234443) (lf 8264979098121896673304) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013061) (lf 950373879711924232) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 7010591485112017682440) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389090457605750792) (lf 102265520603164) (lf 1153029268155433002) (lf 10035389090457605750792)) (node (lf 401453) (lf 1008911876090232860) (lf 401453) (lf 401453)) (node (lf 1712209) (lf 116009886548010) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 1153014972490792972) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087250813060) (lf 900827140743299136) (lf 140751447883856) (lf 954862087250813060)) (node (lf 106115288703129) (lf 139649520484396) (lf 106115288703129) (lf 106115288703129)) (node (lf 974871) (lf 127557510185002) (lf 974871) (lf 974871)) (node (lf 3187075) (lf 6493992585651732906004) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 1071957877122252856) (lf 13221798021)) (node (lf 123705863905425) (lf 711652306021744664) (lf 123705863905425) (lf 123705863905425)) (node (lf 1614019) (lf 7822347331036307374138) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 630578721870413832) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743115) (lf 3359103) (lf 7674728330355460833316) (lf 95117487743115)) (node (lf 7315234859) (lf 9371900836136794882072) (lf 7315234859) (lf 7315234859)) (node (lf 1663051) (lf 950360685840629772) (lf 1663051) (lf 1663051)) (node (lf 15638233288) (lf 127552476512264) (lf 15638233288) (lf 15638233288))) (node (node (lf 114909770817677) (lf 878307491057238046) (lf 7674701315354766327856) (lf 114909770817677)) (node (lf 92487031319405306755432466) (lf 1144037459110920220) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436448785) (lf 130856850292846) (lf 5436448785) (lf 5436448785)) (node (lf 206716105818200) (lf 1044939576550342668) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 10330573028832560988180) (lf 1144026463994478627) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911211163) (lf 105565196386356) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 122607358541872) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 1153019371074240532) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3424597) (lf 140751448309840) (lf 1122313)) (node (lf 1466531) (lf 7084261376612771282968) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 9371873836529263165504) (lf 117111747289221) (lf 117111747289221)) (node (lf 942187) (lf 936836692550746120) (lf 942187) (lf 942187))) (node (node (lf 43432789811215) (lf 878304191582781456) (lf 1044931881713664038) (lf 43432789811215)) (node (lf 96768634470564) (lf 918828887084204060) (lf 96768634470564) (lf 96768634470564)) (node (lf 59928820162573) (lf 950352989393338382) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735147) (lf 666609717912698892) (lf 8523735147) (lf 8523735147))) (node (node (lf 10403094675) (lf 12080930868) (lf 7010591508201761865778) (lf 10403094675)) (node (lf 64324987412501) (lf 109961766567966) (lf 64324987412501) (lf 64324987412501)) (node (lf 941365585509941392) (lf 127558315442212) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16846250171) (lf 792721504877281294) (lf 16846250171) (lf 16846250171))) (node (node (lf 119307817394313) (lf 774698303697944592) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362510381) (lf 7600923348458071916596) (lf 4362510381) (lf 4362510381)) (node (lf 14564270233) (lf 127557510299704) (lf 14564270233) (lf 14564270233)) (node (lf 3490073) (lf 855774099891798052) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 828755800662409258) (lf 1335431)) (node (lf 837756402512576650) (lf 8264952072126085890064) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200686117023) (lf 123158187999296) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056403) (lf 127557510496336) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 3260771) (lf 7674611236765148987428) (lf 1138699)) (node (lf 3825606693) (lf 105563317338136) (lf 3825606693) (lf 3825606693)) (node (lf 44535120437257) (lf 1004393985495842824) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1044928581165465608) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854093) (lf 900827138058944536) (lf 801734199408476202) (lf 26939175854093)) (node (lf 12819161231) (lf 17046683676) (lf 12819161231) (lf 12819161231)) (node (lf 61028197523471) (lf 950363984912433172) (lf 61028197523471) (lf 61028197523471)) (node (lf 202317387923504) (lf 738667311950757900) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 99516071190675) (lf 15033983072) (lf 1153035866567475262) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 7600977379558972555294) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834406084) (lf 1071972720931880998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310388927) (lf 1153052356020912142) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483200005) (lf 3244349) (lf 855781796473192498) (lf 2483200005)) (node (lf 8191075032088930599054) (lf 7600923328666862616592) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197744801) (lf 7527136375461634375738) (lf 141300197744801) (lf 141300197744801)) (node (lf 14832804045) (lf 17181597804) (lf 14832804045) (lf 14832804045))) (node (node (lf 15944059559941) (lf 3309941) (lf 8781451909986754379812) (lf 15944059559941)) (node (lf 12550758539) (lf 7600923333064909127704) (lf 12550758539) (lf 12550758539)) (node (lf 119310502109321) (lf 1071979315988381704) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 828737105475076104) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316511015053) (lf 112161125400604) (lf 127554758213674) (lf 97316511015053)) (node (lf 4362477585) (lf 954873077803057180) (lf 4362477585) (lf 4362477585)) (node (lf 44535523155985) (lf 116010423418930) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443547861) (lf 1044931879968833548) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080563219) (lf 927847081589628992) (lf 17181769836) (lf 2080563219)) (node (lf 12886417560) (lf 7822257251347178405932) (lf 12886417560) (lf 12886417560)) (node (lf 1777863) (lf 1098994318964588586) (lf 1777863) (lf 1777863)) (node (lf 3293443) (lf 1044925283435839508) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 127556100816958) (lf 2617319431)) (node (lf 1008894837821472912) (lf 837753097467166744) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 46734412161093) (lf 9371954898024021098554) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 6789041405042750504968) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112709673787525) (lf 3473791) (lf 936838889694953508) (lf 112709673787525)) (node (lf 3288702989) (lf 837756396002066460) (lf 3288702989) (lf 3288702989)) (node (lf 99740291179273090748661770) (lf 1004417075508805644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 140746616045576) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559497) (lf 954870333990141982) (lf 7674728336952530599984) (lf 114910844559497)) (node (lf 1089973376486105250) (lf 7527046288075924013086) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 6510223377) (lf 1004393987374891044) (lf 6510223377) (lf 6510223377)) (node (lf 206715971371064) (lf 1044942875085275148) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 84122774184073) (lf 1008922877850550356) (lf 84122774184073) (lf 84122774184073)) (node (lf 855786745484361882) (lf 116560312827956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385241) (lf 950360688390766642) (lf 5973385241) (lf 5973385241)) (node (lf 3490065) (lf 1044939577087213588) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4899086345) (lf 3424599) (lf 17181769888) (lf 4899086345)) (node (lf 125906229502117) (lf 8264852997332330070040) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 7600977402648716738632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 140748226887688) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 927831143100301328) (lf 1044936279760240678) (lf 87420906365067)) (node (lf 11879669927) (lf 12080021532) (lf 11879669927) (lf 11879669927)) (node (lf 100344827885064449117683724) (lf 950360685974847502) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735119) (lf 792721504743063564) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 864790088998453300) (lf 1153022671622438962) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 123155906297886) (lf 64325255864357) (lf 64325255864357)) (node (lf 696403) (lf 1071979317867429924) (lf 696403) (lf 696403)) (node (lf 17181917428) (lf 1071944681774759950) (lf 17181917428) (lf 17181917428))) (node (node (lf 7969714099905612644488) (lf 900799095143366672) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11658630516849915559964) (lf 8265042163909842763828) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 680011) (lf 1071972722139840568) (lf 680011) (lf 680011)) (node (lf 3440925) (lf 1071946882005975076) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p40514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119c743819b19730b9c767419b871a3b4c1c58e69058e09dc952819b19720d92942c061051932e62338e8704d21a8c1b3803f04f6205446088a70046005473b8155242e039c9428e9c915700ac00a802308ce3a1c13486a3007e09ec40a88c1114e32dc65c858b0b223b2c9548e9d1d9e39dc36f815511561bca954c2ef254e48ec33e86eb0902143c314528589da3b3c36cc6df0de5066e95284671d0e09a41c68ed30d460d9c1c58e69007e09ec40b88ad0fd2205446088a704ee32dc65c8e5304463b341b28015005605bc0bd819b0b16164476586d90d5211fc90a86bb0d2d1b6633e86d909da120236cc6d908ce3a1c3519284a54f0bbc16152a58da63b3294dc49100591b4e343867f0d9d0b1e13b84671d0e09a465b8cb91d4e0a4c7488ecd0d7e0a4400d801d00e24a6c1ae836506ce0e2c1c6867f0d1a1cac7348ed3058e00fc351827b10321b4c446849b242a215c76592a388a61644232529b9d4e119c74382931d2209dc76686bf052201c4039801d04d232dc65c92a306c20d9c1c5838d1cd23b4c01f86a305b609ec408881511a22304414883f25363b3a951c67f0e560d6c2ea83bd0bee1b4a94cc0a725314a8600e8364a3931b8c8e4529f82f206d294ec0a1023e032a94dc3c308ce3a1c134926b1d3a0f4c763842f08010b1e2338e87058a0b1c1618e9ca53309a416382aaa52f01542ce81b4a52b4854368529380e60a42906c05524194a461b3827308ce3a1c912836f07063ac47698729238d4a3e10e821b00594a3620a83dea51709b41e3842f24c94a2602d802ca50f1c1434b52858de63b3a941c6e31da11ed63da800ea503086c1f1527f84d60d523dcc7b9001d49f63948ed2a4f717bc2d1483591a220d23fcc1d90f8f1f1c3fc52458c8622fe3c286230a2d146e39c819b0a3622fa3c3c401248a20d23bfc77f0c221e1a93cc06f0ba949de22b8480a4eb01cc2ea52738c86145a938d26308014916468883c88cf4914233526d8d7e1b3a455c4ed01cd1ede13783ff107a1edc41a926688cf119c93647c58f8a22aa937c27100ae1ac4144526da39e3b34410c6b90d9d1ef63de8820914719e43e288a2a4d71b7c156526984e21abc394828b002a0d8245dc83511a222ea933c17106a5497e138925ea4cb088c05182d507fe0aac931d259107949861388286a4bf013c143525da4b21f3292bc45700ae1ac423e47eb8f3a1eca3e0c45700ae1ac423f446788ce3b3228dc7c10fd5119e28d8467248609c43558287009e394c734822324ae3b2a92dc6850d9d49664688828a4af3b3c28a84fb05d62bda924c81f2473234c41b451b80a6119c1389245050d0a0e13882828a2b146c307851488cf09c417982ed1d9e394c74e924908ce3b2c3589239051149562728516a49f17dc269523988ce3b2c3588ecf05e6394c1768e9d2492028c36f82c506ce48e4734924d1d620e44769869b1cd200e411180a30dbe0b1465b924f24a71bcc069925191521f4e44687d2a49f115c276847d090217bc32085a2a49b00e41118457014609b41e58171056220a43db87cd0fca034c0cd84ed0b16120291cc3670dbe09b41c7839b1d623b4c1e58723056220b43de883906a9119e1798e5305da3a740518ecf0dbe09b4162869d09f648e42338eb107960ac441487b7114a1bca233c03d08a60e3c1c88e691da6088c2c880d308ce492e3e788539182214a91cc2f31ca600f476784fb0d3a114c1768e9d2492028c36f826d058a09c4144867f0d5e3b4c37988a5114e1edc3de882910a60ac423383c30796164475892391cd1492605186df04da0b141388015005e015c13e80531d9639a4229869d09f6088c06987cd0f9e1edc3de882910a60ac423383c3079616447588ed3248f1ca41b152458d563b32921c27100ae1ac41435241914e48fe4608814a47b1a7c01f827aa4771bb405c82c2a47305e41b152378f7a227433c52358c7217b433452338fb248c646c8804a45f1ae48ec522d8d521b32915c72907221d1a914c38d0775489674383811cd1291e523855d0a9e4892523d229244a14f452352298aae152c63f5227876a2a7a912ca4f0a8629127dfc383070a3efa911c0b90c5148863a5875d0866231c4648848a43f232c90ec8b510bd1b5e32685f30ae619a236ac6d70cf61b5290dc2931d114866326856309c214ba8f5c64f23d54226135826904da422290bc0ad05de039290ac4bd095a1752909d14f0e2e4652908d20b0e1d1dd63bb87750d2d483e8ed824709ab085c01644cf89aa16fc267520d88ae16743568480a4171b9c3728628a41317dc10152078bee0812902c8912407235443a5201842e02ea8ffc6350b2a089443bc87723fb23243ff51fb8c62089432c91f98ffa235444851f789b213f28fac4e90a6947ce32885d50f2a18a28f8c64f091a13842b0852ea3df1db48f6c2b507c947ae2468532a3d3123432685670a5d479e3b987a4a3cb19342b6863b0ccd478e3b68784a3c30c741f251df900a23643f751dd8c96084c3b2822f07c31e34103c80d113223820fec2070b8607f21efc3e10c4e0f7a8edc1c9042a091a8ecc6a70d99475e1a28557018604d28eac2190481474e1dc8200a3a319142ec862d0cb5473e7688ecf0e263a9a8e6c6450abe179432f51cb815602bc31451c984da0f1c15651c782f20d828e2c04d01cd) (q (ReplayFast.packedGroup 6 0x4b463b687809047208c46b52cf8ca610848ea52cd8ca64b2e2108814a593194420f82410c4e1e8a941d28310094b1e2f2864504260274116476f8ee21dbc34b52c5809a06b401180eca587161c3b7872ea58319443b984250f514afe2c1863f0b454af62c185a2a57711a42cf52b98aca138428952b7a09a10c481752b58b06167a959c899112d4ac60bc835ca5531ff43f8409da3be075a04dc09b0022027294cc651084e1e8a94ac63d0f014a4e37a871ca52316b432d52858e061c2434b4e698c9239a2941c8d9111d39a632d888f11b2201446b8e68a4e3085c07f823e9d3b177c2bf8e9ca493225c44c884ca46b223c912c8d911ad473e08e82249da7179432d4ed1891a134a767d2050b2d3ac6325840b042608b243ac4a910b721d446a885a9d4f15fc2ec8597240a474274ec59703ae3a4643a88d50fe139a611685b70f19398e21187a2913b21d446a880690771ae43d0483781ee04da406c89910191ff646a87fc9057225c44c88cc90532014411c8d9108d207640288d90ff520560e291d49027193491a46c9842e090235ac63f08d21682339c3b30bd60762240c6c90d8e1752002c2730d924a4a000c4671d0e000475382db00090e1e02680ec86eb0ae434b42b3919a066e44c87f6833302b40724007906a2042002c0011d4e119c74380051cc60a4c7488323239d00160008ea708ce3a1c240800711824a440024007800e000475384671d0e20b494c8e9d062e473a002c00701de3ac42338e8704d2205441c8ecd0d7e1c8476986a30e4609ec0028356800f001c76380ef078a3ac2004c6a9252900060038ec701de3ac41e280ef1d620004769872308ce3a1c351837504d2066474e80091d220c2435a8e63014e0acc41688c1102a20e41ab800504f60b4c767400983323a740778eb100023b4c39184671d0e0dd41348355107622b4411882f0336398c1888ed10dc61adc004419b814e01841c382b2833303bc75880011da61c8c2338e8706ea09a418182ff060a398c7488ed100c21adc1aa9249051900062338e8703360664000419b800e3b1c0778eb108ce3a1c13486730d6a3a444098ed1060a0c4474e8e6307a20184146881f11a620ac0cd481381de3ac40038ec7078a119c74382690d6a3a4433980ef1d621b8c74e83031cc60184146881f11a620dc33b836f06a91ad617f830b25063a72000c0010d6a3b34390c6a70d9d000676780071d8e03bc758800111a6204c41b83c508ce3a1c17380ef1d62119c743836f04d20d4c002827a8003207c76686a71d9e119c74382690d9e1afc748828d0002018473183031d3a0b4c0778eb108ce3a1c1b780071d8e0f14134827b1022234440e8829055a4aa474e8e9106064a147314009851a0024159400788ce3a1c3908e9d059e001a390c4671d0e0c041898ea709030a4c748400788ce3a1c1348007118220b42408ea705263a44190831f2449001e0778eb108ce3a1c40a889d0e4249c4183830f1d223b4414a86e30d6e3aec21a80071da639a4767400784d20dd4391800704f539a62338e8704d239a2938c4671d0e3a9c1498e910642473a734c3b906ce0e6491e8e688e43119c74381998d3e3b3a003c0070cf103be2338e8703323aec077829f1d4d1206187928308ce3a1c134830d24e103be07781991d76119c7438295060e3a42077c48108ce3a1c1678e9d03321c8475d40eb81d6004c07752a985fe066c74e4481a5523b1c24081991d7610b45d552a184ee1cac9508290a55339dc2238ed4a4e332e4731448183323aec24087211d39394e13b8e528903066475d84671d0e12040cc8ebb08ce3a1c1bc82c504d20c241838e631d8e029c21683c724e20aaa912ced11cc6485e3718cb89d9701ac2ea4841915a2102729c1790726491a65cc0a7055d22f631c85a28e43119c74382ff09030a54748419b88ce3a1c167826903350e1e339828c858f1af4266419988ce3a1c76782e708ce3a1c1638e5300760e1c93e8ed30d4606641e1827704d2485c13d8815102e2304456883f117a101411192251cd2162c1c591c70e421ce2163cecf08ce3a1c1c3927d1da61a8c0cc83c3058e09a424082ef1d3a485c65c8ecf058e12041778e9d0dbe0e1c90b84671d0e06641e18269000600fc1588e6910520e2c468883d080210ac1dc4481870e49f413b84671d0e4aa40178043007e3b2c73484570716471c33f872d0f0a190c3208480a55f18a48e592aea5530e1c90b92a8a55f142407652a988ce3a1c1c3927d1da61a8c0cc83c3058e09a413d8815118220fc200842b1cee4a960aa834e99731b7c65c827a833747240cd82aaa4fb09dc1c6872906c1215e4468856a44b088c7348e77071607ac0d8521784ee119c7438367070649f41b04cb99022234441482ac870f32e41c38ece9157123c269438782f2119c9128e69002a008c0cc83c3058e3a1c134869f247a205446088a7107e10141118e771ca6055490b80e71d3a13b436c419b814e3b441888e6283330b1c95482c708ce3a1c0cd827706be1ca4769835d02f239a41c38cb904d21a8c01f827b102e22b43f4817d02de4a941dd8223039a394c4558198a55b05e4955c04d03594aa62218ed4a54b32e40cd827708ce3a1c134835f06ba1ca40b781791da639a4351803f070e09ec40b88ad0fd2065c0e683ba9973119c65c8e868337) (ReplayFast.packedGroup 6 0x4b962f992e4a5871d3c961523b84ea48ea8f2c5f323c9476e32991daa7ef070c0ff53b78aa24eda9fac04b0a254fce0258092848f194c12353f18456181429153ef891a15a426953ed89c2145a3fcc7f911354b1e0dd92c6a7d7011404953e982ba026a9efc56f099911be2c1873f08dd20ee3a8883aa76306449d853c9840208140d0931ca4e3194c93852e58c9a18ec2b686689da70d0c38e4e638d561b4244bc077068604e242fc6510ee6398a42dc85b09411fde3228ed30fe7225c4498899119223343f993c88b3f191497244a58b0602042f583b527be16dc2d981d90fea1fdc45a889910be2334252875f08ba1cc42cf53e7916a16cc42f84a6a7cb03fc081802ca79317ac1da808127914f8e26784cd0d4e1af436753e1838a4c0232dc6450cb54f7e2c185eb076a4f743ae85b51196233445a889910be1fdc25281d308ba06042d053dd8bd60ed404093db83b24f66159875ca7af093410053d589c24f4e31d85630a212056326824d10294f4632581bb04594bb62ac871ca3ab09c49764823904610ca5d5cbab07de47529e7c5ad100947568ea8ba8a79b1dac3b4869690bb232442e53cb8dea0ca2401c85110054b6e30992daa7934e740ec53c7838a092404881fea78b0ec43a58765081a4f0e3ae88c311af236432488d70f194bf632692fc9073230441c53c18c621d9410884111cd339a42d685ab07c14efe0618f04a77b085426a53bb82ae14429d1c07f27454ee62f18765082239a29dbc07f276b117c25452fb8be24bea9d9c0df005916562bf8594a7631cdc74e53a78c6a063c74e535d80fe04e28ead35d274e1eac8ea8bb69053192c41453a98c3a1752402c64b0866211c42488d911922014463822d273b16dc3ae51d5a3aa2eac995c64b081e0d049ce85ad0b564cac46c884727514ebe457871ca75b0d0491053ab86824ea61d88432a74f4d749d2c63d26d31db43c14fcda6d23f329d1d361274304dc9cfc85d11921f6a9cec40f06820ec4910539b88be46aa9ccc081272f1214253539590d61f62998c63726614e4e2ae834322c94e4612b86d6a71f0d0c8b8538d868210ca9c5c271073d4e2622f84a0850f0e7c14383a0a6bb4d745da5351881e1d2c446c3b10c9606ec2f5935126551efe007888d0f7d4e0e318820b25bf192c96f52fb8e864bea9aed1d517561db49c1935d0f654e1e0dd81d6a70b0a4c81645a38b0619042d1535d8ca2192c9828897113222dc46683b10bc60d049a4875d08121d243d486f50e1a4d7210ec21d09ca18a29c1cbab23aa192c9828897113223343b693830ca20ec42f1834126921d7420487490f454e0e1d88bb70682103c9a4538180f607629bfca1101862eba9bec75726f71cc43c253798afe06042cb428780a60a1a9bbc3b903f94dd62e881fea6e7129c9b8d21d0fe94da61118f3ea3ab47549b48b58a6df15748b2534b8eba1bfc9a588caa6d71b5483f47e190a21f82435c8d910d54da65d583b1175608643b692cb08424da4128936aa6db1ae4387536b8c7a19341df8a11067e4dac332834f1b924534314854b0aae2ec42708baea6d728441df834f067e45529b4c2190c9a090c1df8109069e0d04816536780f601fc54441db808a03920e9c1db0b5a074a965c64d049a4b2a9b2c57f0bba065439b86350b2d4aee2c192baa6c7030c29f81348d6b160c35a53618bce01fc2428545094d4d2e38e88b3916a22ca8ead34b23aa2d629a4c645269147568ea8bb4a6bf0a5c752446f88de167a9adc7410f0947565d5876d084a08641f28645084a4c1444b8899116e4d6c8ea85d325821bd4386834126bb1c742a38bb0a6b719149828897113223341d885e30432109432881c5048e0c7496093598e921d7293dc5830c821d0c93d53578d1200b28eac2190ca647549718246a613177c98452fb8b06190497d535580920e929a9c6430f054d2e5db934b17554d4646c934f91861d729a5c74b0c924d2c5da534d8b5a48829a5c3b10bc64d1c9825349a62a4c129a3c897113223343ae534587561d729a1c6430f094d062c192faa67f1d9499ec41107c319241f051fd8fe647f4112533ba63e1d6a99cc7310f014cde0d581a300594cd603e84a6a66719043c2533181860892997c4e10c514cb63128518a657201446b822d0c0e1e32994c2b30eb54c9e978875687c30f8411653258be20802987c6510f5a4c3a991c6110c260f8a414c22d105210ca990c091240d4c7e90188c4a63b022c042802ca6371cdc3ad53198e064c5a767c57f0c5a474439b8ece90fb236443e85b8a62f1d3c3a88696a62b492421945a38be2168a989c36f1fe9213e428884ea623237c437c8b510dd4c3e3b387a2a61b01f40ec530b8e8619043c05309831e075a981c64d26054c1e1db8450a60b178c318865aa3c3478496053038f624bf2980c653084a475297fc7ab25fb18f433552fb8352168a97cc5e70eb9195e2f085590cad4bde35f86d0a5eb472c01652f38ed21e02978c5b3094d4bbe03e81d4a5db1aac14252e98ca64ba2975c5e10ab61962974c41723a94b9e08691f0a5cb18c476952e38212099a948c847109a236444c8805112e4a4411652e18c26189c3c248bd8b0622f296fced30376226c116880f90a2203a96ec63b0ae219a296dc6270f014b6631885e51da6075c96bc89325ab23243f952d38c7a))) (q (ReplayFast.packedGroup 6 0x53b62c994eba63e1d5aa74c0c329cf117c781545190da2374a2854d390fe21743f1875d094e06e41d394d2821f085c087823e8f871f0c46654a1a94208aaa72c3811e35538e24a811524310dfe7a6837f1e3553869b187130a01537e2c884a8a9bb16dc3c554db89ca14628fcd1f90cb5536605480e4a9af21fc3ad54d58ee61ea2a69c0770409534635e91d8a99f1d9c3c254cd8ad2532e246852ca99321fc42e93b8a98f136442c54c58b82174c0ff54c380a211eaa60c5d3040152fe3128516a97b0144a5dc6ad08fd52e624292eaa96f18b42ec854d08be5082a12d4250b2d52d612394b3821e044c01644dda8e21e1226dc4dd09b6220aa58c07f264d52be9418658a95b16fc2e88202a52703c409192930a6952ae2708534a9531ac493b54a78ba60812a52c86f1129528e0e28204a94316d4291549f8a764baaa4ec6ff0a4e14942da949b8c0a08aaa4cc48d0af1525e20494958dea1ea2a49c45d0e624ad2a48c7fd0449523e2e78534a91b1024116548b8a2252263118784a90f117427e548590de237c3c8487588be18cc43a8594a90703dc456533ba676165aa40c6f50f1551fe20893d0a8fb1c343d9547b80a211f2a3cc52126221e2a8ffc1bb01ee075496a91fea8ef480c2cb54758ba60902a00d4010b2d51ce2f487310b4e117425454718c461462a37c867100151b63038224a5331d9c94c546b80c60252a2fc74b28bd51a600e81aca8cf109ca32c7730f45518e437880aa8c34f3431453798e624de2a2fc6ff0f15517602580450a29516e22e8510a8b31444028847ea6ab011c9aa54578c6e1ff443282250c0a13f2a2ac04d01c9514e2718696a8a31484a27c6030f155136303878ca8970afc1f2521b8bda486aa24c74b0f15511e1ee8628a88b08641235443808e02528ffc80910da47faa20c76524171d2c3c6452ba41614ac275543f891a14baa1ec7670f6550ee2728512a873012c23d5437884e091aa1ac4e30c5150ce0868530a86311a428a542f821a05aaa16c1bb041608aaa15d2050b2550a6318865b0416223ca13d2310455207640e822aa84b480c448865aa84718b439b940ca8431654901941f9122196242dc63308be216c2ca488191022382a0ec1c90059506e3128534a833179432f5417817600b2a0ac6ad08f9504e98f8592a8231384296540f8c0a148aa06c659240a165aa05c1c902fd4dce9b981d8a813169c92b83a4a80f1d9c3d2526b8c6e063c984845f24d5220e3df88828eab03bc233839e8b731d542dc54058d5211f2a01c5ef25794e7696a887f0bd64e7498454019d2207529dcd3b90ead4e8e43f93a30ebe117439885a6a7ff1ba416153fd80ae1ac414553f18ece1e8a9e4c82b0cbd4ee62d984a0a76f48c4447865ea747217443f84a10b661d72982c7670f414bae26c8520a5b321ac29052a780aa11f2948c4e10a5d49ae7488594a4cf1bfc29052658d5211e2926c7bb0f9d2bce5d58af2a47b011c02585a0a44f01a42ea521b8c72199a907c371249947fe32393f0a3f717c49e451dd8a8a4e8a753c64525b132e6322929091b309b493248d58ca6483a469c57f23fd234632291fa9193084c9dc48c78bb64eda460c34122e122d63168ea6915b10448ee48a18c8a4baa44fc6452609226613a92a6911709ac65c48898762489a443c29b24352216137926690a309b4935426984d248f2117c64b045d197e322865e86ab09bc1aa435784de0d5a1a9c26f06a50a36135828c855f09b415742ab84da0aaa158c26d05610ab613682ac88c7114c231446588a6119213dc26904f5148e32385228b2f15fc2cb45938afe164a32ec6450cb91e36324878c8457192c11542318c9608c23c7c6490f1d1e2e324878a8f2719243c945298c8e14a2293c6470a4d148632385208a4b191c292482790a2209a440c89911011f0e44c87c28fbf22643ef47bb91821eea3f3c8c10fcd1ee646987b890cf22d443347dd916a1f72412c8b510491f8e46487e290ff2324463486191aa2182432c8d510c9216646c887e82e723640b94845908a21623f4c8ad0fd11ed646887b48cf3227c33c4883914219e2304c8890c112206445860890ff22143044861910e18222dcc8830b711f8e43f85b88f8722042dc44df90c2137a0b9c7e302e5003e3e1800e8f771eec00753fb8e964cf63b282132679195e3228656845b192c11646598c8a19620bdc38d0e5205ec1b052bb8bde18fc95d53f9838a09023c8c6490f2111be320846e9077194441d52dd8c9a4b729e3c5f7278d1b2632986c8a56309dc95852ff8ca24bfa950c6c72541485e1369216a4571abc915524784ee491a934c39124d1479e32891e6a3eb193c8fa428b84e20a2a144c271051111e622b847888ff115c23f472f8b0e1cba0bfc58902fd0a161388284852309cc148466d8c9a19b2335c64d0cd519a632686688ccf193433345a78b06169a2d0c5830b4116962c185a489d7116c275447b88ae11ea23ec45708f914be327852e8cdf1934337449988b21262161c275058514c632785308a5b193c29645338c9e14ca29ac64f0a691ea632887a88f4319443d047a58ca21e92743c4671d0d0d8e13b836286cb09dc1b2436184ee0d821aec27706b90d7e13b835ea38f09dc8e342458ca6091211fc653047d090632982408487194c12147a38ca21e8a3d3c6510f4d) (q (ReplayFast.packedGroup 6 0x18f4320862b261e1d242e087670f4a49dc1a3844f08960bdc17e83a7076e1ba4056931701ce1c340a7815727c624944e885590aa6273a4e8c9d10a86276a492cacb00025564492808113a1589e0139316a81b1764a06561f8c86009400b827104ea0bdc17d834d01cd4dfe9bf8aeeab6356c498787510f5a584cb0f83c5079644b2b12c7e11135587e3d6930f06a2582c991863d0c8218ac3a48bd50756587ab11c24b0481587eb0f950b26760dc45ea561f9e56316aad8d60b0c7a18ac98787510e921eb4b10844f089658341d383bd03d6584cb1183512646190c31e86412b620dc4b0f56239e562f82b10c7ad0ece0c143d2561f878a3f7aad8ca231622304460695b1182558760618138ac3718c479556198ac6199ab0bc259260558563578284ab630654ad85613aaca1b3ab08cefd059e3be2b07c04f05055836227844b04aa0ef2b05c7ad2a2d58263219516aaaf52bc115511fa39651527a5c6411e9542f619b871ca133555c3ae4f4b8e7e1df2795c5e31e2b4d1c32d42d19e563c5416982d11e953c5685e82d91e293cae88f909905d23caab03d1cb2b960392b02c04d0369580e00b8019262d580631c85ed0cd557fe35d8752abfb1e24aaa55fb80aa00b2afcc5e30cb557de3178658abeb18bc2a98658abe702a407355f18e624aeaaf7c0ad01cd57b602980570b4157ae8b481571e8d4f262f1855927921d72a48c807018618dca4841d78bd6075a301c6030a4157a612286250ba214d2af3c5ed0c72577e95a95df257957962229516abc7086412f55e1a57a4ad40bc95df80aa06b2aeec6110c260f92aedc2b505ed576618b83e4abaf10dc81d55d58af61ad42bc55d3a3b6574c12388d50c4a125429755d38ba2072c29795d189d200b235ac5ef0d69573e34286ccab9b170495e55cb809a01442d053e5ab664f9426ad5b3048a090c0e584d4ab930404082802c8f471e8cae3d3190f4957162f2865aab8719fc1af5595849e5652a0fc45f0c5a47dc432941eab831d94a95501ba0560f2c80d55bf8c461442adec41704320f8aaddc219048556e62e185d109a156de3d6877e820f1254083852e8d1b1a343a35589ab6e0dc4ac455b79f4e0e047f955b5863a091aad9c21503920902a12c62d2849502e10a940aab63176431a85550cb22244901950b0b2d56be02280e6ab5b14ecad5c4d90a4956a618b82f6ab4f0ad41ef55a58eda0f8aad1c6230f49568637f8790ab3f18f4a8b559d84360d82a0ec1cb2839499e2a784d9090a499aacdc1090485563631d958cab3315ac33652c9882a113a3d7c7af2591565e3a58b1eab2b106ca3ac10904894b26a3a866b0b82170c96447c38f861d72ac9c5f30ae6134aa3ac6130c22107ca3a841f0f45564620d82448cdf17cc2b9866ea677177499d558f84164f42ac6c5710cd9562e08b8242ab130dbc7d05587a47e1f3aac2c5c30cd5560eac182db059e0b947945583ab063c4c16a9096ab070b2416f8f10ab031a1c3a3557f80a655f6357828a95ab178c56a409d837602749e8557b80aa49daabcc5fb0cb52b562ee85eb15a955de3198596aaeb130c25885d4aae71af435d85d4aae31c3c195556baad614baab7c62d0b2d55b62a788749597178c2f585e7159555ae192852caad31dfc3b495678d5e1d1aab2c6a70efd553616782db2235552eaa5954caa5754ac32c554b86e6552aab1c74b14615536aa69048aac31774aafc7370c664ceaaaec45f0b29556e3a58c38aab31d6caabc82b0cb155563a58aaaaaa71d2c61d55518bd621fc96a875d0b6e075aaa7c0a7055555361b79000aa970e0c7f95549882a47b2aa3c2b505e955162f9866aaa873b8472d81291eed55062af865caa7f178c4685521aa42132aa9ec18d1d4d4cfe3a581bb04164cfaa95c8d7111d2a1e4648a86a40b48149b241b7876a54aa0d8c1b7002a06c2a9dc55501862342a9cc18f1d4d53ee08b91f0a3ff2ecc57994fb23fe2bbaa9bc76508221e3446e94eb90fe1d5aa00c5dd0c6a473ea75859690f706ec10585df031e18d4a00859710e621ec9188803239e08aa8ffd1ff1509542e398877ea3ff094c12d953716b2177c0c787b10c7a18d40dd8a1123fe2eb403e940103aa1cc496a92d11012542aa9bc25316b2096c50895370ece2edaa9bc1bb0bbe063c3d8863d0c6a47fc5d6807d267250028ffc1bb041617cc33391ff0ace08945d880f7103947fe9bf863b23ca199c5d685370ac601f45d8848523fd53eea7d8bb2aa6b06341d68ea6aa671cc43ab5531809e0392a96c3b523a24e7444954fb95de53eca968a84aa5f02cc016552d95e62ed41da824f23a2224c96a8a11031e54ae03d81d2a9f7097c5da94fb150954a61d3875ca9f7046c579818f29f6549e1da8ea6aa4b518c2935523a5aa07529c0c3b5270154860259276aa3f116c314551d80fe04daa8dc415089554663168658aa2f1d9c3c1551589c21462a89c5d3048d544635c86a70d2d543e027828aaa1b1d2c3ad550ba8fe2ea2a84c77307c5541e9258462aa0b0ed43af55038e1a1ea2a4dc0f729361492098c0f70261540607b822aa8ff084ca3f54ff80220a42a7ec2a122a953ee0dd8a11049e2d62a7cc27b108a206aa7bc7070e021a5aa7ac5e70e96192426c84850dfe1484436886f29a6237c300878aa9e7082c11654f1a43e1d5aa77c4990ba9) (ReplayFast.packedGroup 6 0x37cc1cd827f1a2236346658c9f1b320bc4b3588210655332e6c98d9d0c2e182c665851909f6088c58b4d8d993e37f46cc4c9f993e0a6414d8cae993f36341528c9e9bfb130436a4d9d9bfa0a646ce4df38c32182c3c24d8f9b1e5ab4b5186510ca610a46a24d8fad5a5a8c32886531b1e10a46e64d8f9be65ab4b5186510ca6363cb3a81f50852383465986bf054235bc13f86ce9bf3561c13d4d8f9be65ab4b5186510ca610a46c7829b196607d4b3a4df3ad465ab46fc86510ca610a46e68def05320a94b4c4d939be60a646c94df98ca2194c2148e0c9b3337e414c8d98ad5b186c30c82b507ce576c1c896a0ad57325c1508d30ad531a24147802ca6af011403380930522035c9ab56a78d7e0a42b52c06700c60caab51c61b0c3210248f6969aad431864328864d0c165a7e3d98780ad3b03dc678569bacf219443298d8796ea30842088c089abf357c6e58d65052a361a6afd69b1abe0a7c6c6569b85320a4c6b556999b1e32ccb4bc6bf2d2b019c14856938dbe0aba68ec85d272d344668e82991a214f6e0dd93daad2300ec13d568f9a6a34c414b8c96ad1b34f42228ddc886f373421b8d3cad1710ec21e8d5a997732ec1528df8ad135a246c38ca5052e3592b44d68905260a6c64d5689993e0a846af56879c2a111c6a256758c9a194c1304dd399820a8c6c14d778072088cb3a4cd99ba636641498d769997336414c8ccaad0b046c12f5683acde3852b40c42f085a372ab3fd6571a8959f637f8e42acf3194cb3c967b881e10345b956798ca2194c60a840b1701561eac380caacef38142188ddcaceb1f4c06556738c9a194c1a48262ace3029c157566f8ca219343d9566b8c9e194c054966aacdb1b8c157566b827636a2b34c11b01cd599e033802caccb193c3298b7b0c9e19442088c34acc7193c607566181520462b2fc20b0c620892b2ec20304c1596e2f1865eaa331764a8c565987221e12b2bc64d0ca6098a6d4c0630231334e1cd8784999f334c6d482f3199d334e17682f119a559561cb8784aca7594c6fc466b8bea19aab29cdd3053e35dab28d0d105463b22066c03d08c6492c066564f8976495a7e8d64f1fa20e0485b564f86e20dbc7dd559b8836566a96ec5f504ae4b72b26c4850a82148aacdc24f2b35592e1a58255089159263948360abe7011409d95f298ff154c63f56478a7a150c6404c7f8a8e156463f54618c865182b22c4c10d52012c23f41318a7e04c2b21c59710ee4cc2058c177016200b2b20c5e10cbd53262d485b50cb24a0c11654a58bce5322987c5470dfe4c3c3c585ab0b661964a528520a61f237c470886f256614842d48658a4ff17842ac952aa25f1c8c93f496d80961aa4260847c924b0bc402780ec85a34c3c3a787ad12da44bc3b387830c8618f431589250e921e9416883a71e56267a168c44b068e006401580270d0203b493083052bba0d94168896aac7f58dc863908f053a3a22b1bd637052a0a8c74956379d7a58ce14b90feac1b03dc8ee55e591662252ad8c6410c8649da8c2c13d064d460632180ec92db4c3c3a887ad2c2625b288ec49b0d9943ee00b802501c925b6492827504ee0f7c1388273217643ec8c0911d059e0f1c4b68293068e451a897d30f0ea21eb43b387a5225e4614227844b2c5a58ccb0995b126a61c34af2863d2c7258dc2ba95b70e8258341de8a4703ea45944439108ac7b4594884829321b958ee87b90af052e3aa2b1bc5cf0b8258dab1cc6ad0efd58de26884cb02ba15e2a0fc54d283d58d6b1a90b505ca3d1ab1ac2db05be3c82b19c74f0efe58c635783970e8d58beb178f3f05b63c72b17c2e505be42bab16c6412c1558ae7a491c71de958a624d8462a30b1eb43b3935306964612b10ce7920220a5c7fd559f808e02628c2d5b12c421eb43b3930f0b82559449285cf0f4a567cadb86ad0e1a15e42659184ac435884ad8930f0e9e58a4b0595dd06bd58a63d687410efd589e16a82cf1e35587e79882e5213d580e1d2817906c9571e78682e5200556c698787ad0ece571aad4d5a905aa0b9485155a99e6a0b3c78f512f8f5a1d9c3d28703261e1eb43b387a5262e44bc3bf86af068e56a2897c7ad0ece1e9418587ad0ece4c3c2e08f4b2aca24943a8874f0b9e1e94227844b062e0a44008801b003a019c38695e50c7a190caee80ed06ca44bc98cc283072e1dfa897d583225e58342bc84d3230b291c8c250a9835e0e8a797c013004606ba4c2c011003a06ba492c7ad0ece56c41a8930f0f4a24943c1877f26461d0438183c5130a261c98b4925924a56c43d687670f061904797912f069642a2797d30f0f5a1d9c3d2892506a21e0c99195b10efe1d0498c87511e5e584c93096029e5f3cbc98787510f5a013cb099603a25a0b3c8685559804e0064076531984ea1ba4b1382c2a15324943d687670f06190c07595b10efe1d041a893230c824c3c3a887a5225e3d6c18290a907961b3c896512f8856113c22583b723fd42a65098af101862eea797cf2f225e0b547ac4f2f85ae0bac7974acb83d2024a4edc9db05b60b8486949dba1520b9c8ad49258f5a1d9c3c195b1261e1eb43b387a52c3e249413f93192b6224941a893230f5a56dc1cb844b05da261c1e289d1879644c2492d5b1261e1eb43b387a50efe1d0449287032c052496ad887ad0efe1d04398961f0c86)))) (q (q (ReplayFast.packedGroup 6 0xa846ee4b5b84ca2d6c30d8ccf088a32ec6ee4b5b8c365a5cb294a1396b60b6c5094b5b971a3592506c6a90d9d0996132843715e628345ad82db171b0b846bd4b5b8c3610dc1328af3141a3594509c2e71bad2836506843704ca2bcc30d8cb324c2013c02980491c1a34f416f8cc6941b0e5cb50461b8ca2194c30d8a1316b60d2c5068e150851283621b826516b60d2c5798a130c360c046e38a0c96b7186cb458d8e9427186c509843508760c1c66c4a138c360c0421b826515e659bc6a2461b9426186cb414a138c365a1a506cb5b1a71186e13284370c361864328840914262bcc5c68a0d060632fa506c2650ca2284c3278b8d18ee194c5cd8a0d1786290cb2b8d5297872f0c13286511426193c5c68c770c9a31f421b8af30a8e337c6784bc384ca28345098b8d178619443278c770c9a31f421b8af31ba6151c66f8d351a96057cb478c97053a2ce46a183f51c2a311a66fc15502c2337c1758e22997f0f9462383f516712f0e328864f18ee0c2c18482ff19f236f46e9851d1a7205846da4b8d942609943298b75142609945c64bbd8c5a3caa5c6c4090c361864b4d83e5060a0c0c3268c1f0c9e306c37f85471aae341c71380f702c22892509ca0d086e0d2c5098bc31a122ef420896631446354c220844717192ef668484370c9e194c65f830516f6356c37f84431b422ef47004d5b8c9e194cb3e8b7a9787284c5068bc31a130bfc65fcd39088e370a5e1c34b0ca232fc6848a311aa611042238bc29aa75a741818d389a13193c328966518b132fe328865317012f0e21b8b8c9427186c30c840907ca0bfc21b8a13171a111c6a18d35053a0a5464b8d312652353a5dec29d052a32fc6bf93291c652e366d28e05053a0a546b74a13888611046ad4a0d886e186c30c840905520f9470e834b078e28345c6844714260b5c7204a138c9e19445098bc3177a03dc37f8d090622390a5c6c61b0c32102415483e5078e10dc5d48b5b85ae354a506c333086e193c328864d0b9a194c2de8b8f16b62e245c68a0d05ae0b542a386ff0e3622dc95987df239a29d41db8e41088e081403b81389c3b186c30c840905520f94b4d4dd38c9e19443298b9b18ee03dc5214d99871e0f8a143c2ff0d9509966cc8265050d367613b827507cd32be377869684cb3674132842b0c9a194c6c98d9d04ca10ac21b8caf02a20d3a657ccaf04ca10dc6e94e158c3618641c48dca9ba75a3c6968d4e800f001c1ab4dcb9b960f8a6e6c2a1192d36766ce8caf995e37341c68df2999f333c69e4dcd8c3618641f1831307cd367621586510c9a1ecc21b8d8d9b4a3774149829b1adf360c66093291c7135ae13a82c30d1e00b2657c6530ca210ac2148cae9a8b370c1678d8299671abc6f94caf84ca10ac21b8cb31b1a32bc21692a51a8532be6c68caf04c932ce132842b086e59e46a2967503ea32cc6ce8d6f054237340aa8d6a9b3b186430596549b2705541314d8dad023672696c6ab24bd33ae0a78262995f32bc0aa8d44995f10acb3f46e38dc60ab230bc72306ad09966c98dd31b3210ac6578ddd1b1a09946608ceb086e185c30585bd2cae05847168e151b060e541cb92431a5a391495e8e1d0a26088c2c884f5168d385614b83071b493636215864d0ca609842158e1519d610dc30d861903d65a6c69683e304460e2457782e51b050996326865303ea056c1324caf9ba633ac21b860b0b7a0b7c6578d83072a0e5c9218d2d257a39146c68e1c995f0a4c1508da5195e33026e9cd99050f364c1434dc78c361864b2b815b1c1a0e3c6e34287885610dcb3b965702b638346e9827107360e3c14386ab1c71374e6e98e04a83f084c9e853578bce507a994c6ab1bdd383632685cd0ca616f4b2e4def809249826e3cdc71b970c041f34dc78ca2194c2144d9d9b9a10c46f74d999ab6364e215966e9b1f10dc1a74d8d8446164457d4d6b88560d3a68bc6a32d2133666988d35052a350a64fc61b0c3247b221bc437193e356a21bc437068e59ba64fc437068e59ca21bcd8f193e10dc6f9839719b25aac2228cc10542360a66ccd8f2d1a327a21bc4371be5332e3628290886f332c64f8397197610da667cd31052634d4b4b8d4e9997327c6c784390732173430d838d02fe0e5c1db874105ee0bf413a966b26ae3364410832e9977360c1498da5195f5a5c71c4437993e186c1c687311b1e0edc1d386192a92371c21b80770ca2194c1e28a9d182a2dcc3a585eb03764ca40ec4c9f993e594c6af86bf2d2a326a652c51101cd326e6578c9b1aca0a8c6524c9b854a0a7c64d4caf9b9635ac1508cae993f186430d8d8f2a920b141b385cd0b7a37cc1c8839b193e372c6eb8dc71a2e32ec6678223076a297458883c51bba080421f8dcc997705c436f83cb055a20b441c8352993f37cc1c885cd0c360e6c0bf827f04fa09c464f8ccb1b1a0be422b8cbb01b61d0c93b4cbbad5232ec0164d8d9996115c64f8df30722173430d839b02fe09fc13e827105720adcb548d118e7a1a5a665cc9f1be60e442e6861b073605fc13f827d04e2332c17c82b72d520a4465dc0670d9e32ea665cd8f04e209fc6f9839b0722173430d817f193e34442de827d0c9e172c3268ccb00ce053c14880970d7e5aa426580db0af1332e13f8ccb193d34462e685bd0892080418982f926ae332e9368cba993f) (q (ReplayFast.packedGroup 6 0x518c11585af10c2201ab91ced117e50ace2f5807d03b20acc3ac5721a7f62ff2b8fc341279d5c762078c3aae37102c60950bf8e6242fab8cc7410e7a4a12b8bc73f0f09477e918922523bd5c562b491eaae2702040ec5711809e5afab87c38121995c3630e8534ae1719ec33f8752ae1312041485707a1c6465414a910cae0b1a2434987532cf155c61399570ae071a0c34586ccae031a0434486ccadff55cc3664d5380ce354ab7ec6d520dd5bee341868b0d9d27c603f89f0a953015ca5456f988be419ab7bc45f15695bd604d8e7eade758e423c53c38e961d9420893c2ac2720ecb09525b8cfa496ab78c3952ddf014c14456ed8de21c7aa26c75b118648c4912944d27a119e63998678add701ec9ed56e9898e1b52a17c569285d580eb01839eadcf05e41b156e5a19e0b3c89556e38e964f0ab70c6d520a55b7e3958752adbb45cc16d90ecadb712ec91e847cadb31bc419e80c51e8146463899190adaf0b6c877450384e209d417a44ff89fe17e428156d59826104461d517f86e245faa04c743281145161b89144ada70d1c8b85405897250128cdc17907160d828c7d15123361c548c756d18e9606ec9ee56cf80c6024ab65d6cb20a95b3635782f324bd5b2e7d781d11cf55b26356805124ed5b1e0dd9500ad8b0d1c2244c858bba179c64255f78a7657dab61c0ad01d15b0615d83e4ad7f1abc14456bd81e2058ab5dd11b05b64292b5cc80925aa45eab5bc4950a695ad63a593d286530ad419456b38e964f72b58c11500595abe2f1862f0e6e50aab56c27d05f95aae2089440a9331344a4c84cead53019c04b542b8a9a117ca158658ad4714c429a848d0af95a861a3844aa7630eb49d85409a57a17bca04468d8cfa1a32b4ec27107395a6e31795c4ad331abc3c2567ba47a07fa54ac3a907662a529e9c1bb26794a0e2058c14971f59ec9418b8ea7634f4c2db93b09da317cc2b38ed0ad2341343329186a69b103c9a688d6a79f084c20593cf2d1d518e26c80f70456518c291568d83761d2cb46968ba4624894b45568f8426102c41453b18c664ec2b46c3b30bd6230c3f7875b070a075a46bc74b081e10cc41488470c0e235ab45c40f23bf482c30393d0904710344118e14a2ab453433291548ce7102c0dd941f23be19cab43c5eb07661d729edc5eb27b55a0e82683c7203d4fc63d593f0ad0313642428f4aacff42c41679116acfb1d2c61055718d1609d4348957085170b0c33e828aacf311642c285d4acef1bc438d567581ae037401653f78be206849fb54138bba504ab39c30b060e1ea2b35c3592cc559962dd85c903fd3bc67a285911de1598e0e1817ea15742ac1739162acbb16ec2e48200a9831704a605653838e01d2b26c2850d5e1df29bac5bf26e9591e2488074ac7702446bf8d34a507102c941562789a61334b11c6a924ed587e0318045012d58662fb91d2a637177498d4a538aae154c29e8a52928f15fc3198860928b25144a3802cac2f24d4498802ca5b31bfc9a5871d0b524b64457534b8e964d2a3acc7590b561d7aae8c6ff0f224c44ad55413a8261d7aac3c3a5073a1ca41b25585822247d24a8c95112a600b2abfc1c7011207faab6c4212b754a6697e85c12531557e12182450c265612a82c10d284715a4a1f4f4b8e961d9437f94788f471d9c7a587a2a8431d3c1b0540d8be6159c33453d38bd60644aaf5381881a2c7a96fc5bf0cd14b0e2b586690b7e170c2978625047d4ade319955ca54b1a2c13982750d221c3c1945283881a2e02909d213231945ee2f59380a25f176cab650bf8bd6541276cc5e3284521d62ed887490b7176c42d4e4584e65aa2721c5472c8d2b2e35388208b03011c565436d86da44ba26fc62d281905ce2c0817288ab115426f4cb38d5a32ca720c63b2c3138e60e29622924b02b44924e3380920a0a713c5d90c5a50826e6c1c51b9932ee2f68cba9c4717d4b0b47af84a61eba70ec39b2afd11be2f7846e9c2b1d94206920a9c1b1db49854e0586b64b0a700c6ff0c061e3a6eec5330a621254ae84dd78cae15646e9c89511661c7a6e6c24b25d114ae2a084850a4102d631480b50a55371e10c86530eda190c3144dc3843208fa6dec249038a0814938931c9b6b1364b264da5a56e10b4217902c9b431ec4b004d8f883a0b426adc45708b21a2434085ef1ab5363689d82c922cd360e20a84489aff1a2434086ce9af7115c22d93d29adf17b431c92b49acb116c22c856b021a14ba6afc45708b21a2434085f30ae6356e36784ca9aaf15bc66f4d53a31a459414c91089a8b46bc8b287132361350e3a595c09a7b189c3c14d399db2443c14b90e4910f58ec443908f05423a4a69ac45708b217dc2684d31ac4e587a3c6c4110f1a34262db822c9a0f0d342284cf984f20b9cad443d787ae18a2678c76d0c51337e22b8459012217dc2664cd999b20da41b790ca99b342fc1bc917a999f26ec22f89c0998f27644e9845f13c12266056889883af0ecc0eb4cc1890a17a40c7885a997f0ad417b839107bd32ee31c85a09967167423f4c9b856a09fc17a4c978d721b9434b4c7d8bea4bfa5e1c65d250608ba5c6c5fb0c0e4b7a5adc47f0a21186e132861b16b6357cb448b8d088a333a5c6c4370c3636345adcb8d0c362d6c1328c9b088a2f0a5c6c61b16b62e325e1cd311b9a34f25c6cd831982) (ReplayFast.packedGroup 6 0x4b1e1a496bca507103c9414d5b86824d32586cb0d11292a6654c8d5b07de0fac5824d5b97ce0fe45914c4fabca1c7254cc67307624bec54c8c4f1ab6084c1f78b3f0c5a32e49c64d5b96460d049a44c4faf46313a586c8b30eb519ce3398b0d0c7a1b5c5504b0d8ce618f436b8b0d16ae356a826c7431179356e9a88c2896af108c5a5d2ff0b824fc2586c3b30bd606ec339863d0dae2a645868b4b04160fbc04e8c510302063ca268c4d0e6222f25a5cb2327f62d0a586c67307661eacbbd4a998816302a54acacb23c520a60c988828ce719cc5a5882915320fe45354829969619cc54a81bb0bd60ecc4148b57289a5a2cb4687310fde2c349c393090302500c6014b57980e0fe45ab4b4b8ce62aa454a8673037617ac1d988292e3a30ec58e968b04161fbc04e9309030249ec61b49438f66418a414c3b30ce620a42118943077e41324a1c42f163a0efc81683fb06922ed2414c67310522adc1f78a6a905306ec1d9971b06825a3c414820b165519ce4a18673151e0fe452e4943928619cc54a8b4b112621fc2f18d5b076255543ae4d5b884629741df83fb1b4a0d2454249438ce62a544a18d5b07de0fac52d4d5b95220fe452f494396960ec44a14b4b8bc6227c8e8865b14d218bc3a192bb14c9250e44d884f153a102c9c6475b86821c72381d20b0c0e08b2339ca950ce62d2c38183b30f66524a381c5e30eda108c3ad969b113e474432f8b1b0a6e356c2a387030f522c5c58c85cf28211c0e237870d0e061c245a289430d2e1cec95d475b8766178c0dd889310fe4b549c381810eb64b1ca9e953917bd4b1e2f183b3112621fc96a938703021d6c58d819115fd1d6e211876d08de19042f792bd0b421cc439d84570eb61d243d4928517a309dc13a83de96972a54339976d0766178c9638b4b0f665db41d981bb163e4e0ca9c83fb085e2f441a4903aaa07227c8e88b54969706ec3a1927b257606049c38ea725aa2d2c449969aa58f4b1cb4d889f23a22c6c3a192bb162d4b1e1d984230bc61db40dd888f1126225491892d511664e1c0c0927b258e18b4a9c974b162e15bc1df90511e56151c3a4950316315d2e0dd83b32a72178c96a81d900ee108cba58aef06920ad48f7942f04122c6411580f1065a1bd41a0978aae97154cb70c6f106761c7a963cb1b270610bc1fd8bb306920efc8164673876606ec96396e107d619cc1f683ef1d625a3c03b8aed24620cccbb2888f2d362c1ab70d2c7076606ecb70953d16215b86580974b27054b1e1d981bb2dc2102c33983ed07de3ac4b4792c700ee48c41998181111e49ecb4d91d1168e5d9457d56e1adc25a6c44f91d1164a2ca43a192baadc30ecc2f1889325aa4e1c0c0927b2dc15d962b79764adc30ecc0dd8b112a723042a01c64128054cce3a19332952b2a5461353d9a7b24c2254ad7a5152a0f04b7057a5af4a2a82bd5c3fb17555e960dd83b32f4a54e458a57758daa5dd2bd2d7a5184a5ea63a197a78c82478abd2c3b303765e948e89539111e48c47588b22af4b5db460583ef167e2d0c3a18641299d5e8e1f78b40a43f487c97c57a180ee06040fe579f84463c32bcec107251d4c7e98f974c941b2834266579b865a01b41485371a6e24e5abccc04d035d21c6438880f04555e5e1fa8af2a5231594948548789b2521abcad5c902c53b2e937851880df01bc765555d8a9e5572bc9c06300595e46061845f11a555e6abc920aacd7086cb35578f8daa41f47d682230b223c1c833850b29855e362b88812af1714f438e88af116221ac43f92eb0b665a1abc4d44b00595e1e06c8164a7cf4f9c117578585820f7abc1c4232ead5e06340802caeff13842b28516aefb0604aa8577b877e416abbcc4232b4d5dde352827aaeeb0d0481a44eba39613aabb9c3bf20a55dc6ae580e680b311c491e95cb2bda0162a5cc539297151bea3784fcaedf20d4442576d8bc6103c3a581bb2d162e342fec88f0bfa0f82bb5c5c50c515da60708514aecf4aec23480910ade4f8abb2c0e102d94b7e31d856325be5042bb1c5630cd15d862fa8668aebf11d46b7575d89c60b0437745fd8bfa196abadc3b3270d5d6681d8e7f0542400a3afc5e710fe1d7c2d992f890f3153c43c5757856a5772baac3b11e555d4e1d89751867e10caba7c74b1e555d361d58758ae97102c5ea574987562fcaba3c34125b15d1622f974290f318cc22f8878ae8717743198592ae8337d46e4812719fd3e3e7a38ead023a3e3a9e7c34107624f3a43cc5e710f1589e24685692c4d34463a08d10ae7f1d5cb9ec73123c55cee2f393889da312342b385f31da2132c3568784a9db1774a7657398e9610443b293c32416237443f837d0ead5cde19d9676ae6b153c9c45265a4ca2b02b96c557018a5cb4b9354d78be6159c33353b98e96385499e88dd0b5a535a43cc59310f2480c90e88c527715cce37684eaa3ef14fc8fb573190ba1282932c45f24c922f62f688bcae5f17cc246856709994a6e22c929aae5b04d43f08868ae571f6409b555d8c66557442d92030b66231497c57298fb204d2a90c74b18f5524e1dd905a9da3159c24685f32a423b423afc87f10ba1d7ca4984a0a89b0ecc2f5874b081e5132b93c557018a5c963788500a7cf48cc09a5265a0ca499483753dba7b64f9c3fa54638c96518a2d7c5af10c1518e26c80f70a7e))) (q (ReplayFast.packedGroup 6 0x1b842dc958d0f5615c440986430dae319493381bb2d6631ea933c18f0daa3eb44c2959f010239e2932c18f0b2d3566bd28bfa8dc3356437052378e121ea26acc49b0daa0efc44490528dc319ccb8e86e1183a307c0dd977e8dc35c740dd85b90ce6305c2b786b5257606043a183b528623a9c070923717f516e633986e10c7a1b5c2dc8abd1576153c6ac8ac524ce2afc2b5881324c9499e3a585e70a9e136424286ff24ce51e4436876110fe4df26acc63d0dae2aec3b387ab2c022b0499c88788b731b8431e86d72e3a19cc2dc96d10ce65c74370863d0dae16e46ac8c65037617ac1da93dd24d65482632c1bb18d231943a593738bd60ed49ec4d599ab21b842f6863d09493566370971d0b7206ec31e86d70ce63564ba5523787fa2bca6acc6d5076a414c1e087a18e86478a2dcc5eb037618f436b820b0ce6192c3b387ab25fe2d2cb00866d1ab21704204856b0f424f4437a88071012202c407920325aa21bc91b8c6118da31ac31a818f261212142dc8596a46f17ac60b94b918e6063c95b49c78f663832370c6730dc22a7a4e1c18124f51d36320818128111b860dd971d0ce61b84bd185eb26e51b86bbd83c30bd606ecb8e820b0ce6192ca9397ad1386271c6378c79076a18dc9d8818f274e4e7498487330e6a1ffc45887f10f8e089490188cf019210042ca875d107e13c427a84fb0e9a48dc4a386e10e31549e0dd8c1f0b3e224c43f95272f155deeb8e86732ef617ac0dd97a326e731bc9ee83b50102153c2d99372af4718c43fb577b8ce65c742f581bb0416192cbd1977b2f5a31bc6228c79076a18dc0c7939d26121ffc3f8822524060f242ca84f1128d5eb61da81bb2a723072bd2c3f318895e8e4448c1f0376167c7538893030221fcbc5d78b182d549e0c09526af1717bc32090bf25795dfe1da9538aef706ec10593d12706202463c92d5076a4c22bb9c54f24ce1bfc26c848510da51e430087e2aedb4af42d385ef24ad5546aa88892ae9731a49fd8c3ca92f1d24a4b573b8ab2154c630535ba6b649dab8fcc1727123072b8ec67316255b466388c612da22af2b8dc3372dd95bde1da83ab15255af681482d721095a6e1da8a60ad1705e4b35c053036957c603b84a6907720ec8ec877caaf30ecc554550381c2058a659c05519654ee624b8074a69f117c58b50198ab2197a6adc5bf0a5d211e2d0941525791c0e2a6973a8ce719cc2f383b10e06082c80c8673108e1c0e38183b11ab62c7a381c6730e06126c3b38c7d269e1b549dc9503269e19cc423c49b0daa211a9dcc5e704160ec480c83b108124ee4b8d4847885e211aa4ac64301c25dfa9e4c05305054d3e3818673269e126c36a8c7d0ece540c1d88409163a4ee69e493b90e925252a81c42320bd4ee62ac8b0d2c814d3e1d8971f162140661a08804908f0fec423903499730ecc2f3874b2d164d3a585c49b1971250eb7b8ab08e0719cc24d83b10daa5dca339c7030ce60ec431e86d718fa356c61447038e06250c5854f159cfe400c14b901896173c5458e4a95833e59aa4a1c67316161c0c4a193b9152a51de1fc8be0952b02441d88a9506925eaa54ac34108461db4816903507f62ed4bbc978307162a54a6287a8a7732c74381cb0b0ce64ee43818f158f660d041fd903b108f0d245d547038bc60244381944b163e1d2c4238aff075210cc19983f715de5d9458b862f1e29512e2078b1e908f178c42354038bc6540c5878b55112218b439b94768e074beca0183a726422c7c58d81b9081e47444479231244a1c0aa01d2fb163e2c6c3a58bbca77319cc5858943289655e4a01809107724c840fe81c3036a013402993b8a8071db4a015579913e223c918820b2af24c840dc83fb045a2eac20483491b4955e644f888f246255e41c597792f5555e6211820b0bee0244a62957f03fe53540dc870904560a4407883fb17560d24aa3c2b5064d512e33989431616551ca2595790ce6250c58595472896178c2fb80912be24c840fe85d1038606d402a8053099a3fd429b865f112621fc3ac838315fd57c64a186731616551c1dc944b81221db4af881fd034a4c840e181c72c76108ca2555f1812258ec21195f1034a5314a6a86f50e1a2c6c58c834123a2151c62755f18eda108caf8838b07325a3e99191e2abe3108c2fb966b2afe512e4989617251e512aabcc3a915fd551e3398b0b12861db497d940388de500aa49c5f7034e0162a01c09107620ee473a932103fa174c0d382891fea0a5c150900b2ce640b29dcc3fb17564e361a49546a6a31d2cbaa4847908e213491292b32af132e63d9936a96171b5458a83fb06822eb41a49034953313ec38c49439286304c1f78b1c928719cc54c8cb912860fbc9a8862d0c5e2c6c97d938d07522c2a9a8c8c9163d2c2e1f58b0f16162c1caf893b89287089c2148c15081e250a65cc67326a232e49f8c3eb271b0fbc57f4cb981224bec9c68cb9074e4c840dc8eb12462223c44f91d1163532e61f78b170816084c58d862d197210cc1f683332eca2bba9c6c5e30c5e196c44792311d6206e499083a72e3d4d46339809126a22c4460683fb17520d24bb253518ce6178c317865b111e48c49a883a726422c440dc820b085a08b29a8c5e30c5e196c44d884f271a18bc3b393510e923caa9a8c5e30c5e196c44a88b308121ea437a85530eb5) (q (ReplayFast.packedGroup 6 0x6b23c9c42b0ce5149629385250b66513a294c10b2586094430786130a5e174411f4231846208bc2da85b70c0a181c29493110f2521c626c853f01ee18dc061820b045621c4403880b10ca1f74a7057d5838a093412257d3802a00441b0868705215f4616b88509fb7046cbbe855d18cd3eee7ed83831f755f3e10a8dbcaf9b063c04e5535837654d2be5c6310cb55f260c081d128e55f1e08a97acaf8b5f14208840b18ed5f16620840f18b1311e37f8c46a94321ac91894a0a76f0cfca8e5299a76e507a941c7ab25312e3e9418b8ea5870944961556f8bb255bab8ec5d92e3932162f18c84a56f176c95b561f8276587aabfc5f72afd534e2f394d2a9eb14f4a7a5293824a4a4ab21c6352c85581e2c19606a963179ca58520f85aa483a660c53d19811e9ea4787a6af87138c37757c1826e129c0789481890616cca4085348f1b084c91292310eca1e32bdfc40f0dfe1e42bdec40f187121c607b88710a495eee3868d08a90b03dc2a497bb0cba102444787a9246221ac37a9484a7434e8425357bb8a921974a07888eaf731c2c29a4d09884653523c8d231244a1e3c3c886071a115ede37a9766af6b01fc76e52d7a5ae0752bd9d7b30882111485a57b3a19e111c85357b1856a0d2417c4f8b88b6115c28c4ee99dd204a47c54e018f2216cc70057afa3e20c4463257ad89c25adaa4cd1f117ed51462ac9450a81f21ac91880f7046208bc2da940e971b17dca4c45fd971a06ec2f1874b23be17f29bdd37b2e855e963608752af475a9c197578b8aa65c6a9adc05126b55e260e38202aa3f1614a8f578787621d62bbfc55f0cbd318e51d854918c55df62ac855f147515062ad8541147d5dee2c38746ad3b09dcb4e576b81124822bb3c10d0aca5d2e2708530ae93145428b859d29115c7e1d98a9cae3b18b42c956ed8b12161c1b256d189c25dac29a532f8c9e4cbab59c4770b415ac637a84832955527607b949ca747178c80c855911265df49d1549b82225ac2a42d48529355abe3868c30a9371524a4d54a181ee5282b3bc33d2dd954861da8f2aa94f0cf4b3b532780fa4c9aa50d49b290b16d429353b1868601fc75453a780fe129a632c4e10ac2532a630c5490c5e1964447923110d62c2e26c80f7294119ce2dc8c6125ba19cc60f8b0b18ca126c33986d516260ee42f386310cb6414c449887f17ae0df4ba653758e6e529ca8c51f99d9a437414b9108961716e463092dd0ce6307c585807718c231942f3849b0ce65c7436a86310cb6224c42e855920de4e5c2b28c1a961716e463092dd0ce6307c2dc92fb18ca179c63092dd0ce65c74318865b112621fc42e91f9030218c42f3865b1122480c3218b0b0ece30749bd8596a3f3179c24d81fd0daa0e9c3ae87590b6630742ac93b10941355e19b8af298db18c48fc965e98cb355c6308c650ade16e463693a69aaf31842dc92dd0ce6307cb8e820b0b7231940488c610ade178c318865b111e224491887fd1aae0604b2f80bd02ca03c411581b90b6e4f649904d57812217dc935856f1aae55fc0ff93750372134c266822b2df611b40789787005951462a38c62a74f17dc04883b926ee4c842e881c3099a11b40da4c6d8b7231842f8976718c931862dc86730c965214a908c610bce4e9c6378c6d0c7a17d463e86690afe31c429b856b0e9631ac24286ff29a651429d3c5b9274e17d46308c7d0c7a19a429b856b0ce63084a7a8c1aabb7060442d53a798c25484a428673274e2fec63c959f8e6e21e2630c67318c218f4acf52f58b92071c97a5521abb619cc2dc94852a424bec24d83b90daa0eac82955db8ce61904630959f8dae305aa93c3492bb554862f8864125f62fec5fa8c7d0dae204c5fe8bf30a6e15aca7a8bf6a90b19cc60c9521290a195463086732d5e3072a90c655274e19cc5eb5205a40a4742a42c65518c24e9c2f185b90ce61904a908b310c62521432d55218b72190432a8c61274e178c339854d0c5e1964a42c89310fe17c424d8bd72e9a1cc495a92bd24de015423e867f238e552a630c67318c2307a98dc6ff290a4baa933d5730d9d318693393a70ce6318460c95270bc64e9c339862f26362f5c32d889124064d9460e531b8c5e16e49d395270ce659f404885e30aa61964449887f16064c6c1d381fd03025482a93d3a70f6616e4320949308de02441dc828920b639fc151900298c319cc634874b0ce6318431797491e553b3e2f18eceaa432f5c76c8c1ca6374c6c59a54a790565d32a18cbf707e63102a04c7652dc54e9e33993a7183d4f762e094a6a74f5c7431893a70bce196c449885d10fe126c2dc92fb0ce6307460c94b708be15340c084a92e3e01dc2d9952903f94ec62c88faca74f19cc60f971d0c62178c32d888f244a19cc2dc926718ca4ec43b6967d183230844c7898b0f66154c83b856918361bfc3c88409274e4f661d38f2aa763307c61093c11811499eb8e926718c94e9e04885f724d64c840fe81c7034a4b1e9479788a4cf19cc9338c1ea4d7070c0cf81fea4cf1d9c10586730bc618c432d888f246221ac93386731832154c339898b131e178c32d88951166223c91885b901223cacb8d83a715e64c840dc81c7038608acb3a92c6a4cf1d242db85b3045a306420487a90dea1c34a4f8c1a98cb19cc60b46e18dfe2cca2dcc5b90ce62a7a2dcd71d0ce6) (ReplayFast.packedGroup 6 0x584a7ddcfbb070a5c3a85bc383216d60c61b990ccb05f022404796c1805a4a3cb6053e184924f82c16c64323c5469e0fc81e50ba9435e8d390df0d3a435a8d3c6a50d3e469ac15c1c5049a370ac14c74b2fed106620c82d0aaa30eb42cf818d2aa15d8e31d9762a68b178c318865b112621fc9a258278c7a582ac12c4092415608e04d8e6ab0430d1c228581d84326072a1ad4350d2d607e39897d6b03b10848f740b1849a17d4bea80b10481606ebf2888eb033071c0449206aa27544c3d447bf8f7e20c2c0bd23d108d5e5e06d80e300594b8e12092e3048d32be20a82c28ce30fbcbcb400785560ab4001800d0ce219dc003827a959316142c3861d0c3e32ba524ca491f520df47d94a4986f60e1482c49f193e2020403d8a4893e327c456456718dbe59c2c0ac4f3093e118a23cc4b908f1604e36a86a702f60e3439486cf2ae617bc3a35811aaea1b52c07c5c3000960361e283cb2041602605198078dbe0ac2002c005052201c42ea5805882a569a134c2e704d15fee1698268ab530b4cad457e98036004c04b50c1a1823e947d082931f45430686082231df143061118eff05263bea7ead0c107020e0c1b78fd4a1835fa41b8838521815fa67dc83731f815d960908efeadeb006c0098092ab531a7c13d881124b21b7c4454f11ab520bac16b8f10adb71c9439583a2acbf130c36a562780260adc93055d18ae617cc333530d8bd24c32adcc5f7253600b404484ccab6f046c03e96f4ab17106cac54dbd838a08146de957f828e558610a823e961721ac918820b161514a62b58528aaaf02442fb863f08d21ad42b79493099a068494d80d92875500e0fe96db10254fde29e95d0a71b0b4c36c419782e2065a964c297054243e27e1d2c91f860dc486152c987020dbc7eb529f891e13428e3c6ad28f52fbe1c991c695b709541a68adb25922fbc56d94030872569a5f7cadb280658ec1db980727ee095404885f717de4a7c0ff81c306c219fc34395b924de4e3294fc25527ee601ca0183b72c762fbc56d8179036a014c9c64bef81ba4a7cabf4adba8060edcaab8adb04aa4fdcc0395b701ba2fbc3378be097df58ec1db83a704aa10e49f28e2316de2fbcbfd87ad2786301a98dc53d2635555e12a9807280658ecadb957f03020d34048976527ee2b6caab95611c4630b2aabc25515b6555aabfc0910bee55fc0ff81c32ce9555e3379556aac30e9c21c8e2305a2554cab08c36ab6f024412a834d28060edc56d816d0ae62f840488255069a2b6c0b685732aaf2c741f98c12aa4f05dc10f5403b00e0954048834d240e070c0e3963b2cea058cbf4964aa60f1054b624df3911e2e7e37f97e495b7178c12a8091069a5d949fb98072c762b6c0e381c32cea2e7c0b685690a6e058c07881c503721964447889110d6480c6f994032aae4d94078825516f62de45b195ab260e1bfc3d68b80a80703c458c8b172b561bfc767cd8f163d37ce5be980916352e7e316862f0c622d1a56dc25501220d342fb81ff15b6037402982fc95b72b6c12a8091069a5d942fb93f72c4e07fc0c09321076e0e9c1a69765173e597c6f98b471db22c1a6f9c7890c5e3b3a5cfcd8f28052b6e6c798050cf6095499083b7012217dc0ff93f7036a0074148863115b60d340c083a7110e49bc26785371d9d2b6e12a9321076e02442fb81ff300a19fc1a6976527ee589c0c083a70d561a9c0da8df3301a12c40b5816d01e202f4a93877f2b6e10e4ad98b9f15b618c4767d0992ff2426476c955a95b7603c5738ecf15b5603ea0185e3301e4f0c580580f8bc63b649e18b28973f2e7cc07965e973f151c2a98b9eb01f31b42d6881cb01b17dc2c485d52b6e57fac02c25526420edc04885f703fe4fdc1a697652af60a24c02848f09a21afcc0696892ae560362c481b4b00b095499083b7012217dc0ff93f7036a0074148828901220d34c0255b981221b3cadc53f7a7ee601e048834d04e209cc3458683300b1b3c44353f7ac76095404893f7069a5d94c0380dd01ae59d494d957f08de1904c02920d012259d406e80d725365724b298e45279a1e1284cc5e32131597e58c853b162d2076105881d2cbd602e318965f0ffa224432e55578416178c3189556b013178ca144bc384162f0ac03c09104aa0d340b193f70c82524cae45805812217dc26684d102821b3c35f9652b007094436b58018bf25ffeb128134afb75f6c7fd55b5884a0864a3291e70ba656d2bfec2f905055fee2ee85e318055fe63a58be2883f107c16857f78bc6195c415c82b0ead02c6102820100c6011c058578184e25e0414457f580925fce3558288afe316242c181b4a6af03149ab5591838a092cac8567b8be2069cb3d57ef8e520d7abf6c1c52b295bbe1cd96eeafd707d404957e986320be278fd33711793c4e78f8f12816b02d4a8957e78b5a16d425351e184321dcc8f041cf8bd216d40e784a6a68317c49a040598bde01628bec6eb0585433686690c106f245f2866c36906de4332bf2c86b244a1492bf1c0390446032abf0c3972d7d5f7e05080ceafbb088c57b4f1f85b60b9c1728f409e273c7c17082eb1e253c7e85882df1e3d5f6e81a829f20a55f6624094eeafaf1d9ca70c63d0f561e022fcc62f0aaa1972290c8af116e21ac959865d0cbe17e42d48520a72b4e549b1477d8c821d9c3be52c382ee))))) (q (q (q (ReplayFast.packedGroup 6 0xbb46f7544389ae1bd4b5153ff823e3922992c1a9264948d63b2920b246a57e29fbc6ff210d4e56ae18288a6ff106c9b3c24f0ca60424426959b2b2a0d2c9b38621042e170c2e980050d0a1b14161832ca6cf093c084884d2b360d2c193832f042e4ffa9a6c34b04ea09cc084841b064d3906321932e9797151c37f944e8fdf09444264525a8861fbc113863d0f62388cb959545150a149457895b714212bc6c5d98708fdf2bc45ac944308561ec4711825b23fe2f2c2f68a11150a2bbc5d381bb041606342f583ad270e1fbc3f892310ffa54049988bb11c822eba3d1c4230f454c363d5951695e32bc45ac85250c7a19cc3d88e232b325804ac68a8517622ecc5d78cc115dd2bc69868a110c7a17d433485371c462bcc63e852509362d645db834515e24d345d883a70752158c5d380eb175e4dfc97d8bb33156539a986d30d0f62149424d8a112b6e2a12986c52515e62d64508930d150920ee3b3883aa313134c267846d2535180e24285430dfe180ca244f4b88562eaa700c07d0aba4be446588cd243a066cc434bcb84ba6114c5b4bc7863a14b25e2c295229d2ee61da8ec496bb19948ab4afd8c4a14422d2c1a90b492be6b28918895b3071412492ce9513152c5784815a44a21ac37f854b1c0114965448e230a4904c629f81308a4b14945448afd175620545dc89f725ca2bdc579840f0aae08c457c8567281a41745ae860f061e532a40acbab17722b643c48814977318f49c84afd951217d497f8bab15f92d761a2903295eb03dc1a288710b6a4e52578c40f04612b669668ad8942b218c28045af8dfe16bca24481595e22bcc31e940d13ee17d4334853715fa2be470a86ff11be22cc7694671838a042411f45af9e9616bc46d4525b17a2bd42928671177114962928bc5317e2f2cc5e8a89142a1d2cc448b5d102a60ac294840901e24fdc5e34a15978a2bcc57a8a1501d64d9a292d8bf179662f45798af5151217d431d92dd0cd2285429b8563178e0fbc5dc92cd16ba082c20780f70a4a08bac5fcc7d151162f67118a8884631bfc29280f70461609e10c9301084a174c8f0824295132a24a21cbab15dd4d9e061834f06823bfa5e4c40f2f992a2654485f326052a265448af5304e285498187b10bda2f240c78fb5130a510c9b38e7eb04f609c5ae93033177170caca5827b176609c5e558bb83764fec5dc834b082a1ec422758b9837621c2a92c4850dfe03dca929500b0bb082cc2e9330b16f097421591fea5df17a497758abb15650e40fe58b581863b82becc3b32f9949d693a97d886ff0dfc7b34bef8e522fbac59d8b3229a43f414990c4b16762cc8568299211962ce14a829f21e94c4e989903cb16302a48e255fb81224c84c0c81fd038657ea954d2a926111df63a1877cb15f15bc28b58ad85423fb2c55c05508f55f3610585df2f9962a60f981e10ba9629e013802b043e547a43ac081031e21d2c52d6150efd5cae1298b58ab33096cacc54a181ee5284b9555b5ab6a6142c51c20b0139628625c86d0b02b142ca0252af80a24abaa3dc6a928f51f2e02e80370d3a127cc0a81250f95627e2f892b4b13b0b5cc4c52a380824a8ac4dc2c5248562668138fef058a40946968efcb12f01940f38092b11b126c285947a8c2f05c430b4efdb11a3bf416b8f08b12b3fbc16b8ffcb1271644834502785ce0b3c813589183de0f02c47c2d505ca3fba5a3cb47018a28b2c46c2eb05aa409ac45c2c501d54f6e2c880410a3705c439183770a354c360dd85eb0766157403e93db2619622612b8672b10f5f9c986486fa9662352407c1a91179202e20787908a4b203c471880b10de03dc37f8524b10b17bc04d581b84ce098c0e294448a8b50742ea4527890a1514293544fb0365462295d44f0a55620e31880c10672617ac40c64326d161fe0c785948b7309842dc587d881e4e0ac3dc0f1285106f602e81bd03a948f608493e52b9648f40b15879869a61de1278448a88f0f6ca2352658c6a4992ad1c7431add1e9ead187a6ac87063c2ef96428263030c58587d902614ba612992e90b8661c202cc64100b161d602280950036039ac39c635031e0892336c7b10cd961c61299302a3ef18dc06191f6a8e751cc0c081d3039e0752c37c6410c51370e0e282491b8561b60e28421288961ae03b9208b0d3190cb6858678c7a19a29aec33526b9618e1ef986307c9619602481fcb0c7086cb24557f838a0924938957f2639618615a9850b0bf5ffc32e585d96161feac2dc6ef1a21235e0dd83b311ad2136084956c8fbf1f7c42658598b9e133226ec64309b9615e32185188163071405858558d56499ab77c6af2ddd614e2ea84b50409614610c8773084a0f929cac4d9272a148ac27c63f08d21442c26c427022e1ea431186270a6a174412347a38f561e8ac25d58305ea2bcac24d4b3063256cac23c737075a4ceac22c7430f621dfac21c11d03a961062a5934aa4bb060445e42af8dbe028c069925d055d60fe13b827507d160f62c38362b077071411f524b868628f26abc3411aad37e677f811d1ce51f2e42287cb010513ae92580d2896713ac31440cd89f60332174c2e90d3e37e2034c4b300d2126297ac1c325e95bae1da96eab0731aecc1bd2150da960d60aa813f047d60ce10b823eae1f03ac32191caaa6f1d2ca9b54f9808653e423156138ece) (q (ReplayFast.packedGroup 6 0x248c2a3865f111e48c443589209247006401580270042585c12a834b0bc65f2c449887f0e96244c2fe84092a52112a472c90d0832269a09ac0c102691f8e2c7868f0d12243420c870f0eda075c3f189e30c7a388c12d894f0f02635449389050e6221ec4f047e383ae089c4ca80190056009c01086ff133e388c12d98d5023206bc7cf8feb01ee2394474818f1459163e3d8899f088e10fc3478689121a106438781d7044e265401380210bc6163c48982550232151c32f888f246221ac00c80270d121a04490832d056a1f8c4ba49218a8e527447947e381ca1b3c930962e8b1f178c20c81cd0376163cc6d87e32f96223c4359225134e180c4c847e3ae02191c4a7893d0dfe1d2c242886d1c621f8a2c7c0190056009c010858f129e25143a5862d2a41163e0dd8631076a54e4ba789e083af163c4c381d7133e254410c8cf091ef32ec1cc8d6e90db21b446e860283af2544329858f0d261a240eb89211b9a071447b89ad0bee59e420f875291ef24846e685e30b1e2654bf688f7127218c432d889310ba4d82490c90d0432566c486853b132a151c49a890d1242006401581af11e6195422d85851b8e264c00c802701ce030c2bc8ef3031e2662490c971121a19544ca801908b61614015802711ca152429d89232a3222446e388651242039c0d7890723ee030c2c8908692e3243429d89131332178c49a896f831e5092496c6130c4e5a7a0ebc95103ae24362c7898683af075c29dc641316d075e0eb85c3043219544ca845b0b0a371c29d89bb138210848f792e315b22bcc2fb88f926ae26da29dc45b0b0a371c0eb853b12820fecc0e896e8a77170c4ca853b0432195400c802b004e0084b0b842123de4b3c12392e312d60924078988311e5075e69a892d132a24d46da821903ae10848f783fb12e1075e44f889325aa08643299705037207140eb842123de0fec4864db58bc6194c4dd893b138257dc44992d52e0a06e40e281d7123934d622d85851b8d24b622d85851b8e264c3b9951f0c82109410c85e3132a14ecafb8893112a4b544598db5288a544c0dc81c50dea34d4960930103ae24ecb9b892ca6032704b9b8970a5832474b9b890c83af063c0eb898e9b6b26542f195f7111e21ac29d845b0b0a371c32a80f11b6a56ac37a92c10b82174c980899108ae1164c43814b02861332c43c5791afe099a4a8c0190056009c010895099e3193422d85850c7a33c2118c54b0461539e105822ea8c7627481b53d3b03655b2295c6ff0a554cfe07097b0a10f15e47794d358ee6547c2129756912f1044117458fb1c22654c6b858f0bc618c42a38659111e489431988971a6a421c4cc818f1b1e621ca7350878b1e635c31889950786178c2a38659111e489431988971a6a636c320933f0fee274a69acd8f124d251e1da94e6912f635c6c78947132a163c31885e30a8e196444792250c66224c42e8905112e4d844e94897932a163c31885e30a8e196444792250c66251c482889b0fc2195434486811afe15e43218f8b017a1b3c44b8d349aff17dc22b84591afe132a4a3d63b128e0f0cc6b858f0caa15d43219087267f1944c735087b1ae5c0412a868f0d121c3c1a5895fa0f640d43899078928f635c12a89950b1e151c66f970120dd18ce3b2945e8b1f267c4ca98d70b1e388c319868f0d12251c387933f13c21ec43a586ff27a6421c129895ea67f635c4adce2331a9251ec6b83c328c518cec6a89228b1f63acc6b89950c66084400c858b005663ac0d798d70786265434786890f62518c387858f128e17cc8f2987112424cfc4ad4947ae023fa40c798d9124d163e1e194630032162c01581af0b1e136429e85af128e62ec49354638c7a19343d798c8928f18f432683c30be6357cc3898a731d21d843b38947124d18ce00c858b005606bc2c7864d0786241c31e87b10c662504c6885f31abe61c447498bf1252629c3b09462b1a3115cb80939b127918ce483801900424794b80893d0a8646d42b898d111d1163e22b86330c6a25043d891e52e023fa42c791aab1d7388cc6b45af8c8e1d942d758e9b192258ac73c41f3191636e2f7864108ae006401598db0b414cfe4a0933f13b163963d993f6b1bb02f4c6e547584920714a3a58e393c65b1c61758e1803200ac01380212c2d637e37a8ed2b1bb115c22d98571325636ec6992b49f3303dc7cc5475884e51d2c6cc6ff23814e262a39519112621742f084852711635e4c780190056009c01083ef2c2d635622b8019005632ec6b798d38e8606b2c68c09500fa3b72c67c18f1fd1633683d8f7d0dfe632e07b8904b1931d9cc5358c780fe3b32c62c5f10c821682c61c2512f19630632a8260ad8f115c22d863b0ada1442a15c5d92855452ec06903ea19b084cb634f118796452a67cccf91e2142de86690b706fa4332a57d4af29e562fe1098211125162d607b98b4b17b106c71c494789b2084c3238633128e518c403947f120962ee4a789e11982274aa31c1bb28c51e3e3b286ff0f1d62de3b6951eb12b17c42d0551f8ca60864a8f45a58be21692813d02731295246105949129e5182e305860d2ae5621e1da8926afff5ffc32c4d3d8c2634f2c15c76d3055611607b87d926c560ae9918782ae57190495a56018c76199aae1c15701d556de00a821eaa2f18f433354e78c623cac2db8ea6a89f) (ReplayFast.packedGroup 6 0x28365068047222d14769328a0d0a3a36b45238db3098e473c04d4a478a6e311c1628a0d0b0659146d880430d4a0e0413d881910ae499430e860d148e32946668513044613d4500855d08c5329630e860d008a02a46524a478a6e36c430e85c50c1a14bc6dc851109e6118c24d8a46a64f0284bf15265a4ca34dc13c8c47141a056c17a5265a4ca283298dc49b01354c0630f860d0f0928369808da7188e0d1c65082971b0a4c046d38a0d0c3e171cb3987b31b814c461878246a6030a846504a0d9b8228343328d36941b32842e285bb052e36dc6c286d50d7e2832960c6a90999311e98092c1188e14941728ccd069e18342dd815902aa19a2980cdb71b824b0462386210c3e18742c285890b8e1b54b7d87b3069e59cc6c282971942021c0a28151011a505a960cc470a3a36b42208d36a39f07d469b4c479b4e36dc62382931b09311e15096971941147628e829f1b4d147628e91cf1a6d147614a8d85060e36bc21686210c3e0f942e48309048e33dc2e2861d061614d46dd85c72ce6311c28e8b950dfe2e6a28ed7c5082234dc28e80f71b6605845214c47988e3102951c6650af949960a78d36a3c307a469b5117a22e34da8e7c4471b8146c602285850b1202a4bc94a478aee291c6d951178b0616240f481ae9e6b34540e88ca29e533ca488b82e105923cd288bc2df1e53445c17582d71e51445e7a082d5222d44ae13f839ea1ff13ec70b50f789ee3862525d0f70aae154c52550f7948a157c64050b78c1e14b2847c61d0a593a8e7e38ea303a244aa843d831216d3f0635387469f773eec1bd837906fa3f021ecc7c50de50f5e1ec83d6a03305e40d74ef19de23cea034c48f095e01a42884fb18432542209ac33d02693e7e2e9980e85d300ec1744f99884a47825adc54f16b525be2ec896e9f031a849ed4f7f8bbe61fa768c69f2719185e317942a859b0b34b38437786ee185a749c5df24c909a61c082689c631a849514d659aca075a6dac0492fc135ee1798d2c9abf02e4b994d359af6075a678c5e7264d331e3249772978b18f47684bc38c825d225adc5dd27692c362a5949c951317748e749e3867a5cb24f0c5dd2ab9276629e968093a7193cb6849cd8aae529a2f0c5e1203126b61d896f68a4f1e2c9888526932b18c4a5749918aaa60024c3c04529b125d654d818f161d25c636f896b90ae22a4379495180a60e5414148a7914a229c92c923f2d26000c13d49278c7e5aca491c923124e43dc1528e92924f43fc491c923124e0a6c75e4927a29e248e14c829d1d5124864918921218e0a648574923a11e43fc14f90f692430a4c5e2491f9d8a0a5c867490d850a0a0c33e8013058524162fb808f03fd23eebc6863b25ca2d6a156c3cb055923963188bc291c3105c08595ba8f4f1c34c264795884e1c3408b87a7309a1e54a89480d8e1a07142138117309a091c347c5cf2835163e0da802d038e47ea05fc635017e064c112452190da1d2ca75422d882a592a0ebc90d0a4210644c7890d0a4210642c781d7044e08b43398021004e04644ca88f301ee152c7bd857909da152c1a280f7003200ac0138021133e585c31898dd30bd14862c7822d03ae089c4ca868f004e1a24010870f0a4210ac3d9867302323e049fb98ca8a431a3c344870f0b1e08b44ca852131ca2732290c99503ae08b42c798e1134e267c3a586ff0bc6151cbe58521111e1e44204880d06661c72406c63108921f8e1d390988b1f08b44ca868f0d12163c38787e3101a24ec4a787b127ed20360eb8227132a009c010880d1c46273437f8673023223e407b8f7e901b006401598d5035e20344e6891d13821bfc0c78fb0901b1ec49fb89a68fc7075c4ca87e30856253c3398a8911d11f8e0eb842b0d1e1a243878655044e265400c8027004219cc08c87e32d8e039c4068905316a638a406ca8911e51f8e21586732e0263322c7c22d16ae2432116c90d03ae26542c787e312a208b4406899f126a2384479854b15ea62044c948e1926a00640158d5f31125c04c6a8913035e633c4cc480d8f56267a116c68f0d121c3c4a887e30b1e24340eb8995045a1bfc4f1894f101a14dc33288e123ca357c4ec8af5120923860eb8227132a115c01380212e0246ac4708119120a03dc7cd48e1b11215c4c6a8cc6901b26540eb890d0b1e1f8c4a8868f0d121c3c11686ff13c6253c11380190056248cb8089d30a862034c4498d5124e06bc4f0818f1fc520360eb8227132a009c01081191f322412116c227045a278c4a7880d0cca248449189d2901b089c47291e51abe248c4ec89050a6e2bd2116c74b081e5efc54495a11186238440688fb133e1db431e8cf1041208b43c085ad2a6523ee3a582270f6619946788921041208b49e885b52636248c48f88fb25ba273a4a8c58f131d248e6af8d7f04b9248624d85432e0246c2472d70123811f8e2c7898f003200ac01380212c2e075c2c78655044e098c3f185e3132a24343d985470cbe2254459842312420ad41a4868900420a449e5875a8fc71f8c2c7890d132a23944c7842323ce1bd42f18547161a197a490c3fb12d523964ca85470caa075c11382630d121a044e688e502c21b3c8da48e58d121a0436788c08fc7163c32a81d7044e098cc6085e3132a151c32f888f10d64894bdf86032c7626da2c7c1d7132a163c3f185e311ca))) (q (ReplayFast.packedGroup 6 0x23662c3858914b623646ff4a5b8b060b2c1118afb0072028c2c385892cda20c43e980d309da52a441988d988622364422c3c306c920ce70185911be119d612c82cb01460aa419983670cea34346be8d81251659b46b6883106561f4cbf18d2f023604b421f823d1066098a33ac333017a0aa412c800b108a0bd416585830cea0e9c1c68a0d05260a846d18d97193a088cb228afb0b223642422cd890526359a33ac29f0526362a12cc00b0596028c12c842b086210bc5068039044621146f58de11bbe34fcb3688310fa65f8c94e812919fa329c0fa8674908b088c21882cb05520ccc05e88451bfe0e2417a8aee908b0b2c05188452cd9283600582cb01460d9c68c8d291a3659b41c4838d105a3434695923f1a2d1f56351827a84b3002c12c86bf1a4a0b2c051836700724a2c1118a0d07861f52506c36711b10966005836704b228341e188d8941b088c1b3928b00720b2c05187d5adda37ac6f0966d10621f4c94e831f19f9096600585870b1234641b282a90c42187c1f28415001634641548333017a612c1c482911a36019c1528c9280170f2c31080bd0c3e0aa41a883e7141a002c68d843107420b2c1998d0b0e62160c3ea82f9177e47fc45a82591781002e1e580bd0552283416583330b06342c00587d5076e0be48ff47d585f22bca005ca5b079628340058d0f085e1f5252dc3cb141a296a56bc49b0da9296e69487131a4d28361b382cb01460aac46c884590620cfc6bb400b86ce0b2c1e580a3055620b441c87bd001519d611e884480170d4c1aa800b0cea0a32422c14304b91f9e3f38196906719946b947ed905a20e41bb47d58642347a0cec591007a016c05182230faa2114718849b0fda5f8c3e787cd0fce49640ce966d039a38949f48d548fdb046cb5280968fab028c3ea87ed10664a740ce966d1aaa34140e68aec91cf047c677451d8e624c020d9c0492fd5016e28e8d610c3e18345068cd30366283402d8da70a3a3584138861f0c1a36e417088e71b5a10c4579827f0f0a311c6db8acb0d7e2b220d9c51d1ac228340d987b787224c023c3c3c50f6d06ce69b851d1ac2344c4738a0d07421abc6d5842b0366013c1b3861f0c1a49841628783087e36bc1e287871109239e506851d1ac20d5e30f860d2ca906ce506851d1ac2188430f861d0b061834666835714b62b5c0d98389072e344c6d583e71b7e088c5f48db12952239c3e04be98b06164459483c51b8210e46d74ad794b6016c6d38dad1b6e0a64b4b8d8494b7328428e8d61141a016c6d38a5b04fe36dc9368be894b7016c6d3851d1ac20a6c6db8d850d561afca7f926086af016c6d3851d1ac20d5c008804919420a6c56b43578b06162452d81af06ad311e6d6805b1b4e0a646c24aed82865b3a1abca5b00b6369c666851d1ac209c4310861d0b0a1624689822306ae36b42188a6103a2328469b82991b0a019c0168093028602ea1abcccd1a26088c3068a0d0a3a358430e858307120e5c6d58dbf1f0236c4a5487c106ae239e25d851686af160c28e8d611a2633341118a0d071236ac1cb8dbf1f0236c4a5484ed0f821c8c0b8826f0072296c02d8da705be0d9c1388ca1025203543e787cd10720d5c1e28daf11ce2bb469b48e780b6369c6668ca1025233dc02e80a10f6a239c2b7816695db16142c4823d2b92097252dc05b1b4e333416f8a0d06ce14746b081cd14b6344c01c822315da0e241cb8dab1b7e05c40cb87230fca1fa441a87d106ae4a741e28cf71b5e473c650831f17d30a6c6c24aed999a016c6d382df141a14746b08dad08622bcc13f82991b6e49b46c24a5ba3c214746b08a0d00b6369c1ca8dad054a3282506c5890b0e187c3108a0d06c20f9a506ca0d199a14746b0804f2fe636da506c05b0a3a358405e8a0d19420124bfe4a0d817a161c2c483631b56016c28e8d61188e283452d82f912a1296e02d8da705be02f4689822305f22bb2506c0770a3a35842e485bb1b5a283468982030446074452d4a0d8b061624b35405b8a3a35842c3858900b628341c48360941b016c28e8d610c3e1834b2a851d1ac228346d58c470c3e18841f3805b1b720bcc666861d0c1a49bc6d8851909f62fa465283c517ea10d46d74ca58c1a1874937851907de2c1a623c51d1ac20dc41b98d132dde36fa02dc61f0c1a1e146d6805b194214746b08a0d05e6333401882c50b9216ecb778d1304060dec11181d114b60e4414e8dab1b0a065c18487e919ee1f4408e9326941b016c650851d1ac2283435792612c2a00441cb8dad053a2b5e6c296a71b6d28366df8a0d0a3a358402992610d5636da506c51d1ac2344c5068dad248636c46db8d2d23aa33341c48dab15a3088c7c04a0d80b6344c2e485bb074e080c02d8ca103a214746b0861f0c3a160c2e285c7248636c42c8829d1b0a0c2418596731b7614d456b86ff15a1016e02d851d1ac20124506830d1b5e344c13891b1199a188430f83e504464c04b5f83911b56291e1e28b10941b016c03181450b0234da02dc51d1ac2016c135d6ef2601016e67b851d1ac2012413886210c3a16142c185891a26283416282f3199a02ec6dc80a10072088c016805b00ce361413593012d7e0e446d5817112661eec3e78db701a6591427d8db0941b14746b093291b6d06ce02485830b120e540f781b28a3b36dc506851d1a25) (q (ReplayFast.packedGroup 6 0x3b2691c58330dd347e00b80290369345e0ca818d15691356a5984d4992709c4ac8811703ae324ca5944ff8a9e117c27f4d13808a03b2687c11703ad34161048607304a38e267fc7b12b1929663208a588b4f19042d34cf7913e304a67ac17d043d2a460c78a9099e7008c00a80e499db011c0d64ccd849e549a65ec6af2a1d32de199812f02463ba2658c70f12bd329e1cb96148e131c243a88d08994b404482982951ff532862009263300d326631d9760949332645248c471ca63202524ca49193332841b48c9906f20df47f996ef2091328681e931306e20dcc7d496ef20b1326681e837b1f4d324e0299864990332047fa83811f5132061bc837b1f41311e623838306fa3fd2623d05906f240025f4c6250c260bcc7654a4997d22924923801512552fa602996e70cfe0a225e6d14b301a0f1c80e4bc1876e026a5dfc255011607f25ddc1c72ed52d7e3b692c695f72bec15182a5215d2bee8a782a1218d2bde060935c8faf227c44a88b30c620ec41a097550eb6525c9a440fd81fa1ee43eb4a5baf422d6a1f4c77307d12966af6828292d71a744b588e6948f1c4438a9036816b171c05a4a0d9ade4a9c45e49f7884a3ec2495c3912d7d239e34e803d08c5236646c8127025e396a46cce73024a3dda422d0331cee04a478245138baa144c0a6813f0c3a183428b45138a2605242ea81450b0652a464a8d2f061220ce14b8d328a2705240a685d51a921754419813f029a18743068513028a13340a48669192a351c24f84f51902043463f4833827e052466247d18c7e4cba3e6c63d28191ede35586ce8f0f190c28947458e8a4af233ac5592f924e8a28ecfbb2dce421a24cd2c10da911e60089468880f06540c68ac087ff421c0f58fd4864b064459a42e98d521a9c95a42e3a2ee0f2c89142dd802a025a166c24d0cd50b2e361849884830714126824084df574412e42598b1260f211ec56309c251649f641b384b243fc710419d847a052c13141858d5211e20b8c4bb2871002e16f800b05360a4c19980bd0c3a160c30681711a1a06cc64c8d792c8a14646b884fb05fa5f720b8c00b053206141ab8dff0e2637ea005c00b1b3606143898d9e8017002c16f80bd033a0ccc17e822315dd002e005805b033a09d41b382df044605c49808391072e1abcb13826f194e32ac2188787062632c2137c5850b120124b3341718c3e1834152878504460b7c01c80bd07220e5c6ef8df704de05c418a82ab19fe37c4050805d253a114c92642ab8c3a160c30694a90f8212e428b419d86ce002c02d819d030a187c30682ab19260a94b2a8d1a855709d405e86210c3e18742c285890b8e1724306804900ce00b418a8313057e0adc3d482471a3e490c69382ab0a320b8c5dd8b5f08222f320cec583059a343416e82a11a4a324c18a964519da3484050811f0d4a09ec40c87d30556033a0c2c00b00b606740c28d0d05260c5c68741858016016c18e818483670a4c6ba41858016016c111818503660674005805b06ce028408f83171aba0ba46cd41b3862e33d20c2c19d0016016c13a86e9052635d430f860d030a1e120cec00b00b60c6c0ce83890016016c13a86e903660d9c18e861f0c420f8c7058d2504460b2c5238cfc859710bc111803905be4a743e8884107fe0f146f3419d833a002c02d82750dd237dc0d9c5870b0a1ae43558696833b002c02d83170366002c02d86e904ea161c2c282cb0d2e1aac0ce42cb8d720672155cd2709f634820d9c3a70016016c374827506660e9418b8921030b161c2c295108017002c0c287b703660a7c686418583660d9c0c2829f0555061605e82a906660be40c2419d8532365a0c2c00b072206cc0ce8367059618341d3827701460aa4136861f0b064a2c111843115f62bcc19281850f010c9670985912486381a0c2c58304462bec4958039066602f4310861d0b0a162421f832511ce597405d97e313ee29643e78163030a012494487ba855702f41548333251610c46b6984b1b0210fc69741b385520ccc05e82f90596002c1558407036606741b385830a3a35a49458223072237b457d8325106633fca5487c1023e15bc4fb451d8596028c1b385870b120e241a197e325161f346b69259064a0d9467983c32a9d101e68683891a350aae005819d05960d9c01d84071a360e3469586a304f6204492c82aa880f00ec16580a306ce101c1c683432fc61f3c91f97fb04f61a8c71e440781460d9c94582231bda0c9467f811f05d237ea155c00b0596028c2c38589108a0aaa166c03b007234320d9c1b31a461c5c69341b384460b2c05e860d05520ccc17c861d0a2e2bdc00583670b0606cc1c894a904b21474714425989ea43da0d9c0a30b0606cc27a84f71af238647179645054232f20d9c5831c3e38846b982e909f604a470b9645196d002e00583671a3206749458de10596028c12c97e30f9a49646f482cd0365096608f81b3864a33f20cec67504b2002c16580a306ce06746f58d191b1259b401c8223106220bc3e9884105365f8c94e8ca71a7e046c67e80630366377c2188406833b19d412c82cb01460aa419983670b060e241c888d904fa296c5068dff1b16380c01c82232cda20c43e9829b2fc6034c655812d09da0674a548df094b7096433a8391053214746d148d98cea0e441c4825906ce236450682991a1d) (ReplayFast.packedGroup 6 0x1f84449887f111e489461580c30aa607142f18d052a76060481e8bed076e21c24eec2b30cde3b546158af1145a2cfc711912313ba277c1f98c03049631ca59fc41f1c46155c06182110496323485f889111361ff43f0933103020fcc60283b703fa01dc09c833324c92bc633789d9afda0aca438c343027201dc03f9209189919be60882b31c4619bc76a8c2b0c6e21c45d185531c462e8c3b285e30e9649d4a9548718cde0acc9e087af9c4630da337cd8f18711486048942e856721c484b82b30f5e2d541298ed518564ba43d8863d1652551459f89d915e22d32159d0970c7a1ec4438866f165210645aa8ed518561484516855715ce29a403d83430566535c82c42b38a4228b44388a69212e18f43d8866f16524b443988ae703762cfc1da82b28cdf21c48a58871239d148684b863d0f6221c412d866f2b324c0c59f8b4d0bae315c594841925a22d54398852098af3b5461589d922952856061863709b22c2c50a487190e2425c3d893a4974b18f43c14b8b8e164a1a4f8c7dd027121c64f8887095e3094c20d81172abd27c684b87b10c7a094caa28ed518562bc451680c31e1a61d44f84871a59a2e9455a8b8b0376425c31e87b11daa30ac4388c572b3228b46c792c118b921c631e87b110e228b412d866f260631342eb907f107631743a58cc6974b2a9c84b9313174a47846c78a2d212e18f43d88c8b29ae0fd429283430daa5b4a5d2ced518564c4c5168637264e363c5d253278a7e16be26c85ae974b62e45d2531384b61ec4337936aa59b082c1088b8aa58334745c552a981862642953d6a30af14a760788134a51b05840aa8f68a517188c31283e2a513183c3118780a4930324b92509796362a9c61b8ed5212e30ac317955b2a41425e20f82d10812425a76ad2491daa18ec3b687b10f054a0631186252a9141665a686ff29413b569248e2320b22ad4924863b1daa4b9462685eb0f6233fc3368a2d0a6e158c03e8c5720fe4e5c41d885d10da317276ad059156a2ca4924825b04a628b45c5820b03761ec48f28c4d00fa15746c78c5d2a4a315c2b1809b1da934763a596ea9927347443645278dfe149a639c3b7038a62f420d8c73042a06946499586a0b341647119248a4eb10445be524989da45de8bb8c3693e327c473f5059a0b230e42769177186e492497286d50f6241fa932c41b0891493620d96c4a493094c55391e1ad6a2df28e7ca692d6a2b9a8bbc1d9163518062f186008b571e34447977f0b5a16ac99e514b9b1e2d528a2c2b92f8531cead994b30489076663981d91d9542fe318954083b3363c63981d9217e30e4891c24b038a1d943189235113e10244478245244a045ca2f8c30a22f57c40fe50ff868601fcbe050cf81221b420eccc731d9631cc6158d8f03b1428e094902c83b32a9c2cf889325aa179485190bf03b228b461c859f1126217444792250bca1d942af944928be1bd461884e118ca045ca409335184907661a59595049e042486781b9074e07649b390f780ee540a867c34b30ed42fe5be93c11871428e204841b212f4e0c5be50598c86582a765c3ef183931ce58d8c731821385e2af87670fad384e31893509be760745d54c739c2e3b2c709865516fa4b3456c8421303628b407881170abe31cc0788ad9145a6074c418baa98e7157c3188c731be6197444d87e1026a61845794df398f637cc32e504981c65ab27ebc33530bd384e6158e171d96307431890491c16384c54a8423044e195499f9779305a28b4131839324fa53047eb50498caa1eccc404ecb9c2e3b2c615503d86f60e14a86501d8a6a075a765cecb1fe7106461c4fd78ee65214b5794d49fab1384386948f1a113b2e6e68b7d0416227c447889b112a48c443587e1116610547658bb307fa2f7c1db964b145a157c58680c1067a54fc09a8c310272060427080771f9752b49494fc9a2f616dca904af78ab62bda7d8cf1d18b93e9e3188f1d8e965482765d82d2b4e0d1c15a8e5ba4560bda714c0d92765389628582fc91c3093c4704e1798562c6c553859f112621fc60890bf3059384e1fd8bb29c170fe45ef4601aefe4924ba840b58ee602d22ffc6010bfd02d610c8653084a519c05a91e68cdb18f43364dff8a860ed490f8dfe9c0f381c17382eb1e39381e7b582e521c5380e93a84810ea517fe2ff94788f1f10443c74dff8bd24e626d0c25b1b4137de2fa824d038a07fa6f6c27504ee4a326f5ccbb0a16486a6f0c3611fa9101e02797f2864b101c1928a609b8305ac02281689b7f184c1f34dbb8be207bcc0b4db98e4a1d4a665cccb064d36de1b4837b1fad36ceabe877e9b63004400d80ec8b7f16fc2e086ca9b5f1db41f34d2b9b5e34ac88d4daf85920b7c79b4dad9b5a433c85a82a51d1d36b66d68ec5053e3ab26d6c2a329f936aeb5d954d059242d26d3c45908b614b40eb4da39b46369c16482e12145369e85882d7212d368e16d82e72cfd367e6cf8f3905c23d426cfc2eb05be45426cbc359250136260568d85a2fa1e0a6c0d6d516fd344e0568d129afb02b41614d77816605a2397c76d06b61cf4b6d872e9ae302b4657494392862aba6b6c6410ed21cec3c04d69802e00a40d7969c9ac3082c0dd92a930e53576792829b1ca934de6ae8d371f95357669b91449aab1afc1974d3786f60da47e44d2b85aa3d1a694c023002a)))) (q (q (ReplayFast.packedGroup 6 0xfe44bb8be312f21e8a3d7c09d25f622341fc8b628f43521c65d409d914e0ecc57a83ef013a1e845b987a10c7217b441d904d0302229c1f78743256a117450692bb30061eba5f5d3cd26651ebe60687af144528364538af50f1217ac1d9883b209a06ac3a198d517d628343418bf104a24f94409840919620ccc9104bf18f42229c57a83ef0e960ecc5f34beb8f42229c57a83ef0e960eccc618be79816380451147c78f8e233cb4347af8186155ca2b88c50fe21eba57ac83b26ce1e8494e4a19970228c457a8c34914f278c3d0c83b0c721e8241dc3f9114e28641d9883b013a2d8a41dc42b0c7220ec453826f0f560fe45f14a1987f210ac31c883b114e09bc3d58a9b265629c2453c3f9111a0fbc5ea483b914e0fe4a0d83b30bda18e441d8789094a2f9a41dc3f928360ecc31c842b107617b431c84a51801229e1fc941b076622345f8874b07de229c70092f9143221fc294886d17d52fc6a0d888d076618e4215883b17e1506e1fc8a8e90771eac41d83bb877646625f3cb69013a3002453c3ef17cd0b4e16988a6a82f14fcc2e4069891a01a26eecda71bb91dde3bb975ca82319ecac04f9f8d526282585c5c91f3d261e29f8b0a90e30edc43848e789f6239a09dc13b130d33fe12d8cfe9eff18d47bf4b3585662cd2493c5f1124d4ffe0289814a7d3162cbc753db8bce51ca9e8cbd1305d4f2e2fb9852a58f2f449634cf18aba33c247dc57111f54ed622b95fa95eb14f457a52f58b9a4bd26dec2491b794ece13a9848a75f193cc3441918322611a6fcd5431bf2048c9ff539f81ee4f9a92ed1cb2ee102762f5820b289a103c398925d0139399608f8e6487b30f6440d523d82120c9c91e53999c52059a9c6c2070f1d4de66af83e4a6cf1eac3be536188b2116c80e4cb19ade15ac2b98571141a501433d867d19610ca615a8328a6bb4c74bca4927834e249a9abc3df2b3a0f929a8cc371a11259e13b95a712cd4d2610c8421307e52d299ac775286919c61248670a64f14bc0eb5271982a474e1f98be2980f0fcc603432784e609d41934dc38b8608fa5d9cbb30cd12e2ec168dc30e821cf45c54dc3b05a319411ec7410479347e0e282570bea4c9c68f91d29b3b2a546e1821902063674938530983ae5722938c257038a49c429481d726114c9e2fa81c502120ee4be7823ea61f158ca2d46478c8e531a984d31d005a06946fb52e3ae0a00b28e7d1cf073d44ae3a0912aa5b3103c5bf52d18c1a187428c52cd87de27b2960c3ef18a14ae62ab961c841f038426e420d8d86484207ec6050c0e083c106930f01f94a761f78c1497e30fbc5f8529187de2ae2942c1a525094a1e0e38085040928765108bcb14392fc61fc8bf0a50b09f41d252758c864ae28f6c1d5025661ca8f3c5150a2e11aca29423d8c7608f28f0c5570bb601fc22f961d273e12a28e7d379073945de2b19410a29718ec17d85190a2e15b43e05123822e5d2a84bc2230271416610c842123d940f608b986c92eb06544ba4ff38ae25da27d8cba1225e2e7276ac21908424b8a765c5db2f21381639e8e0490b75c64c2d4329af360ca229cc4850a72216a639c7ab18e53a463988e929cb718ec71ac56327d931ce639831118b9382e21597aa9a0b18d49848e911efd331e2138cc72b66075c26a4cc7884e1e9c08b85d3048932363b387a89917109c3d44c73884a479a62ed467084a174ca224a158a7e285262dc5070a1a18a262bc2f7080e0be2626c01d038653ba61cc2f72e220be261bc70d03ae4a12618c3ef144530969208ed09823151c5bd4bb38c2608fa5c2c15f0a292dbe1f98b6e96fb042c94849e387de2a724ccc3ef1709265e1f78a748f871f0c4f18bed17664b2c5be899713324cac61c8e0b179f108c3d591e72e324b4a5d1c54b0dfe1d6a578c4d90a7a4b624f1cbed0f860acc8bb8c11184a28b41a280c315e2278c4c880f130da2df24f1ca2d0c6e0acc5d181c5259e1084c0d80f1022e60746448bcf09b2278a612c2b315e22b645be4c1197da45dc31b8c112ab65d549958c8c982330443b98c05186d30761a186ff2fca4eba601d29d15e52f7e21293d2956b19948c6426f84de5512553c76d29c11f0e5538bed156a2ecc3e1888db03a27323e1cbb30bd62fb41d98ab516fa06ec3e1955b18725ef444647c396fa192c31e82b30f562d5c21191e728ca097438687492ba230c4612883b090a38d43e14bb397be2fb255acaa717da30dc55a859f145a224c43f92d50f5d2ad65f683fb156a300cc0e8bb298070acc130867316f92ad65f68c0307de2ad2601cbed22ee18dc60e8c0307de3ec260ecbed22ee30463b38c03180b154c3eb4c0387de316a5f6c2b318392f7e1f78c1095e33b2c60849cd87f614923d7d17b0b6e5a1a337c4e70ddd17e64e6972701e2510a159cb1b056619bc6e68b7d1daa0acc33787af15e230ac5f68a2d0832155406185f93016224c43f8bdf18712fb63d78ed5056619bc5788c2b0c6e154c32e889310fe2fb4c058ff317bf2f7c2f1903c97db0d2c61580bd01922ecc15a82f895e3277c5168af1185617e4449887f082a10645d997571872178c59fc74b2e7d2bc66158a2d0bf2225445985552ced1ebe3d782b293bf0edc11649dd9cb6478a4ecd5ef05ed21c60d28bbe8cdf19bc76a82b313ba388c20f89d918b6317451690bf1136) (q (ReplayFast.packedGroup 6 0x154c3e186b517b506de1f781b7113e0fec3d2889310fe1d9c21743fb8f4a1e4c5c783fa8f4b382c1fd81b7113e1024449887f2eae1e923e3c7090eda0ad440247a5ae7a5e1a1fdc1b7113e226c42793aa820f13842b28107273106de453932b036e1e9442d83fb07de02742158bab0f8e4bec609809d056a5e0cbbc8a2f06922772453c793013a2dfa3bbc7090c86478cb8c87771a2122361c697851a211e9604e87a5036e1f1c54a8793013a10ac08d826307f6216c43dc709176a5de4bc191e307621c8493e905290b7027461d480590b6478a3e3c09d28ed1e4e3c98e1307f602743e387a48f270fec0db88050f2521e63d98d3c900b1f1c40294751c2e30c2402d29d0f8f10ac6f947938f2602743d2c3ef18251e8e8a28d108f2710ac3c9986117551e4e04e981d17a5164e075863f2c0d10bebc387d70e62154c9a18c0c87d307a4652426f85d21b3a0dbc3fb1e9606dc3a5826f0c625d520dbc9e3155606dc04e842b303a09843c9877304de27ac2af87d684df027455441b7b03a29ca0cdc7312f0d02d673a900b052e3fd204ec09d016a066c3e181b7076606ec50697d907d235845e48d050fea10bc39889cd08ba22ccbeb820f185e13ec27a871e836f02d499589cd013a10ac05a863d033662243e181b704de1eac3b397d72ba24d4c39883ef155e21e4558426f836e10ac05a819b31124a420dbc09d085602d431e819b31121f0c113933f04de4b4c39881b684df10ac05a819b31121eac555423d9542117c551419b816a4cac0cd41d38c6a18dc615419b8c7a4c3494e819b03a608f447988ef179d08f60cd8a3083a7066c1fc8a16836f09bc453419b8762066c3b683fb0a4a06dc3d58e052fae1d042118967186e1e920dbc0b5068a082c0cd809d0f8618d411381b71556074c6178a19047a47842b38c28847b18f405a8345013a1f0c0db8aab0bea19a410586350336074c617855701862a544d385dd0eda19348f08805185210249e88bc52e5e12348f786d32bfe4d6c31091a71e99074e54a85f51346269c1a285dd0eda60b45c58731186a03dc8ee8805282630a4204845d0ada4f449f141b7816a358443d80c30e6260b4617419b87f22f8c3d593a4816b0ec405a87a3013a1f0c2ee819b0f122e3c9d6419b8762066c31e81b72722095c4e683492ee906de4e681d3033606dc54a876d0bea02743e186350bba02d43d1823d16ee282c5bc8953068a155c9d6934b08122dec8f793d1178a159c246862509322084296423d952a1db42ee8d35275a10245e88b770c7a15b42c941d3836e02743e180b50f461d2c24d92f910fe21b45bd81d314162de41a291e083a708f4c1641b787f202d43d18b62833702d43d187c703360ecc4cb419b816a1e8c04e87c30f8e06dc31a83ef14ea063c1f48731111a26644e685dd0e960d04b4388c5119a480c0cd859503a6117403b820f2e5e2e1c5788b88911b02743e180b50f461f1c1f78a75031e06dc1fd89e1273a14945c3886d292a2e223e3c0b50f4602743e1863d14e65cf41f441b7816a1e8c50580b50f4602743e181b714e5164e2ee93430e62543446292030b261174288851509ca038cadc47a38c7a02743e385f5049a19a43e1888d0f46600c2948d6525ba24241f785371356312c6248dbd09b20e9cba349098bba4f141d892dd0a521d2c97c887f10da26bc629957f13c206046fb47a38f46223461847a387621f1c31e824d0bea19a429b809d0f8622341a283ef0f4617743a5934b24421d7420488cb2faa1f74078811723ae312c9728c528f470d142ee824d038a17d43d787a3074e0804a51818100ee44bc607976318191e8e1a2874b25f2488446584090fba1e8a446d2cb0f8f242431e83ef0f8e600c60587ef0f8f242c04e87c3111a245a0dbc18f0e961f1c0db491787de288c1f4873107de0ecc3a5863d17ce245c6078117291247a248bc34507661774c20490b911a278a484c9090a5202743e1891707660fbc485939d10da303a48bc9090a52242c48b83ef2e3d245e3a583ef25f22acc43f886c92171fbc484c09d0f861d2c31e8909031e0ecc1f783e90e62242c44692f913c24e744628a3510da480c9a18a371efe188c987490b92120ecc3a58e009213223496689cd111a02743e185dd068a0fbc48491e11561242631e83b11a6a245c1a292213082102455981170ac638d407195d2816b02d4484825718fa2e0412b8c7d0c7a4e441fc890b18022a9c960490b813a18f496e87c304ae31f46178d650bea19a44858aa707de15ac29b89b318b255fc24295db1bed2a9e3b68d9c921710ac68f490987de2a9c57a809d0f860fe4484981f07d124264858a7514e224245e74af597022a9e1f780b504a24a0c05a82510a5218f4c01809d0f862a9c55c8c5118b233042a18c550ae25bf2553c7ef016b02d442fc7670f562e92058d7d51a1e02c23d1d7d501e24eda05ac0b525390fa631a87a2816b18f405a87ab26d102d605a92cb170102d63b6863d013a19342158af50f56108c5ab885f0f4a09742e085c7154e086463980b518ba6074a8b8629063a0fa429285072456560a57ac9cd303a2e02506c5dd031e5d6a4bbd4ad0999229e550887915451e8e0c783b31d3a16dc99d409d87de0fe43d1809d25f62f5241dc6651e991ebe37f871d115e21ac91286028f471ebc995809d25f6) (ReplayFast.packedGroup 6 0x25ae27d896a94930d9c5244ad38836566caca98790c26170c0dc83a71d4e54e40c092bd056522867d3937f1499075639887432539073e2cf889325aa217443f88912406223c2f286450ab24be40e781d48fc7045c0eb94b2864f1f8c4508aab068e106cc0e86310abe2b4c19385e32bfa42fc44a88b3112621fc96c83a71da64bb43ab86f51226091c398832f065a170c2e485d10ba6072c14882b70a8a1a1c13e960295a742fc44780f1022e2e7c55248a195561f8c85f889b0fc2223c2af8a8b112a22cc08d8a85114208643b689f38abe3b4cb8d86f50dfe2a949d78aa28fc7106c31892f1261a27ccaaa987915a61f8a986c9eb2bfa0d1c20d824f02124d34c3c83a71b8214dc84c4dc19a1e37049f252f1a6fe27aa976d2af0ead228685f88951166157c31883f5114242f4b8d86ff156253ec5594a8b81e2045c54552d9abfa3caa969c219083656ecac580f1151704d45cf8a8aa56f13746174a4d8b3e224c31883b5128e1fdc9ce8181256e2932966c18124f630a2960c44320694ade93d82b295a7151c2a98ad3292a2b3a957c73125c14a764b782b2a52318c4060855f2ffd127644a88b325d907562bf818f1efe21f424e81d4973317ac1da9712939310445bf494b929602744e44af7983e027458e4aaf95d602745cd450f8a1e4aba450c9ed155e2bdcb1288a095ef27b457b8aae8a9315246354ae99732027457452798c264cb292ec3b50eb948f678e8c20a4671c34b514c8b8dea322a913cfcf22c616448b952218c26170c91e4827904e233a2dcc2270b71386e2ae807d10fe217496a8e1a8ceb19d40e892f12fed386e9ed8cf094c701ec03f8a62941b00cc5064ce99c3638fc27d8ce89ccb399472c43258b1602740c78324a3bb07a4c0b51d78c8e218c8fb4d8784262c825c7cb8f1b0d43368669233106d45160cf9662a25f15c428a4c938a86324a863c5df031e07523efc7df027120de2a5883690f721ec5cd485b864e216c016493f9372027449f4ae7972e027457349fb946602744fd4a3b941e02744fa49ff947602744ff47458bea18e40d487451331428e3398a769707082c5c1501d8bea528a7bcc1d11ce53d2e75e9633218d3c2e3b284a69e0719f4ae74ee39dc60c34777ce751e0204747bc4ee39cea428c7804e9d88222c42731c5e72dc5391e03f8e7889ab56cc26a43f98dea0fe2721d38d28fd38d637f8a669c6702742078adc9c2f124c8bb4e138a96503a5cfc54b173d382e093812d1c8d37ce0958ee29bc3048472f4dbd8aa628f26cec1bb0bca50a26b0c015009a378263fc1a324f5271629f855518e925264e28948938731fc4e14d1f80920a224e2c09d138907260e495609a1f116422d93269a0b00541ae4ccb8b92080a65cc06703ce07ecb844a7bafc2015c1cb96ef14f532c6008801b01c9320e0a795ae98e702b4178953098bb0bcca984c59893615f262ac065244d314602496be95fb0b1407249e38c262bf20a3c04913c6131c2bd8097028e5eb2625d26f0e8652a2618c61128e10c961928a92980b184ca5f4bf18c4649ca5f3c1c5048d2f66133824294b71afc3db46938d26116c61b8a5a97a7054402296a8979315745254bc5ac060d7a5d5c5c130b12e9600c8d6501cd1efe03087bf111513ae05084ea972313ec2754b8b83ee078c2ea4b898036004c04c4b878d5620822a2c6530a892bd6a0e824695e31b042ea4abb87ba0356396836481a3013c02b85188007034400180d480d704640359278954f52a425c921a94f758c4c6283c080d701ac08c44c580ce01140a984c48aef126c2bb4a5b88b24072522c49b08f9286613a877522f928360e8819681a7028c16c80d2828f018c0a349e3898e278a066c69d019927be25c9256898b625c04b84c52e1127362af89cc89eb00f409684f52a0e0352275c03d09d6118a0a3c147012d278e35c8e62939b154c2ac8a448dc31b8459c49c796264e04588434f858a0d3a4e1ce431906153c64349b393de01fc55d440b936631c42058c549367103c2088c3e935f29ecb558ab093573bbc78185911e15269e3398b8293475aac5ac49978bea265a4ccccbb0bda18e4a014997838a4f5a4b3c2c523c61e148be8da2922f0a6c84a490b9c660a0c02981fc92131594270979d265d23be5fa845f17e5229e04e80c1019228f243dcb95085e2e4242dc2b719960cb241dca5b256d20162c1925c8faf02f422e88d28f5f2a7cc448a248f4b5cc4436479380f6020451d45af8a7a16ba2ffc83b1e01149e20d9878894f179c2ae874b0a4e21b424287af10ba048c253442f8e961bfc21784850bfd10be3a5864910da1214a6943fb8836094c22743f98836562c08b95e887df03c4099409d88560274bd541b780a2144204ec3ef085e02741fd876707f22f540db9343180a30320dbc1b70e621d0c4b787c287f71d9c0db85eb056a108cc0e91ef2bba2f4431283fb1c0a1f1c340845903ae254c61b8535037661ea1fdc3f907f5027621782c5036e073404e842b1826108cc0e91ef04c2086c43d442f836e10bc44f889310fe1e4c60a874b2d0d1e4e44f8893036e0ecc04e842b303a1e4c4e3939d0f851e4e0db83f916c661f45f1442f836e17ac1d9809d1876304cc0e8b7f25b25a345e48cb931462f843e189c3184d0fee44f88930c6206dc1d987f7128e1f5c9ce8bd90302))) (q (ReplayFast.packedGroup 6 0x4dc3298655013a6074579859301821ecc7b44541943a04dc08d809d0a8218c432e889b0fc223ac1938a37b03a300cc364a2180fe12a250ec8eb064e04dc04e8ad9144923ae475813713d302746044829830e20a22a0c54118c52416243929c91d7027409b88eb07e62f5a47fd36517ad23ae19388eb03024bec3e1890511fe126c09b809d144a178c108809d07ea42fc2af953b116a234471388950e6202f422e88b309ba492c4f448eb920a04dc04e88eb074e289485f88951166224c43f855f0bc604dc04e875d0e9259f43b38c8b1da523ae04e8137120a0c9c0e288ff113e28941fa88951166226c3f088912406482403b92fb0f86126c50e876711d61cc49a1889f11361f8404e83431f4e3062475c55f2e3a3b4c1a188eb0271287644f889310fe178c32a809d0f6659f4a85875693d323ac76949d98abe36f2482c32711fe04dc318809d278e06a43e193c70302195448248ff91fe060419381a90f8618c42f1809d026e2764bbe86591122480cab787310caa1dfc3d987670302178cbbe86591122480cab787312686305ca5b8c1893b30c9c04e86550c6204dc47f818103521f0c482d4750f6619c4b3e92db0e622a2247fc6310bc6027409b88ff2efa1964449885d10fe241419386550daa4bec3b387c313b21cc460b94b1144927669a1857d1fc646cc2c88223234a530c7b148ff920a178c09b8327038a18c404e824911fe1b5497d87c313d21964449906f10fe21749f4873113b127a629b94510216091411f879d0c4a14c24ecc7570eb216cc1d39117182d241619381370caa1ecc47f86310bc60274bbe86591126217443f87b3013a1dfc39887570e96290ca588c6891ff09249b547a38ea21d9c9a993430f321e8a47ac07f29bd23ae38f86db12d51b2613b938a893b276417e43d1893a195a09bc41f083604dc19388ff03de0edc6e6824b038a56cc12286c906ba018c47a83d108865624831904b078a2f521e8c32711fe092cad981c5048a0f4408d8655022e4a942af87e3011e1b5447548ff88360c9c09b824b038a194c71c82450c4223fc22183091e2a240c83f48ff864e092c0e28e39048a045c95281d72b661b24089802d07a223fc31086530caa27a408d82791206013c02990351aba2414094812d0af63a1a4f4c6270c42184c44386d50da657fc90a85f72aea4f8c3c249038daa17dcc2a48ff864e38e4310824b038a091408d86530caa01b408b96a72e1217dc2af88eb8af641ba09bc41b064e092c0e286531c7256cc12286c90c4204dc4758063091211241848ca511eb0124bc0448989121b52475c137064e092c0e282452b6608140fe92070be21b540da805308920c246524137864e092c0e2824501e20f44992844905660ccc8e8889b0fc223ac03b855f026d23ae193824b038a4c941598e3903fa060495788b487a30c9c6e688ff0e9a23ac0e2865307a2240c0fd9705083607bc12581c50ca638e4ad982450d921884031802d1972011402490c1088623d2481c41b07a20c9c6e688ff0e9a23ac12581c50ca656cc12286c900c6240c04785f725c5240e1e883270496071412289030e9a0c2403186d5012e012465244898da657fc9e543d1864e27a41e88443086a34f471c43d193d20c9c6e688ff0e9a092c0e28205240e07f42f886d525620acc20d9591022e0d1c184830301e212249e48f4b2c6e428485d83d12ca127a620d83271b9a23fc3a6824b038a38e4ad982450c2603c408b811303ae4a94437967b056612241f98a1c92070c9c125926491ff240c3a68327049607141db932505660edc6e6824b038a106cac881132b6623fc10085f7012e0054024958692070c9c12581c5076e4c94159874d03fa067c47fc1a52b22045c07887e312062f2c47f48f5af3e3ed2475c8eb07e623d23a6d7ed064d122651c8bcb146d0c9e3a68a21064e12244d689e894430c9c244922093d3195404e930c8e9b122404e832717ad122620f874d2aa212224f3cdab1b1258d2244c4890c622b4c3a644898e9a122419386311e3a28823a6c41f0e991f462c187d08e9b2aac3a68417043247bc4f383270eda0f8c24490bf0abe223c448889b24061f849698a8b288a476c2e196490efe111c4f4936505661904af049e9a3de1db454187850c862a5c07596d893cf1d3420b821909120c9c4f491ef07fa279a545c55f15151d3654e83f3064e2a3a244d2f90e9a0c9c32a809d135a1224986c3f32a7a06e476a8c088f0f135c3c352f9864e1d3404e8bd6a47b151c55244898e9a1222910c09d15260fcc556981d15e6027419383fd15251d36127832708360d2c1de84488c2f156484c454d87e6305226dc3bf07410c9e2a6832709b654b43e187430ece4d0c1df874d128d1536193922109b70c9c244c09d153d121e31894b708be153430b84870912061c27e87330e6a136a910c631013a48f27e4c24f08365654910959a9f4f1554b0e4327883e0c9a569c59f1143224c96a8fc8864f2284569832681fb18c407e4ad38b3e224c96a8a4d8c623f22450c32703aa22845698a4d1f4e0c9a8eec5f123b94bc6abc8c1e974b009c5d2529d8bb65cd25e4c11b17912a9e553925685a71a7c16951e7813a512a80ec24d20392b9e1598ae696171734585458f8b1e06b28f0cf8b23cd3a9e1a191e0989b1624626497185b225c26aecd5d1e7d) (q (ReplayFast.packedGroup 6 0x19143b2863310b2512426b86f516f6319487f8b768a57363c29582b280f3030419e85930272089402e80788a570c9c5b985d90c62196c4479225064e0fd44d18b608a4314ac32a8327001e046c12f852106860d1c81d45218a420acc2ec800f0c62196c0528d8f0451148615985d90c62003c32d889325aa2934290452b801e0acc2ec86310cb6224c96a8a4d0f5a0c9c318852b074e08a496c8a808a570acc2ec800f0f5a18c432d888f244a1954193811b04be14acb6284090d2608a61148aaa8d2729d4a208a808a571eb431885210a560fd4301c229157114ae5438a8c8a430c9c53a83f514dd0b7600e82dc89e3313c32d448b8cb6223c4359231161a2f72243c4152d4108be1a1951c845b063c40388090ffa4b548f64229a7822a72052c89325aa22443fe888f2462082c0c781bb285a610cc39400f856648140078a170566481415991d1112621fc00780a50bb208a420c97f92a5208b2114c2b3001e54b454740fd864e2d8a03cc03701f9003e00780a500f2106451841738d021a4a03cc0a5001e18c415985d923a222449018229112621fc20a874b076e05cc3ab873100f20ccc1a3822f088e1dfa117ca1111e62a540e78b5f303232c451386d51e0e0bac6eb41cf834a4d540fe4079801e0acc2ec80a5039e18c43c491d11122480c114889511661054478889310fe23b43a587570e62121c51588f3076e05cc54a8449045e122c2788b5f305a28a4a5485532e3601e4aa38a1080f3006c32a8e4500ce1edc03c8b8d144d13c600881a5250a013c1408a11066e3f3441097a28917193c3b68173152a473c1d2835b034a07b40f481dd16be006c24a96531c8a1d4c2ea861d0c42576429a44878dfe151c85e8a1108c34b848f7422f8bb21d2c8e8889310fe1d5c398889111e618c49018173152a03c4a148bcb037228ac08a8b5f034a4d5494283a52412284402786d5066e3f32114d52d13d5073e1938a0a801f02944ef80a5001e0acc20c8107aa5a2aaa007c0a5039e277c318874b27b20acc20a8d690eda365c1a584490e9647443189521020e0acc2ec86310e9654848e8889511662244901888f244a027424d822f247a2a9400786ff28be064c114422faa0a4b9c9408aa32f1647fa007c5d90e964744449887f0eae18c4a908911121e225445988912406223c912923d154a003c37f945f030e08a685e87190ec631b44b58594820f17643a5889310fe1d5c398888f244a21ac36a8aa10ab2180c552810d020e05749aa8d530131041e488890f1226041c03c8aa2839f02944ef81cf2a5a0aca0e7c32714e506f61a5951a82e709dc13891ce814b363c05240fb84aa341a052c2b3014a03ec9028bd481f7029460a80a502e603ec0de82b323a2223c1059231076e288c0488255240e06e4a46964a837b0acc8e8888f11262174448920314460edc3a5922510d60954605852b1076592c2048c0f181a5edc3c840fb856602940b98631037a03ec78e89ec81f718c478e849b0e96474444a88b3112621fc4489203111e48942ec83270c62073c3ab80fb18da16541148ab3091a15a408692e70a6626bc37a8a9884531bfca2f87190ec60bac4b540fba3a22244901888f064e064c0c38915123248942c8800f15665414973860f0c464dec4d7400f8e6a1ccc3a592250bb215fc32286ff1796517c07c8791045203ec3b1800f10fa122c45141cf8a8e154c55992e7156106f615980a50e962a740e78c0a82e702941938b72814b0acc0528173032b4f048e94173864e2e040b98327037a28241938255069614845b1819518223b620dec3270c622ddcc14873716c505ce0b993c107e625d44a38a9a82e708442bf83270c62191447f8a1d0eca05cc1f991d1111e489442c863309ae54145b641738e960c9c1f98a71039e2da2052c0a502e64f040de8a3083ab12a48b082a5231506f615991d1111e48c4449885d1122480c9e083b7042209541fa8bb7069a2b6c2248c290812156441d822f29e65f9c61780f121ed05ce1938b81014a0acc1938a0b0bb20c9c318874b10e209543b283b70696592c20495c10a6e1d2c93f854716ee17dc048852119be49ac0b5895d2b91029605293c11462029415993c11556474444992d51122480c3fe888f24624f0410885d90afe18c4322818f270606eca1698731efe07541e483c502e60fd40de803d0142114c22e885909e25f7c3e787bb13ae083c4b9407991262174448886516b652dc94e80790446121a067c4610e6a5c72052c2b3064e0294a968a80814b0c9c31880a51e3a2792052c2110c621d9432282b30afe4744447885909ae224c42e889124061ff49128327146e25bc7bf987307ea1a8401e84f1014a033c3e788530e96073c2314a378eca18cca248a7d0dea5414bb3810d14f226bca408702943b0c9c504c3f3141123fe19383f316e11f462a995c0864f0c9c50e813703b2195447593e117be03c404e8631303a2bcc06085938abe3f5a2a0c393071a2eea0ecc137013a0764610453b8fa212549de41d9864e15040ec8641292623ac29d876d143a046c0e281370caa027481e934903421ad4aea89d90b250cd604e88fe83b3287419388eb026e027451b81d9303a61b457980f1066a4aa251bca1d23a223ac44d87e1064e04dc04e855f146d15064758327207a15022c9c3270be223ac3b6811b0f12) (ReplayFast.packedGroup 6 0x1ec447a96b50c8a282a47ac461144523ae23081130a5623ac47a807b1b1e1ec431e8c15122a24445c04915868601ec8668c3529ae0d1c36a8bc11d5124461299545178239fa47ac1131b1e0edc55548eb9b1e28c243ec181209a0aca322c34707f514ae488811308c20e9c295864510fa23ac47a88a3914617ac3a5807b16fe0d0c70098410eba309c61988cb29f61f7495c8c2c91eb0e9c41248eb945e23ac47a487d8e96288c3e78c128c8b0edc1d395fd153a2aa447593c10c8914ae23081131222363c1db83a7155621f403d8c3b11d618c42958b8092230e9c6c789f9163a565c3e74113868e044a487c9d12305044e08983bc91e3554455c41138226363c2308e2311e20c9c47f8327182523c61d3886f23a61d2c47889050f9e2dba482d3c111ff0fcc5f048f191e223d69e08a0a91e30fcc50f487d94aa558cb0d486f982a20dc3a5875d0bc6304a41bc8cd256633da412c74b0f9f178c9a3977e82270ef46c78461074e388c089844503f207ac41286411ada16841af926f1f862bfa089cd8f08c2044c43e903a8227388c1d384390f9e0714ad98e392b22184c089811703ae4a94437967b05662c742ec89f9163e21f42af934b16311f3e58887cf11da2c723e7caeb0f9e20da476c9f90b5716ac58f482585662c7431695971e551fd641287f4914751fc0dd96b89143575c8ae487d868627e241bd02f0ff3104456e47cf868627d23c8c8a123991d8e3d8825b089d17e63698fc085430a847fd4461882a11843b685f888c3105423046a1872a5db2349c6a10d264b2448b4735939a28ba37dcb9d01023ec2350c6931d1e0a4c74c46939d5a4b2485a45978bbe165a33cc72b23350a8681a82a11cf119d62a3855f1405196e32d8445088245c232dd2c120fd191653f961b14ad17e615a954907be086c93e459397a25b020b9cbd10ee605cc6cb92c68a5717940dd87f92b8914862f281bb25ae57120b9c1d7021a05ca245c4d7246503ae2ac93a30bc619d2052c76d2a9101e63c68bd4801f0acc2ec86310cb6224490193651b1e01e45f180791b1e0acc2ec8631001e196c448920326ca5fe4290876d0a5603ac449887f09162f6c0528693174d14ae15985d90c62196c448920326ca224c43f8d8f00f2190c290876d2ff24df2290c0eb05661764318865b1122480c9b28d8f00f20f265f180fda7822f52075c07905661764318865b1122480c9b280fc814b18c432d889511662244432811b0caa0cf42fc929080f30f2420c8079014a10540758bb7300a0ad41a38107aeae2772075c2b30bb218c432d889310fe1db43a586930e96003c15985d90c62196c083855f112a22cc449887f1122480c1e18367013a25a44b28baf019e100442080ea820f0acc2ec8631001e041c321855f0cb62254459888f10d648c420c8bb7161a2ec4769852b0dea31945d64107882a1912075ced30df61bdc33c8756814b003c15985d90c62196c03c80a5079203046368181020e176432d855f112a22cc20c80eb2e3630ba075c11b058a03ac32d889b0fc2157c19e813900ee164c078889511661db432a85210c1e184c4f983b703fa52b435092930af1041e15985d9001e030463681810c62164c32d889b0fc2157c19e81390832190c2908077001e03dc15985d90c62196c44a88b3020e30d41db84e11f95148632d889310fe2cfa03cc00f0566148445a86310bb2196c44892030b2a1cc41e4841911361f8443287fd00f260b43b6800f056617641938b7916b254ec104954880f30c9c31880c1044a1814b9391e30c862e844ac855f08a618c403c452187920acc31883270bb2196c449887f0a421db420c8b8116b21d2c349d2ed2a91148619382b30bb2003c318865b0abe148444a88b30d251a8679e84471ed11a4eb8d8b788a430f2420a85210c8b60b41a38cbe8a430f24159818f064e29cc1db8b59001e030415985d90c62196c44d87e10abe0cf409c80770b260c9c0c78a73030222544598419295a1482295d73d305114865c0852116f6138494945218dfe42f21e4c00f05661764318865b1122480c295820b079222d463685952a761cc405e845d0a4202f426e8c0c8a434f046c792b686eb0bf417c827f06e90f266c783c9182a0f2429582b30bb218c4007865b111e21ac9188521076e2c34607874b0d262ea41a3855f03021764318865b112a22cc449885d10fe046c1a18ed30c8a1bd43ab8c0b18ca1cc42468c0d250a0e94ac280c32952039c77846938bb218c432d88951166224c42e887f0abe3b4c322971b0dea302c6328c0c8c8b17642ad869287930acc2ec8631001e196c29588910ffa4f040c0820b017e224c42e88650a420edc2bf8d8f134226943508c2f018631844828c3518521234105855f0c62196c44a88b311361f84448864506863e9c95480772526482426b81b910c20f244ca46a18abe176432d88951166226c3f0889310ba21fc447923103020d0c76986930dea30a46328c352a0220dc0dc986a8d2723d4a58452b864e2dcc349852b05661764318865b111e489429083b7064e363c1a3844b081251045c04693864e2dcc3d68327170218c419382b3001e084434985d90cb6223c912811b0afe195432287650c662164a2484d70dea2de45bd80c32d4603c41a189908d271eb45c0855f0bb2196c44d87e11126217444792250afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31b22c7c96112c6163a336c24f07f517ee2f18ecf0e9601e41a6811307561d7446188cd244a4acc21b865f0bf614dca2486f50e22463a31fc079022603ec3d68b1e8b631fe458f45ad8c7e627a2a6c079069a044c224854d02c516ae08693088a9b140c17c82b706320c6c9b0931c88c31184ac7452ba75214d20eac8dd10ba0752243c079022609541a68d8288ab2f2439a43e1afde4bcc1af437b9fa20de41bd83691f710d1e34e8b9084973abc1b78e848463559497b42298c3e1864ab993cc826f01ec5dc40bf8e421edc1d240a58be249bcaf696bf313d01e6114811300f202fc09b87b104a629cc6c78347014a2e042258b730e961d94204920b08a2237209bc079045208c420f813704960f840528455163a0ed44518c1288ab08c403c83e10496107c09b874b239a224c228c87f08350f864fc8327145d092e52e8327155104de61d8137163d08c6114807904bd02fe03c8113017e08c46c7834708a21ec4225840908aa121c0dd87b10c7a092c105852b0e960f843b087828a5706ec125958f1012217443f87b10a9a14ac617454dab1e201c3fe820b0376030ca48987310fa49c2295d1e50efe30a43988cf0890f28c4b5a8a2288ab555454e8aab267a16b4a85953688a320dc609424b963e565c99e8b10846301e411480a5814a121c3d895e2817f089c03c82290caa097a03cc2291c46092c03c8b7f0a5601e4114824b1c46192c1058d8f145e266c61d899d0e9608c424380be846301e46c78e2318761d2c4ce899b145e14ac105864b0452092c21f8451017f36046098231120a510499e878d115a1d9461992fb11b616c40df81c10ff622bc07880f3056602fc3dd863510c2135c22a8c2d2d461e2cc6f4455986613b48f88455184e1b7437b855d0e3111461a380a5056a569c228861313b914ae03c8e23163901e6114824b022614ac6c78347090e112c204854d0c6201e45c0923516e501e629584870a9a003c97d8d6d06be18c40898347089610246c7820b0b56227c447923129e616b49388e6900f21d84336935303024f04a9d8c0c8b5714ac2438d8f1c461fda2a6c22904962b7429584871b1e23b4588452b8452092c21f852b0a9a003c97d845116e60fcc5b1454d8a5608a41258adc8a5714ac114843f0f5a16ac0078451217e223c97d854d0e9601e41d587ce8a9b003c97d8be30a9a114697d84508b5714ac2af87ad1c4616ac05285e32cb6565c449887f25d914ae114843f0f5a27e400792fb0c6228c44648a2308a31db415a98632f4d106e2f5925c84530fec20d822902260d1c22887b116fd12263a585e30a56426220dc4890452044c6c78347260e112420d844908122e042af85e30e962b7431895c116e512261148113068e112420d8a0a886f0eac795422984521ec43b1422982264c1c4378d8f0b56044c1a3844908124c1c1148c1318764fecb5a890503722aa421b83431a76122481a42298416157c2f1800f0c62227c9c188e5132a08a497d85f1111e22440dc82010ffa06049588225023e40b4815836900f22f8a2d5cb110b562c72437cd8f02260d1c98384510f621fde4fc8a23145e4f04518478b8a6e153ca1f8a4a8ec7044cc1041299f1e399409181291dd91d368828e990546425237dc3b507562a3a336cdb722fe3f72322c6450ba2125446a4645a3ea14d43128af4890f044c2434603852a3a3a2ebd0e923320a8c76e44618376202496a90c6845f157411743fb822649321fccc370f51065655b860314e9044e08981951b420acc1fc83fb08c2084431a83b704b636841a683a70bba18f43d8876319fe4c0c3368d8f0dae5664b7984090a6e597c2eb864510ea177432287b10c7a566412d86d7185216bc6114645869a1d8c2048cff074e502461745d78bba084431a85d72df22b342d78ac68baf50245674461822606546d082b304b618f43d88cff260619b436b96f32cbe2c549cd8b1687f70ef4711819487f3044c0ca8da1056611841fc8b11076e096c1a68461074e1d8c981866d0812597c2eb8a9d031e5f341fd83991f590fee3d8863d04b60d343b184090dae33fc1d387810ec20fec2ee96e30df5175e1db97d707323eb40c78a9c87f3044c0ca8da10566096c23083f91c4606c4981866d2cbe3eb468b8a9087f311845884195832a363c08985d72fda1914aa983a70e9a1d941278aa90bd61d7446192250c661e2c1fc8c328e9b06546c78c3a8baf06546c785d70e9a2dfc23087f7106f30ecb5a8aa88fef0e9c62f8ab70e9617ac41b875c8e9b06546c785d702260e9c1db8adb0c8a301c1f987651392398c5ff4645832a118460941958226175c6c78195001e1d342308631074e0ef4322865b14e63c745c0465b8c624f0455587f7259a251a322c6312e9e30520cac74d08c20e9c1db8adb10de18c40ca8b8116ee1d2c30b45d7963a044c6c785d7076e0d3423083a7162224d44988b1f14ba1d942f595970eba4f0cb7188cd15ba10240848fc92566093c6e082b30a6e54622ebcb1d1b1e2c7c2eb83bd2fda044a2ebcaff15ba118458885e32e7114ae2fd96e2888334149ca41138c8a044c29588eb08821ec431e83a70e9617ac1a196eb0cb6610436a85f329ae61c45bd44418f620edc2308a9d0eca1104208834707f629ca220c7b1074e0d0cb7185d725fa1104450464582260edc29588eb13d6) (q (ReplayFast.packedGroup 6 0x2745878b05161253d4583402780f25b940ca402180f20fc40ca4019926a00643208457004217c42d08181004d0086010832712a6006422b80270302169c3a18021122654d44bc4027804e00841938952804f009c01085e300f206540eb845718da02f406080c911e649d44c94021804e00844cf402790ea24d2010c95b003324d404e898f126a0064007899e8033075c22b80190056009c3448681004203942b185670d9a03a44a28941127a117c07340e9845a075c07285631aca228c07488fc845b02740eb80e50ace158c11689b7139e03a63d880e8845b0274340868903ae03942b386cd0ac62e9422b80e7199e01e40ca87b101823dc2073d0670cca46aa072cd6501ce343c6d3831d062203941168957013a24a2116c8e51aca343c6d3831103ae116c22c956b045a0274129894e845b35946d380e71a1e0c7418880e5003200ac4e084170bba06bc11640e58032009c03c81950f620394695422d9a1e03c449d88a304ba22b4a16820b031e06ec1168faa882f359422b86890d02388c6bf88a30d9a26dc2ae91a51a6a333a129c42b013a103c451884711ae455c483855d1afe24f207dc78b1b46111c81340e78032116c2c2802701ce01e40ca82530a52039449a8327120203ec6e3887c81f701e40ca832710fa275403c81950eda105c10c83e501f65b62294c07903ae00640158459004e00845be88e12ab20d2c6b582f884a7039c03c8195003200ac01380210f62094c9748d6b2d79039e47281d711d2252c31e8529316e228c073894f127624e42068e1511c6213cba940e791d2252c34a81d70a52228c31e98b7013a27044d480e70f9a22b234ac1d70032116c01586950fc647a23e6c18f042202744db8ecb1a6a26ea073c09d03ae14a445184570032009c2fa824d2ec61f3407389bb29d226da474c3271269239649a8d8f10eb02744c740e983ae18f42768019004e1a0403c959901d221d21a4c349032922b648e809d120d228e474809d11f1228617390b490eb498443a487d87ea26c243ac19505f603ec78942f99e520be40ca47f78fee446c16b917490df10a45c7902e908f24ec1a288e89077310c61e845f187d0bee17d8cf903291496a5496c9074911362f18d4288331c2c8bb425f889a06f412f4195832a14945da419595de06545d3841907e62ea220cc09d15e618c420c8113176d06562928bb515de20ec44f889310fe0274579800f150a06545db874b083520ee2928aef013a2bcc5da92fb001d20de2ae93a6901343e414e8eac8ff318bcafc45278666149a3fbc2c905c245023e8c4af097e17523e7c6f10ef91e2e3c590ef05ae42923c5c2cf05ce45023becc6f013a2d2223ac09d16890ba6320873f05d211d435947638c825c5a39ac82312991c664e586ff13791bde5f98bfd085e2fda36ed3cf155d19b669c91f90cb71c44871910d052e3b5a31fd11121d20a5c76e45fd87fa0fc41fb8b208bf703642c7c4e524e515368b2916b0e2245b2293cd450e2a1c5c8de4487890e047c0938f4c890f3e440968ee4886f0584951441f883e0b9c1728f08883f3be41758ffc87f748ec056821f22fa284c691434da8c60b24c4c425b853a3bea107c443088a07560ea82db05ce40da0eacff105c23ff20cccafb1d790646175917482271d2c21b41079e2606646d140fdb11e584207dc30506064d8203cc0fb020e096c07e8d8f00f230ec5bf8aa92d6a304a03cc66d00f103ee03c834d02260954224840903224bec15980fb0f5a2b6c438810704b603f410792fb3156321461d86d51826309c616944108be153c0ea410783225ea403c834d082a0ad408395a687934d9439b931e832306441e4825b01fa0fea0c8c3c901fa096c20f841903221f0c3b18be08323554c5f0863503222aa220fc0fd04b60f2424383fb91fe304a1e4c25b01fa2c7212dc0790226096c3d88d06832b1eb43be40fd8dba03f41e483fb083e003c293874b0c6254841938655032a4f045394527864e2e0432d8c14883f0fec1e486dd00f2044c2938b1f15ba3a742fe8a5c87f70f2407e86dd0ece1eb4985800f05660b44204841f23a2223c9188a5d15ba507c58843c980f209541fd80fd25f60acc316800f00f2044c07d87ad2b2e0d3412a8449081221c456d85e30dba0f24107854d15be1f44571420f81c2190c7c5820e8a9b18b42f1854d111e2244449922524062174b558b2310762c922a6c6572bea2cea107d2fb01c2190c28182fd05f21f0415b820f0a324d741c8839b0c4a598a1e4c0fd25f6003c31f40fd8dba17ec07e8719064e0f245b140fd81fa17ec20f82d108122bfc5b19383151d03f63c586410bc61b742fd8079069a044c12a80fb15b611243d684092ff22bfc19386310dee1cd40d381a10a9a03f45b287d116d5153603c811301f61eb412a85fb130626042c795c90a991e2e00787198bf62bfa36ec6dd001e1db499986dd0e32003a36ec6dd0eda17ec9998afe8dbb0acc31686dd0e96121ca908a5c8dbb106458f45fb8dba1d2c9a285fa8dbb17ec00786dd0f1658b41f988f08f1717ec007876386ce1c6603c834d056a30e4bd346dd8bf6003c320836700f20d34089825501f61eb456d86f70e321b7239ac5f100f2044c5df88468e3317c406e88470342163a37bc079069a190407086dd814a0bf22c7c181064e02f406b858f0bc6) (ReplayFast.packedGroup 6 0xa0c357830500f24984009923b05860c0c8be834b24b61e0c32196a3254e140c8da443d887a10e4225807905061abc930801324be37bc17c82c30626496c491443d8872546a007c9f9001e28ba141c0790efe4b84141925f1a5a19f42248447087a16143b69343124a0f922c2c079032a35f4c4e9078889301e4141925f0cfa11246be8d2d00f20654237c8f305920b8489f44498efe01e40ca876d23c64d0c492834d087e5772141d2e10efe0a0c03c9243032a1614224843f08de1db49998d99121911be2c280792486065423780530b4d11be2c280792486065423785a78b4e243647f82b288df01e42c282f924c219f4161801b0d5619ec21c890d03ae3cbc2378b890522248a486c0790b0a0be4930867d0586006c224858100f249843bf87b10b0a10e417c923b2486615c48686ab062e248a486c2f900f2498433e82c301661aac91d81952d464a9c28186818d0246ba224c58505f210e403c92430892243402992610d560c6c4af45858efe1ec4970828300f2490c223843d121a0e3cad28079032a3bf49218305060648ec1a598572d464a9c281858520e1243603c81950b4e0acc4d582eb2106624c7d7428380f20654c52960f0506243477e844705f10a0e03c828291ff23fc16f82e11ec23dcc2c88ef6887301e49218951194e10e4b07895a887301e4653838912ba258498c84392d1d258603c89512486329c4b0495d80f225449218ca712ba2586027895b8b4e01e40ca877f088611144ad495d80f225449218ca70b4e065493093190cfa110c222834d1afa256e15989ab05be23fe91382eb1de108b6921960f04591f2e03c81d503290ef603c81951b463c4c05681d71a260e1c076805103aa04f40ab895b11fe0b848558f831f6e3a0c85687cb03a20ef485348ff91fe42c24adc079032a07544ad82db1d560a8c8a8844522e9256e03c82e7032908a6374869680330064114437580320dd24acc0192935191600c86448a77006429d495780325e5a2c9c0190b251e8e00c87a289ab006426a485b8032216a4a9c0191431151600c8544929f006457a488d803222323bbc0190eed1f1e00c87c69297006499a494180322faa49ec019179d24ee00c8e28927300645af493580323442497c019283924a600c93b2923f006497a491d80323c7a48cc0192e31245e00c9674922b006464b491380325182488c019251d242e00c94f6921300648fd490780324f32482c019266d240600c93168edf00643b7477580321dd246ac01911a91a5e00c8696805b006401648ff80f20cdc0ca48fd80f24dfa0ebc34b03ad23e617590c921220a7474548f585ce23c475f82951d2923c61518297220123b647682e71cae0a8c7a848ed9c963c3c14e8f1691d316ec2e4820491c7238c87182cf227d238e17382d721411a061758f628b4b1a0417382eb1e350ede28c81590a210c7e0a88b8484ab1aa422b422d986259320ebc0790b4a0c7c1db88e323aa065478980ad24b60b0c6e6825511da113c3698d8f045a075c2fc89671ac24602471c5a5063e0edc03c88e32c2a2434141c283050a005433f841506c25a3a471c079032a21c643882db05ce45aa438d0e305c242ba2d2c079063e0edc1298026863f095403c8195089223a4485887124c219f4355831f0b4a238c47688f111e745ac16b911491e323c414c82e1232923c6170910c91db01e46b848e380f2238c17c45a5924601e40ca815305f2367c18d844d05324434389910e889b45ac1758f3e883b0b5c1709112863f23a403c8255121621c493084490cf60c7c92186af0b4a102420a841d05225a54943816b0bea14dc1598079032a23ac007862d163e113458848eb963a0fd460948e984aa112403c8195004e3c4c0568caf0cfa1a1405682750626248436890cf26424ed40fe88e1070d239687682e12165238e6bb8cae91c317442e193de90eb0d9c7dd88ad00aa21d42e1972b03610ad615a8194915b0d9c7dd908702f221d40d648a385f60c14789487590ea3eea43ecb93013a2b8a43ac1dd188d211ea288c670a8631d23e6d1db2c911d3600c85d50a8a08e490046f7aefa3f6c52046cd85e6490a301c74d123e0a7430146898d123c8417590ee8d130b9c3444695a0060b3c814468985ca3dd2340d0df05ca3d922c2c2eb1e0914a618a81628a07294c28185470a962942281ca53149e157c643445bb13a41c221ac27504ee10d222cd779032910d610c8dae804300844c5809d0052005c012801f2c2d0da604e894c85ef09d413885032b060652013c2f71b460652010c02108b209d4138827708b610f421a802706f20da4861445b80f2065413a82711b45008613a827707be116403c819500420ff449b4021804211666f6897b00f206541fa892e88af1844adf4417803209d4a9743fb8ce62d9a129c283009e0be2116c079032a0d2c01580e9045a17c452c8da2845b363cbf6834b005601e40ca80e90c8217c452c8f1303ae4da44f341d78032284c2f886410b0609d405695cb12ce03b439d87790e7e555c97a81d71c0608b4160869704a64c74ae493b90059094e2f885830342086c28785a0845b02b42f882c307f61a146dc8c4c83af006413a89092ece1c1416140e9801e2bfa073ce532dce1cb43c240e59d2e440c151909280572f8431e8e230bea095c63e92dd0cd24e4429b856b0dee))) (q (ReplayFast.packedGroup 6 0x3d1a476c8ed11ea23e253dc09d15fd244e33e89128a3b0d9c28e4a218aba28820b9c42302e528360078a7a86d70dac5064a8f827a62c2546c0432eed294e1398a52845309d411442f5ab060bd2364c6c900412a2eb4e8020950f09dc3948696950b18dc8eb492d80f224b2541c3b12e8d0bf678982fc950355cc4554a7f8c2236fa53ec05b14f30b2416b8dd494c70c6c123479382361e4c04e8a6294eb01d40164a73a396268a538cfbb210e06c40bc95e6936749bc4f385148f271e4c4d94a6f94de426c173912694df0b3c16b90c89487290c6b182e11af1290e16d82e71ba9121e2438f391f1204848a649d980c6105a096c9d914863b840968f769487049cbb248d991b240cc7bd81231ced287ec4586888dd31ba42338a43143e397252bc67314ad2956819903709e640c250eca5522cd1ba63748a1c94b3296417082e71d05296675582db1d15295617390ac8cef39bc73982931cd90d4e7b282e11e79003692c883506a60d5400686770561294e054806d0059294648883e69487290c65b8466949f323c6488628949b16ec6654a4b86760cf45184a43996e382a114c6b9045128fe2f18dd32be917f62fe840507ea0fb45814a39875228de60f8327162528c6520832713f928be35396fe94573c141728ff88133126c04c4a2983d2099a0f9c1e103e61202513c29f1d51288e6158a2d0aaa14fc6444a1f824e048472646e9824a1ba250ecee9025e37ca4ecd0331e0a047c7bd46f79432276437b4a198aa6155c52049d9943224ec63289d8943331bc632893a942f240468449f58aa6151c23a89f4927724ec63a854b148124ee2af8547147d211e423809d127527d62a9854718d526ee04e8b1e91fb027458847cd813a29b23c0c5e525311016580809d17c91006202809d08011ba665b8ee9023a3cf236cc6e9058519c6622809d165508b692886f28207040c11686710f010eee34e86d8845b040c321822d02060eec32182710f061dfc69e87f70f9a60d406c80df125d1e06070935324de30c2338c0e111fa4d4a1ddc3bb0212190c08186710f021db43b589ed11fb1dfc3e6c6230c861d0c28c98af0f811e0608193528ce326ec00989f50eda086421087810f9a0f8a1ddc64311fa040c13880e1056e1dfc9a98d3d0d5e188c6188671315e015c3e0892f0e86166400c89ad0775040e47e8102934b2d0c37f8b3c927724ec5a78543168124ee2ac85471679153638f95e50cbd040e321810330061eca081c54d02061eca0cac92f047d040e0ca82510ae2190c33485c304e214542888457050618944d28961072208fca058103127515363e098c30f65149e293854c83b302740ec8d5892271a142718912942b0c6c4a74a118c86626c41f84572d31282e1ca838928152826483878494072fbc6d74403ab960bea162c2c50805097e162825e93eb0b146c249f3858a329a4f6c2c51af908b6162822c84a70b1412949e7858a583a083c2c5020d06567f9819492af255c0ca49e5a092065224ec49d0329277e71281948b27164c0ca47a38f46065203cc0790329143e162850e83b70b140ed485b90b606524eec2c521f5275e162925e93ab0b14a2a4953858a254a3e3c7c703290ca6194819493a3452c0ca49cfa25606524e6d2850329272682c81949383315c0ca49bd987206524ddc2c51b6526de1628d2893630b146d849af858a5c3a4d4c2c5223d26961628cbc93470b14a9849a197d2065209dc2c50275267e1628cf2933b0b146ab4951858a25424cdc2c52b85264e1628dee93230b149fe498f858a47524c1c2c52c292606162950e92f70b148be4979858a55f24bad7b1032925cebc1819492df0b14b614917922e0652145c2c5051525a664d819492cf0b149944965858a34b24b1cc9f032925861628e1c92bb0b149624387858a0e1a4adc2c524752436162926891e747bc0ca427d84fa0652178c2f103290bce179819481c7038c0ca42ed85da0652177c2ef03290ae615c8194857b0af40ca42b7856e065206dc0db03290a161628284907f0b1493040ed858a03b2161c2c505850bf617e819484ff09fc0ca42f585ea065206bc0d70329037606e819485770aec0ca40e181c206521bac3750329169e4c38a1501ee1f6417093628b0b60740ca44498762208a21ed833005910e602d82c9059e358a215c967015a009a201c15103b50a0e31e878484bf33cc2b78d28837b0b7c1708f6a801f01e40ca84390506387435796150e8648ac6f7925f06ce003c0de8d9f080601e40ca82df05d640dc8a48eab1f9e10fc111915b04be2832201c439050601e4357925f037a37bc03c81951b3e100c726829d089a296c791440380f2065417082a51cad096e77f82e11e1106f6141800f00f21abc92f8def1c3a10e40ca84471dfa0bfc0de8f0104b639220dec1fd05d63ebcb65822314b9003e007843d00f20a0c3579261005e58541b3925f1bde1d0c9158e1d087206540de82d520523f1c75191210876088c898819704bf0f14bb787e4837b01e40ca8f3705ae3dd2007c07905061abc9308013001e18f49b48d84801f01e414196150e8648ac224876d2b7a38741e186af1bde10f417f9261005e0d9c92f8439060610540de825f039a003c72c8f53053a3c9a007c079032a10ac00780c10806161441f8eb50fce39aa2c2c11d1f2a0a747c34449887a) (q (ReplayFast.packedGroup 6 0x8f603c82c9008301e42c18cd71986335402083cb107602740a041d18c3a18342c1800d0f82088428c81970c42187c526823d05da016c1f382b119b6335c6618cd5149e0f2c0e889428563088430e860d0b0600343e08519047a065c15883471a4232d40e88df0868f01e4164c4fb162e027460c42b18c1a01e4526861d0b0600343e08519056213ec532809d15790ac665a8d91053a37c2155c6af0b06161c1b38746847b065c52686210c3e187430682ab047a0bac66181d1149d08f62c1800d0f822974551823d0192336a155c2eb19ad088611082ab00b635ec71782d705e50aae179804f04e20bfc0568899060619f44c98a748443188430f8dca832f0d5c57a412399ce0bac71e400d82460b240cb800d0972160cb2282b10d6209c42c385c900f208841558747073648245658ac90d7e22246558ac11b910b2609182b1001a015c2c194a904e218742c485c50b760b24269819700f249cc8d882f112ae016c04497112dde24ac1b388891a3622146ef42c98246160c00694a90ada15bc25d82b10c3e17249a982c9073648241a3807904ce35321a3c00d0b0652a4285856d0ade027c221826715350b262c1800d0d625dea158c5830b0e58c2155c5832952187430682f30a2d088617882aa832f626c0064123801a160ca54861f2685003657a800d07364c0204fc09f19c60b84668409f85be065a006d3010d5e00344eb800d0246027c668819785d6375204fc00d013e16ec2e284cd001e0d3c0b08cc505d63542019c2d705aa338a006caf500f24c041cb85c9013e4824091839106ce188430f803316125b3402d83e71b9234546e28ca31e6a0f2c556809d001a0daa019caf526020e5c2e4809f2412048c019819705da372468a8dcf1baa334479a84fb044629920cbc60d0c422bd403c9301072e172404f92090b76171426681230722187c02d83e7032e0d1c0b088a8832f372468a8dc519a23cd41e5822314bd051e1e582230281027e98086af1326048c57a9301072e0e441b38033093601e404f805b05da2c246e48d151b9e37146ea8cd1044600e427d88e7166221541d787e9032d027e57a9301024601241cb83910e620d9c0198271013e5b348d88d151b8a375467d83cb014e20e4c03409f8c3e188415483e700f20d9c24d82f90562335466b8cc319b6338c1e58041028202741108c3f028e027c0ad89fa813f160c03c809d18861624b218aad011200b404f8ca0828301e40a042b18c42187c15483e700f20d9c05182c91a4238646f88de3044600e436f83cb05622c8441683af0fcd0b26310861f05520f9c03c8367007a049c5808d271bf637a41e5814196420ebc0cb800d801a1f92093c69d09f625c4473412395ea4c041c8836704e2162419981230282016c16491b114f22c1452984c715ea016c1998a7900f20e5c1c8803314660f2c6f18de919fa37946ef84f3024e10c451e4a3395ea016c1998a7900f2187c310839107ce0e5c0198a33086237c46fa97411bf613cc51a4a33868628ca529c33314f2349413891b11bce221668083cb2a9e20e6416883911090b2657a930102460e5c581414182462bd400593010d5e2c2467185870b8a16ec0a084cb04521c4c6724141898e3382091caf500164c041cb86210c3e1874306812316120502091c61f0c422bd498083970016187430681230283335c1528a4e82472bd402d82c904fa01e498083970b9248242c4812314a605044448ac18536362a0a0ccab05323272091caf5260216ec2e284d1099a0e5c2e492090722016c164814102460b2403c8ac08247016c16480790c3e18841f38cef192a34fc09183cb13f5050613885890b8a172448b814114b601d2584c03312492c1604389169607002c66b829919c25a5c6644b0199c6088c6934af58b0e160cab3930095e70adc17c4ac18c3e1834454c2670cca1e0a1a3c49b028f33146a88d471a16028c11183468067187430685190066259456080330ade051c6398a7c828f0d3c2218e3680671874306851904e2187c2c485c90c1a013c4ab80330112051c90497e10f09051e30f85830b121834669960480670bc402d8079158215b42b784ed0936160c2c482672f32051c6a88d471a16325434e803308c6215c45483ba828f099c0a38d4c95831874306851094d30acc560809d14d12aa653d8a929537331416f834f1a7520ce54d8d2f1552016c16d88331a752a6e639989d1aa120ce05682ff03b632544198d2e95332a6416a8a9a9403154c2af8a0094db38d45364aef87165b9a571c1a931292b3e14786ca81d303a45f042e5a1a60b947ac4acd893e3d7a502ced705ae3a7a33aca050cea152c5a74115892a04542974a058cea281255bd023059e3fe2558cffb05ca3c1a223cc550125110e007844700f2107c5588ab7088e110c03c80ad058a2b3c47a8acc95b73fe4173907095b325ec3144a758b9217142c48a74959f3fd41739054959b3fb414e8e6c958f2b1c16b82e7213d2b1e89d82cf21bd2ac62238ab095733a0416b8e8a956f0bfc2238079001e409a559cf6505aa44ea558d02700f12aae5e996a900920bea554c2cf1a5d2a96029883e95432a7479982eb227d2a7616b82d51ed52a6e84d82e51e592a6679682cf1e2d2a5e53d8b0291f31b5431e88f895230acc5fc48f98dae17cc981834e84a7094c01341918322) (ReplayFast.packedGroup 6 0x182e6008bf326562da20ecc26303b22a5c1c090e880331dfc39095652df6182c00c878292a70274a1843e38d4e254c54383e29687071c62a820296830d3c0134b3f84c6075224ad0ef05b645d2222c4450f95105e13a852d1bba125420b4b3d8be2572c48f470183d6099a1dbc4e3076d19be380866e965f240462a4b2b9d7e3ae427d8e4e9647126ca0a45ad835a16b40da4b1f8d825b7a041c0450152020a531c1c514c52c568e091bf0e2645c2145c95b1322034428c80ad05152c3e130810304cd2c361d58bd696131a1c33f8b05920e4d0a581c56b0ace27fa580c11b0abe157449e972317f52bd67e782e71f6d25be285805112dd2b666e3825c89e718f42794ac98bea08120c8c94303212ace55982eb05ae3cc2560cfe304463d8a55ccebd093e462a556c09d16292a8e5c789c7013a28da54dd65712264712527ca4f21a129fe4ad8ad894f31cec39f869694c34a2c4ad4a5f85be395a529c2e105d63932494c2d7222523d61d180208f97003c22187ca84b7096c81b82df1e11096e175825a87bb0e3cb45420fa9524b943e0413b88860bf422187cb00f204ec2218027311604f421f820f0e52297c35382291aaa1b3a09dc445087e083c3948277088601e40138a131486294c1ee83db18b6207c4898a5f0d4e08a454386bf12520cbc09d88f514b1297e03c844310e1294e221802700f227b433e8685088601e4367887091eb23d4bd9829d21152396056943a877b2394b6e420f80f2083c1de48e585ce23921dec443004e0bf405680790856190c1c3988b074a0ef2527d10705264562520d1970e22463251ac1eb255914a617f8528942b0c7450a404d809a24bc2cd8a33aae61c82518ca3104222e0a518cd8715c1287614b8ec08cf319e4a624a1182ee5812507c1c5085127f6574855310f927ae1d483ad14c1275e5978b352b3e2cc24e2c03d0d3a13ec92949738f862c6a4b8c4430771251e22183c092870b7c1708f748c2b18547e98381217118561b8836f1f7914fe29f8614927743f414b90c48ceb19d404e893a927b2fdc2a58a1a92531c5c38a82db21d5239e3878526915313442bd489fadde0bea442ca7b17ad220601680b7244521de1cc83b890c70c6418e8c8c90ab24a40e4483b803a16240ba97088feb1fd4153483998624d4a3f4c277002e00a48544439a3ca4f542b1921b29790c6e749887730e50b261a0834314490afe1388275004d07ce0f9831a85030b24868417388462f440b98e0526a107e6598853d166507de55f853d157906de17e8107036e622a0b9c42317a224f4684842317a21ddc48c883908720afc2e187e92f761f1c2118bd10ee6365c2fb81ed03f207dc2ba83a5050205cc2d589b102cd10e613182671f3261b215fc42317a2342448c87731b2e194415f828102e616ac8f192e10036253c30693231b32098462a83892f110afe21187c72f7634245e88777123220e43b987090ca210e415f933305fa055c1c380ed103e014419b885513ea20ec63c4855813a27d45a9883b8f9e489a21cc43905ea00148c24839860a57748f1481f943a0b8416d90de8fd33b5413047c788462f443b98973056a0f9431287c68fcf02744fc47e592b25adc01647a187fa286a075c9eb148227f45188a0f2a6a286c3d0889310ba18c44a3818f145a19040c080eb24f627fa3d0c9fd113e29023c9c2c30691185631b80c3282e261c0c088630f410dae453836a8afb1e4c4f5808113fd144eb2380750d7a48b2279c78308cf1db44bd443795720b9c1678ea0886331ac07b8b9286db27143be436b93fa03145984357838a08fc18693f8858309d41608a16868f29fc8f1431b892e594a172d5a5060236ba16ace4f05aa3a6a164d107052e3b22159c3010606253a158c07f08cd09ae17282eb05ce3c6211ec263083d0886133841e809f013c50841b382b2622a0cbc1971a320e046b3419786e20dbc6864147a14e4d7c87941238636009a041c0630059016e109876511025aaa020c3af010500ce2c1803305660034020805b02a25fa462e405b80820bcc027827102460b5c02d82ff015a0c0c53a4123808235ec71740418066160c00687c10c3a183428c8c2b0082048c0a381970cca35320cbc5830c3a183428c8ce91855051e00686d4824700cc2c1861d0c1a00343e085191856171402085750b76171c2e486150afa144c29a947d001a160c3e08ce8808306cc66d8ce309e63372019c0330c3e1834b2c85890b0e0d84019c0411bd2160c00687c11c32187430682210a3200cc02d812316024d3c58a412385fe366c0cb8dfb05da25840918305060638ec68186b700c20a3440f923906da0c041e28e0e806737a40cb8dfb19c6160c00687c11c32187430685190c42187c2e282a900660f2c1f38079107610b471f8e0f1aa210dc18681b30a5e3884624854318a5010630682210c3e051c0e880408283498c200404185fe016c019861f0c420f9c30e860d0b0600343e08519032e08f40a0804119b5050603c8583001a1f0413582ab1a42378c6f8803902810aae36f869d007a13ec11680d284d7160c00687c1013a088c6908d19079620ea11ec2ab2601051e135814683a35bbc3c241478c3a18342c1800d0f82088428c81970c42187c0e893010d5e31444c9944f06ce016c1f3823d19b634846f18df10072051a0a0c3cb0281)))) (q (q (ReplayFast.packedGroup 6 0xe4e17d80e3008e179404a895700f203841b7826307320e4cc0c84de8cd7205c2d6c8410801137e17d809500f203841b78263004e13b436a87890ece1e8cb398ca4812b0bec1b78047012a16b429b80791292008400f818101c6036c36881a9101a1cc426f866a901b01e40d746d181c601e42f281af8efe50f49a1409586de01e44a4801f05f6038402380e301b61b442f281af25760252368c021003e06040d481ef0d921cc445a866b8f8625122d6c36f04e61a2c341801f00f20bec070826301b6009c2d681192f5e1b44b1045ad929216b42ac86750abe47c44ff45ad80420d9c139907120463fe47bd8e77101a403a1b7c04705f6038c321864d06de60b42f285f50b5a142c94b8cb32ec20e641c981dd03d236bc3108a810cd609cc390963e8cd7036c39091888b5b0dbcc1698810b5a19944f18a028b5b0bec071804706de60b42f2802725ca16b4b028399072636bc335895704e65c0cb1f82fb01c6038404b466b8c4260b43a092e50bea19340e396ff040a2f4c65245ad85f6190c02392e501c60dbcc1685e50bea1db432680270b064bec1748021123e5bfc2d68bd303de32922d6c2fb01c6011c1b7982d0bca1db432192fb0042247c56492fb090301e41dc436f808e0bec071864309020dbc28585ad0bca35bc0d745ad85f6190c023848106de142c97280e301c219ac04b81ef003e20742d685818b020e7a40ec48110be01e42768e530f4119ae24086430cd617d417d804706de141c06d95270c9a038c40e883307321de469181b490670bec023864d01b6549c240864306de141c2fa866b103a142c42f807901c613b42d6838b0f412076321820511d2071c31489570ef21b22240c2fb00f2038412e81eb090209dc729858196122f12240c04705f6036ca9380e100f20974240960503d207ac4e7839f0e7a160436a860b85f6038c06d80270bae58fc3bc827306163914be186968b0317d442f864d0c8615b48f293e30ef2142431485c5249e2b2c2148b8f034112062fa81e903d6077403c864d01b60384321858325f6221401080e7210e255c54d8a79051e0ffeab9963e86df204cbb097988343384470487111c1d011e17d80e1004e011c42f81a10ac64f542d3817502ee01e4bd78cb306de448c08b931086df1b5400e858102f209740cf83ff14f6286c3058b01318d0b4e2028a9714f6286c4a98b6729062ff20d0c1a102ee00a42c480470c9a244c42f81791b5e007417d80e100f2190c276858105a609341df888909023a6c7578e8506de3afa240c0470342190c03c82fb01c205dc0bc8daf10be00a42c4864d12260b4c126801d0b02120444483bf02ea13b42be85f3150220ec908893b103a23c4864481d8e22336486580b52251120603c86650ada15f4240480d806a56a23dcc0011d8219663888ebe890301e41df88891d890b4e326817502ee162400e825d2cc210a42fa883b06621c3c1068af08343068417d80470b1219340bb8c5b0a16038403c92e502ea00a432182dd0daa0b4c3bc866b0afa39fa169c64d0efe1acc3308907090258820d0c2fb01c2011c9728079003a038c32184ed10265d8404a81b106ce15f47388e7b1cda02d61698ed0808f05dc2c482fb01c6038401380790cb219443b393431c82316c0d08263008e05d400e807910ee02d414887512ce502d6b1f86d5240e222405a404780f2098c32881750b12007443b8047107628cc65241a1804e01e40d08a290e01068603c81a083db2a5c53d832717f506863288029198e099c0f6883b033e068433a85f923f1196617d80e100f213b432c47a188522e3c8108ff720c20dbc81f4659804e05d40bc801d0f661e2432c87008f131ecc131902920064214825836f9da20dbc169470183920c34ad946598b021c0413381ed0032175a2f2d8d3035d169e2b184e125be5d8c1888d5a89170ec451b41f18be26212023c04703e2024a209c49b1965062e4b282f083071a9c5434135813a2cea075c92503a9030642f80eb0ee61944060988b0c8603f41318833135e26a44d181db298a342459f8305204d03f6c4589dd133e2f7c4fb8f990eee5082060c85f01d6027407e8a25064e2f7cc28843501820c7452586f7101a0c0c79e857907fa1ddc5fd40fd90be027413180fd06d626741a78efe81fb217c13180fd0eee217c04e813501820ff45fd8b670abe0cf4318985f01e203dc7ea8bf6826b02743d040fd84e209d407e40eb81d604d4113825d16ad04d6075809d0f5656d45ba40eb84ce03acc13813503162ba209ac0eb018202740c18ac30abe602c04e80eb03062b0c2af8181082629a419285d9013a060c5618631123603ac32c8891113621943f08777157a04d42d3972701e2122c55f4413813a2b0c31880c10c820cf42af985f07fa03dc5498abf0e865734bdd4183813a1dcc0c185eb0826063c0c68c7926662fea209c18308261ffc96a92f1270d104e0c18949041603ac04e83fd26622fec3bb8c6e830706ec10580eb018218c42f28183044a207446887ff024a548a0c1c0eb018202741e18789031a104c4be897f0305104e3b9818f013a4ccc5f6418b8c6202745698a768307179404e8c6d1b3a4e0c0c1818b01e603d43dc8843082503ae4fc809d01d5281e1268c7d013a281c1d892cb13f610343b283eb2dc629ec2ee92fb14592d267d28f792059) (q (ReplayFast.packedGroup 6 0x6bca5581cb0a62124c29b83590e4224d40ec8fe8803303cc3bf87310c861e0c3b586230c32187c69e96090812007c17d80e1004e01e427681390a6e142c18683070af606bc0e5823b04ce17dc1ac801906ba01a45c5874915ee0f562f1882b2cb50d762fb9209253e24d41dc435980f22a2c4a483a7064e12244a641cb847e60ec0e593eb1e2906be1318193a0523ed480184812109061e8528fc7226e4504134869d0db60f6209cc0f3003e0bec070807909da19d407ad13d21c246dc2408fe481e703d421380f501ee04e4126818701ea009c17d80e1003e011c07980f702720934331823b0c362a2c1ce83a50ef20c3c18395872dda5f0c00e893527d60ffa09cc01f01e6009c17d80e1008e03d407b80bd0c861c04ac38409066601e41d3830d030e60ec6fb976125c201dc29b87310272281c3ef84328273289409c87db10fe1d620c3c079077d03de03c87b281eb01e402380f305f6036c01380f501ee1d9c3ce866f26860c3432194ab13a6124c10f8029126903de3d98563061a0c3cba540f580f2011c01382fb01c203d4214807914620c3c19980e1017a1eac37b8187144a10249f380f71835061e03c8b7481eb009c03c840906660bec05e809d01ea28ec56f844907622abc30087ab15d103d604e8409066601e49e789fb164e152c07b8e132e5103ce023801f004e0bec03c80f301ea061c6c940f581c202f403c80f5030f217c21440f588120ccc03c87eb0f661d9c9a18731030e2a5c53d809516ce2fec37b8c650bc626543188bf30b6e5fda079c409008e007c17d80e1017a01e432180f303261ecc0d780f5004e007c07980470e020d74ac441af8772265a0c9c0790f561d9c0f69343030f5fbcac440f38ca6011c00f82fb01c2009c03c830d046e03cc3d587670f3a07b49a197ef275e065c33a8c5b0c2903ce17d8409008e007c07080bd00f2190c3d9824d01ea0f0407940f5952e29ec50d8405155208445fe944111b623743fe98730f861ad470d8bf281e71ecc1268a712fde0dea023c02705f6011c07980f5305a1d0c3b6988101c6038403c8d9707be164c1f286210c4a086456c804d0a8252ec4f140f581e60bec070807909be011cc1680f5071a620400f8079030e61444cb87b2830f60b4023874305f6038c07a835904ee255c2a094bb0c861db448f838d01e6186c1b398810786009c03c8d93009a198c288830f0c3a0c1c5198401107a49640c3919721ca0a548874187ae0e2144388913881eb03ccc1680470e86007c30d988105f6038401380790c860e746d786210c4a086456c8d93009a17d40f281f50a220c3ca5e830715021c8433640f3808e6204c168079035e0e3407984590f6503ce023982d035e0e346d7821907be1d0c1b398810786007c17d80e3004e01e442f92e529760c3c4f185370cc203d41df802725ca1b542d38fad08120e9c1b383c306660bec07080bd061a0c1c7be908901e503d68358fff0cd62a32079d2e501e6027421987e7134a212c03f89f081e74b9403c8a2510f61b8420080f701ea03cc3e18193030e20f44df87b4835f60b402387430786007c17d80e309da2a2c1ce835912ae0f540d7839d06ce129421a8fef1ffe3fdc0a091c8886b0d9c03c866b151a0a5444481fd0a82019ca5d900c835f01e4c408047003e60b43a18a8b07aa1db41f282fb073a0d644ab861b01c6038421a81ae894b3ea482a8ff5203e12066128268886b188403c885f25ca2c7ca5d89e30cc22d0c62a848087ab007c023836707860f546858d2f1aa219ac13443d5b102190c17d801f008e186c1ce8a8b07aa1db403c8c5b086a19a40d744818afa222473a4435808e186c321801f073a0f54397982d0e822a2c4a58027086a0c1c18785be886b011cc4080790daa4b940d7c7770f65011e3b6801f004e0ccc17d80e1017a01e432180470b12086c1f2932f081210d43808481035d10d6c40802712e210d4321801f05f6011c10d876d0b12038403c96570c521424c4a8c5b004e0f94204802101c60074528982d0e524cbc19980bd0b0a02543a3830f0d4e0eac25244358eda011c10d83e50812008417d80e3003a2944c1686430b124cbc00f80e1004e01e4914843509bf161412e44a59482465221ac333017a1c040d7cc81012b2a5c53d8a1b16ce2fdc49e820b273d01363328d92808f60b400f80792c920ee41bd8884803f025400f982d0432280a00fc01f00f2025417d8047035e01340f642e992023232026c01f00420bec06d80e3008e06d495580950ca65fc403c80e1004e0ee432180e7210e013439d81af086a28a42f882e90c1510d6663887906ad06be07197f1255601e43218885049a5d842838dc70902292200fc095008e0bec0138079035e007c21a839925c212941df443581c610d42f2982d0b0110d64ab824d203a4b9403386d519490e4ea0087c2803f06bc04a804705f6038c0708027003e0e4c36485e5049a40749728096872710d403c83a707324b841b783932f32129612683568727190c97d88f70bda11a448d84a513690dbe42f8333013a1cd449b41af830201e440687310e862bdc45a8972812b01e41b781af05f6011c04a895700f203841b7826301c617940e38393036a5fc42f882e90e76137c3288767186e21dcbe18b2f0409137e03c82fb01c20dbc1c9864309da1e243d9988101cd) (ReplayFast.packedGroup 6 0x294c75541938a0603ee07d82eb06a503ee8b382df1ec903d617582df22b5011e007807901f604ec2218445012a276c023802705fa02b43e580f51b1e064c12789d5073a2bfa0c9c5b11621011e07d8443004e01e417e89ed0dd602b44ad813b1426290c3e5844501ea011c1cf839d0ef62754666862881f701e407d82bf03221fdc4f6867d0d0a03cc4928187892a05fe17088a081f7003c07d4139a3460bac7ad40fb80f21e2c34480ad12f60d2c9a9988a81eb01e41f883fd162103ce4839352812b10fc3e5402b80560062041c09d1c66479c5754029986e0ba200cc02705f600a40aa8b41003101360269135059e4362026c2e705ae427200fc04d010600ac00c801f25ba0ff44f58a6f009a4b7401583c0803f007c3c58018809b00640268026803f00ac00f87b2810700ac442404d80560d3a023c3f517a900ae07d80188053409c00c401f803e0b4401480190f5a10ec34a4029803e1eb46d58018803f009c1dc801914de217c00f8a3903d9007e00f8029005629ec1fd402b80320eac537402980520064c2885fc8053217c1318149003205540b08d3110be098401483b907562a62014c02b14f615642a3949917e5007e1a7801980f20bec013801f008e0064079804d0f561d9c9a180291b26020c03c81ed2fde0ee41bd408380f201a44a48327126101a63b393430e7a1d043d183f880530bec00f8047003203cc02687ab0ece4d0c034874100f203d42c480290106194406d8095073a33d44898901246e24d207ac0792b0e02561c68bcd13d22c42041d5b32b0e0e345e68671064e2c42034c01f00f213b41dc8c81094a29ec586404d8032011c00f82fb01c6038405e802700f201a407b804d09aa020c1dc8069003e0e8c03c802705f602f40708047009a038c00c80f709aa020c9a1876901e61ecc972809505ba0d9204ac3a306ca0efc0e185f503fd020e19983a51f762a5c53d840516ce2ff49e0841117f6169c04a404d803e01a407b802726861da430c861f25c203cc00c804705f6036c07080790c86020c131804d08ae04e40bf8fbb14f6101407a8b6717fa538cbd7841112ae1b5416e8af882ff190c03c82fb01c2036c00f8047003203cc03492e12686187c30c8769004e020c0268457077204e6131825d0bea0e941d181e503ea0d945c7801d2e1204e41988b1f234e0834361848d245a0a0209ccb8f004e0464bd786d5050103de13b88f481074b8407b88bd0482199404187e90041020e12080e301b6038403c894f06222bb41df83a514e226b453d8a1b155201ec3dc406ba5f60ee2034c19300f20efc03c80f30f66006400f82fb00d237dcbea824d25ca587a034c193074e01e407987b3008e009c034836f131501a609c804700f22e3c07987b30bea1cf43a0861b05f603843bc801901c6036c321891f00d61884312821f003a5c240418acb2f4a175436189350e0a0b2c034828081075f0c19886971c2e5982035c64305f6038c0798779123e064c09c838d0e7a186c0138019008e007c06d817f00d60c2c72297c3126901ae03c82fb01c2009c3d980e3123e05fc4ab94e3171e036c276818700d60c4404181f50f41020e53a820d00e901ae2fa8331010601ac0ff86650341061e27695ff030d064e03c80f302721ecc3a0861b05f603843bc8019008e007c06d8a8b073a064c2e085d30b8e4a840d780b1040633d472089131b522a1c3608330835f011c00f8139073a064c39e82fb01c206ba0e5c3b12d3506be95083652bfe00749f5963e8327007c09c839d151601e407987b30e7a1d0430d82fb01c2009c00c804701c6036c0c9892f09aa265c331866506ca5bb44448447042a476c4898311150e1ee4540857c8327007c09c839d00f203cc3d9861b05f6011c0c98a8b0e7a1d043bc80e301c201e4321866304ba247c10183652dda05f416e85d51226123c5434193803e01e407987b305f6038401384ed25ca129436a8ca5155607f4444413982720064023801f00f20ee4bf7837b080a29ec58682e2830f434489691a109023f7a09cc079008e007c4e383b92fde02741bd8bd681eb10141698a7b0b6e5c845b340f38efe34f400c801f05f6038403c84ed01e610e409c81af022e2f9a079d6090032011c00f82fb01c201e4276818701e642947e39141007e1a7c134881910ae19d407a850b0af658a489b40f380f203cc1e389fb035e01e4338832716422cb42168824830f13b400f801901e6190c3c186190c3e1dfc69e9609008e0bec07180db01c2009c03c8deb23ca52f40ec81930396091ca358311030e15f47358edf09023a3a0e5c079125e271c345809d24221c640e58186832701e412e900303260e047da41d980f25824276801f003203cc3218047059a2e3a079cfe121aa44c424091a28033011c00f802705f601e432184ed01e658243c1877f0c3e186400c8deb23ca52f418781d90bea283c51781871fd2072c1ac8481237d0766079801905f61dfc8f2801f1bd652f407084ed004e0c3c0c381cb06b207647f482311f8a0a5cc114359a1b643bc1dd88a524b2485c1868f8483b30e0424091ad151a204492c9217061a3e720e5d0f1238612047f54187830e450a0c9d06d205242145469241077504e61338192803303ccb0482fb004e007c023801900f2190c3c1876b0c461dfc69e840901c213b4186830f060e))) (q (ReplayFast.packedGroup 6 0xd3c179843f060e0c8c1b18f4906ce0d447b7837d070a3d3c77a96f10cfe58aa1a8c3672fa624aa191cf6b1e663d5c1e3835106460f7c202837306e23dbcb778ef486470f2c1b381410dc659c47b683231dd50d8e1a782f3087e3ccc1838f57078e100441e92590dc60c2c7b642ad82de0d3c179843f1e660ab449e83cb06c63d22156c34f05e610fc7998f6b0dbe1efc1568f488f7f0bcc1b1c389053a3d3a0b7c34f05e649bc7af803708a60a2433f843f1e6609b47b586df0d2a24fc1e183c707963d5c7a4830d060e0d8c7758f2502de029c3df493fa4de3d7c01b96bf1ede0a2434c8f332fa220b44178853108210041c283731dea3d2403f84650b165a2a49bc82f108220b4429834f05e610fc799804900c65b3c04b849b126e24f4628926f1ede3d7c71884011dea0df40f78f4e927b20bc4208367080124de1e3893692771b7c428888b078e3bac49bc30d1ead24c615a889e924f1d843c2487ba62a5062415c48d06a51f9e1a9887b216e50321b6c36d0ead1a563f386948d9317cc1a9468f90561b242af868e923719ac04e8ae491ef299404e85be91eb463414a910891e32d4404e867091df009c0a882fa91d337dc93581a5005922d6a768a8908be16fc0c7857c8fd70934bb0400f801e1faa035c00f00d5072e00781ca914f003c55148a5801e2cfa450c00f161d225e007895283db003c0f6448b801e122a444c00f13f9221600789d690fb003c442487b801e2c0a43cc00f146121de00789ea8593003c164486f801e24f20fcc00f03f107de00781f686d7003c1b54431801e10c2110c00f044108f6007823c909b003c54b484b801e2222423c00f1451210e0078a568bfb003c2fe483b801e21f2419c00f15d120ae0078a18904b003c4fa4405801e101240ec00f10dd1df6007877c901b003cb2b46dd801e1b723e7c00f0f9d0cd60078334900f003c57b47f3801e2aba370c00f0dc116e600785b8864b003c19247ef801e428a3f4c00f171d1f7e007893e8fb7003c4d347cb801e271a205c00f08151ee600788ee8f5f003c3d747b5801e229a3d9c00f1da90676007819c8f63003cc4847ad801e5f123d3c00f26ed1e8600796188f2b003cb3e4265801e09923c5c00f2cdd0ee600783b884c7003c1314789801e25521a7c00f069d0986007826084bb003c12e4735801e3082396c00f13191c9e00789888e33003c4c54705801e31c237dc00f18d51bde0078bf48dd7003c5c946d1801e3062364c00f18dd1ad600789b88d2b003c512468f801e28f233ac00f166519ce0078bf68ce3003c63b466d801e2afa335c00f172918b60078c1a8c37003c63a460b801e31ea2e3c00f18f116fe0078abc8b63003c54f45a7801e2b122c9c00f17c916060078b368afb003c5984559801e2ce22aac00f17f515260078bd68a83003c5494531801e1eca281c00f139513c60078ae089bf003c5ba44db801e2e5a252c00f1735125e0078b66892b003c53b4429801e10a2244c00f17f912060078c1e88c3003cb78801505125f841c4966309b5113e2df88aa8897009c0568466801b160c00687c0888f111c80083851f41111e1c183811f6505ee0ff817b2b11111604883528783003c1e044438e4e1cb41d0443f801e0d3c176443b853a0a9487a4439801e2c9c04e8c408427084c44b44358c1e188c3c14425a5ca0d4a20cd58f08c2201c24f92031efd10563328edc88232d7481743ff930e61121f8c3f107f74a34af543f1a07641dc0ac8f0c868b1384a65835282e7003c33940fd801e2f9c5ec40c1801e217c51b800f10be2bdc21380c10ece0d4c07e81730c5a179c2ac809d14ba51d44fc834509e21bd43d487490762185a0b9c09d163503f63f985e081831d9c06083eb266629ea060c85f0182027458e83f101fa213400783f101fa4f8406086550b0a3b542e9817307f30fdc53d40fd8caa0fc41a98559001e10949e998510b0a0d74181857b01fa03ea1f8c8fd0183003c0608a2518121fbc1ecc00f146d03061dd800f30a2046c06083bf801e2c4a1ddc00f1811030606082b4871b09f417e436f933607521aec11706b90db6398828286bb1e9c3ca870d0d1d0d4e556835286b31eacb044353801e305a1a5c0a5003d099e007826685d31eaca8b4045808a012417e42e3801e0efa16ec00f0a962cca169c2fd13da009a168c497159d0b360078cea85970c5c0134281856e4802127c00f06da15542a4424789261062120c00f16620c9c3be41d78386067c1014135801e5cec2a98559026906be0078846827708dca5140e9a65626ea04ac2f90322003c17e989b0d5e0a1417b86430a321ecc3bb895a8033003c13882750031011e7b982e11e89003e007804680f30c5c293404780f202541a5804680f34c4c04a4047835e011c03c876d1b2e02540eb82fd26665e64074844b30560e343bf40e9888a04ec1ce4079808e1054168804701d2091c120809503ae01e4222813b26464a2c843837b05fa06c42ce93bb12b909063e5844e81d32f8404a81d72ff21becb0d8afe812b09043e587b1008e003c09d80952b4a578c1ef80b7088a110c03c82fd020e622c4ea8927073a0dec0744247830e01e2120c047001e01e43b6824082ff05fcb6b4241a6a6287a118d89b12a227cc47f42158a4e532c36a41d992863d1a0d7c415008d064e2bc81928343) (q (ReplayFast.packedGroup 6 0x3140a58f8d0342017408d94a922c618ac42683951b3e01045a98b351bae00c2020c11b008e0bac16f863d0c861634120845f006228fc2c040318e460dcc01883ed00821f2441a8354848315343be40c5817a0b7c0d082eb29521a543da836b168e031408e83f707da23fc5838b25206e3e340ce8d98836702f43da8b4711fe211c12d417f808e0bac8d7863d008e0bac8db80bd0b4a03ec55982750d560c0437140478c86011c0bf988b067206cc0ec81550b8d083e0aa845a8367190cc45864102ae06cc1a681b32986249407982db06a20ff4442417f8c86011cc45817f03b2055c075834c83b3207c492841c82ff190c320988b02a205640aa817f099e35ec56d417fb1160564a548051041e2b1a023c047069e011c19983390c7a1904321862b0c1e05fc59a857d0b0254643788891112a2194459850109fe1c6c26c83530dea533433a417f808e0ccc229863d0c82190c3e786f11856011c19986410c8618ac2ec83f10bca1dec0c0817f135652a420f4047867218f4320864303b20bf43bd94a9008e0cec19b8f410f9e1bc4120883b0afa30ac2c8980a8bcb0c9ca8c8c6d11a2224441d860510ca492219dcf3b05c23d8219cc6430676622c31e85e50d2a0ce41be8f4105f218ac309860f03261f3cc2f8eff01e2098c53196a28bcb0cec1a743fb8af20c0c18296a28677190c1fd833b02aa05642e3cadb124a116a19dc3fb013a179419d8643124a171c350c9291b19179607985e4883b10746c645c782ae0d321fdc63d0c860cec1fd87cf08a73c247a081611ec90fee04e83fb0c863c243788b1687f7114c2ec864307f62c5a229c63d0c8205fc0c084530c822c6a229c09d0b8e0c9cc058ae687f71bc419d854c82ff1904321817f185618f431583fb16a62cd432e889511665b821fdc6410f8505fe31e817f07f605847b38ef30b2216943508f5c87f7190432182fd295223fa0bfc6430ef60fec199817f08a6250a397d4f1272d1b668f483528acf159c1a9467d84ae1a522f2c3f71099143e4ab8e5a89e70ae401343d78bee0d4a1b7c5ed06dd0ef62ab854b16890dbe326863910090b4e01380f3057106660cc8afb144e3a22136c6bd0d7214ca12fcadd013a137a10fd07120e61c4c819421b82e62222079c2fd004e03cc52c80ad0faa076a03cc02700f2221a083c219114903ce01382fd015a119c99980f3020e0d4c10d82db093e21c440f821f0e821cf411482c10cfa13cc33281d4843f009c17e80ad08ce4ccc1de9343070e0b4a10dc26d297a4d0a083c0f3004e0bf4056846700ee290c15f8265043e0144076864308d6142428783d7288e086c3bb82bf004e0bf4056929b08ce03b49a1873d020e190c33e86d72722564c09e85e504520e7419786bf1119087e079802705fa02b403b821f070e1cbc12f84cf06de1d0411482c10cfa17cc9f1436f80ee03cc10f802705fa02b41c382db08ce4ccc1de82d392e6164419b8af484bf0dbc17e421f804e0bf40568467148609949a187410e7a06dc283856d0ade371c45241b7804e0bf4056846726864d4c32182db14860afc4f184cf1226252c35c8a170fce17cc29840f380ee009c17e80ad0db20b4c5218265104a20bc33e863d14fe03cc10f825f24b6149a079c67d05a620bc013895b05fa03cc0db988a8cfb14c40c341b7804e0bf4056863d09e606dc36b40f385a620bc342867d004e256c15f864301e614c40db92e4905f3c0c43841b78cca09440db482590be0b4c17e8027015a119c92d82fd004e256c05686d9110e0c5418987a90b82173c29a81d50a4e055c4b788a88fcf207c52c849f27c60d4a3eac14f03a90b6e85582e121560b6c86c47bf82b63bf23dec7bb05ce1c4487247bb9dae127c8d447818bc617745a945938b2615542a08781092d0eee47e83ba8f73199429842c78daa1edc2b985f3058d1b8e369853124b600a2205c40b10751ade28488fa8d431dfc02b86b12b62101230dc161083d134626883528b5b20943be853d0a53186c04e8b4e88a724943fb426d80a2495c136443f8f8614f45a6443d8c86119c3c24405a99e14c21bec26704b50d8e1cb86a086a31ee45484323921614d2096c169025a1a52156c2a51db909f618c82f482c7058c13e428d8a520c5413ecdf90d2909b6013820f815a03b20c4c2e12d9505be0e4843c828b046c24d9715091a05243f3406187061f5202fc813041d00de01b834f3136017c0ac815102aa133c1a98061028a127c8334145806e0d3c02f815902aa41ba030c037069e017c0a881551cf1017e0308f33006e0d3c7b583051eda1c4402f4061953a00de1a4803680bf3d8c0b08f06806f0bb41798f3300be3bac0538f6b055a49bc7af869d08a61b7c136869506463c9413e8061111620b442981451caa05bc01b80530f763bd40c4807f08c9051617983231e4a09f41568c511ede0df41c28f4f0f623bd202fc2ad24de0bcc7b582ed1e6605141918f251276017c49b8e5480bf0bcc156926f028a0c447b682ed1e663dac1918f2512761adc41687bd00be0a320a2c14d028a3d8c2678e55159a0d4a156c2f3055a3c941a48322855b0d9c1a4827d85e60d4413e82ad1caa0bb47998f6b127620b449e89370f7a0f1c7758f5700c20c3c7b686b705190d461798f6b05da3ccc49d882f0b5a0bb41798f3307860f2c2208f488647) (ReplayFast.packedGroup 6 0x2fc414598af020615c43e092fb04c1016600782fd313644bc04a404f809a003c0ab805900f2013c013407980b201e40268157009d01e6026814f02ae003c03c804d001e016406c843d02ae030428486d501e6613c2fc40c180b2036421e86a7009a053c00780f30bfa29640ab881f14260b6c24f83530da606da02cc04d029e055c007803103b203040568467124a03b41c3878501e6296402882db093e0d4c02c804d02ae053c2fc84ce8183003c013896508dd0136007834d009a030400780ea8183013400780d9027e03cc0a880df0ade03040ae843d072e25840fe813903122d2206fc151001e05ac15f804d01be16ac007813f01e601340a8816b01be03640ae8467087a0e5c42a83191b2e36940b987db07ea13c20aec00f06990546007813f01e601340a9804e827f013400780df01b2054409f843c82a3003c129413f92f2075209cc843013a1fba026c25b001f0d3c026800f0272083c5594139809a05640b08efc8183030408140c5846a08dc46a40b98f2a0274acb404d809a02e4639892502b2013a05cc34f009a0c04007989b01720314340827500621aac41f801308ce1b8c3c140c5801e1a044b382c681730134019830306020c140b080b911f2031401b40b9806202e43c18139280e1db445340b98a6200c43b387a90f0a24342e085d30b9e1abc530824523e620fc16080b72b6d01361808275001e00c402685a5069e058470388f90d121b8c29886a7299d013601880ad08ce1e0c3c2834f015a0b1418082ff04ea003c0aa815923f223e435386e2801f003c1a9804d0aba1a52026c13f001e0d4c05c804d24ae1b540ae81510f7d01361a982fb11de10dc24f88e328f601320aeca050f76127c16b913281730c140ae813f001e495c1a98537006202e423387850daa1abc4c996cd06020c0c14289f302ca0e4453094331386095c4258ab882bb04fc0078353006205740a880ad060a119c3c291c70daa1ef205cc3530a86153c29b8013004602e420b84750df5057600786d51c0d04fe00785370bf6057c0d0843d060a057470383530a6e05540a8813f01be5d2c3de81af0d5a1ada0aec5370bf6068421e800f006205743578515076e278c4c0889907220b920d0c15f0a6e00ac0278aa082bf003c36a415d8f821d0c4c8400f801e0d3c0ae802b02be0c1417f86d3034206ca0aed89b063e14dc4d98265313600ccbd784cf175623841638b87120605742dc8d090f66246c3f9853111424fda0afc34f001e006429b803100560c1417f815f0bf6478421e81510e4206ce32d8d3882bf003c015830306020bfc1a797af003214dc018867b0d0a123c0d981bd11ca1e4c0af815102b61b5c37195c682bf006429b84cd11c217cc2fb87b30dc6057c13080df2b8d06f61a78031001e0064bd7802b05fe0c04181867b091e14dc0d9846d08d259140af86d702aa4e4417188ec82bf1b8c0ae815f0c061db46cb89392ca60b8a0d9c2ff060a113c0d0c15102b62ac20bfc305050d057e1fc815f07fa19cc2a3855482bf19d42a3858082bb23ac2a3843907ea0fb433a414985ba0ff44374145808e357a09acc8d0a61011e181830523d5003e007834e8083152c2ab83bd013a1bea007c00f00621b5c0aa815b008e0104c4d82c68083003c01886d72ba205540ad85370f56052402098030be604d40a293e30505051617d876d0602051413541358a6e003c01886d702aa05240ad804105f657443d5980327220ccc22e830105fe09ac47683a7128e04d43b68145881614f43d6891a826b0a0c99987310eb2231490181352e8610fa09acc2f11ee20ec61588d71d2607e2023c537099e626c70340418be605149f7830504da1edc17d400f8a6e00c42d680410292508c8f586230c4a139c1828435001e14c41f287070bfa23ac2a987df126a1e12020c5ad0a6e0104a1191eb0c4a0c3c121821a808304342d640318c1e190c31e8031008e16b4a82804081eb06f4226405d80ba127c064c1a114a6297a02ec33b05be0bac8b140478c82190c02394a9006214dc31e8695311601741a9834f03220df43bd85f70192259c35584cd091a288c55288fe81931a5402e8353311614dca54834f06fa17dc265848d049e288c11883b11b3d01762ad85510ef9011e018863d0c86011c029c6950d1e155c04e8a010ef9011e02980310c7a190c307804705fa0afc01389b7136204f40a780ad005a296402882db093e0d4ca1185ac80a70754018863d0c86184c3078047311608f41ab8220808f14dc2d680412996508c09f88a280830d4c09a854f0ef900c631e86430c1e011c05e817f00620bf417d861b07f500c60bf8031008205841a74041808e0bac020877b21090106023817f0062010417582df0c7a190432180f50d56263c41f80530e3e22dc959805d039e5b2c53488f72a320324535405d8c82190ca54838900b903d602380c585d641e202ed08320d23ebc56890448083057c1a740318c82190ca54804702fe02f431e819100621dec0d9815d017a096a018c047017a06443bd86410c8652a4020803104b5010616f82eb22e6458c05e82f911fe3f3c11183851f02213459a914907da0e245948d9f07a610b407a40318c86190431e804705d60b7c01880c90efa30ac2ec854c8063011c05e863d03221dec16f82eb22e619041ee914906e605fc30886130c86))))) (q (q (q (ReplayFast.packedGroup 6 0x32638b871122a503163aa90fd05364552018c03108761d5205bd257013e27bc04a8aa72512296c5c394cb0b5a45a48c982992215027e04a8013013e46641569170813f312ca5480570d6256c492b80950026027a057c6e9014b059c34a409f84e217bc3c28767120e22ac29885730cca0b2481a4095801e0bb417980532952495c2f780570d6256c400682710026312c144877f0f0a09943118767120e123c04a89ef0d7614c402f874d0692097204ac8ab0a621994048c84b20a5014ea5480570d62014a03cc6510ea21752011c78b1a45004e025801300461ac4a548053ab624bec0524023802625b40258023241a1ab4a0a95b124ee024425d84bf00f21de490d8053236901e697d8021011201e404a87a10137160c2e68b3d0386220417d4095801e024424e92fb0042160c044880d04c6201402682fb028a18a203cd2fb0122003cbb0836f10fa07d417d837b008f0ad4bf74023a602004c011807900964bec93b867f0cf611ec13287d1008e217c3a9407983ce077c1d240478026012c01192fb08f6024425f808902e225b413280532e12011c0fa906e808f0fa41d24023802625b40258077001e0254011809b01221a5424e95af05f64b84023804100f243741c191b2813702540118021002625b4a1c86411b76168c2f891dd0cd2077c484845520dd0256009804b097605c423e86411b7619fc8f1851d10f9008e007809b2fd2012c011877f002602540da81e90c82204c2024095895e003c025849d0026168c93b867f0d2a008c9708077001e0adc17d95f3015e14bc020807906c2185203cc84d14f61bdc3398131092e0d5c12681ec802725b4025800f0026016404a927708f605c435684bf036201e4b7a809b856e23ba03cc0790136320c0ad82fc8137027c007834880f300840078695093a56bc17d809b04ce111c4268a7b00a601e204dd2e10c7a19a4159825c812b0164009896d001e0254477809b029e0bbc04fc3c12fb5026e0098095001e0d2417e40958c820164009896d0096003c34a96f5093a026c0f893f32ee212ec03382fb0782011c020805c80f34efc37b40598026012c02c927705c61d041cf90190749017647a90dc80b3004c99987430eda1da4171960280630ed41d881f68027495ca5486b104e2012c007803100260164043828918fe245a02ccc4b0062004c02586b12b62593c3bf87850ece016402f853080b35bd46414031a4ae12bca54804b0d6256c4b27896d18960a243bf878506c6188c3b380310d2a5b3c297884b00824632018c15b0dae14c2009d2572952012c35895b104e2003c17c8013010e312c144976d056e2412009c04b0d6256c4b2794a91a3e1a541b196cf1096121a007c00f002600c417e896701e9004e02c80ad0062004c0ed40598062003c013896708dd00c604a807900b2004c34a800f01e6009c056805d15fa0fe402893d5006215b40a4881e806300c402c8079001e10ac04a809f01e6004c01380ad15fa01443bc864d148626a465d941123b221c202ec05d00f1027e03c8059001e00c42258782812b01640078187012a1db402c8013001e00c452180271426027c37681070c51027e03c8059001e009c05680950062478c009809f004e2294443821908420c5407e409f804e14c43848423020e0f8a04ac059001e03cc2fe407980b2003c17e405980f2003c17c809f00f201640098695001e00c404a80b70f0a031437485170a2a0c644ad928b07222642060ce73108a04ac77f40b7813e01e402c800f17e2119c33280b302c50256060809f00f2016400780310ece1eac04a8784813f01e40098695001e0be4064809f063a02dc07d812b025e3d043888f42816f01e40078059016e0316332825a816f02dc060c53100b102de03c800f013e004c42f8193022e096c0098262813f01e402c80130d2a003c01886e91bf2199404f86af0809027e03c8013001e016434a86e91bf219940c9809f0c4a4a9c38680b6813f01e40098695001e1ba402c8df90cca064c327809f05f200c405b87670e1a030431440b780f2004c34a800f0dd201643dc8df880f3004cc4589e704ca01e402c8013001e00c453e80b70ef229ca05bc0130d2a0cf401887850ece016405b83533136115c2b68530816f01e400780130d2a02dc285855d0d4102de01887850ece01e4007805908ae14c4332946280f3004c6394059802601e4639807900261a5400780310f0601642334079801e1fda02ec013311501660598128809f1b3c3848530809b08cc0624013801e013c07a8013001e013c02e819105fa01344b380590ae6198cc4d93e280b3004c007804f05fa260c007804f05fa259c009803100ba06443bc896100b20be404f804d04ca0e5c3a194a900f2059c0868d5f0c5208d413085f712ed01e6007804f05f20bf400986af0e7a08a4132803100ba06443bc8059013e15a42988d5f0c520b0405b925b05850176007804f05fa004c357805905f201341a9925701ea259c02e80fb0296036403c85fc81b300c43b687830cca14c491782c080f3003c1a982fd24ae259c02e80fb0d5e0be415f80310e7a08a403c87830cca14c42ba94d106460306160895a80f3003c3bc81908027003c02782f900621e14233801305fa01e4355883e80f3003c02780f480b3003c02782f905fa013401880590f0a478c31187671862) (q (ReplayFast.packedGroup 6 0xa7c7f6406585320a547f8400b836a002c05980651a6634ec14c8d408167054c56b81b680cb054c0c580492fea002c35582650166019403189d92dd204b2032c1530132019414840b382a65fd4132818b009206bc09689d9016605d4c2a40b382a6002c024818b035e04b44ec81532fea018c0d781b112ce212c8169055209e3ea478090510d3a088c27a4063833e070c100400b82a65fd4024818b0d56094c00581fb03ce06f40d7812d00c627640598a0b05c6118416d8625178e04620f3c0490542079c032809885435fd413286ab052355cc88e424598aa0262005cd3b001633120dac15314b601c603881530d7e2c2c0138315001e0c4c8178245072a0c5c1488329003a4a8440e8abb0f5101c601382fd0686054c139800f01ba1054353867f06820c4c26a8317083a0c5435f969505220a8400e80710a6e0d9456b81b501fa5d642988c8d0ece1e143a4862b06420e9c84c84808643552c18a82a10a6e08141cf83210b2510569368152854323640b54153a06a054c20f901105c2054c1508415206a107c80882f51a9e3534262906f2d2a1b1438a907a883f0a4c7fd43f982f207bc1c58cec85c3003c18982e120be0e5615a832187760f141fc42e182a60a84b4a83130d0e1b1c362905f056a0d94ad98c8d0fd1054e0a9841f12be0c8418b83fc82a740d40a9839505c241e20a9c415206a107c2158db520fa49bc83c904320ce0dcc1a183410e2e41bc0a98f0709ba13ec37b4395882a40d420f842b1b6a41f41ca827f1f5a41e4821842f05e240941e587ed2fa110be83c869b00923c1c01c82231f02146c833858b2b6200c411e878504322fc220fc41f082910ae808829b1cf110861c48440883f0e241dc41fb83f60b8a20ec00f0569105620a9034882f0d0c81a4415a0a60a9414c8e792022019c14886c512bd10161e583ba87fb2f341fdc3df07750fe618b904720561c4c82243f795ae0b9473c43f5868620dc12096b10e390fc62ff8f5287db08cc009823487d31b2406f866887c7138408d43dd801e038428a43498d920d221a8c25106a10f4e8e59668877b019c04b43b7809601546fb438780fe157420a8000870b31542ea809703bd0df641581f10a65041624285430bce1e92080c101020a24121bac2d728090dbe128810902c50db633e82d71931022e00780e124e50216042808b038a04240b7436b8d5a08f21b4c1890ba90d8e0e2835286c30f5c16d81fe86ab20ac11842b385660714084823e86a7109c1a8c10904890d3e4158532869303f4334433d8322083c2d0433b803201a219cc2352c4608c219bd2b50062552a08dc82b0a5d025e08d80968647046c2bb431f82363162120c11b0481024e08d809285d7046c2bc411982360462172c11b2635098e08d826284cf046c133425d8236097216fc11b069d05b60b6869482cb059434a416982d21a520b5c16b0d2907de0fb869483e307c434a408d811a1a52043c0870d290b6e222869481c3038434a42d986921a5216bc5710d290b262b28694858f15ac34a414b82961a520abc1570d2905860b0869482ab055434a413d827a1a520a6c14d0d2905660ac869482b7056c34a415382a61a52086c10d0d290426084869484a3094434a4105820a1a52085c10b0d2903fe07f869481af035c34a40dd81ba1a520a7c14f0d29021604286948493092434a408b81161a52080c1010d29050e0a1869483e707bc0f9405b8c96016a106c5cb04190b1613a8a1480d3003c03442af85b20aba161c00f0f450a3617f828c85831a4448942b3801e24b2156c00f13990a2e3b8866e850f0b64c0442858cf24f72135c38b1469096e007845884af003c47942538d565bc2127c00f0b0903de13880f6812f126c04b4241893615ea11ec49b08fd08de24d847a846b134c1a9423389960d4a118c4cd06a508a62388352844315841a9421b89720d4a10cc4bb06a5083e234835283f311b41a941f78ade0d4a0f8c56906a507b625e8352811b02341a941df895e0d4a0edc4ad06a50766255835283ab11ac1a941cf88e60d4a0dec4b506a506de2648352836b130c1a941b389620d4a0d8c4c106a506be2638352834312dc1a94193897e0d4a043c08706a502260448352811f023c1a941918bde0d4a0c4c49106a5061e247835282ff1b4404e8b1682e716c404e8a5c82e319b404e8a6682cf18b404e8b1882bf1f342d3415d93761cd20a8c3690a050526396809d1265051636e8558827f0afc1ba41398a8610ba098c4932f7104be15a83e68257188c31293788227044c0958773266504ae08986550a623832089c12b013a18c42a481130e6904ae3b98423001e0ad4479986325c104a61a998030d2904967bf845d042261cc05e84dc8243480c7bf845d0ffa192431a857f04221d94c398861017a1e1a083c5c52e19040e00786f281fb0d4c2b9869481f71d2c24285e710da51e443f876106d9039607280fb1d1a0a7486540fb852a287207ac09d07b2097a079c73101db190ca6740eb8d52208206fc56d06a503664ba8694818b031472881211cc10316092812b1dcd02de7cb8f55023a3b1a04fc3050c89014e2e985d102fd00c601894a900ae1ac4ad8836324dd00c6625926f00ae1ac4ad88785016e495c04f89ef012a014c35882710026188c3b38769120e245435f94cb0a62017c018918f018a) (ReplayFast.packedGroup 6 0x7ec2ab80c503ce1174ad1812d0f85079e0618637018a027412783bb04224cc4400886723ee13f4111862c825b063c0bf812d018618d42bf80c503f6027412783bb042261cc18d87fb0e6218f40f3862d022e159c41582010a5d079e4938646825b04b40f3422389ae045c36c421f813a1e541c941fb825a03140e0c2e500fe03e41fb41ab8eda1d0c82687631ade06ac52241b9841e35ba0d2c20f1975063e12780c5025a06940dc87c301be02741dd85b1042218d404e80c506b217ac0c781bf09c20804398859710e6489439a863302cd06fe062863b0a221f5c28b41b9841e568a0d2c09d018a0d643ca812d0b62212c700412d825a0314126800a825b0314126812d0c760d5c31282df034a0edc0718518834b031412683570032189426a830125f600ac17989d0825b027438c81c5018a093408785f5025a033c0b78011011e23a20b7c701038a043c26a802d0fc60c1c044818900e90526044802c825b031412681c5021e02742f3800b0e020d5c30986250fd60c8c08b835d2faa1e5418787e50a6a06942418997106e0e9c90f4025804a005cb3482f682270ad41dd40f995ae0e1a07ac30305f503ce33480070aba1b22067c1c5021e0f5c067926b03fe0694b3487e302c5033e0e2810f07ae023c044966909aa05bc016827d1416018a063c5311a79031604e8481025a1d9c00780c504b6108c38482b504ee095c31281fb25c224643778934818b0eec1f9809d0a9203d4096811323a2223c918821f112621fc2ec80c502fe01a4079840929e616dc3ab40c5818a04b408991d11122480c0678553111e48c40a4809d0e4e088c10f832710f2224c42e886b0ca218d41298293191a1024a7994e7299206e42db81c1037e03c438183d507ae1ccc063862d105614aa063c5530226176497586f901f21bf44148883018e31b2149c767001e1d243a783d50e620804b01827f12020a4615c86ee84a7154c8e888951166223c43587670ca2003c37a870d12321c74769862d055a0ccc9c495ad0efe1e141eb82db01e21e743cc860d03ae06f442d422382264744449887f111e21ac918809d074e2ef43ac80f50e9216dc2d980f329e61b442048c8d0dea1c34a4f862c843f027438c412d813a087c3ca812d0a6262040bf855304461cc41ea42238a621dfa10fc3bb025a05740898635119203d2100c60f291107ee08991d11122480c19a41ef85b2002a0f3c09d0b61044e08980c5818a05ca089c113025906f60e38368836f093c1dd41b5801e036607080d8822706d41dd81130f8506d63e1809d25f6062e1f98548818b003c0e680c5064e098400586310f220b620b2c3f30775031604e80c507b220ca0a9c261001503160e6822704c2002c00782d906660314096c09d090103162cf889b0fc218c42af807b212e1482060c1eb04cd02de3d593048167031405b4065830e08d2021c4890dfe19ca01ac54500de0462003c035000e414201ac1531022496400580b301822adc7fc9023052a403c18590730612485c7bd400782a6206442b8817108204b40608ff9006a41940598ab720de2b5c0039075070638c42008fab07f20192003c0c11ff200d4832804302a6206442b86a515ae11942c5881124b202cc55b90231a92352cc0985f900ca41041b3800682a704b40608ff9006a41940598ab7151a0d9c1c083791f561ec4828412d801603047fc803520ca010c0598ab71cee41bc14b900f0d7e1c84838907502a6018201ac0b3018200ac83780b301822adc7fc896d025a39dc01a802720e21a7c13d81539022496405980c1156e408cb498851014e0f1c7bd830d20b904b60608ff907060e0483a920d1f550306007800b0166408c1798f0520e203048378dfd20ca2b5c09340c180160bcc7828e77025a3dec060905100160c2414e900e8183002c83882f31e0a02cc81180c120ca41bc1298fab04460aaa060c00b0166408c83886df05e63c1402b86b124de5bc41c48fab241e4102059c0c101663c14515800b06060c1416c8f7b20e241cc08e86db1cee41bc56b81b112d64192096c0f1023a0592060c00f05da002a059c00b001e0bba032d02307964102005c1b5025a06dc005829b0166403a005c1b702a604b4032818b00ee002c06081bd080e079c1dd41b782a604b4032818b00160d340db81bd077627040f3c39707120d1a0dec00b031604b403283c30842406a0dbc12d036a0a6c80981b502a604b4032818b04a63e8c0059005069a270417c8367072e0e249ff90172012403434d859107961c8c39c88bb06ed062e09681b503160a6c152900a831704b40da9007053a40b2096c00b004e04b40a98b872dd2087c52390390e2e4202096ce73036a054c09686ab1cf61c4c4108e7c801706d40a9800b025a062c0b181b71ce639ec18e87131cf906de0058153036a04b40c58163036e401c809831d0e2640520dbc29b001e002c0a981b5025a062c0b180c1063a40e477f90370db62b5c10d896b20610306060816c825b19dc032c065052e0a6c7f84065836a62b4803400b8016003c0a9812d00ca5ba40db8ff1037a2b5c0d8903100861a94546881910ae295423141bd86ce0e041e081ef1f4906de0a9800b025a5ba41498ff90e2e3ff2032c065270a3fd2056c0ad2cd104b60da8153025a5ba4807412d836a401c059c717202501960da8065200e))) (q (ReplayFast.packedGroup 6 0x2a2c0e782f30a2e3014272802d2cc60e4410041cf832a031431d83e900b203fc12e803303ea07a41d28731033e037c22e81a50d9202743e1863505d21e54a764033833e00cc36682ef005500ce02c80ff032a031431d83e904ba067c0fc80df0d9219340ea81d7039e09c4019851709ca00b40c481c7040f240c11a41d5832a031406f819f08ba06941d387c30c6a504c3989244839f016407f8195018a18ec1f4825d0d92075c0e781812b0e0ad401541cf818a065406f81a50d920ba493982010e62087a07ac0c5032a084c0cf81a52952065441580c50ace1b240ea816b046a01440e780f510420d3a0ead4a903aa57cc07a41d5905603142b386c90a5e0d3c30784e9060a19a464182fa833f03140ca86c900fa02740ea82070ace20ac1188233042623dc35a808f033e14bc136860f2ec207a4111419f8c9a0c444ac852d0b12070c0cf860f2ae65d84111c1f5017d084e415856707c60c448bb420783aa065402c80ff018a027442f82070df610c40208c1d0e09081e06f851503f70bbc179802a83ab026419981cd018a0654364805903aa07ec2b3882b046208cc2ab807703c658743f088b9018a01642ab882b0ace13b4199864d0e3a1bd41a7852d2be60c0c30e890305f507ee199805907fe059a0eac33300b20ffc062819502b6059a0e6c19500fa016407f80c5013a097424a83ff02b605c20d2c0c52b46065403e805901fe031404e820f25f6097424a88f7102614fc2b38170832b01640d280ff039a06a40ca41cd834a413406241a580b2157404e80ff034a136c2ed80c500fe217c2528c930cd6073437585631cb6538c00080e3012d06960d281d5018a01642ae85f50bce082c326807f15ae07ec07882070ac648649ea8ecd1c3e51742e885cf0709081e02c83432c1a027431641fb868601fc2ae822f27421f642da942683ab01640bf81cd9d4e1f0a0d5c09d0da1069602c80ff032b0974080c07f07ed0236a71850e80fb016407f81cd04ba023403e83f6811b0234080805931720262080c0c500b203fc0e6825d011a056c04e81010cd5056e2b38557000d040606286c900b203fc0e6825d0202159c42f80591a3a23c2080d8670189023602c80ff039a0974062809d011a1b2421281010df6159cc33410180b203fc0e6825d011a027406284250dd606ec10596b92a01023602c807d039a03fc12e83f680b3023402c817e813303fc12f4059818a0694007808d0132056c02c8743209a35bc0c0845d0062040405e812d85b20bf2080c53d09b218dca2b84fd11b621a4a2f880328d9016604c853d09b218dc0d2800f018a065407e808d025a19f407f87f302a20b641058743209a35bc0c0810108ba016405280bd28de08920d2c0c5025a19f404e85b101fe027426f87c302b602740dd879526e5056e062819501fa056a040c0810bd24dc45cc419581320314096867d0a862b5c42582e3231a19948cc418f90960b8c3f48429230d04fe06e838c8243108c1dd408d818a0d64007808d01b20eea08ac0e105ae0452046c0c5001e038416b808d022b2f0c826408d801e038406282d9027e023409082d7022a08f402580a4827f19ec33f813e8243031416b83dc822b03fc09680c50cfa026416b80f102420452046c00f01c2031416b8099025a19f407f808d031e06d41dd82d9014a03c408a82f7032a0486090845d07b9065608081a4824b3a440924115813a12540af8115040e084a090c09d032a129457386ff02421d9446d9448832b390ca16889d0329063e06282d7018a056e36482e8811b031431d800f01c20b5c096867d02b6023404382f70a2a145c0ea81b109ca00b417e8c0508c2063a0cac09d0b4e3dfc3054115813a12543c7815e81330314096867d013a026407f87af0929026606280ff013a05a404c8167058e003c0ca8789035607ec06b8743123a080408a41fb85b2043416380a50e86004c6b741ab858e18e407093ec832b027439a80c50e8635bc16385ed025a19f404e96b507761db4c16876300b206ac41582350e32043413689408133059c0b480c5013a0b1c0868099001e0b6405280e101ba05ac04080010a9e1b4204cc10d018a0b1c096815b029e026436483e3069e20ac3858195046652a417e41958f6e0bf204cc12d02b6053c17b80c5021a0b1c33e80ff03f6003c0228099003a261408a8ddd0c461894373870b0446065417e827f223a2b02111c2f712d204bc1ad869683f718eca7184e127ea02620cac09d0a9e1bac615840b083105ae364882b067105a642f80c481f71bfc07d412d801e07ba07fc12d032a03fc00780c502d2037412882d902120afc0e4816b005a02140438ad705c6063e425921282d303140968251032a003c16c818e81ff003c062825101fe035c16c8168832b04b400782d9032a035c5794195818a04b4007825105ae0b6415f8223021206540bf86270c2604b40848637266607ec3e1422385b20374022836e83f7031412880fd05ae02740fd85c30bea19841a9823f0f2a189c99c88b483f70314128956d0776003c16c80fd058e0b5c04e92ff2ae207ec0bf82230ce233042d34223842202742d7862c83f7031416380fd05ae094404e80851bee40740c083a713c21bec09c870483cf0944334860f021614bc2e88bb2831f04240b4412d831e05fc09680c503ce060482687c283cf) (q (ReplayFast.packedGroup 6 0xcc007805b0e521a34a08922b0e8e060c00f86ad0a2a0bbc9ea88e680b70094077801d02d2010c0108b0906bd010e07783bb042200cc062801d004a027493883f30c921d94548857f0c6a016c1928541011a1fc446d80ff10e6216426b810105ae037c2b192ef00865372080c09d004a00cc54885410bbe0c9400e80ef077608440df40ff813a009401980ef0776031400e83f3152218ec7498f7f0e62117410080c30a21023604e8025006603bc1dd801d07e62a443fe92030249016e062801d06da0274012803301de0eec1f98a910c6a15fc93882110c76003c01085dd01861d2c3f584972906016ca9b889709ae1cc404681bf25c20604b3140ef8066031400e8025305a1db4077800f056a04bc00f86252e222742077c01d0066003c01282b5305a0166915801e806703142f6801d06b200ccb009881018500ce019873f018a007401283590bda18ec007877900b2030c15a801f01d60a22061c01d018a158c06f82d7004a0eec9388f0b112d016601980c5003a0094007809d00b232ec4f1809b03160eea04dcbef025d0166062881300b20314012801d0c76003c0da824f056a0d2c12e4059818a0094010801d041e179c23b845d00661cc41ac809d077649c41f99537020a125c33984e1022e14ec2974033804a031400e8359004218ec04e982d1ade06e4baf8a09077649c422e8105048e0fcc339401d8356009402c809b018600741f983bb0eda031401986390bda003c012802105b20ad417a95ed006232ec23c81ad02f2294200ec0c3013618dc06280330c7217b400780250042572c1f983bb0eda1d8c07f834901de291400e8cbb056a4ab452840ff818a00cc2f680ff07e60eec05e809d04a216c40c683ad0bd604043f9874b08a21ffc46e82250412181cc1282568203082c8fe938681ff0ba40ab92fe8187030c0cf876d02c9030e04d80ff0202155c061809b018a00cc01288130ace0fcc1dd81490066031404e866d049e14fc24a4101813603fc0804149875a0f041f840ff84ba0fcc0db409b8066031404d80ff058e19f440940ff8136031401985ed0b0619340618557034a0fcc1dd876d0ec6067c07f81490cca3d8c0bd859d03ba07a4ab9911d06a905ee65d8ef3006253920a4c0c507e60eec3b680330ec617b40a48cbb1332004c018817a82931db40cf800f126103fe01980c5032a03fc2b38812813700cc00780c502920104061809b032a0fcc1dd876d056a067c44f82fb006232ea0d2c0c500660fcc1dd863926d1067e06280330c7217b42c1864d2b960f4a0cac033018a22f46b781a703d600c41f983bb0eda4a540ca866506fd026e0a480c5006618e42f685830c9a204c19183f30776026c45e8d6f002600c40ec819f0baa0a1419b419f83c221d204dc76d0066031431c85ed004a00840cf8cbb002600c411481ff038e026a0cfc0330eda003c0d38931032b031401986390b0619341e94149818a00cc0128639001e19f41a483f307760b643b682b50ec626f407fc8bd1ade069c52240ef818a00cc31c85ed004a577c0d68b23197503aeaf68402806700940198059813a1522019c3c90f850096007805901fe03140ca8033004a18ec1f4825d13ca03bc00c80c506b2037c31d86c90c9a496c36983432bfe03ac9b680f5037a05240e1895724aa00b20a4d57300121c84a4540eb905645dc07593d481eb37446ea87111bb103be062802500b200cc0ca80ff0c760fa412e834301be45942a5801906b20274316882b011a1384ab58a950fd2456205fc08f029101f62e881e30469009603e8059006603140ca800b0686009433280bf22e206bc3db8dac817f00cc0058025018a199429b8059068601f40ca80bf035e1afc4049154817f00cc0058025018a19949c78058804b065407a882b01de00cc005802503c607a403e80c50d9219340cf80bf0d72423cab9419f818a065436480f510560fb207ac0ef0066002c01281e303d201641a1807d018a0654364864d008237448b29573017d009602c834300fa00cc01280410002453421d82a322ca1afc3db90ac804b03140ca86c9105608d411886a90d9e03140ca86c9105608c411a807d01de075c02c80330016009432686bb0d7214b430e84e92ae606f40ee802d209a14941c640ef8066016407f80ee80fb00cc02c80ff00fa03be12e800a80fb0e9c06281950d92193431e92fb0f8603bc3d5807d0ace20acbb083ed03ea126436995ff1042423c8d340ef818a065402c834300661b2432692fd03ca02668b88ddb2aca499a03ec059018a01042ee8343013a1eac3ca875d1186059c9a58c2f00b2261c04c4033834a067c07a803300fa0e9c0e9845d018a1f0c42f85dd0afe0164062863d01fe02743ca94130eba1cc4461878523c61d8443c87e90c5a2a1440a870480fb01f40cf81a5006652a40628195002603bc10d81cf241a07f433285d680fb00cc199807d013a07342df41cf818a18f4a5483a5073e55ec33f91e3178903be0cf80330026031431e81a5295203d422e81950d92073c0c0920d073e074c02c80ff018a027417491e30f8621e402085dd01de165446988730186047437d8b9f0e09073ea54805901fe03143268525074a0e743569277002a012c31e866905f609746af8a4d288e561a019c19f018a065402c80ff0c760fa406f81f904ba00cc04481e903ea) (ReplayFast.packedGroup 6 0x3a6c75f87111d82041475e403d8e2601ac7604003801e000c01e806b81423af201ec0031d7a2b2c75e8ebf00060aa401e82fb02aa39d201ec6b90dbe35ec3558e4f223a028c0668eb9043602d2001cec10006196475d40039d82029c08082a91c9e0bd4051966d10621f4c0358003007a13b407740a7855205340ac8e5f01a6393c05388310fa601ac001803b007a13b474280ef9d7227bc75e40eb9d0a3a6c16786b901fe028408f81831d8603bc0758e5f061e3adc1e3954f105a48fc54680611d7200ec9ff8e4e824b206c3e28ed11d7d047e74d80a11d5e0f2c1dd830f07bd041618280a081ff3a141c1824b03063b0a075c311014303ac05080ff0203055c73a40ff86863a92061c6651ce902867528e4f1d7e0be417e80a10e2e3aea050c6ab0d720c7472f811f014203fc4f78eb9223a030a07fc11f223a07da077c0eb016b3aec05a8ec31d763afc34d80ef1d0a35ec1828e4f05aa3a6c27b86df045a000a077cebf05ce0b6205acec301de3a141c180b481df35ec72783111bc102d62ab8ebf1d0a0c1405a8e9a81d73a9475d87171d7d034e72f8e9b242e3b0200ec01d0f01034600e82dc819b00744e240cb803a29b2064c01d0289031600e86e081870074066409b803a034a046c01d0f9501ae00e80ca80070074001405b803a2d3202cc01d077d011e00e8b54806f0fec48783c7078a4482011c6c90bda08f200fc263000d005600a801f0042145493982010046007400a801f00422134007851524de00ac15a83bb05fe190c9f6802507d60b741dc805c8043003c0fd401f803e00549a18457305a0084584801d109a49bc1dc851c803f0074012884d002a003c4de834307560ad41dd8037008e1a9c2fc8821003e00ba023c01d22ca0fac16e403789c20854385831d0e424dbc1f1402fa31e03248c8914c804b005400780e107ba0b6402d40238bf22b5c107401f80d60f0200ac037003e003c012802305e249bc41c8c512dde005401780de806f007400f800f004a1cc4426802307561d64b7782ed002a14dc023803703ed011e00e884d06860ee469b4023803a023442680250e62007c29b800f004213b404d83ab00461de43ac88cb243a1f744598ed30dea011c02c82fd06020c0c15a82b90776030c120853107721ea43a889010e421a643568f4f1f2613ac8c540c3803a14dc1d58759119622cc76983590185016600e8025011a026c42683ab0e62008c3ac88cb243a1f7445980470f161de400f80150c86003c01080db01c6141c17780590c5228440bb92c3167a166c4ab80c50cca002a062c021048214c405f818900f20ee43908198808f0d0c29b8563044201fc02385e7017a0fbc1fa4023803a21341d580250e62007c29b800f0eb2232c4598ed30dea03142b18221008e2b5c01140c5803a5824c4083bb109a030e1f586e08137003c070812c811b005400e884d07720dea02cc01d109a5fc40cb40478c8609042099514806f007446692b30bce197c2c083eb022500ce1eb85f10479009604e801d26861d84c1683bb01da0b5c06f8563109a0fac00e8559094e19d200fc01d0c8600ac00f820101a24d0c3b5982d077603b401280150a6e003cbf9926f30ae0384179884d006e158c0194037803a00dc19f858126ea2cd201bd16f06e6451a00fc01f00560054321800f2dde5c44628926f137a146441c84e101de00be00e884d0cca1e9c56b81cb078200ba012c583004a16f42e085c33022007401285f1006e003c42688770e7600ac00a89bd141a26846d79125080a45e201bc0250bda0272012c02b004a49bcb9540258c8603ac012402f9fb20dc48bc401f8056190c00f8191041e0cf4b77972a803f037c00f802f011900ce00e884d0c8600ac068800f051249bc1a1867b30ae1c3c17983eb0dc23c4488c402f803a07dc0158537001e13b43988025005e038c02b82f90bf20ccc426974d119600dc4598ed30e3e1b6c157896b22650096b5f802a803f00acab49352802b190c0618015003e6204073833d00b2030c00f988104b20054110872926a61864b0484351a7a190c007874728221a9cb1c98572422008e1778b14803f0054061800f004606449158047003d008e011801f004a030a011c0150186190c01180330a32083c91540338186190c282922b17de1682011c0c30ef2141c0198023245500ce0be9648802b030c32180150c4a05f492383db003e0344b5f4015818600543b697ee802b4d4c01985050046005202dd26f05f9005606186ad001e08f400a805700b6491a019d353018a030c39480330c86008404d85830e7e16843c58e53024a252a04dc0c3001e03fc04d8e5281ff00744269353018600cc3c5868d282248ac0c180ff1a4a0e046ba40c581861ca401980210b7616f40628101020a05f416081250d2d04be133800a824b14c438497ee820b00cc06180c50ef216ec92381051c8209040da41058186491c39481010e8e1664321800f0c4a0f6c28c801f01c65afa080c0c3006603143bc85bd0b761abc00f80ff02fa0f6c92340ff801e316c72082fd01df090416c40c58c8662041f040c3806602763bf808d81da14c2019c02100662c24c16835e80873efc7f3838121cd00cebf780330bda190c007804300b70ad400f4043abda5afa019d22b003e00960078046803b03bc0b480c3003a009406281690086)))) (q (q (ReplayFast.packedGroup 6 0x8043988759118648943c68e1509bd00360198063084a1ac402b8023003a0994006827100e60bcc06d825d10960d0c4979855229d01ce06f82e9084a09c413c92731cb6138c2728201126a061c12e884b0a8a01cc35d86c10196465a039c07b06860ed42f580730b6e028a039c07b06860ed43fa917a80c72b5c3588057047a1d0c031406b9d660f2c74f40638d62015c11e8033003a00f41dd88bd071e018c1a182e500fe3acc75483cb05da3a7a031c0330d62015c08a823c80bf0b5c128805e80670074019807d04c204243588057010e08f400e807d1142018c2cc80ec80c71ac402b8087047a007403e88a104e2018c3a8894080c7007403e82610066038403184e50501018e02b800d003a099404382450d6208f4035807d04c200cc0708271125e1514044804d00e6018c0b08c0480c7018c491408980ae007403e826104e224bca1b88a0810f00cc00e807d04c2228416c810903ee083c0708057001a09c405296450326021c0ef804d01121394045408984e215144a7879b0f3e2c5203ec03303dd018e0069836809f5bbc1c8940a806700f41dd806305da0074027803304ce212c03e830d05c63bba03ec3fd07125a0a031c01d025d013e179812e806700741728265001a064c02b809318aa083c56a807704f21d24097884b0666028a00ec271012a018c04482db041e01f402789570d62015c0198265001a070c1c2874900ee09e400e8343017a028a027c057012a018c16d820f00fa01dc358803304ca003413c804f038a0e143a48343003a122c051c2a7104e1d72027c643012a018c16d821900fa098c45f809500c6190c10c8db524aa013a050c4a30b5212a203ec6b100ae02d41b680950c861ac402b8033007a09940068271043210940ef81b10fd601f40fa8b8b03d2028c05084430d2e2fc437282f30a4d028e1a183bb00f21b040468429019245dc8ce844901a10286132827101420e84395869709c618a428b80db19e9028639282e90ea5025632186b100ae00cc04a836d014e030c05f80df046a028405194ac817f1ac402b8033017d030e56b805704ca003413880df1206071c48f81c30b1e00b2053c09506da190c3588057006600f40068271014e0bc4179850b0cce1fac06180cd07760db41a180c3018e444c1e384110f2e10a2066c62700ca08d4293876f10560832063c36d0a961ac413881db0da624548bb81668187157415840a7812a0db435880570066029c05fc23d00fe01ac00180bd87620162053c62301be49ca04ac0950c46018c3588057006609c404e83972dde075c0fe8203038e07144ab826303ee49ca04ac6b100ae00cc138809501c20bcc28580a103ae029c4ab40bb861a0be204ac0630c861ac402b8033001a028404a81c70406028eb77934281435f849a1409584ca09c40eb802d09ca18a410b809504c607440fe409583ee3012031c6b100ae02d2027c6b100ae00cc0318094807b1db406c803d152a028417982ed009e183c309863b2bba2724186826301760252027c03d152a09943b6800d043a09c402b86b1017a00f454a82650eda003410e809501b22724131827100ae00b40e386b10066013c11e818901be081a050c03d04e2015c54a800d04ca028401681c70d6200cc06c834301460be415e80bf013606f40c48901120608d48b880df0a6102fe13880570d6202f605f80b5a5f608f2051c343152a09c402b802d0a16028c053c1c70d62015c0198265001a026c0c48206814702fc6fe936e8143036c15d82f8812b1ac402b803304e200b40e38095017e08f40359324812b07fcb788204807b00f404a80d90eda026c09784251392097204dc34300fe2b5c754403d8eda015c358803d05da1db406c89c901360f9c22c825d084a031a04ac0d90eda0b9410c809505e60bb460283e701370e44c16409581b20b940d8876d1392025412e8424812b5a1420b406bafc25bc495f404f80ae1ac401981c7268206a41cb8202807b4ccc11e40398abe152c2944003807a013c76180a100060bb41798ebf1d36393c36f80a3019a3ae404a8eaf00d600e4733838f24dd02561b983cb0802498c143406b814200f400182f31c9e3afc1768e9b0dbe013c76180a3019a3ae434d86df012a13b408192510135000e0278ec31d0a0e0c35180a1007a000c75f806b1d821b6c3888ebd1d76029c74d82ef1c9e00ec13d881b0f8a1bcc2768b2b030a501410d8055117a0c7a053cebf00d63b043888ebb1d7a013c7618e850706028401e8333000632a465682a905f602f49ff8eb9151a204440b812524b2210427c84ef242e100409983cf079a1f74304406b807a01ac0278ec31d7e3a141c180a1007a0c141888e9b1cbe0f1c0a09670814300f416f8002809f013c75e406b861e3ada027c00f007a1a9c0358ec50ef63afc0508e850d3e02d475d80a71d72013c408881b24b21f1406182ef020a2cac76086db0205030e05a8ebb001e00f47628ebf014214c40018e9b00560bac14580eb1d82034c8e4830d1d6d02d60078ebf0142000c2ab855f0e223b04082802b0ef9029e56b821a814300f46bd82ed170e393c74d8ad71d82049c3888eb904363aea027cebf1d0a09a47338ec5001e2a341b3824b009e039a035cec501863aec75f871115963b0201ecea50686000e75f8003007a3a92001c0031d76058473a40038006) (q (ReplayFast.packedGroup 6 0x1aa43678ad703b61aec0d88001052e0a8c6ca90fd05c6469c003404b803a006c002804323f223d417185f503ea619a021c02305b200142ae834f0a96059a00dc02305b2001400e830905fe006c2ae834f0056010200dc02305fe0c1c139803505b200140218067077a06c4028801b0775010e01182ff060e001402583bb00a21aa435f911d000a008c18382ff00960eec0288309006a010c3674051a33a0f1c89c404384e60a3c36380430b860f5c46a8c8d031d012e011804b0042008c184800500960004028834f05fe0c1caee896304e600d416c812b00c649dc2c1819100861dd4377805680c7008c17f83072bba1ab48f14051804601fc16c404b80460074025403580460074028803500970bfc17d403580a2007417d803500461aa416c800500961b3c35d8051056a0c0c1808c8d011a02ca02ac3b11046032201ac02305b2001400e804b23f215742ab855f03f2010441582350d921df2011c0050a4e005e00280170d9e01540028017006a49dc2c1896d0046007434586bf2d121a4c29898390dc61e5c02995b1167a0b8c42598b301ca1c540a3403595ae001400b86cf03b606c40f682bf003a009c02a8023000a005c35f86930a621b8c3cb80530c8600d202fc5c90b12161c0168697051e01d434983190dc5015602880528047007400282bf00aa193400b80630d7e1af435d805f004e091c15b8ad703da07e417e80e1068603d42a2802300c9017e00e800500aa018c35f8ad703da619c02f825100ca04f417e4065865e0cac15a842880c7001400b86ce80ab5bec0028017003a13cc48080b6806b0adc18c8a7500f2247c171884b005d008e02880e1004600d2029c01d05f9010e35f8064802f1aa42934011861e048a004c30b0595001600480430022199410d8219003a5884021800901fa01cc0218011060e007400280090436086429b80172ca20b8cb4840178086004433280050012086c171801700b1006e4888256802f10b48294011800a002410d8219003a0b8c2eb40058086002407e80df0436076410c81a1003a004400d8c7d000a07fc3d3904d00aa1ab439e96c924ee01cc17d80170572014c34b40558086004400e80090342086410d80df003631f40ec800503fe1e9c31e80f707460154031828d05f5018e00e80090432086c008962080ab070c028891f23c60352002c0050c9a62a490683b9101e5c2cabd40058c9a58fc56481fd27ba001433d80548037187cb32920d0505004600480430436199471b80430cca002407e80df0c9a086c10c81a1003a18fc2eb81e52e12004400d806d2cd2018a02bc0512cd202ac259405580aa0774906957b0e8a22b443e404380d6002410d8219003a015c02182632c4101ae00e80430012086c10c8057110e18fc0438071060a01f403582ea810f0c0c08b82eb00fb142c17d40718012086c10c801d00ae18fc03884270a6101c6004821b0432007402b80430c7e076419891db04ea0adc03582eb03f200b4497807480d70d742984057808600240ec801d04e601f4184830b05fe0c1c02b806b04ce2f9c312853500e101ae0ec824309aa18940fc853505d5015e03e80090432086c0218307061601ac13180571cf201ec0b94057a98a015a03ec073008501ae02a80430012086c10c801d00d6098c060963f033209cc185830905fe0c1c322807180560baa035c04300120074039821904360154b10830b05fe0c1c1fe817900d606b41c5809080d70a1402bc13520fd010e02b80090432086c021801d2c41015e16c8043003a01c2021c01d00ad002600e80090086015e0ab816105f9010e0048057003a098c03e806b046e08f4039850b0d06010c17d406b80d6002402b8263003a0144043850513be0bec181824106ba04c47cf853100c5021e02b831e80fb015c03e8477063d01f602b831f00e6002402b8263003a142c17d827500870c0c021406b8012015c133801d03d207d4039806b0d5a623417d83030096007402b800904ce07a40fa806b0d5a623417d80731516098c021c043048101ae7dd83a510f9010e180809e8013002400e806b00fa291411b94050d5a010c43e83a50b460b8a03ec06b00ae01f404e406b80ae14dc22e806b013a1cc4a5288932c8212042f385372f0e232c90e8a2109420b24242852880d7014402b801d063e04b2004c009003a01ac28582b705f501ae0048057003a0c7c06b812c8013015402b801d00d601cc18f850b0a0a0bec13a82ff06060c14120864f0fca5f1c0988107295605d404b85cf00125882039c01d13be017a035c06b02b2002a035c01d0259018e7b88f9b023a3b7202bc01d00c6277c009805f05fa009c06e837502ae015a031c3330c9a14dc22e885f00e60b6403f80a110ba487445888cb0e3a01f43bf82830cc2187c2f3806b046e158c03180c5012e0ec49ac8c5480d701cc03e877f15ae0a0c3b486610c7a478c1dd82010a6e117416c807f0142217445883330e3a1bd400e92bd010e004c1918a451d123b6c341838310fa4bec0d1884b0fca3af415b8aef00d5021e16c801525f6070203ec6ad06d629143a1801480e70b64025806395ae03e4723405f85fa009c02880ac80af0b84443403d821a02ba00ec01d24dd00ce0e280cf06c10076018800d803a0b8c01986b100ae008c00e803d0776018c06f800d00be212c174808b0192) (ReplayFast.packedGroup 6 0x159c00c400187620044001800d000200c431e833f2ea6212443f97870e625f5c02a8040800300c400e863d076217d40078227049a010c94187eb002a05440028033008e00042ee87370e6221f405c875d11964874463801280431b242b38020803b00c4008817310be02e41d9833f2d0e233c42780030865004e00e92e106ad00062fa9787118a0fac901887d25fa1eac0a887f30026011c2ee97452aee06040008df7011e05ba019c63915c64fc200ac031001e38543b2986711ba237c73196e3000a21fc45985670bba5e1c5d187311ade016a001c031000600540db885f010500560188015279e0b8c126825e802b10240188b4b008a00c42048b4b036e020a001c4090062005401996fb0006217c058808280672ad48294003806218f442f800d0006097402281b68007496c56b803101e6056cb74936d0006032c82b40158062464c82d919915ae5ba42b38137006605c400a84d91506584c0af4033a3320934b09808280630cfc403855f07621804017c4092cb62254459889310fe178c38e875d0eb21bd43a48731026a1dfa015c19b0401009637a870d10160572010c82b003d00060008032803f00041f6401d8002033a00dc00100610066000816a802f00042d64015800223da009c001185d00462ab800d800205fa004c2db02a5000e1d7807b00050006009800900421454007801d05f60c1400040098c8600540078013003e006c4f280db002e149c008878525c2115c006802b00120b144908887013a00641f481f504b90066008801f001e004c3218785002a005c22b800d0a4e00242ae963c8023009400980170a4e190c00c8015003e246449a86c30022144421a85312726009e36482328023004c00b85270032005401289350d8a2464007800d004e00440898045149d00963218015001e004c271802505a5005e00c8015002e1ae4017925b126900be321801900261e1412a8b04802f003c009801513ca190c00f80170a220804270802f0056044c56b83430092152c068803910be11244784049802a0d9c007801309da435c85694f922bd00bebf080bd005d00960068510802700940108012808b0f0c0464043a5960eea020d1e3077500de96783ba806b1dcc1dd402987ca0eea009c02900822b5c0148041002a099400f800f004a00d409782bf01c6143406d83d70366027492d80430e42004c35f80372fc2009c349805f0ef2247c2ea40378052010401282bf006a027439086bf008606cc00f800f025e0f5c1a1801504ca075c4ab81c700ea0264102819d006d010600a801f06860d9c0078025006a04bc15f80e301b6001427693b122c245ac1eb84d10d3a0624a7c802d215e49ac0eb8a0b04c500d600f809b01bd00a600f802901be158c56b8035001500a601282bf003e00a402083432dd214c48b84041802a109c0344029859a002a012c00f004a00a40028c3100821acc021c741002901063539342806b0d0c120866522e100a6012800f04fe0052012c035004a003c002801f0032005426e8839186249e496882650e7a390416086970a6200a412082c3123201040c38043060e0c04365802b113e5ba41cb8ee303fa212a021c95f2dd2058a020c015003201a41618863017500d600780051072005400f802504c614c4213833a804b037c00f807f004a2b5cbda86651cf1009601a80410cca037c2fa863b001e001428c861d24f201dc2b1864d0a6e007c26e8c7d0e62179c01283570086315404b804905f602e415a87570e5e0eec461891b0f1a23c2021c5e70e921cbc0b3402589ba007c17e8045004a5f8404b94c1168501060078005107100d606f82e5003d009600a839b09b9007e020801f05ae003c01280190c860384002927918621e0c28c94db09ba138c3a0873d126a14c43a882d9186e04fc17e82d1006a00b2020c01f15ae07da00ec01d0a2900fe00782d880770f5c16d8230806b0e44027914502a5008e3648230803f003c07082d90037014c28a40138d761b3a000c01300460004181801d0055004e00f802300020c0c01a8005003a004c52282370d5a204c17d8a8f1179004e00f802300020c0c00d803505b2001400e803b0082004c364864d0d52588c2c188130d9e1aecc1c806f0472046405482fa8077008c0008303006a0b6400e81112cd20bea00fc02305b2001400f855d0aae152c2af877d068a14a201bd6fb0dc5007e002802300020c0c186801f0076006c00e80368077007c011800106060c34002867f0d5201441dd876d0f8e4d5a01bcc8d0ea200ac3678013802647e200fc53100460004181830d0036001400e8e2b1c5a438488591b9233e00dc89e91c9105a48fc14a91b52326604c8dd8061007e00ec83b8fe504d63da2000c02305b20014000804b0086007a025c00100460b64002804b003a001401182d9003600040268057000e099c0fa805c80af194c35481b12c8a44741728583038a60e2026c0010036008c0028057008601341988063084e001c32986a9000a08ec36785311c5660e2031c005003e0b62026c0050086015c000801b006a008c16c8275056e0c0400f894f125e1354289804c80af000400d802305b2001400e91f9009715742a5855f069e14a2000c0430c9a006c002801d0096423486e8d730d521b3c56b98390362000414e8007218a0794171404b8086193400d80050096))) (q (ReplayFast.packedGroup 5 0x2631e8001803e001400083b5100e00bc02840018a6e000400b400582e6007401a80090c7a19f442f9761058e004c0b3800f038a00d433e863d2ec200141a485f50c9a00fc09c86f502a20b64084810f010a0d44c1d81c902c604ec0ff86210c4a189c06e8181005a00340f980471ade0a4453c4013806a002433e863d2ec20b1c1a485f50fe604e448d40098012004c12f4021804e0122009c03500250026004800f006a09240f740098056009441985e1112600840048ae680431784449885d00420044014803b0302012c05085b300ee07f41d386168057009441985e1112600d40048ae7008a246c000814b0bc2224c42e887f0042007c1e8804b0dea120c0158534804b013c12f803507ae09240e2803306c20e641b182b2803b01540128807002e0134007803500622254459888f10d648c416c803d0dea059c013801d0a4603c4020401d801e16d428f8037003a08aa012c055009a201c0078021006a00040f88657111e009416c810d00830104007811302420cb200ec2090039015601a80550bea014c02b405580aa00d402c82c700ae19f4007803503dd00fe008803f10d622bc01e405780aa004442f805680b3004442f80350c7a0004334867d00af057c0b8802701f5015642f80350c7a0d2433e804302bd014e1638000805700ac02c4025804a0162028c87b00b1013e9f88058809b03a402c400d8a720032025c703001901265418058808b4e240064043a6560162020d3cf00b100fea5c800c807b1d6c02c403ba96e003201cc8c100b100de75880588053117c006402789b20032010c62f0019007e1a08058803714f400640118a9e0032005c40d00b1000e2078058800301640008003007e008a004c6410be24bec43e800d00b2153c1d4875e8007043408d84350006043408d860f02520df438685308007043408d800300120082001c0590682000c419810d06fa1bd4013400984da1c841004003800600d401f4003806a002400780dd0046002c31e86c900420d240a7813d000609b4137400b804620ac0048035044e054c1eb803b0016007c354813d006d002617e801b001a00d41138011005200240b64011806a00f4008802395ae0102008c82b004600e4008403d806a089c130803d105600ea01ec03d0083003402c854f0682459201ec0350d5600f40a1826d223900f601a803c8073050c355803790420df2004c0090d92619a01ac00100b100ce16d94a280631fe400640298a9e001a013c00d0aa618bc627865c803b00d408981210051006608580190c4a0b1c6ad81e680330b1c0858dc303cd00563b28e62802707141248036802320ac2b380268007) (q (ReplayFast.packedGroup 2 0x2001c00b00120014003874b0836230c43f886d1236000c8ef400b806a014c0004007806a003c00382d90002008c56b86650071001e0048001006a0014008885f0fe606ec00382c7010223c2004c009000200d4002812904a2006442f800b11e202e46ff400b801200d40008005076a04a40db800b0029) (ReplayFast.packedGroup 1 0x20574004800b0086246c00d80208003000c000800505d1000e0018001006a03f2002c0030d92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40514 : (runProg 6 (evenMask 217) (s40514,get4 s40514 0) p40514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h30 h56 h60 h64 h78 h84 h87 h91 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R Z7305 u16 16),(R u1 Z3 1)⟩,⟨Z614,(R Z4760 u78 78),Z614,Z614⟩,⟨(R (R u30 Z1541 30) u62 62),Z5624,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u45 Z2307 45),Z6560,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u20 Z161 20),Z3722,(R (R Z7392 u16 16) u118 118),(R u20 Z161 20)⟩,⟨Z929,Z4936,Z929,Z929⟩,⟨Z1782,Z5791,Z1782,Z1782⟩,⟨(R u113 Z2509 113),Z6780,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4032,(R Z7527 u118 118),(R u87 Z329 87)⟩,⟨(R u87 Z1176 87),(R Z5116 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1967,(R Z6150 u52 52),Z1967,Z1967⟩,⟨Z2827,(R Z6922 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z459,Z4466,(R Z7707 u52 52),Z459⟩,⟨(R u30 Z1324 30),(R (R Z5257 u27 27) u91 91),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6346 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R Z3207 u94 94) 126),(R (R Z7067 u16 16) u64 64),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7324 u16 16),(R u65 Z27 65)⟩,⟨(R u30 Z677 30),Z4837,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u87 Z1612 87),(R (R Z5671 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2324 109),(R Z6658 u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R Z7418 u52 52),(R u1 Z195 1)⟩,⟨(R u20 Z1001 20),(R (R Z4993 u27 27) u91 91),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1858 u52 52),Z5978,(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u49 Z2530 49),(R Z6814 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z357,Z4092,(R Z7587 u64 64),Z357⟩,⟨(R u87 Z1192 87),(R Z5138 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2017,Z6206,Z2017,Z2017⟩,⟨Z2893,(R Z6945 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z489,(R (R Z4509 u27 27) u91 91),(R (R Z7808 u52 52) u118 118),Z489⟩,⟨(R Z1356 u94 94),Z5291,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2203,Z6392,Z2203,Z2203⟩,⟨Z3258,(R Z7173 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R Z7347 u16 16),(R u1 Z44 1)⟩,⟨Z773,Z4863,Z773,Z773⟩,⟨Z1668,Z5710,Z1668,Z1668⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6700 u64 64) u118 118),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z261,Z3854,Z7442,Z261⟩,⟨(R u87 Z1083 87),Z5015,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1879,(R Z6028 u64 64),Z1879,Z1879⟩,⟨(R u113 Z2612 113),Z6845,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z383,(R Z4160 u78 78),(R (R Z7629 u64 64) u118 118),Z383⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z5160 u78 78),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z2054,(R Z6254 u16 16),Z2054,Z2054⟩,⟨(R u126 Z2990 126),(R Z6978 u118 118),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u43 Z530 43),Z4568,(R (R Z7847 u52 52) u64 64),(R u43 Z530 43)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5459,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2229 107),(R Z6446 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3326,Z7200,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3665,(R (R Z7373 u16 16) u118 118),(R u1 Z100 1)⟩,⟨(R Z826 u78 78),(R Z4911 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1748,Z5753,Z1748,Z1748⟩,⟨Z2478,Z6740,Z2478,Z2478⟩⟩,⟨⟨Z289,Z3885,(R Z7478 u64 64),Z289⟩,⟨(R u30 Z1110 30),(R Z5063 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u109 Z1918 109),(R Z6082 u52 52),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2692 49),(R Z6885 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z399,Z4250,(R Z7668 u52 52),Z399⟩,⟨(R Z1304 u91 91),Z5221,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2076,Z6298,Z2076,Z2076⟩,⟨Z3105,(R Z7018 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z594,Z4692,Z594,Z594⟩,⟨(R Z1514 u94 94),(R (R Z5593 u27 27) u91 91),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2247 43),Z6502,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3399,(R Z7271 u64 64),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R Z7309 u16 16),(R u1 Z8 1)⟩,⟨Z618,Z4771,Z618,Z618⟩,⟨Z1572,(R (R Z5653 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z6606,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z176,Z3738,Z7398,Z176⟩,⟨(R Z933 u84 84),Z4957,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u43 Z1793 43),Z5838,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2513 113),(R Z6788 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4054,(R Z7552 u52 52),(R u87 Z334 87)⟩,⟨(R u87 Z1180 87),(R Z5120 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1976,(R Z6168 u64 64),Z1976,Z1976⟩,⟨(R u87 Z2831 87),(R (R Z6928 u16 16) u118 118),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z469,(R (R Z4473 u27 27) u91 91),(R Z7743 u52 52),Z469⟩,⟨Z1335,Z5261,Z1335,Z1335⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6358,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3211,Z7108,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R (R Z7331 u16 16) u64 64),(R u65 Z31 65)⟩,⟨Z741,(R (R Z4841 u27 27) u91 91),Z741,Z741⟩,⟨(R Z1621 u91 91),(R (R Z5679 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2328 109),Z6666,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,Z7426,(R u65 Z221 65)⟩,⟨Z1042,(R (R Z4997 u27 27) u91 91),Z1042,Z1042⟩,⟨(R Z1863 u52 52),Z5989,(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u113 Z2551 113),(R Z6824 u52 52),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z365,(R Z4124 u78 78),Z7594,Z365⟩,⟨(R u87 Z1196 87),(R Z5142 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2022,Z6222,Z2022,Z2022⟩,⟨(R u113 Z2928 113),Z6959,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z501,Z4516,(R (R Z7823 u52 52) u118 118),Z501⟩,⟨(R u60 Z1426 60),(R (R Z5443 u27 27) u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2212 43),Z6404,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3263,(R Z7178 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R Z7351 u16 16),(R u65 Z64 65)⟩,⟨Z808,Z4870,Z808,Z808⟩,⟨(R Z1672 u94 94),Z5717,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z267,Z3861,(R Z7449 u118 118),Z267⟩,⟨(R u30 Z1097 30),Z5023,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1883,Z6046,Z1883,Z1883⟩,⟨(R u113 Z2617 113),(R Z6858 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z387,(R Z4170 u78 78),(R Z7639 u118 118),Z387⟩,⟨(R u87 Z1230 87),(R Z5167 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2058,(R Z6270 u16 16),Z2058,Z2058⟩,⟨Z2999,(R Z6987 u52 52),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z551 107),Z4572,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1470 30),Z5475,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2234 107),Z6454,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3351,Z7227,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3679,(R (R Z7379 u16 16) u118 118),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4915 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,Z5760,Z1768,Z1768⟩,⟨Z2483,Z6758,Z2483,Z2483⟩⟩,⟨⟨Z296,(R Z3980 u78 78),(R (R Z7482 u52 52) u64 64),Z296⟩,⟨Z1114,(R Z5068 u78 78),Z1114,Z1114⟩,⟨(R u109 Z1931 109),(R Z6098 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z6895,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z403,(R (R Z4323 u27 27) u91 91),(R Z7677 u64 64),Z403⟩,⟨(R u30 Z1308 30),Z5238,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2082,Z6310,Z2082,Z2082⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7026 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z602,Z4738,Z602,Z602⟩,⟨Z1518,Z5600,Z1518,Z1518⟩,⟨(R u43 Z2251 43),(R Z6518 u118 118),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3417,(R (R Z7286 u52 52) u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R (R Z7315 u16 16) u52 52),(R u65 Z19 65)⟩,⟨(R u45 Z628 45),(R (R Z4801 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1588,(R (R Z5657 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u109 Z2316 109),Z6618,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z185,Z3759,(R Z7407 u118 118),Z185⟩,⟨(R (R Z986 u84 84) u91 91),Z4980,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u107 Z1819 107),Z5956,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),Z6800,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4075 u27 27) u91 91),(R (R Z7560 u52 52) u64 64),(R u87 Z342 87)⟩,⟨(R u87 Z1184 87),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1990 u118 118),Z6180,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u56 Z2843 56),Z6933,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z475,(R (R Z4480 u27 27) u91 91),Z7756,Z475⟩,⟨Z1342,Z5268,Z1342,Z1342⟩,⟨Z2175,Z6374,Z2175,Z2175⟩,⟨(R Z3236 u64 64),Z7131,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R Z7336 u16 16),(R u1 Z36 1)⟩,⟨(R Z749 u16 16),(R (R Z4848 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1636 30),(R (R Z5687 u27 27) u91 91),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2333 45),(R Z6677 u52 52),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3828,(R Z7430 u118 118),(R u65 Z231 65)⟩,⟨Z1067,Z5004,Z1067,Z1067⟩,⟨Z1869,Z5998,Z1869,Z1869⟩,⟨(R u113 Z2558 113),Z6833,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4142 u27 27) u78 78) u91 91),(R Z7611 u64 64),(R Z375 u16 16)⟩,⟨(R u87 Z1200 87),(R Z5149 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2046,(R Z6236 u16 16),Z2046,Z2046⟩,⟨Z2946,Z6965,Z2946,Z2946⟩⟩,⟨⟨(R Z508 u78 78),Z4536,(R Z7834 u52 52),(R Z508 u78 78)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5447 u27 27) u91 91),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u43 Z2218 43),Z6422,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 Z3306 126),(R Z7185 u16 16),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7356 u16 16),(R u65 Z68 65)⟩,⟨Z812,Z4878,Z812,Z812⟩,⟨(R Z1677 u94 94),Z5724,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6723,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z271,Z3866,(R Z7463 u52 52),Z271⟩,⟨Z1101,Z5036,Z1101,Z1101⟩,⟨Z1887,Z6054,Z1887,Z1887⟩,⟨(R (R Z2677 u84 84) u120 120),Z6871,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z391,(R (R Z4206 u27 27) u91 91),(R Z7648 u118 118),Z391⟩,⟨Z1254,(R Z5177 u78 78),Z1254,Z1254⟩,⟨Z2062,(R (R Z6278 u16 16) u118 118),Z2062,Z2062⟩,⟨(R u107 Z3042 107),(R Z6997 u118 118),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z579,Z4604,Z579,Z579⟩,⟨Z1477,Z5498,Z1477,Z1477⟩,⟨(R u107 Z2239 107),Z6470,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3376,Z7238,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R (R Z7384 u16 16) u118 118),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4924,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,Z5767,Z1772,Z1772⟩,⟨(R u49 Z2491 49),(R Z6766 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z300,(R (R Z4003 u27 27) u91 91),(R Z7487 u64 64),Z300⟩,⟨Z1127,(R Z5091 u78 78),Z1127,Z1127⟩,⟨Z1950,(R Z6108 u16 16),Z1950,Z1950⟩,⟨(R u56 Z2750 56),Z6905,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4348,(R (R Z7681 u52 52) u64 64),(R u1 Z414 1)⟩,⟨(R u30 Z1313 30),Z5246,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2090,Z6322,Z2090,Z2090⟩,⟨(R u109 Z3145 109),(R (R Z7030 u52 52) u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z606,Z4745,Z606,Z606⟩,⟨(R u30 Z1524 30),Z5607,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 Z2272 107),Z6542,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3433,(R Z7295 u16 16),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R (R Z7319 u16 16) u64 64),(R u65 Z23 65)⟩,⟨(R u109 Z660 109),Z4827,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1602,(R (R Z5664 u27 27) u91 91),Z1602,Z1602⟩,⟨(R u109 Z2320 109),(R Z6638 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3763,Z7412,(R Z191 u84 84)⟩,⟨(R u20 Z994 20),Z4986,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1833,Z5970,Z1833,Z1833⟩,⟨Z2522,(R Z6805 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z348,Z4079,Z7575,Z348⟩,⟨(R u87 Z1188 87),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z1994 u118 118),Z6190,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),Z6938,(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4492 u27 27) u91 91),(R (R Z7762 u52 52) u64 64),Z483⟩,⟨Z1349,Z5272,Z1349,Z1349⟩,⟨Z2195,(R Z6384 u52 52),Z2195,Z2195⟩,⟨Z3242,(R Z7158 u52 52),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,(R Z7340 u16 16),(R u1 Z40 1)⟩,⟨Z755,Z4858,Z755,Z755⟩,⟨Z1658,(R (R Z5697 u27 27) u91 91),Z1658,Z1658⟩,⟨(R u109 Z2356 109),(R (R Z6688 u52 52) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,Z7438,(R u65 Z239 65)⟩,⟨(R u87 Z1072 87),Z5011,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1875,Z6008,Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z6841,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4148 u78 78),(R Z7618 u52 52),(R Z379 u16 16)⟩,⟨Z1215,(R Z5156 u78 78),Z1215,Z1215⟩,⟨Z2050,(R Z6244 u16 16),Z2050,Z2050⟩,⟨(R Z2971 u62 62),Z6972,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z512,Z4558,(R Z7841 u64 64),Z512⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),Z5455,(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,⟨(R u43 Z2225 43),(R Z6434 u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3641,(R Z7360 u16 16),Z87⟩,⟨Z822,(R Z4906 u78 78),Z822,Z822⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5737,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),(R Z6730 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z277,Z3881,(R Z7470 u118 118),Z277⟩,⟨Z1105,(R Z5058 u78 78),Z1105,Z1105⟩,⟨(R u45 Z1892 45),Z6064,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z6875 u52 52),Z2681,Z2681⟩⟩,⟨⟨Z395,Z4221,(R Z7662 u52 52),Z395⟩,⟨Z1286,(R (R Z5210 u27 27) u91 91),Z1286,Z1286⟩,⟨(R u56 Z2066 56),(R (R Z6289 u16 16) u64 64),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7012 u118 118),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4648,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1507,(R (R Z5589 u27 27) u91 91),Z1507,Z1507⟩,⟨(R u43 Z2243 43),Z6482,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3392,(R Z7252 u52 52),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3712,(R (R (R Z7388 u16 16) u52 52) u118 118),(R u20 Z157 20)⟩,⟨Z883,Z4928,Z883,Z883⟩,⟨Z1778,Z5774,Z1778,Z1778⟩,⟨(R u49 Z2505 49),(R (R Z6774 u16 16) u52 52),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z315,Z4012,(R Z7511 u64 64),Z315⟩,⟨(R (R Z1145 u94 94) u118 118),(R Z5095 u78 78),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1960,Z6120,Z1960,Z1960⟩,⟨(R u56 Z2790 56),(R Z6917 u16 16),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4424 u27 27) u91 91),(R Z7692 u52 52),(R u65 Z440 65)⟩,⟨(R u30 Z1318 30),(R (R Z5250 u27 27) u91 91),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R Z2099 u120 120),(R Z6334 u118 118),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u126 Z3185 126),(R Z7058 u16 16),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z610,(R (R (R Z4756 u27 27) u78 78) u91 91),Z610,Z610⟩,⟨(R u30 Z1531 30),Z5611,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2299 45),(R Z6552 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3439,(R Z7301 u16 16),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R (R Z7306 u16 16) u64 64),(R u1 Z4 1)⟩,⟨Z615,(R Z4761 u78 78),Z615,Z615⟩,⟨(R (R u30 Z1542 30) u62 62),Z5638,(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u45 Z2309 45),Z6562,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z163,Z3724,(R (R Z7393 u16 16) u118 118),Z163⟩,⟨(R Z930 u84 84),Z4953,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1784,Z5797,Z1784,Z1784⟩,⟨(R u113 Z2510 113),Z6781,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z331,Z4046,Z7528,Z331⟩,⟨(R u87 Z1177 87),(R Z5117 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1969,(R Z6154 u118 118),Z1969,Z1969⟩,⟨(R u87 Z2828 87),(R Z6925 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z460,Z4468,(R Z7711 u64 64),Z460⟩,⟨(R u30 Z1325 30),Z5258,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6348 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R (R Z3208 u94 94) u118 118) 126),Z7070,(R u126 (R (R Z3208 u94 94) u118 118) 126),(R u126 (R (R Z3208 u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,(R Z7326 u16 16),(R u65 Z28 65)⟩,⟨(R u30 Z688 30),(R (R Z4838 u27 27) u91 91),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u87 Z1613 87),(R (R Z5673 u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2325 109),(R Z6660 u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R Z7419 u118 118),(R u1 Z200 1)⟩,⟨(R u20 Z1003 20),(R (R Z4994 u27 27) u91 91),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1860 u52 52),Z5982,(R Z1860 u52 52),(R Z1860 u52 52)⟩,⟨(R u49 Z2531 49),(R Z6817 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z359,Z4100,Z7589,Z359⟩,⟨(R u87 Z1193 87),(R Z5139 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2018,Z6210,Z2018,Z2018⟩,⟨(R u49 Z2902 49),Z6947,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z495,(R (R Z4510 u27 27) u91 91),(R (R Z7814 u64 64) u118 118),Z495⟩,⟨(R Z1358 u94 94),Z5298,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2204,Z6394,Z2204,Z2204⟩,⟨Z3260,(R Z7174 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3608,(R (R Z7348 u16 16) u52 52),(R u1 Z45 1)⟩,⟨Z774,Z4867,Z774,Z774⟩,⟨Z1669,Z5711,Z1669,Z1669⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6708 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z262,Z3858,(R Z7443 u64 64),Z262⟩,⟨Z1093,Z5016,Z1093,Z1093⟩,⟨Z1880,Z6034,Z1880,Z1880⟩,⟨(R u113 Z2613 113),Z6846,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z384,(R Z4162 u78 78),(R Z7631 u64 64),Z384⟩,⟨(R u56 (R u20 Z1220 20) 56),(R Z5164 u78 78),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u56 Z2055 56),(R Z6256 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 Z2991 126),Z6979,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4569,(R (R Z7850 u64 64) u118 118),(R u107 Z542 107)⟩,⟨Z1466,Z5463,Z1466,Z1466⟩,⟨(R u107 Z2230 107),(R Z6448 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3327,(R Z7201 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R (R Z7376 u16 16) u64 64),(R u65 Z115 65)⟩,⟨(R Z827 u78 78),(R Z4912 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1754,Z5754,Z1754,Z1754⟩,⟨Z2480,Z6742,Z2480,Z2480⟩⟩,⟨⟨Z292,Z3886,(R (R Z7479 u52 52) u118 118),Z292⟩,⟨Z1111,(R Z5065 u78 78),Z1111,Z1111⟩,⟨(R u109 Z1924 109),(R Z6086 u118 118),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),Z6889,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z400,Z4252,(R Z7669 u118 118),Z400⟩,⟨Z1305,(R (R Z5235 u27 27) u91 91),Z1305,Z1305⟩,⟨Z2077,Z6302,Z2077,Z2077⟩,⟨(R u45 Z3119 45),(R Z7022 u52 52),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z596,Z4708,Z596,Z596⟩,⟨(R Z1515 u94 94),(R (R Z5597 u27 27) u91 91),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6506,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3401,(R Z7278 u52 52),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3464,(R Z7310 u16 16),(R u1 Z9 1)⟩,⟨(R u45 Z622 45),(R (R Z4772 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1575,(R (R Z5654 u27 27) u91 91),Z1575,Z1575⟩,⟨(R u109 Z2313 109),(R Z6610 u52 52),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z178,Z3739,Z7399,Z178⟩,⟨Z934,Z4959,Z934,Z934⟩,⟨(R u43 Z1801 43),Z5842,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2514 113),(R Z6789 u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z335,Z4056,(R Z7556 u64 64),Z335⟩,⟨(R u87 Z1181 87),(R Z5121 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1982,(R Z6170 u16 16),Z1982,Z1982⟩,⟨(R u87 Z2832 87),(R Z6930 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z470,(R (R Z4474 u27 27) u91 91),(R Z7749 u52 52),Z470⟩,⟨Z1336,Z5262,Z1336,Z1336⟩,⟨Z2155,Z6362,Z2155,Z2155⟩,⟨(R Z3232 u64 64),Z7112,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R Z7332 u16 16),(R u65 Z32 65)⟩,⟨(R Z746 u16 16),(R (R Z4842 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1625,(R (R Z5681 u27 27) u91 91),Z1625,Z1625⟩,⟨Z2329,(R Z6670 u64 64),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z225 65),Z3817,Z7427,(R u65 Z225 65)⟩,⟨(R Z1063 u23 23),(R (R Z5001 u27 27) u91 91),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1864,Z5990,Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R Z6825 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z366,(R Z4131 u78 78),(R Z7596 u64 64),Z366⟩,⟨(R u87 Z1197 87),(R Z5143 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2038,Z6226,Z2038,Z2038⟩,⟨(R u113 Z2934 113),Z6960,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,Z4518,(R (R Z7826 u52 52) u64 64),Z505⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z5444 u27 27) u91 91),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u43 Z2213 43),Z6406,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3293 126),(R Z7182 u16 16),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R (R Z7352 u16 16) u64 64),(R u65 Z65 65)⟩,⟨Z809,Z4871,Z809,Z809⟩,⟨(R Z1673 u94 94),Z5718,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6716,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z268,Z3862,Z7450,Z268⟩,⟨Z1098,Z5024,Z1098,Z1098⟩,⟨Z1884,Z6048,Z1884,Z1884⟩,⟨Z2626,Z6863,Z2626,Z2626⟩⟩,⟨⟨Z388,(R Z4172 u78 78),Z7640,Z388⟩,⟨(R u87 Z1235 87),(R Z5171 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2059 56),(R Z6272 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z6988 u118 118),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4586,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1471 30),Z5480,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2235 107),Z6456,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3359,Z7228,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,(R Z7380 u16 16),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4916 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,Z5761,Z1769,Z1769⟩,⟨Z2484,(R Z6763 u64 64),Z2484,Z2484⟩⟩,⟨⟨(R Z297 u78 78),Z3998,(R Z7483 u118 118),(R Z297 u78 78)⟩,⟨(R u30 Z1115 30),(R Z5072 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1939,(R Z6100 u64 64),Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R Z6896 u52 52),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z404,(R (R Z4324 u27 27) u91 91),(R (R Z7678 u52 52) u118 118),Z404⟩,⟨Z1310,Z5239,Z1310,Z1310⟩,⟨Z2084,Z6312,Z2084,Z2084⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7027 u52 52) u118 118),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z603,(R (R Z4739 u27 27) u91 91),Z603,Z603⟩,⟨(R u30 Z1520 30),Z5601,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6522,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3418,(R Z7291 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7316 u16 16) u118 118),(R u65 Z20 65)⟩,⟨(R u45 Z634 45),Z4802,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5658 u27 27) u91 91),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2317 109),Z6622,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3760,Z7408,(R Z188 u84 84)⟩,⟨(R u20 Z990 20),Z4981,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u107 Z1827 107),Z5962,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),(R Z6801 u52 52),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4076 u27 27) u91 91),Z7572,(R u87 Z343 87)⟩,⟨(R u87 Z1185 87),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1991,Z6182,Z1991,Z1991⟩,⟨(R u56 Z2844 56),Z6934,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z477,(R (R Z4484 u27 27) u91 91),(R Z7758 u64 64),Z477⟩,⟨Z1343,Z5269,Z1343,Z1343⟩,⟨Z2176,Z6376,Z2176,Z2176⟩,⟨Z3237,(R Z7132 u52 52),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R Z7337 u16 16),(R u1 Z37 1)⟩,⟨Z751,Z4849,Z751,Z751⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5688 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),(R Z6680 u52 52),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,Z7432,(R u65 Z232 65)⟩,⟨(R Z1068 u23 23),Z5005,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1870,Z6000,Z1870,Z1870⟩,⟨(R Z2574 u118 118),(R Z6834 u52 52),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z376,(R (R (R Z4143 u27 27) u78 78) u91 91),(R Z7613 u52 52),Z376⟩,⟨Z1201,(R Z5150 u78 78),Z1201,Z1201⟩,⟨Z2047,(R Z6238 u16 16),Z2047,Z2047⟩,⟨(R u60 Z2949 60),(R Z6966 u52 52),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z509,Z4550,(R Z7835 u52 52),Z509⟩,⟨(R u60 Z1432 60),(R (R Z5448 u27 27) u91 91),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2222 43),Z6426,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7186 u16 16),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R (R Z7357 u16 16) u52 52),(R u65 Z69 65)⟩,⟨Z813,Z4884,Z813,Z813⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5725,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6725,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z272,Z3868,(R Z7464 u118 118),Z272⟩,⟨Z1102,Z5041,Z1102,Z1102⟩,⟨Z1888,Z6056,Z1888,Z1888⟩,⟨(R (R Z2678 u84 84) u124 124),Z6872,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z392,(R (R Z4208 u27 27) u91 91),Z7649,Z392⟩,⟨(R Z1275 u27 27),(R Z5178 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u56 Z2063 56),(R (R Z6280 u16 16) u118 118),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7000 u64 64),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4620,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1503,Z5502,Z1503,Z1503⟩,⟨(R u107 Z2240 107),(R Z6476 u52 52),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3378,Z7242,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R Z7385 u16 16),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4925 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1773,Z5768,Z1773,Z1773⟩,⟨(R u49 Z2495 49),(R Z6767 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z302,(R (R Z4004 u27 27) u91 91),Z7502,Z302⟩,⟨Z1133,(R Z5092 u78 78),Z1133,Z1133⟩,⟨Z1955,Z6110,Z1955,Z1955⟩,⟨(R Z2759 u62 62),Z6911,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z429,Z4365,(R Z7683 u118 118),Z429⟩,⟨(R u30 Z1314 30),(R (R Z5247 u27 27) u91 91),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2093,Z6326,Z2093,Z2093⟩,⟨(R u109 Z3147 109),(R Z7032 u118 118),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z607,Z4750,Z607,Z607⟩,⟨(R u30 Z1525 30),Z5608,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2273 107),Z6544,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3434,(R Z7296 u16 16),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7320 u16 16),(R u65 Z24 65)⟩,⟨(R u109 Z663 109),Z4828,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1606 87),(R (R Z5665 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2321 109),(R Z6650 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3764,Z7413,(R Z192 u84 84)⟩,⟨(R u20 Z995 20),Z4990,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1837,Z5972,Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6808,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z353,Z4082,(R Z7577 u64 64),Z353⟩,⟨(R u87 Z1189 87),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1995 u118 118),Z6194,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6940,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4493 u27 27) u91 91),(R Z7763 u118 118),Z484⟩,⟨Z1353,Z5276,Z1353,Z1353⟩,⟨Z2197,(R Z6386 u118 118),Z2197,Z2197⟩,⟨Z3244,(R (R Z7166 u52 52) u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R (R Z7342 u16 16) u64 64),(R u1 Z41 1)⟩,⟨Z756,Z4859,Z756,Z756⟩,⟨Z1659,(R (R Z5701 u27 27) u91 91),Z1659,Z1659⟩,⟨(R u109 Z2357 109),(R Z6690 u118 118),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z244,Z3842,(R Z7439 u52 52),Z244⟩,⟨Z1076,Z5012,Z1076,Z1076⟩,⟨Z1876,(R Z6012 u52 52),Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z6842,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z380,(R Z4152 u78 78),(R Z7619 u118 118),Z380⟩,⟨(R u56 Z1216 56),(R Z5157 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2051,(R Z6246 u16 16),Z2051,Z2051⟩,⟨(R u126 Z2978 126),Z6975,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4560,(R Z7842 u64 64),(R u43 Z519 43)⟩,⟨(R (R Z1462 u91 91) u124 124),Z5456,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2226 107),Z6438,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3321,Z7192,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3653,(R (R Z7361 u16 16) u64 64),Z88⟩,⟨Z823,(R Z4908 u78 78),Z823,Z823⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5738,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6732 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z283,Z3882,(R Z7473 u64 64),Z283⟩,⟨(R u30 Z1106 30),(R Z5060 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u45 Z1898 45),Z6074,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2682 49),(R Z6876 u52 52),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z396,Z4224,(R Z7663 u118 118),Z396⟩,⟨Z1287,Z5211,Z1287,Z1287⟩,⟨Z2067,(R (R Z6292 u16 16) u64 64),Z2067,Z2067⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7015 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4656,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1509,(R (R Z5590 u27 27) u91 91),Z1509,Z1509⟩,⟨(R u43 Z2244 43),(R Z6490 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3394,Z7255,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3715,(R (R Z7389 u16 16) u52 52),(R u20 Z158 20)⟩,⟨Z908,Z4929,Z908,Z908⟩,⟨Z1779,Z5778,Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R (R Z6775 u16 16) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z318,Z4016,(R Z7517 u52 52),Z318⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z5096 u78 78),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1962,Z6122,Z1962,Z1962⟩,⟨(R u56 Z2792 56),(R Z6918 u16 16),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4426,Z7694,(R u65 Z446 65)⟩,⟨(R u30 Z1319 30),(R (R Z5251 u27 27) u91 91),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R Z2100 u120 120),(R Z6336 u118 118),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u126 Z3196 126),(R Z7062 u16 16),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z611,(R Z4757 u78 78),Z611,Z611⟩,⟨(R u30 Z1533 30),Z5612,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2300 45),(R Z6554 u118 118),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3451,(R (R Z7302 u16 16) u52 52),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R Z7307 u16 16),(R u1 Z5 1)⟩,⟨Z616,(R Z4763 u78 78),Z616,Z616⟩,⟨(R (R u30 Z1544 30) u62 62),Z5642,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u45 Z2310 45),(R Z6568 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z172,Z3733,(R (R (R Z7394 u16 16) u64 64) u118 118),Z172⟩,⟨(R Z931 u84 84),(R (R Z4954 u27 27) u91 91),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u43 Z1789 43),Z5802,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),Z6783,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4048,(R Z7530 u64 64),(R u87 Z332 87)⟩,⟨(R u87 Z1178 87),(R Z5118 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1970,Z6158,Z1970,Z1970⟩,⟨(R u87 Z2829 87),(R Z6926 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z463,(R (R Z4470 u27 27) u91 91),(R Z7718 u52 52),Z463⟩,⟨(R u30 Z1326 30),Z5259,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6350,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R (R Z3209 u94 94) u118 118) 126),(R Z7081 u64 64),(R u126 (R (R Z3209 u94 94) u118 118) 126),(R u126 (R (R Z3209 u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3512,(R (R Z7327 u16 16) u52 52),(R u65 Z29 65)⟩,⟨(R Z693 u16 16),(R (R Z4839 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1614,(R (R Z5674 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u109 Z2326 109),Z6662,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R Z7422 u64 64),(R u1 Z201 1)⟩,⟨(R u20 Z1006 20),(R (R Z4995 u27 27) u91 91),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1861 u52 52),Z5984,(R Z1861 u52 52),(R Z1861 u52 52)⟩,⟨(R u49 Z2532 49),Z6819,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z360,Z4104,(R Z7592 u52 52),Z360⟩,⟨(R u87 Z1194 87),(R Z5140 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2020,(R Z6214 u52 52),Z2020,Z2020⟩,⟨(R u113 Z2921 113),(R Z6954 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,(R (R Z4511 u27 27) u91 91),(R Z7818 u52 52),Z499⟩,⟨(R Z1359 u94 94),Z5302,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2205,(R Z6400 u64 64),Z2205,Z2205⟩,⟨Z3261,(R Z7176 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R (R Z7349 u16 16) u118 118),(R u65 Z62 65)⟩,⟨Z775,Z4868,Z775,Z775⟩,⟨Z1670,Z5712,Z1670,Z1670⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6712 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z263,Z3859,Z7447,Z263⟩,⟨Z1095,Z5020,Z1095,Z1095⟩,⟨Z1881,(R Z6038 u16 16),Z1881,Z1881⟩,⟨(R u113 Z2614 113),(R Z6847 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z385,(R Z4166 u78 78),Z7633,Z385⟩,⟨(R u56 Z1221 56),(R Z5165 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2056,(R Z6264 u16 16),Z2056,Z2056⟩,⟨Z2992,Z6980,Z2992,Z2992⟩⟩,⟨⟨(R u107 Z545 107),Z4570,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1467 30),Z5473,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2232 107),Z6450,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3328,(R Z7214 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R Z7377 u16 16),(R u65 Z116 65)⟩,⟨Z828,(R Z4913 u78 78),Z828,Z828⟩,⟨Z1755,Z5755,Z1755,Z1755⟩,⟨Z2481,(R Z6747 u64 64),Z2481,Z2481⟩⟩,⟨⟨(R Z294 u78 78),Z3976,(R Z7480 u52 52),(R Z294 u78 78)⟩,⟨(R u30 Z1112 30),(R Z5066 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u109 Z1925 109),Z6090,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),Z6891,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z401,(R (R Z4321 u27 27) u91 91),(R Z7673 u52 52),Z401⟩,⟨(R Z1306 u91 91),Z5236,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2079,Z6304,Z2079,Z2079⟩,⟨(R u45 Z3121 45),(R Z7023 u118 118),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z597,Z4734,Z597,Z597⟩,⟨(R Z1516 u94 94),Z5598,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2249 43),Z6510,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3412,(R Z7282 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R Z7313 u16 16),(R u1 Z12 1)⟩,⟨(R u45 Z625 45),Z4773,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1576,(R (R Z5655 u27 27) u91 91),Z1576,Z1576⟩,⟨(R u109 Z2314 109),(R Z6612 u52 52),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z180,Z3756,Z7405,Z180⟩,⟨(R (R Z962 u23 23) u27 27),Z4965,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u107 Z1815 107),Z5856,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),Z6790,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4064,(R (R Z7557 u52 52) u118 118),(R u87 Z336 87)⟩,⟨(R u87 Z1182 87),(R Z5122 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1984,Z6174,Z1984,Z1984⟩,⟨(R u87 Z2833 87),(R (R Z6931 u16 16) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z471,(R (R Z4475 u27 27) u91 91),(R Z7754 u52 52),Z471⟩,⟨Z1337,Z5263,Z1337,Z1337⟩,⟨Z2169,Z6364,Z2169,Z2169⟩,⟨(R Z3234 u64 64),(R Z7114 u118 118),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R Z7333 u16 16),(R u65 Z34 65)⟩,⟨(R Z747 u16 16),(R (R Z4843 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1626 30),(R (R Z5682 u27 27) u91 91),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2330 45),(R Z6672 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,Z7428,(R u65 Z226 65)⟩,⟨(R Z1064 u23 23),Z5002,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1866,Z5991,Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z6828 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z369,(R Z4132 u78 78),(R Z7607 u52 52),Z369⟩,⟨(R u87 Z1198 87),(R Z5147 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2043,(R Z6232 u64 64),Z2043,Z2043⟩,⟨(R u113 Z2937 113),Z6961,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4520,(R (R Z7829 u64 64) u118 118),(R Z506 u78 78)⟩,⟨(R u60 Z1429 60),(R (R Z5445 u27 27) u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2214 43),Z6410,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3294 126),(R (R Z7183 u16 16) u52 52),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z7354 u16 16),(R u65 Z66 65)⟩,⟨Z810,Z4875,Z810,Z810⟩,⟨(R Z1674 u94 94),Z5719,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6719,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z269,Z3863,Z7451,Z269⟩,⟨Z1099,Z5028,Z1099,Z1099⟩,⟨Z1885,Z6050,Z1885,Z1885⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6869 u52 52),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z389,(R Z4186 u78 78),Z7646,Z389⟩,⟨Z1241,(R Z5172 u78 78),Z1241,Z1241⟩,⟨Z2060,(R (R Z6274 u16 16) u52 52),Z2060,Z2060⟩,⟨(R u60 (R u43 Z3007 43) 60),Z6995,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z565,Z4588,Z565,Z565⟩,⟨(R u30 Z1474 30),Z5487,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2237 107),Z6464,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3372,(R Z7233 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R (R Z7382 u16 16) u64 64),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4920 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z5762,Z1770,Z1770⟩,⟨Z2485,(R Z6764 u16 16),Z2485,Z2485⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4001 u27 27) u91 91),(R Z7484 u118 118),(R Z298 u78 78)⟩,⟨Z1122,(R Z5089 u78 78),Z1122,Z1122⟩,⟨Z1943,Z6102,Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z6900 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z405,Z4326,(R Z7679 u52 52),Z405⟩,⟨Z1311,Z5240,Z1311,Z1311⟩,⟨Z2086,Z6318,Z2086,Z2086⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7028 u52 52),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z604,Z4740,Z604,Z604⟩,⟨(R u30 Z1521 30),Z5602,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2269 107),Z6538,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3420,(R Z7293 u16 16),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R Z7317 u16 16),(R u65 Z21 65)⟩,⟨(R u109 Z657 109),Z4804,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1600 87),(R (R Z5662 u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2318 109),(R Z6628 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z189,Z3761,(R Z7410 u64 64),Z189⟩,⟨(R u20 Z991 20),Z4982,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u107 Z1828 107),(R Z5966 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2520 113),(R Z6802 u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4077,(R Z7573 u52 52),(R u87 Z345 87)⟩,⟨(R u87 Z1186 87),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1992 u118 118),Z6186,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R u56 Z2850 56),Z6935,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z478,(R (R Z4488 u27 27) u91 91),(R (R Z7759 u52 52) u118 118),Z478⟩,⟨Z1347,Z5270,Z1347,Z1347⟩,⟨Z2177,Z6378,Z2177,Z2177⟩,⟨Z3238,(R Z7136 u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,(R (R Z7338 u16 16) u52 52),(R u1 Z38 1)⟩,⟨Z752,Z4851,Z752,Z752⟩,⟨Z1656,(R (R Z5692 u27 27) u91 91),Z1656,Z1656⟩,⟨(R u45 Z2336 45),(R (R Z6685 u52 52) u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R Z7433 u64 64),(R u65 Z233 65)⟩,⟨(R u87 Z1070 87),Z5006,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1873,Z6002,Z1873,Z1873⟩,⟨Z2575,(R Z6838 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4144 u27 27) u78 78) u91 91),(R Z7614 u118 118),(R Z377 u16 16)⟩,⟨(R u20 Z1213 20),(R Z5151 u78 78),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2048,(R Z6240 u16 16),Z2048,Z2048⟩,⟨(R u60 Z2960 60),(R Z6967 u118 118),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4554,(R (R Z7836 u52 52) u64 64),(R Z510 u78 78)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5449 u27 27) u91 91),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u43 Z2223 43),Z6428,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3317,(R (R Z7187 u16 16) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R (R Z7358 u16 16) u118 118),(R u65 Z70 65)⟩,⟨Z820,Z4897,Z820,Z820⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5731,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2435,(R Z6726 u52 52),Z2435,Z2435⟩⟩,⟨⟨Z273,Z3875,(R Z7467 u64 64),Z273⟩,⟨(R u30 Z1103 30),Z5042,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1889,Z6058,Z1889,Z1889⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z6873 u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z393,Z4214,(R Z7651 u64 64),Z393⟩,⟨(R Z1276 u27 27),(R Z5182 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2064,(R Z6282 u16 16),Z2064,Z2064⟩,⟨(R u60 Z3056 60),Z7010,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4632,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1504,(R (R Z5587 u27 27) u91 91),Z1504,Z1504⟩,⟨(R u107 Z2241 107),(R Z6478 u118 118),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3380,Z7246,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3708,(R Z7386 u16 16),Z139⟩,⟨(R u113 (R u65 Z875 65) 113),Z4926,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,Z5769,Z1774,Z1774⟩,⟨(R u49 Z2496 49),(R Z6769 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z305,Z4006,Z7506,Z305⟩,⟨(R Z1142 u94 94),(R Z5093 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1956,Z6114,Z1956,Z1956⟩,⟨Z2787,(R Z6912 u52 52),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4368,(R (R Z7684 u64 64) u118 118),(R u65 Z434 65)⟩,⟨Z1316,(R (R Z5248 u27 27) u91 91),Z1316,Z1316⟩,⟨(R Z2096 u120 120),(R Z6330 u52 52),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u109 Z3150 109),(R (R Z7033 u64 64) u118 118),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z608,(R Z4751 u78 78),Z608,Z608⟩,⟨(R u30 Z1527 30),Z5609,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u107 Z2275 107),Z6546,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3436,(R Z7297 u16 16),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7321 u16 16),(R u65 Z25 65)⟩,⟨(R u109 Z664 109),Z4831,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1607 87),(R (R Z5666 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2322 109),(R Z6652 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3769,Z7416,(R Z193 u84 84)⟩,⟨(R u20 Z997 20),(R (R Z4991 u27 27) u91 91),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1841,Z5974,Z1841,Z1841⟩,⟨(R u49 Z2528 49),Z6812,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z354,Z4084,(R Z7583 u52 52),Z354⟩,⟨(R u87 Z1190 87),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2006,Z6196,Z2006,Z2006⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z6941 u52 52),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨Z485,(R (R Z4495 u27 27) u91 91),(R Z7803 u52 52),Z485⟩,⟨(R Z1354 u94 94),Z5284,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2201,(R Z6388 u118 118),Z2201,Z2201⟩,⟨Z3246,(R (R Z7169 u64 64) u118 118),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3598,(R Z7343 u16 16),(R u1 Z42 1)⟩,⟨Z758,Z4860,Z758,Z758⟩,⟨Z1660,Z5708,Z1660,Z1660⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6694 u118 118),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z247,Z3847,(R Z7440 u118 118),Z247⟩,⟨Z1077,Z5013,Z1077,Z1077⟩,⟨Z1877,(R Z6014 u118 118),Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R Z6843 u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z381,(R Z4156 u78 78),(R Z7622 u64 64),Z381⟩,⟨(R u56 Z1217 56),(R Z5158 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2052 56),(R Z6248 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u126 Z2979 126),Z6976,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u43 Z521 43),Z4562,(R (R Z7843 u52 52) u118 118),(R u43 Z521 43)⟩,⟨(R (R (R Z1463 u84 84) u91 91) u124 124),Z5457,(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z1463 u84 84) u91 91) u124 124)⟩,⟨(R u107 Z2227 107),Z6440,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3322,Z7196,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R Z7371 u16 16),(R u1 Z89 1)⟩,⟨(R Z824 u78 78),(R (R (R Z4909 u27 27) u78 78) u91 91),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1731,Z5742,Z1731,Z1731⟩,⟨(R (R Z2459 u16 16) u64 64),Z6736,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z285,Z3883,(R Z7474 u52 52),Z285⟩,⟨Z1107,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1107,Z1107⟩,⟨(R u45 Z1899 45),Z6078,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2687 49),(R (R Z6877 u52 52) u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z397,Z4226,(R Z7666 u64 64),Z397⟩,⟨(R Z1301 u91 91),Z5213,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u56 Z2068 56),Z6294,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7016,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z592,Z4674,Z592,Z592⟩,⟨Z1510,(R (R Z5591 u27 27) u91 91),Z1510,Z1510⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6492 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3395,(R Z7256 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z159,Z3716,(R (R Z7390 u16 16) u52 52),Z159⟩,⟨Z926,Z4930,Z926,Z926⟩,⟨Z1780,Z5782,Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R Z6776 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z326 u23 23),Z4020,Z7525,(R Z326 u23 23)⟩,⟨(R (R Z1147 u94 94) u118 118),(R Z5101 u78 78),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1965,Z6126,Z1965,Z1965⟩,⟨(R u56 Z2793 56),(R Z6919 u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4429,Z7695,(R u65 Z449 65)⟩,⟨(R u30 Z1320 30),(R (R Z5252 u27 27) u91 91),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R Z2101 u120 120),Z6338,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u126 (R Z3205 u118 118) 126),(R (R Z7063 u16 16) u52 52),(R u126 (R Z3205 u118 118) 126),(R u126 (R Z3205 u118 118) 126)⟩⟩,⟨⟨Z612,(R Z4758 u78 78),Z612,Z612⟩,⟨(R u30 Z1536 30),Z5616,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2301 45),(R Z6556 u118 118),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3452,(R (R Z7303 u16 16) u118 118),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3462,(R Z7308 u16 16),(R u1 Z7 1)⟩,⟨Z617,(R Z4767 u78 78),Z617,Z617⟩,⟨(R (R u30 Z1545 30) u62 62),Z5646,(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u45 Z2311 45),Z6602,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z174,Z3735,(R (R Z7396 u16 16) u64 64),Z174⟩,⟨(R Z932 u84 84),Z4955,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u43 Z1792 43),Z5818,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2512 113),Z6787,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z333,(R Z4052 u78 78),(R Z7541 u52 52),Z333⟩,⟨(R u87 Z1179 87),(R Z5119 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1973,Z6160,Z1973,Z1973⟩,⟨Z2830,(R (R Z6927 u16 16) u52 52),Z2830,Z2830⟩⟩,⟨⟨Z466,(R (R Z4472 u27 27) u91 91),Z7742,Z466⟩,⟨Z1327,Z5260,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6356,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u118 118) 126),(R Z7094 u64 64),(R u126 (R (R Z3210 u94 94) u118 118) 126),(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3515,(R (R Z7328 u16 16) u118 118),(R u65 Z30 65)⟩,⟨Z724,(R (R Z4840 u27 27) u91 91),Z724,Z724⟩,⟨(R u87 Z1618 87),(R (R Z5675 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2327 109),Z6664,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3813,Z7424,(R u1 Z206 1)⟩,⟨(R (R u20 Z1015 20) u52 52),(R (R Z4996 u27 27) u91 91),(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R Z1862 u52 52),Z5986,(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u113 Z2550 113),Z6823,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z363,Z4120,(R Z7593 u118 118),Z363⟩,⟨(R u87 Z1195 87),(R Z5141 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2021,(R Z6218 u118 118),Z2021,Z2021⟩,⟨(R u113 Z2924 113),(R Z6958 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z500,(R (R Z4512 u27 27) u91 91),(R Z7819 u118 118),Z500⟩,⟨Z1413,(R (R Z5431 u27 27) u91 91),Z1413,Z1413⟩,⟨Z2206,Z6402,Z2206,Z2206⟩,⟨Z3262,(R Z7177 u16 16),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R Z7350 u16 16),(R u65 Z63 65)⟩,⟨Z776,Z4869,Z776,Z776⟩,⟨Z1671,Z5716,Z1671,Z1671⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6713,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z265,Z3860,(R Z7448 u52 52),Z265⟩,⟨Z1096,Z5022,Z1096,Z1096⟩,⟨Z1882,(R Z6040 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2616 113),Z6857,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,(R Z4168 u78 78),(R Z7638 u52 52),Z386⟩,⟨(R u87 Z1229 87),(R Z5166 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u56 Z2057 56),(R Z6266 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2996 u124 124),(R Z6981 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4571,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1468 30),Z5474,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2233 107),Z6452,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3339,(R Z7226 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R (R Z7378 u16 16) u52 52),(R u65 Z117 65)⟩,⟨(R Z829 u78 78),(R Z4914 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1756,Z5756,Z1756,Z1756⟩,⟨Z2482,Z6754,Z2482,Z2482⟩⟩,⟨⟨(R Z295 u78 78),(R Z3979 u78 78),(R Z7481 u52 52),(R Z295 u78 78)⟩,⟨(R u30 Z1113 30),(R Z5067 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u109 Z1930 109),Z6094,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z6893,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z402,(R (R Z4322 u27 27) u91 91),(R Z7674 u118 118),Z402⟩,⟨Z1307,Z5237,Z1307,Z1307⟩,⟨Z2080,Z6306,Z2080,Z2080⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7025,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z599,Z4736,Z599,Z599⟩,⟨(R Z1517 u94 94),Z5599,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6514 u52 52),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3415,(R Z7285 u52 52),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R Z7314 u16 16),(R u1 Z18 1)⟩,⟨(R u45 Z627 45),Z4774,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1582,(R (R Z5656 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u109 Z2315 109),(R Z6614 u118 118),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z182,Z3758,(R Z7406 u52 52),Z182⟩,⟨(R u87 Z981 87),(R (R Z4979 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1818 107),Z5954,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),(R Z6792 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4073 u27 27) u91 91),(R Z7558 u52 52),(R u87 Z340 87)⟩,⟨(R u87 Z1183 87),(R Z5126 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1987,Z6178,Z1987,Z1987⟩,⟨(R Z2834 u120 120),Z6932,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z472,(R (R Z4476 u27 27) u91 91),(R Z7755 u118 118),Z472⟩,⟨Z1341,Z5267,Z1341,Z1341⟩,⟨Z2173,Z6372,Z2173,Z2173⟩,⟨(R Z3235 u64 64),(R Z7117 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3522,(R Z7335 u16 16),Z35⟩,⟨(R Z748 u16 16),(R (R Z4844 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1627 30),(R (R Z5686 u27 27) u91 91),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2331 45),(R (R Z6674 u52 52) u118 118),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R Z7429 u52 52),(R u65 Z227 65)⟩,⟨(R Z1065 u23 23),Z5003,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1867,Z5992,Z1867,Z1867⟩,⟨(R u113 Z2557 113),Z6829,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z372,(R Z4138 u78 78),(R Z7608 u118 118),Z372⟩,⟨(R u87 Z1199 87),(R Z5148 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2044,(R Z6234 u16 16),Z2044,Z2044⟩,⟨Z2942,Z6963,Z2942,Z2942⟩⟩,⟨⟨(R Z507 u78 78),Z4526,(R (R Z7833 u52 52) u118 118),(R Z507 u78 78)⟩,⟨(R u20 Z1430 20),(R (R Z5446 u27 27) u91 91),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u43 Z2216 43),Z6418,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3300,(R (R Z7184 u16 16) u118 118),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R Z7355 u16 16),(R u65 Z67 65)⟩,⟨Z811,Z4876,Z811,Z811⟩,⟨(R Z1675 u94 94),Z5720,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6721,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z270,Z3864,(R Z7452 u64 64),Z270⟩,⟨(R u30 Z1100 30),Z5035,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1886,Z6052,Z1886,Z1886⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6870 u118 118),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z390,(R Z4188 u78 78),(R Z7647 u52 52),Z390⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5173 u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 Z2061 56),(R (R Z6276 u16 16) u52 52),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u107 Z3037 107),(R Z6996 u52 52),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z573,Z4592,Z573,Z573⟩,⟨(R u30 Z1475 30),Z5494,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2238 107),Z6466,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3375,(R Z7234 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R (R Z7383 u16 16) u52 52),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4922,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,Z5763,Z1771,Z1771⟩,⟨Z2486,(R Z6765 u16 16),Z2486,Z2486⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4002 u27 27) u91 91),(R (R Z7485 u64 64) u118 118),(R Z299 u78 78)⟩,⟨Z1124,(R (R (R Z5090 u27 27) u78 78) u91 91),Z1124,Z1124⟩,⟨Z1949,(R Z6106 u16 16),Z1949,Z1949⟩,⟨(R Z2731 u118 118),(R Z6901 u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z406,Z4340,(R Z7680 u52 52),Z406⟩,⟨(R u30 Z1312 30),Z5242,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2088,Z6320,Z2088,Z2088⟩,⟨(R u109 Z3143 109),(R Z7029 u52 52),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z605,Z4741,Z605,Z605⟩,⟨(R u30 Z1522 30),Z5603,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2270 107),Z6540,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3432,(R Z7294 u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R Z7318 u16 16),(R u65 Z22 65)⟩,⟨(R u109 Z659 109),(R (R Z4826 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1601,(R (R Z5663 u27 27) u91 91),Z1601,Z1601⟩,⟨(R u109 Z2319 109),Z6630,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3762,Z7411,(R Z190 u84 84)⟩,⟨(R u20 Z992 20),Z4983,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u107 Z1830 107),(R Z5968 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),Z6803,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4078,(R Z7574 u118 118),(R u87 Z346 87)⟩,⟨(R u87 Z1187 87),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1993 u118 118),Z6188,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R u56 Z2856 56),Z6936,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z480,(R (R Z4490 u27 27) u91 91),(R Z7760 u52 52),Z480⟩,⟨Z1348,Z5271,Z1348,Z1348⟩,⟨Z2178,(R Z6382 u52 52),Z2178,Z2178⟩,⟨Z3241,Z7146,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3555,(R (R Z7339 u16 16) u118 118),(R u1 Z39 1)⟩,⟨Z753,Z4852,Z753,Z753⟩,⟨Z1657,(R (R Z5693 u27 27) u91 91),Z1657,Z1657⟩,⟨(R u45 Z2338 45),(R (R Z6686 u52 52) u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3831,Z7434,(R u65 Z237 65)⟩,⟨(R u87 Z1071 87),Z5007,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1874,Z6006,Z1874,Z1874⟩,⟨(R u49 Z2588 49),Z6840,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4146 u78 78),(R Z7617 u64 64),(R Z378 u16 16)⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5152 u78 78),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2049,(R Z6242 u16 16),Z2049,Z2049⟩,⟨(R u60 Z2962 60),(R Z6970 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4556,(R (R Z7839 u64 64) u118 118),(R Z511 u78 78)⟩,⟨Z1451,(R (R Z5453 u27 27) u91 91),Z1451,Z1451⟩,⟨(R u43 Z2224 43),(R Z6430 u52 52),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3318,Z7190,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R Z7359 u16 16),(R u65 Z71 65)⟩,⟨Z821,(R Z4904 u78 78),Z821,Z821⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5732,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),(R Z6727 u118 118),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z276,Z3880,Z7468,Z276⟩,⟨(R u30 Z1104 30),Z5046,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1890,Z6062,Z1890,Z1890⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z6874 u52 52) u118 118),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z394,Z4216,Z7661,Z394⟩,⟨Z1279,(R Z5186 u78 78),Z1279,Z1279⟩,⟨(R u56 Z2065 56),(R Z6284 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7011 u52 52),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4645,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1506,(R (R Z5588 u27 27) u91 91),Z1506,Z1506⟩,⟨Z2242,(R Z6480 u118 118),Z2242,Z2242⟩,⟨Z3384,(R Z7247 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R (R Z7387 u16 16) u64 64),Z141⟩,⟨(R u113 (R u65 Z876 65) 113),Z4927,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,Z5773,Z1775,Z1775⟩,⟨(R u49 Z2499 49),(R Z6773 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z309,Z4008,(R Z7507 u52 52),Z309⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z5094 u78 78),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1959,Z6118,Z1959,Z1959⟩,⟨(R u56 Z2789 56),(R Z6913 u118 118),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4422 u27 27) u91 91),Z7689,(R u65 Z437 65)⟩,⟨Z1317,(R (R Z5249 u27 27) u91 91),Z1317,Z1317⟩,⟨(R Z2098 u120 120),(R Z6332 u52 52),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u109 Z3151 109),(R Z7056 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z609,(R Z4753 u78 78),Z609,Z609⟩,⟨(R u30 Z1530 30),Z5610,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u107 Z2277 107),(R Z6550 u52 52),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3437,(R Z7299 u16 16),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7322 u16 16),(R u65 Z26 65)⟩,⟨(R Z665 u78 78),Z4833,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1608,(R (R Z5667 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u109 Z2323 109),(R Z6654 u52 52),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z194,Z3771,Z7417,Z194⟩,⟨(R u20 Z1000 20),(R (R Z4992 u27 27) u91 91),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1850,Z5976,Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z6813 u52 52),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z356,Z4088,(R Z7584 u118 118),Z356⟩,⟨(R u87 Z1191 87),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2015,Z6202,Z2015,Z2015⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R Z6942 u118 118),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨Z488,(R (R Z4496 u27 27) u91 91),(R Z7807 u64 64),Z488⟩,⟨(R Z1355 u94 94),Z5285,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2202,Z6390,Z2202,Z2202⟩,⟨Z3255,(R Z7171 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3601,(R Z7345 u16 16),(R u1 Z43 1)⟩,⟨Z772,Z4861,Z772,Z772⟩,⟨Z1661,Z5709,Z1661,Z1661⟩,⟨(R u109 Z2360 109),(R (R Z6698 u64 64) u118 118),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z258,Z3848,Z7441,Z258⟩,⟨(R u87 Z1082 87),Z5014,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1878,Z6020,Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R Z6844 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z382,(R Z4158 u78 78),(R (R Z7623 u52 52) u118 118),Z382⟩,⟨(R u20 Z1218 20),(R Z5159 u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2053,(R Z6250 u16 16),Z2053,Z2053⟩,⟨(R u126 Z2989 126),(R Z6977 u52 52),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u43 Z525 43),Z4563,(R (R (R Z7845 u52 52) u64 64) u118 118),(R u43 Z525 43)⟩,⟨(R (R (R Z1464 u84 84) u91 91) u124 124),Z5458,(R (R (R Z1464 u84 84) u91 91) u124 124),(R (R (R Z1464 u84 84) u91 91) u124 124)⟩,⟨(R u107 Z2228 107),Z6442,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3325,(R Z7197 u52 52),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R (R Z7372 u16 16) u52 52),(R u1 Z91 1)⟩,⟨(R Z825 u78 78),(R Z4910 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1742,Z5746,Z1742,Z1742⟩,⟨(R (R Z2460 u16 16) u64 64),Z6738,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z286,Z3884,(R Z7475 u118 118),Z286⟩,⟨(R u30 Z1109 30),(R Z5062 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1913,Z6080,Z1913,Z1913⟩,⟨(R u49 Z2688 49),(R (R Z6880 u64 64) u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z398,Z4232,Z7667,Z398⟩,⟨(R Z1302 u91 91),Z5214,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u56 Z2069 56),Z6296,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7017 u52 52),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z593,Z4676,Z593,Z593⟩,⟨(R Z1513 u94 94),(R (R Z5592 u27 27) u91 91),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2246 43),Z6494,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3397,(R Z7267 u52 52),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3719,(R (R (R Z7391 u16 16) u52 52) u64 64),(R u20 Z160 20)⟩,⟨Z927,Z4932,Z927,Z927⟩,⟨Z1781,Z5789,Z1781,Z1781⟩,⟨(R u113 Z2508 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z4022,(R Z7526 u52 52),Z328⟩,⟨(R u87 Z1175 87),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1966,Z6130,Z1966,Z1966⟩,⟨(R u56 Z2795 56),(R Z6920 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z455,Z4431,(R Z7696 u64 64),Z455⟩,⟨Z1322,(R (R Z5253 u27 27) u91 91),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6340,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R (R Z3206 u94 94) u118 118) 126),(R Z7065 u16 16),(R u126 (R (R Z3206 u94 94) u118 118) 126),(R u126 (R (R Z3206 u94 94) u118 118) 126)⟩⟩,⟨⟨Z613,(R Z4759 u78 78),Z613,Z613⟩,⟨(R u30 Z1540 30),Z5620,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2306 45),Z6558,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3454,(R Z7304 u16 16),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40514 ok40514)
