import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s38937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980599027) (lf 8707709969688055742500) (lf 57349)) (node (lf 15101075617) (lf 1135014321366990912) (lf 15101075617) (lf 15101075617)) (node (lf 8389140541) (lf 8265096200508301541416) (lf 8389140541) (lf 8389140541)) (node (lf 14564368585) (lf 1062972120223285308) (lf 14564368585) (lf 14564368585))) (node (node (lf 13490004103) (lf 3490077) (lf 6936804531906789441586) (lf 13490004103)) (node (lf 101716168319113) (lf 8264898028930557345808) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115943859833552900) (lf 1144024268729729096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8302034753247350751392) (lf 1062937482385784844) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7600770206283894702214) (lf 3178857) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449485355) (lf 954855485616750620) (lf 7449485355) (lf 7449485355)) (node (lf 59928820162629) (lf 9371900862525073948744) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196222757367775272) (lf 828750302298963988) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1302679) (lf 136350381572124) (lf 1302679) (lf 1302679)) (node (lf 11363716799950966112276) (lf 92369580261406) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 114912858284177) (lf 1071979316256817164) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007157) (lf 1062946279820984368) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335443) (lf 139105067180221) (lf 6936804525309719674918) (lf 1335443)) (node (lf 1026915284316102818) (lf 1144027568137027662) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823350956063) (lf 1008906383632629804) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827037) (lf 15973736558) (lf 1827037) (lf 1827037))) (node (node (lf 11476770955) (lf 3359023) (lf 129754720993336) (lf 11476770955)) (node (lf 15772000427) (lf 12214992912) (lf 15772000427) (lf 15772000427)) (node (lf 13893181639) (lf 15033876576) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 6936768482219049484300) (lf 1990891) (lf 1990891))) (node (node (lf 10035244958226898321416) (lf 3449251) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7449600015) (lf 112162400469020) (lf 7449600015) (lf 7449600015)) (node (lf 130306960662733) (lf 9150593979034708475980) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742795) (lf 97866467393556) (lf 7315742795) (lf 7315742795))) (node (node (lf 14563844233) (lf 864783498371137576) (lf 14563844233) (lf 14563844233)) (node (lf 7010591510958326464662) (lf 7527136360068471586846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 122606687879206) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 1062952876890751036) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 11074084997) (lf 140204578889919) (lf 96768432144426) (lf 11074084997)) (node (lf 31338833174565) (lf 1135030262339436640) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738222010417) (lf 8265060173910305767468) (lf 35738222010417) (lf 35738222010417)) (node (lf 6510321741) (lf 1098966279136378888) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000833945388945089052676) (lf 3227973) (lf 129755526299716) (lf 81000833945388945089052676)) (node (lf 59926672416805) (lf 9371864802941729341456) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 9298059838636526469184) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 104463000387596) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697043081) (lf 3539327) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751733905) (lf 918844280247222300) (lf 106114751733905) (lf 106114751733905)) (node (lf 100949364644900102929465358) (lf 139651802185806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429720636300764741676) (lf 828752502127525924) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1269907) (lf 13087637548) (lf 1269907) (lf 1269907)) (node (lf 136901614297257) (lf 9150512888952648220702) (lf 136901614297257) (lf 136901614297257)) (node (lf 729171) (lf 1071979317867429924) (lf 729171) (lf 729171)) (node (lf 16577880247) (lf 6789149506826970382372) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134610055) (lf 3293449) (lf 97868346441776) (lf 10134610055)) (node (lf 57728186064937) (lf 774698303697944592) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115288670369) (lf 139649520484396) (lf 106115288670369) (lf 106115288670369)) (node (lf 794719) (lf 103363220307976) (lf 794719) (lf 794719))) (node (node (lf 918828891447050372) (lf 3473749) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511141) (lf 756691601501437980) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262138234951729288) (lf 9371900858127027437632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 6494001589552452780046) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 92369915805724) (lf 12013723795) (lf 12013723795)) (node (lf 4094058533) (lf 1135023662652096540) (lf 4094058533) (lf 4094058533)) (node (lf 1712209) (lf 138555109113976) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 1098969579281874982) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 88521357582479) (lf 138551552819324) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819259563) (lf 1008906383364194344) (lf 12819259563) (lf 12819259563)) (node (lf 2023635) (lf 1004403883784994864) (lf 2023635) (lf 2023635)) (node (lf 136905641238713) (lf 8560081973902582349860) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1106053) (lf 17114816747) (lf 114360215797796) (lf 1106053)) (node (lf 319523) (lf 954875284275494988) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 9150593959243499175976) (lf 4094009373) (lf 4094009373)) (node (lf 16711950553) (lf 12617146428) (lf 16711950553) (lf 16711950553))) (node (node (lf 11342585993) (lf 3473695) (lf 9002857882564526833714) (lf 11342585993)) (node (lf 128105521225897) (lf 7084324422609508073488) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111478853765) (lf 1135019268498227276) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 6272631652368769122316) (lf 843877) (lf 843877))) (node (node (lf 927828394254614662) (lf 3342697) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228259855) (lf 1134999473395925020) (lf 4228259855) (lf 4228259855)) (node (lf 100344827939109294114947140) (lf 9371954905720602493000) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608430249) (lf 10738630676) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12282159251) (lf 139648916504604) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 7084324430306089467934) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556881) (lf 1004396184921784334) (lf 123709085556881) (lf 123709085556881)) (node (lf 68727597867093) (lf 846774597218435122) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 872488965) (lf 1139548161054703836) (lf 8781496947082539794470) (lf 872488965)) (node (lf 1368103) (lf 14227767331) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 1144014372453990444) (lf 17114341567) (lf 17114341567)) (node (lf 1810587) (lf 76974940848136) (lf 1810587) (lf 1810587))) (node (node (lf 13624270987) (lf 3506485) (lf 107764756545596) (lf 13624270987)) (node (lf 26941055131685) (lf 7600923328666862616592) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893165191) (lf 16644489336) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 97865930522636) (lf 1990819) (lf 1990819))) (node (node (lf 79724190736521) (lf 3219847) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288702993) (lf 1490972) (lf 3288702993) (lf 3288702993)) (node (lf 121509793800333) (lf 138552156323916) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 101165002326036) (lf 16846266603) (lf 16846266603))) (node (node (lf 828750302433935496) (lf 927848736896958504) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651826838) (lf 9150449838557864919070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 134151156957267) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980628) (lf 1062957274937262148) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13221601413) (lf 1148555360443547838) (lf 7010609518202224869418) (lf 13221601413)) (node (lf 26940786663433) (lf 1144037463741677664) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047702576) (lf 9371864818334892130348) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369941) (lf 6936714436824497684488) (lf 8389369941) (lf 8389369941))) (node (node (lf 81000834017453136398098436) (lf 3457353) (lf 130855843250256) (lf 81000834017453136398098436)) (node (lf 33538124849165) (lf 116557896908816) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035269) (lf 8265060184905422045248) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 114358605185036) (lf 15638241445) (lf 15638241445))) (node (node (lf 97317584773257) (lf 878288798419763216) (lf 97317584773257) (lf 97317584773257)) (node (lf 105564995944592) (lf 1117002666804314140) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912858300559) (lf 9371954912317672259668) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307900154029) (lf 1044925284241702948) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10478020865789331144716) (lf 109963377180707) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16711688377) (lf 9298113863140357341214) (lf 16711688377) (lf 16711688377)) (node (lf 974931) (lf 1004396186532397094) (lf 974931) (lf 974931)) (node (lf 9372063017957968363702) (lf 6494019616045590200356) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13356032135) (lf 3244301) (lf 7010609521500759752752) (lf 13356032135)) (node (lf 101716168335525) (lf 918813493921284112) (lf 101716168335525) (lf 101716168335525)) (node (lf 869299194305052832) (lf 918839889314283584) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1843423) (lf 134149546344456) (lf 1843423) (lf 1843423))) (node (node (lf 43432789811215) (lf 3391835) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304007577741) (lf 900806791724777500) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 136352327729216) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 8560081961807954444302) (lf 16577847527) (lf 16577847527))) (node (node (lf 5704425491) (lf 107215269134364) (lf 5704425491) (lf 5704425491)) (node (lf 7852154917) (lf 1135030259721961500) (lf 7852154917) (lf 7852154917)) (node (lf 53331750412361) (lf 1004380791356112904) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 828755800662409258) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8191210140627843104918) (lf 918841539252813888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16845889707) (lf 7379562412976084877352) (lf 16845889707) (lf 16845889707)) (node (lf 2023623) (lf 1044957720908464176) (lf 2023623) (lf 2023623)) (node (lf 1121531563521933496) (lf 6789203550022498926628) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 130852890460196) (lf 1597573)) (node (lf 1400995) (lf 1144026466477916236) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 138549740404776) (lf 12953559213) (lf 12953559213)) (node (lf 2040025) (lf 14161526846) (lf 2040025) (lf 2040025))) (node (node (lf 7379454313395251101828) (lf 3195173) (lf 134152364916786) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 7822194185559232315408) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412670172896167502018) (lf 13825917006) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 8560027917512914272268) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898509) (lf 3309933) (lf 44531361898509) (lf 44531361898509)) (node (lf 2886000655) (lf 918828887084204060) (lf 2886000655) (lf 2886000655)) (node (lf 100344827939109294114897932) (lf 9298276015816687157320) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020816129425608) (lf 6936714443421567451156) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10805764245) (lf 107214598815774) (lf 10805764245) (lf 10805764245)) (node (lf 135802505339063) (lf 94568603549726) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008921229322190992) (lf 1071979316391034894) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8389566549) (lf 11946688562) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1409392645) (lf 9335178535360133824700) (lf 127554489745446) (lf 1409392645)) (node (lf 127005875298439) (lf 1135023662652096579) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819292319) (lf 8265006130714777223212) (lf 12819292319) (lf 12819292319)) (node (lf 1728715) (lf 747685508200841224) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3375425) (lf 127555966140476) (lf 1155085)) (node (lf 33538124898341) (lf 9298023783451228373008) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874309) (lf 1144050657008795768) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 101164465455116) (lf 7852597349) (lf 7852597349))) (node (node (lf 88520417992841) (lf 3441021) (lf 88520417992841) (lf 88520417992841)) (node (lf 35737416605737) (lf 900825483422728220) (lf 35737416605737) (lf 35737416605737)) (node (lf 8117504253868195217548) (lf 9372081008709192351820) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 103364025614356) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878685320429704) (lf 11274838056) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 8120705081) (lf 109961766567966) (lf 8120705081) (lf 8120705081)) (node (lf 134705007206597) (lf 1004396186398179364) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147495) (lf 1099005863165591656) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7231862348606289805445) (lf 3162371) (lf 103365502009386) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 16644595832) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691421873) (lf 116559775957036) (lf 106115691421873) (lf 106115691421873)) (node (lf 8389369885) (lf 6936723444023752441864) (lf 8389369885) (lf 8389369885))) (node (node (lf 95117487743109) (lf 3490125) (lf 134156257230956) (lf 95117487743109)) (node (lf 97318390292645) (lf 9298167898639304491024) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 9371864829330008408128) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 134149814779916) (lf 16443547845) (lf 16443547845))) (node (node (lf 6493974569610265067656) (lf 918841536031588368) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12282388627) (lf 954875276826345500) (lf 12282388627) (lf 12282388627)) (node (lf 113813078204559) (lf 9372062998708729348180) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127393965) (lf 11007164452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85837127663780156267462668) (lf 116561320263764) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819341483) (lf 9371954882630858309662) (lf 12819341483) (lf 12819341483)) (node (lf 581655) (lf 1044957720237375526) (lf 581655) (lf 581655)) (node (lf 13872496543863466164312) (lf 7674611236765148987428) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 9740061023700435124228) (lf 3408145) (lf 103365904662576) (lf 9740061023700435124228)) (node (lf 97318121824393) (lf 1134986279256293392) (lf 97318121824393) (lf 97318121824393)) (node (lf 565315) (lf 12886392896) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 738678309214519308) (lf 1843297) (lf 1843297))) (node (node (lf 87420906365067) (lf 3408225) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 1008893184392282140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772278987) (lf 9372062987713613070400) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 104463134605326) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182981046450943836164) (lf 112163272884252) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7852236857) (lf 17046683676) (lf 7852236857) (lf 7852236857)) (node (lf 44535388905489) (lf 1004403881100640264) (lf 44535388905489) (lf 44535388905489)) (node (lf 139654017663182) (lf 1062942981286101034) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10805829777) (lf 1008911880586788928) (lf 10805829777) (lf 10805829777)) (node (lf 1126004373065187498) (lf 9371810772940340330536) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1777753) (lf 14161412144) (lf 1777753) (lf 1777753)) (node (lf 1121530463204868280) (lf 97867541135396) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1597575) (lf 14020088513050138345532) (lf 6789194543922755797030) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1008919577168183374) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138551351550124) (lf 864791195556511788) (lf 138551351550124) (lf 138551351550124)) (node (lf 1007691) (lf 1071979320820219984) (lf 1007691) (lf 1007691))) (node (node (lf 2885804043) (lf 3326245) (lf 103366441533496) (lf 2885804043)) (node (lf 8560118009301034107016) (lf 9297933711458680799248) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412670172895966150788) (lf 1008922876978135124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 6936741460621285212172) (lf 1925351) (lf 1925351))) (node (node (lf 26939175837705) (lf 3252619) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449436175) (lf 1116987273641295900) (lf 7449436175) (lf 7449436175)) (node (lf 130305886871693) (lf 9150539935839179931724) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117020816129196200) (lf 96766955749396) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 12416376969) (lf 1008913529518686238) (lf 12416376969) (lf 12416376969)) (node (lf 100617327796375) (lf 1008906382693105694) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745107) (lf 1004406080929234964) (lf 1745107) (lf 1745107)) (node (lf 139104933028069) (lf 1062950677867495480) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4630683653) (lf 14093884496544902398014) (lf 6936768498711723900970) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 15033720928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 7527172396562072010796) (lf 1581121) (lf 1581121)) (node (lf 2056347) (lf 855771899257929736) (lf 2056347) (lf 2056347))) (node (node (lf 42333143965709) (lf 3522881) (lf 8707746012778725933118) (lf 42333143965709)) (node (lf 59927477723179) (lf 8265060158517142978576) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485877828) (lf 7822320312737077985344) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 8707709956493916209164) (lf 7315693637) (lf 7315693637))) (node (node (lf 114909770817679) (lf 3383707) (lf 114909770817679) (lf 114909770817679)) (node (lf 11215908654132547092496) (lf 12885426204) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8707854109071898083468) (lf 123159127523406) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 747687708834709540) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1946378259) (lf 878307491996762156) (lf 1946378259) (lf 1946378259)) (node (lf 106115288719529) (lf 9298077834343338311710) (lf 106115288719529) (lf 106115288719529)) (node (lf 8117540287063797563540) (lf 1004406082002976804) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114800375) (lf 15973220462) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 129753781469226) (lf 2617368583)) (node (lf 31338833158153) (lf 1135043458626453624) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691323553) (lf 9150593961442522431532) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 96766150443016) (lf 14832804045) (lf 14832804045))) (node (node (lf 774698310208405636) (lf 3539279) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 139647641436176) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 8265096213702441074752) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 792721504877281294) (lf 1892455) (lf 1892455))) (node (node (lf 7674638256168252833928) (lf 1135014318145765392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094107699) (lf 1144026463994478620) (lf 4094107699) (lf 4094107699)) (node (lf 8191291231262545068174) (lf 139653010145376) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413930401964) (lf 828753601639153702) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10551960982613777399830) (lf 1491107) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685041819) (lf 9298275992726942973982) (lf 12685041819) (lf 12685041819)) (node (lf 1777863) (lf 1004406082405629994) (lf 1777863) (lf 1777863)) (node (lf 13872496542763149099064) (lf 6567833613938326896676) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 9740205152083120300036) (lf 3375389) (lf 9003074054247129382960) (lf 9740205152083120300036)) (node (lf 128104447402121) (lf 8264852992934283558928) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 918844287360794696) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 846764700271607820) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 113810124972175) (lf 3514795) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488437388) (lf 100066832744476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 113263120072776) (lf 1679437) (lf 1679437)) (node (lf 13282196222757368004680) (lf 747685509006147604) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1237015) (lf 123156241842204) (lf 1237015) (lf 1237015)) (node (lf 4093943829) (lf 819747501761691678) (lf 4093943829) (lf 4093943829)) (node (lf 114912858317001) (lf 1004399483322499084) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846332147) (lf 828759099197292592) (lf 16846332147) (lf 16846332147))) (node (node (lf 123705863954577) (lf 13087801408) (lf 123705863954577) (lf 123705863954577)) (node (lf 1126004372394033306) (lf 112161460944936) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6510288969) (lf 1044957721445335096) (lf 6510288969) (lf 6510288969)) (node (lf 8389615723) (lf 101166076067876) (lf 8389615723) (lf 8389615723)))))) (node (node (node (node (node (lf 90117) (lf 16980599019) (lf 9002857874867945439268) (lf 90117)) (node (lf 123708011454609) (lf 1144019869408149568) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738221912093) (lf 116559507521576) (lf 35738221912093) (lf 35738221912093)) (node (lf 16711885013) (lf 1071979319478042684) (lf 16711885013) (lf 16711885013))) (node (node (lf 9731907717) (lf 3522845) (lf 9002839868166017318962) (lf 9731907717)) (node (lf 128105521160357) (lf 92368640737296) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747322053) (lf 1008918478931624012) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714764448) (lf 1071944681640542220) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 927820697673220230) (lf 3211625) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228259879) (lf 1008898681950502940) (lf 4228259879) (lf 4228259879)) (node (lf 44535388872717) (lf 123158724870216) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196222757233557544) (lf 846764700808478740) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1237127) (lf 136352529055772) (lf 1237127) (lf 1237127)) (node (lf 11363716799950563344404) (lf 9150341752166807830558) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 123709085573265) (lf 14966423564) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867123) (lf 1098975076840013872) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1597587) (lf 139104664527069) (lf 8560118003799113007142) (lf 1597587)) (node (lf 8412490009117514285188) (lf 1008922871206674467) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341855) (lf 12215222316) (lf 8523341855) (lf 8523341855)) (node (lf 1810643) (lf 16375513171) (lf 1810643) (lf 1810643))) (node (node (lf 13624254603) (lf 3211569) (lf 130854232637496) (lf 13624254603)) (node (lf 15771984011) (lf 1116992772810670096) (lf 15771984011) (lf 15771984011)) (node (lf 15503794375) (lf 1117015865104990304) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 8560081960708442816524) (lf 1925315) (lf 1925315))) (node (node (lf 10035389073414974177288) (lf 3506553) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11142112670088564097038) (lf 113261912113180) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 121510062301325) (lf 9298167931624653324364) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742763) (lf 6936804515414115024916) (lf 7315742763) (lf 7315742763))) (node (node (lf 12416458889) (lf 878307491728326696) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 7822284265248361283614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 122607895838776) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 1098981673909780540) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 13221568645) (lf 140204578824383) (lf 8707664936990316838954) (lf 13221568645)) (node (lf 22542605918217) (lf 1135030259721961539) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779568176) (lf 112161729380396) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8389402717) (lf 10738532360) (lf 8389402717) (lf 8389402717))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 134153572876356) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 8265069165716397735952) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035271) (lf 9371846814931498893376) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 8707745985290935238668) (lf 15906709733) (lf 15906709733))) (node (node (lf 97317584773261) (lf 13087719459) (lf 97317584773261) (lf 97317584773261)) (node (lf 864788446778294416) (lf 954873077803057180) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100949364644900102929432590) (lf 9298276019115222040654) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788191944442740780) (lf 846766900637040676) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1269899) (lf 1144008874291871788) (lf 1269899) (lf 1269899)) (node (lf 16711622839) (lf 8265096195010743402526) (lf 16711622839) (lf 16711622839)) (node (lf 729159) (lf 1099000915631702052) (lf 729159) (lf 729159)) (node (lf 17114783975) (lf 6936723459416915230756) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208351879) (lf 3326217) (lf 6936804530807277813808) (lf 11208351879)) (node (lf 57727649128457) (lf 100065222033424) (lf 57727649128457) (lf 57727649128457)) (node (lf 7121298999747529801888) (lf 9298276000423524368428) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 778319) (lf 104462731952136) (lf 778319) (lf 778319))) (node (node (lf 918828891648401540) (lf 3490133) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 774706000279355420) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769480) (lf 123158187999296) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 6936723447322287325198) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013756563) (lf 12215148572) (lf 12013756563) (lf 12013756563)) (node (lf 4094058517) (lf 1144030862041055260) (lf 4094058517) (lf 4094058517)) (node (lf 44535523156041) (lf 139654620758136) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291535) (lf 11141382182) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 105014166282383) (lf 139650191876222) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819259547) (lf 12215189544) (lf 12819259547) (lf 12819259547)) (node (lf 1728663) (lf 1004406082808283184) (lf 1728663) (lf 1728663)) (node (lf 136905641107641) (lf 8707655926492527198244) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1138821) (lf 2089211) (lf 8707908128071660404772) (lf 1138821)) (node (lf 352291) (lf 1008918479804039244) (lf 352291) (lf 352291)) (node (lf 8389107757) (lf 9298167911833444024360) (lf 8389107757) (lf 8389107757)) (node (lf 1843417) (lf 14161510460) (lf 1843417) (lf 1843417))) (node (node (lf 13490069641) (lf 3490079) (lf 103366038880306) (lf 13490069641)) (node (lf 128104984289417) (lf 7379472327789397770256) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377247941) (lf 1144026467752984652) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 6493992581253686394892) (lf 876647) (lf 876647))) (node (node (lf 1187857) (lf 3178861) (lf 1187857) (lf 1187857)) (node (lf 7449600049) (lf 1144006672784883740) (lf 7449600049) (lf 7449600049)) (node (lf 100344237589254090412032012) (lf 136352864600136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 6493992585651732906004) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671546503) (lf 139651063988252) (lf 10671546503) (lf 10671546503)) (node (lf 101717107957911) (lf 7527046288075924013086) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085524113) (lf 1004399483456716814) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389599349) (lf 855781796473192498) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1409359877) (lf 1139548161054703804) (lf 9002857875967457067046) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 14227767363) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115691372703) (lf 7379562415175108132908) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827019) (lf 720654014831771656) (lf 1827019) (lf 1827019))) (node (node (lf 11476885643) (lf 3522869) (lf 114361826410556) (lf 11476885643)) (node (lf 33538393350187) (lf 8265006115321614434320) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503777927) (lf 16912924796) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 6936804511016068513804) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 88520417992845) (lf 3375485) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362477609) (lf 136351656640540) (lf 4362477609) (lf 4362477609)) (node (lf 130305886822541) (lf 139651667968076) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 7010609506107596963860) (lf 15906726091) (lf 15906726091))) (node (node (lf 972865490509791368) (lf 1008898686447255592) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653868811560468630) (lf 9298023791147809767454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726246480931749908) (lf 1728672) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1135043461982748884) (lf 13154648132) (lf 1135043461982748884) (lf 1135043461982748884)))) (node (node (node (lf 11074183301) (lf 1148555359906676926) (lf 7674692304856976687146) (lf 11074183301)) (node (lf 57727649128487) (lf 16643981347) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047669808) (lf 8265069181109560524844) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820701) (lf 8560027915313891016712) (lf 6241820701) (lf 6241820701))) (node (node (lf 95117487743115) (lf 3375437) (lf 134154378182736) (lf 95117487743115)) (node (lf 59927477723173) (lf 9150539902853831098384) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455598217) (lf 112163071557696) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 127552744914956) (lf 16443613413) (lf 16443613413))) (node (node (lf 114909770817673) (lf 107214598701072) (lf 114909770817673) (lf 114909770817673)) (node (lf 105564995911824) (lf 1135017065582231580) (lf 105564995911824) (lf 105564995911824)) (node (lf 114912858267791) (lf 136353669906516) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590605) (lf 1062939682751217700) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164980977407000588) (lf 109963377180739) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16711622825) (lf 123155906297886) (lf 16711622825) (lf 16711622825)) (node (lf 679959) (lf 1004399485067329574) (lf 679959) (lf 679959)) (node (lf 2039929) (lf 6567806592340562624548) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7305658333200028598407) (lf 3293453) (lf 8560136023695180660784) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 927820693310242832) (lf 92919941079177) (lf 92919941079177)) (node (lf 869299194036617376) (lf 927847088569040960) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1827023) (lf 720654015100207116) (lf 1827023) (lf 1827023))) (node (node (lf 5301739535) (lf 3539291) (lf 5301739535) (lf 5301739535)) (node (lf 103915460010125) (lf 918821190502694940) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 138551351017536) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 8781442890692871716878) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946329093) (lf 109964249595932) (lf 1946329093) (lf 1946329093)) (node (lf 7852154901) (lf 1144037459110920220) (lf 7852154901) (lf 7852154901)) (node (lf 44535523123217) (lf 1004392885984198664) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144045712696983758) (lf 846770199171924010) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 8191210140627843104910) (lf 927848738507571264) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12013887643) (lf 7527136365566029725736) (lf 12013887643) (lf 12013887643)) (node (lf 1630359) (lf 1062972119417978928) (lf 1630359) (lf 1630359)) (node (lf 1121531563521802424) (lf 6936777502612443775012) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1138823) (lf 14020088513050675347548) (lf 134151425392676) (lf 1138823)) (node (lf 1466531) (lf 1144026463994478659) (lf 1466531) (lf 1466531)) (node (lf 16980123837) (lf 139649252048936) (lf 16980123837) (lf 16980123837)) (node (lf 761931) (lf 14966833214) (lf 761931) (lf 761931))) (node (node (lf 1138699) (lf 3227941) (lf 8560136028093227171896) (lf 1138699)) (node (lf 8560081976655523119240) (lf 8264916043329066860560) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7822338331541218279556) (lf 1117005969500340302) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 8707601870102859120652) (lf 1990885) (lf 1990885))) (node (node (lf 26939175854089) (lf 3342701) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449436199) (lf 927836086473162780) (lf 7449436199) (lf 7449436199)) (node (lf 114912724082885) (lf 9372081006510169096264) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425576) (lf 9002749779680795328532) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12416376981) (lf 864780749256523806) (lf 12416376981) (lf 12416376981)) (node (lf 101717107859607) (lf 9150359766565317345310) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322158224) (lf 14966439950) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104933028083) (lf 846777895753318456) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 2483134469) (lf 1139544861982818492) (lf 134151559610406) (lf 2483134469)) (node (lf 819747502366670982) (lf 1135023667417153620) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 17114325175) (lf 105564659515436) (lf 17114325175) (lf 17114325175)) (node (lf 2056403) (lf 765699906710355976) (lf 2056403) (lf 2056403))) (node (node (lf 15944059559947) (lf 3408193) (lf 129754989428796) (lf 15944059559947)) (node (lf 24741897609229) (lf 9371810759746200797200) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 1144052856032051324) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 7010609501709550452748) (lf 7047258181) (lf 7047258181))) (node (node (lf 97316511015049) (lf 3506557) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941055115281) (lf 918839882200645660) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707800064226900869260) (lf 8265096221399022469198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 114359142055956) (lf 16040943787) (lf 16040943787))) (node (node (lf 972878685320413320) (lf 13087604776) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 8120639529) (lf 8265060166213724373022) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206549) (lf 1004399484933111844) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800691) (lf 15570567272) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1105927) (lf 3227907) (lf 104465013653546) (lf 1105927)) (node (lf 31339370061861) (lf 16913031292) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691421857) (lf 9150539918246993887276) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101305045) (lf 8560036922513145774088) (lf 15101305045) (lf 15101305045))) (node (node (lf 112709673787525) (lf 3359055) (lf 134156391448686) (lf 112709673787525)) (node (lf 103915728511147) (lf 9371954874934276915216) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107668971721) (lf 8265069192104676802624) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 738678309348737038) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674566190327676371080) (lf 1008895936393117712) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16308953267) (lf 13690830876) (lf 16308953267) (lf 16308953267)) (node (lf 131405532717199) (lf 9372081013107238862932) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413930598604) (lf 765703206855852070) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10478164998020038557708) (lf 123157517459552) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12819341467) (lf 136350046027806) (lf 12819341467) (lf 12819341467)) (node (lf 974871) (lf 14966636582) (lf 974871) (lf 974871)) (node (lf 13872496543863466164280) (lf 8560054952304818077732) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 79791760605864921497911300) (lf 3457297) (lf 8781505959779352690736) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 1143993478645252112) (lf 128104984289447) (lf 128104984289447)) (node (lf 1614019) (lf 1116998272918945856) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 747685508469276684) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113809185431691) (lf 3440993) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707709976289488486564) (lf 10603446300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 9372081002112122585152) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 114358739402766) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408787) (lf 113262784528412) (lf 14295408787) (lf 14295408787)) (node (lf 3825508373) (lf 1135043453861691420) (lf 3825508373) (lf 3825508373)) (node (lf 53331750395921) (lf 1044957718224109576) (lf 53331750395921) (lf 53331750395921)) (node (lf 139654017630414) (lf 1098971778305130538) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 12953329823) (lf 1008913531800387648) (lf 12953329823) (lf 12953329823)) (node (lf 1126004373065187482) (lf 7527172394363048755240) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6510288981) (lf 14966718512) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 6936804524210208047140) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204363) (lf 14020088509751603462204) (lf 6936768496512700645414) (lf 1204363)) (node (lf 95119098552453) (lf 1008919579315667022) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 900819992575541292) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 14966980688) (lf 614427) (lf 614427))) (node (node (lf 2885902347) (lf 3162407) (lf 104465953177656) (lf 2885902347)) (node (lf 1400875) (lf 9371720687753653223440) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 14228570196) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 7674611223571009454092) (lf 1990887) (lf 1990887))) (node (node (lf 44531361882121) (lf 3375481) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228177935) (lf 1144008871808172060) (lf 4228177935) (lf 4228177935)) (node (lf 121510062301381) (lf 9298113888429124780108) (lf 121510062301381) (lf 121510062301381)) (node (lf 1117020815994978472) (lf 6789203541226405904404) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10805747849) (lf 10940039198) (lf 10805747849) (lf 10805747849)) (node (lf 135801968418983) (lf 12215107614) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728707) (lf 1071972719723921428) (lf 1728707) (lf 1728707)) (node (lf 139104933028053) (lf 1098979474886524984) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4630814725) (lf 14093884496544365527102) (lf 8560081977201117233194) (lf 4630814725)) (node (lf 1035927981061849222) (lf 15033172035) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356260921) (lf 7600959372857044434988) (lf 35738356260921) (lf 35738356260921)) (node (lf 9224371956932425629850) (lf 936836692550746120) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42334217707533) (lf 3547567) (lf 129755123646526) (lf 42334217707533)) (node (lf 59926403964941) (lf 112159850332176) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527523827993837576) (lf 8265042170506912530496) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315693605) (lf 8781496932788888633356) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559503) (lf 3408255) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751766697) (lf 1116998268757737500) (lf 106114751766697) (lf 106114751766697)) (node (lf 61028331806735) (lf 9298167932724164952142) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 765702107344224292) (lf 1941613) (lf 1941613))) (node (node (lf 10671579283) (lf 927848737165393964) (lf 10671579283) (lf 10671579283)) (node (lf 12953526455) (lf 9371864810638310735902) (lf 12953526455) (lf 12953526455)) (node (lf 9003002018649834406036) (lf 1004407181514620964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 16375873652) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 130853293113386) (lf 9597689991)) (node (lf 57728185999397) (lf 1144052856904466556) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115557171377) (lf 9371954890327439704108) (lf 106115557171377) (lf 106115557171377)) (node (lf 16980353237) (lf 6936804508817045258248) (lf 16980353237) (lf 16980353237))) (node (node (lf 918813498284261508) (lf 3244369) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739125925) (lf 9298275985030361579536) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 116561118134336) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 1071944681774759950) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 1144021517400522768) (lf 1204243) (lf 1204243)) (node (lf 3825623077) (lf 13825064988) (lf 3825623077) (lf 3825623077)) (node (lf 8781650092566125297806) (lf 9298276029010826690656) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298226494919463764140) (lf 855775199403425830) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10551960982613777399822) (lf 1491011) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16845873331) (lf 9372062969021915398174) (lf 16845873331) (lf 16845873331)) (node (lf 2023641) (lf 1071979318270083114) (lf 2023641) (lf 2023641)) (node (lf 136905775554793) (lf 6789194542823244169252) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 9731907719) (lf 3391773) (lf 129754184122416) (lf 9731907719)) (node (lf 101716705222821) (lf 86871082516496) (lf 101716705222821) (lf 101716705222821)) (node (lf 46734412161093) (lf 1008916279908368456) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 855771899526365196) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 113810124955787) (lf 3539297) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288686631) (lf 900812289282998300) (lf 3288686631) (lf 3288686631)) (node (lf 59928551710789) (lf 8265096218100487585864) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282196222757368004648) (lf 765699907515662356) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 2080563219) (lf 123158389325852) (lf 2080563219) (lf 2080563219)) (node (lf 7852236837) (lf 7527028273677414498334) (lf 7852236837) (lf 7852236837)) (node (lf 123709085573325) (lf 1004406080392364044) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443662515) (lf 846773497706807344) (lf 16443662515) (lf 16443662515))) (node (node (lf 123708011454623) (lf 1116998271643877440) (lf 123708011454623) (lf 123708011454623)) (node (lf 1548349) (lf 9150503887250951602216) (lf 1548349) (lf 1548349)) (node (lf 8120967257) (lf 14966784056) (lf 8120967257) (lf 8120967257)) (node (lf 8523833459) (lf 7010609514903689986084) (lf 8523833459) (lf 8523833459)))))) (node (node (node (node (node (lf 90119) (lf 2072827) (lf 103365099356196) (lf 90119)) (node (lf 1008911880453079184) (lf 1144021520621748288) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 68723839311917) (lf 9150539916047970631720) (lf 68723839311917) (lf 68723839311917)) (node (lf 1777877) (lf 1098994320172548156) (lf 1777877) (lf 1777877))) (node (node (lf 11342520453) (lf 3359007) (lf 101167015591986) (lf 11342520453)) (node (lf 128104447385737) (lf 9371702673355143708688) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713432342661) (lf 13691699276) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714698912) (lf 1098966279404814348) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 927828394321764490) (lf 3228009) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288653839) (lf 11274616860) (lf 3288653839) (lf 3288653839)) (node (lf 59928820162573) (lf 9150593976835685220424) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915977) (lf 1044923084413141012) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1499287) (lf 138549404860444) (lf 1499287) (lf 1499287)) (node (lf 11363716799950965997588) (lf 9297915704756752678942) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 123709085556937) (lf 122606285078542) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121131123) (lf 11812470832) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 7158066364012550996100) (lf 139104664527037) (lf 101166210285606) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 1008922871206674499) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575607) (lf 1116992774689718316) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 16376389748) (lf 1810635) (lf 1810635))) (node (node (lf 10403045515) (lf 3244337) (lf 134152767569976) (lf 10403045515)) (node (lf 1053936882281627786) (lf 7379562399781945344016) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13490512007) (lf 1135030263614505056) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 8707655913298387664908) (lf 1925283) (lf 1925283))) (node (node (lf 10035389090457605750796) (lf 3539321) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1450033) (lf 116560447045660) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 9371954907919625748556) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960491) (lf 8560117993903508357140) (lf 7449960491) (lf 7449960491))) (node (node (lf 14564139169) (lf 900812289282998307) (lf 14564139169) (lf 14564139169)) (node (lf 9076653869361651925142) (lf 8265006123018195828766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 122608298491966) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135043461982863572) (lf 12617777212) (lf 1135043461982863572) (lf 1135043461982863572)))) (node (node (node (lf 10000375941) (lf 140204310388927) (lf 6936804527508742930474) (lf 10000375941)) (node (lf 57727112241189) (lf 1135030264486920288) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806208975238779568176) (lf 9150503889449974857772) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321693) (lf 6125057697579801018376) (lf 6510321693) (lf 6510321693))) (node (node (lf 81000834017453136398098442) (lf 3342661) (lf 127557308317776) (lf 81000834017453136398098442)) (node (lf 59927477755949) (lf 113259361976336) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455614601) (lf 7600977398250670227520) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 107761535320076) (lf 16443580645) (lf 16443580645))) (node (node (lf 114909770817677) (lf 139651063988259) (lf 114909770817677) (lf 114909770817677)) (node (lf 105564995944616) (lf 1008916274136809500) (lf 105564995944616) (lf 105564995944616)) (node (lf 100949364644899552838074382) (lf 123159530176596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639757) (lf 855774099891798052) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 33537051025429) (lf 105565331415104) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526441) (lf 116558836432926) (lf 12953526441) (lf 12953526441)) (node (lf 974937) (lf 14161313828) (lf 974937) (lf 974937)) (node (lf 17114783927) (lf 8560036937906308562980) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355835527) (lf 3178765) (lf 8560118009296671146032) (lf 13355835527)) (node (lf 57728185999369) (lf 864770297587531792) (lf 57728185999369) (lf 57728185999369)) (node (lf 869299194305118384) (lf 9372062976718496792620) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1040479) (lf 127552476479496) (lf 1040479) (lf 1040479))) (node (node (lf 1171471) (lf 3539285) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 100066161573916) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 9150593972437638709312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 6936741461720796839950) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 13087719452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852236851) (lf 15033171996) (lf 7852236851) (lf 7852236851)) (node (lf 53331750412365) (lf 139654889193596) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 792727003643379754) (lf 8523735119) (lf 8523735119))) (node (node (lf 105014032031887) (lf 139651064447102) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845889715) (lf 1135007172930797608) (lf 16845889715) (lf 16845889715)) (node (lf 1827015) (lf 950363986791481392) (lf 1827015) (lf 1827015)) (node (lf 136904835801273) (lf 9002803831672416895012) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1204357) (lf 2056435) (lf 127554355527716) (lf 1204357)) (node (lf 1351843) (lf 13691805772) (lf 1351843) (lf 1351843)) (node (lf 8389107741) (lf 9371954888128416448552) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 12617244732) (lf 16711885001) (lf 16711885001))) (node (node (lf 110512261177481) (lf 3522847) (lf 104465550524466) (lf 110512261177481)) (node (lf 128105521160329) (lf 7527046280379342618640) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111747289221) (lf 954876382914707534) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 6936714439023520940044) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9346855575561) (lf 3195245) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449485327) (lf 100067101212700) (lf 7449485327) (lf 7449485327)) (node (lf 100344827885064449117683724) (lf 138551887888456) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108474212521) (lf 6567779561946705330196) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282224791) (lf 756694358199435294) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669491) (lf 7822194193255813709854) (lf 135802102669491) (lf 135802102669491)) (node (lf 1008921229322191048) (lf 1004403881503293454) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121131109) (lf 1044932980823097394) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 2483101701) (lf 1139548161054572732) (lf 103365233573926) (lf 2483101701)) (node (lf 100616656707719) (lf 1117009268907638868) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200686117047) (lf 7527136367765052981292) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 720657313366704136) (lf 2056415) (lf 2056415))) (node (node (lf 13624500363) (lf 3277113) (lf 8707908141265799938108) (lf 13624500363)) (node (lf 26941055131661) (lf 105562780467216) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486430125394151096454) (lf 17047142526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 8707691942095406694412) (lf 1876069) (lf 1876069))) (node (node (lf 97316511015053) (lf 3391869) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288670225) (lf 138550679928860) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629901) (lf 9298276018015710412876) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 8707709960891962720276) (lf 15906726059) (lf 15906726059))) (node (node (lf 972878685320429716) (lf 11274616867) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1515577) (lf 9371810767442782191646) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 1826976) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 13959954512) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 1148553160883421374) (lf 8560136020396645777450) (lf 13221666949)) (node (lf 31338833174537) (lf 16644333688) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187618913452080) (lf 113261241024556) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8389369933) (lf 90169080578056) (lf 8389369933) (lf 8389369933))) (node (node (lf 112709673787531) (lf 3391821) (lf 129757942218856) (lf 112709673787531)) (node (lf 59926403915789) (lf 123154966773776) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 9150503900445091135552) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 129751768203276) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559497) (lf 864780748316999696) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446778294416) (lf 1144024264971190300) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 131405666967695) (lf 138552693194836) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 1071946882005975076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10478164998020038606868) (lf 112163273752652) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1116998273120780456) (lf 9150593953745941037086) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778263) (lf 1004403883113906214) (lf 778263) (lf 778263)) (node (lf 66528306077785) (lf 6789167521225479897124) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1122313) (lf 3326221) (lf 8707709976285125509168) (lf 1122313)) (node (lf 128104447402149) (lf 9663905808) (lf 128104447402149) (lf 128104447402149)) (node (lf 869298094524989600) (lf 954868686333313088) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2089183) (lf 8707502790911056789516) (lf 2089183) (lf 2089183))) (node (node (lf 43432789794827) (lf 3318163) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304812884133) (lf 927828389891653660) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 139650862661696) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 7010609502809062080526) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190509573) (lf 112155286593564) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094107685) (lf 16643981340) (lf 4094107685) (lf 4094107685)) (node (lf 53331750412305) (lf 1004393985495842824) (lf 53331750412305) (lf 53331750412305)) (node (lf 139654017663206) (lf 882798996190953514) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 8191210140627843072142) (lf 954868685058244672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16845791403) (lf 105564391079976) (lf 16845791403) (lf 16845791403)) (node (lf 2023575) (lf 1071972721602969648) (lf 2023575) (lf 2023575)) (node (lf 9187586568371679461560) (lf 8707664933691781955620) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1204359) (lf 14020088513050675347516) (lf 6494019617145101828134) (lf 1204359)) (node (lf 1351717) (lf 1144026468625399884) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 9298275998224501112872) (lf 16980091053) (lf 16980091053)) (node (lf 1007709) (lf 14161576004) (lf 1007709) (lf 1007709))) (node (node (lf 1006739467) (lf 3260709) (lf 8707709980683172020280) (lf 1006739467)) (node (lf 8560118005452542083208) (lf 94567664025616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412634141899923931268) (lf 1135020368009855054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 90169349013516) (lf 1876163) (lf 1876163))) (node (node (lf 44531361898505) (lf 3285391) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228210703) (lf 1008900880973791260) (lf 4228210703) (lf 4228210703)) (node (lf 130305886871749) (lf 113263388508236) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 90169885884436) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805764233) (lf 927848736225869854) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669479) (lf 9371720695450234617886) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229187940496) (lf 1004392886789505044) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905641320661) (lf 855785095008075832) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630618117) (lf 2089087) (lf 6567833617236861780010) (lf 4630618117)) (node (lf 1035927981128999074) (lf 1144030866671910996) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 17114325151) (lf 9150449846254446313516) (lf 17114325151) (lf 17114325151)) (node (lf 2056395) (lf 792721504474628104) (lf 2056395) (lf 2056395))) (node (node (lf 42333143932939) (lf 3440961) (lf 130854501072956) (lf 42333143932939)) (node (lf 59926403964965) (lf 7527172381168909221904) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 7527172407557188288576) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 7674692288364302270476) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697059465) (lf 3539325) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416605713) (lf 954868679756480540) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132620) (lf 116562057658446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250155) (lf 129752305074196) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269787) (lf 1116985077504344104) (lf 1269787) (lf 1269787)) (node (lf 66524816023593) (lf 112160789856286) (lf 66524816023593) (lf 66524816023593)) (node (lf 134704470204565) (lf 1004400584444756004) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800679) (lf 1099008062188847212) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 127554758180906) (lf 1006706695)) (node (lf 26940786647049) (lf 17046986878) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691389105) (lf 9371900847131911159852) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 91268592222216) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552868493) (lf 3408207) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 136349106503696) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311039013001) (lf 113262583201856) (lf 119311039013001) (lf 119311039013001)) (node (lf 15369543845) (lf 747685508603494414) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638247921714299016) (lf 1008913528579162128) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308920467) (lf 1117004865827602460) (lf 16308920467) (lf 16308920467)) (node (lf 131405532684431) (lf 136354475212896) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413930598572) (lf 792724804620124198) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1302559) (lf 123158390030432) (lf 1302559) (lf 1302559)) (node (lf 16845889725) (lf 138549069316126) (lf 16845889725) (lf 16845889725)) (node (lf 1777875) (lf 950356289807319082) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466033208) (lf 8707628904894762926116) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 9740205152082650513412) (lf 3522833) (lf 104465416306736) (lf 9740205152082650513412)) (node (lf 101716168335497) (lf 819742003263946768) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630403) (lf 1135012671428460608) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 765699906978791436) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 87420906365063) (lf 3473761) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488486540) (lf 1134993975837704220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772246155) (lf 8265060189303468556360) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 134149948997646) (lf 1908841) (lf 1908841))) (node (node (lf 14295408773) (lf 116559171977244) (lf 14295408773) (lf 14295408773)) (node (lf 7852204069) (lf 1144050653250650140) (lf 7852204069) (lf 7852204069)) (node (lf 53331750363153) (lf 14966390792) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144045712696983758) (lf 11409817642) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 15100813471) (lf 12886237248) (lf 15100813471) (lf 15100813471)) (node (lf 1126004373065121946) (lf 7822338313941447966760) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 5973385289) (lf 1004406082942500914) (lf 5973385289) (lf 5973385289)) (node (lf 8523849851) (lf 8560118002699601379364) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1335435) (lf 139105067245805) (lf 8560081975002093977638) (lf 1335435)) (node (lf 125905692598437) (lf 1117005970372755534) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 918834391085056044) (lf 4362592287) (lf 4362592287)) (node (lf 1007643) (lf 15571083368) (lf 1007643) (lf 1007643))) (node (node (lf 9597722763) (lf 3227943) (lf 114361557975096) (lf 9597722763)) (node (lf 10994736873683535806474) (lf 864791193677463568) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302198343) (lf 1135023666544738388) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 8707628891700623392780) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398541) (lf 3408249) (lf 44533509398541) (lf 44533509398541)) (node (lf 7449600039) (lf 105565330604060) (lf 7449600039) (lf 7449600039)) (node (lf 130306155323589) (lf 9371900864724097204300) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 6936777493816350752788) (lf 7449976939) (lf 7449976939))) (node (node (lf 12416458901) (lf 13087522846) (lf 12416458901) (lf 12416458901)) (node (lf 105015642742935) (lf 1116992773750194206) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990867) (lf 14966489108) (lf 1990867) (lf 1990867)) (node (lf 136905641205973) (lf 12349341752) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 9463472261) (lf 14093884494345342271550) (lf 8707655929791062081578) (lf 9463472261)) (node (lf 1384489) (lf 15033983072) (lf 1384489) (lf 1384489)) (node (lf 35738356260913) (lf 8265042159511796252716) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810525) (lf 1044923083607834632) (lf 1810525) (lf 1810525))) (node (node (lf 42334217805837) (lf 3178821) (lf 134153170223166) (lf 42334217805837)) (node (lf 33538393350181) (lf 9150503874056812068880) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485861384) (lf 109964048269376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564549) (lf 9002857861673805905932) (lf 7852564549) (lf 7852564549))) (node (node (lf 88520417976457) (lf 3473791) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318390276241) (lf 1135012667535654940) (lf 97318390276241) (lf 97318390276241)) (node (lf 100949364644900102929465414) (lf 136353267253326) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478765) (lf 792723705108496420) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671579275) (lf 1008900885470511148) (lf 10671579275) (lf 10671579275)) (node (lf 136902151184567) (lf 8265069173412979130398) (lf 136902151184567) (lf 136902151184567)) (node (lf 9002984002601856041108) (lf 1044957720103157796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130743) (lf 6272640672762163413028) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11208302727) (lf 3211529) (lf 134151828045866) (lf 11208302727)) (node (lf 57727112224777) (lf 711647907975233552) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115557171361) (lf 136350985551916) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980353229) (lf 101164197019656) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046280383705464964) (lf 3391829) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 9372062961325334003728) (lf 103915460059277) (lf 103915460059277)) (node (lf 7969930299079227113608) (lf 9150539929242110165056) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 10738581518) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403094675) (lf 89620801110044) (lf 10403094675) (lf 10403094675)) (node (lf 3825623061) (lf 14227767324) (lf 3825623061) (lf 3825623061)) (node (lf 8781650092566125265038) (lf 9372063005305799114848) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413527748780) (lf 1044926383753330726) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10551960982613777367054) (lf 1597622) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12684976283) (lf 9372080983420424912926) (lf 12684976283) (lf 12684976283)) (node (lf 1777815) (lf 14966669354) (lf 1777815) (lf 1777815)) (node (lf 136905775456441) (lf 6936768495413189017636) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 92918464454791) (lf 3440925) (lf 130853695766576) (lf 92918464454791)) (node (lf 97318121808009) (lf 9150296708473952649232) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681079912863791333380) (lf 13423263816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622460577) (lf 882793497290637324) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 113810124955783) (lf 3162467) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228259883) (lf 918826688060915740) (lf 4228259883) (lf 4228259883)) (node (lf 42336231399437) (lf 116561655005256) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282128667113555558440) (lf 792721505279934484) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2080563207) (lf 1335324) (lf 2080563207) (lf 2080563207)) (node (lf 7852236821) (lf 7822176178857304195102) (lf 7852236821) (lf 7852236821)) (node (lf 114912858316945) (lf 950363984375562252) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846315699) (lf 936845490254381104) (lf 16846315699) (lf 16846315699))) (node (node (lf 12953329809) (lf 1116999922857476160) (lf 12953329809) (lf 12953329809)) (node (lf 4362575917) (lf 113260972589096) (lf 4362575917) (lf 4362575917)) (node (lf 8120901705) (lf 1004407183125233724) (lf 8120901705) (lf 8120901705)) (node (lf 8523833451) (lf 7674692301558441803812) (lf 8523833451) (lf 8523833451)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17114816755) (lf 104464611000356) (lf 77978150488493595035746308)) (node (lf 303139) (lf 13423370312) (lf 303139) (lf 303139)) (node (lf 68723839311901) (lf 123156577386536) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101272265) (lf 1099000917242314812) (lf 15101272265) (lf 15101272265))) (node (node (lf 13490004101) (lf 3408159) (lf 8707709977384637136946) (lf 13490004101)) (node (lf 101716705222793) (lf 819749699845455888) (lf 101716705222793) (lf 101716705222793)) (node (lf 125908377215173) (lf 1117004869988712524) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976446263456) (lf 10738565132) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 927828394321764486) (lf 3309929) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449485351) (lf 1116985074618007580) (lf 7449485351) (lf 7449485351)) (node (lf 59928551661581) (lf 9298167929425630068808) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915945) (lf 1098966279941685268) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671546515) (lf 138551552344092) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091763) (lf 819749700784979998) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912724066449) (lf 1004392886386851854) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329415253) (lf 828760198708920370) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1089541) (lf 139104127525053) (lf 7010609516003201613862) (lf 1089541)) (node (lf 1026915284114751620) (lf 1008922877850550356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575583) (lf 1135007173199233068) (lf 12953575583) (lf 12953575583)) (node (lf 2056413) (lf 720652915320127496) (lf 2056413) (lf 2056413))) (node (node (lf 11476787339) (lf 3424565) (lf 104466221613116) (lf 11476787339)) (node (lf 1417261) (lf 7527136352371890192400) (lf 1417261) (lf 1417261)) (node (lf 15503843527) (lf 1144037462869262432) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 96766418878476) (lf 1990851) (lf 1990851))) (node (node (lf 10035389090457605750792) (lf 3187075) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477613) (lf 123157516910620) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 136353133035596) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 9002839851673342902292) (lf 16040960235) (lf 16040960235))) (node (node (lf 14564139145) (lf 900812289283219496) (lf 14564139145) (lf 14564139145)) (node (lf 9076626847213796245654) (lf 105563719991326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 130856850292846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117027414004498644) (lf 12751994942) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 11074117765) (lf 1148555360443678942) (lf 101166478721066) (lf 11074117765)) (node (lf 31339370061863) (lf 1144037461594194016) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047702584) (lf 9298077842039919706156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 6493992579054663139336) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000834017453136196747268) (lf 3408201) (lf 129756331606096) (lf 81000834017453136196747268)) (node (lf 59926672416781) (lf 9298086833846011674640) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 7822338327135587500096) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 8781587004781436207116) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844559501) (lf 107212047613968) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318323159184) (lf 13422362652) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405666967755) (lf 9298167936022699835476) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639725) (lf 936838893184614436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 33537050976269) (lf 107215270101056) (lf 33537050976269) (lf 33537050976269)) (node (lf 136902151184553) (lf 9150539910550412492830) (lf 136902151184553) (lf 136902151184553)) (node (lf 729111) (lf 14966620196) (lf 729111) (lf 729111)) (node (lf 16577781943) (lf 91270471270436) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208417415) (lf 3195149) (lf 101166881374256) (lf 11208417415)) (node (lf 97318121824421) (lf 900799095143366672) (lf 97318121824421) (lf 97318121824421)) (node (lf 869299194305118368) (lf 900825490804768832) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 778271) (lf 129751499767816) (lf 778271) (lf 778271))) (node (node (lf 2080514063) (lf 3359067) (lf 2080514063) (lf 2080514063)) (node (lf 130304812916909) (lf 864777994168942620) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 9371954901322555981888) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 6936768483318561112078) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 105564055535644) (lf 1220629) (lf 1220629)) (node (lf 3422855189) (lf 1117015860944044060) (lf 3422855189) (lf 3422855189)) (node (lf 44535523155985) (lf 9372081032898448162936) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773485263) (lf 801734202898137130) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 8191075032088930599054) (lf 918839888039215168) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819194011) (lf 1144014372185554984) (lf 12819194011) (lf 12819194011)) (node (lf 2023647) (lf 1004417077924724784) (lf 2023647) (lf 2023647)) (node (lf 1121531563521933528) (lf 96768029491236) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1335429) (lf 2056427) (lf 129753378816036) (lf 1335429)) (node (lf 1368227) (lf 1144026463994478627) (lf 1368227) (lf 1368227)) (node (lf 68723570745373) (lf 136350717116456) (lf 68723570745373) (lf 68723570745373)) (node (lf 1777865) (lf 14966816828) (lf 1777865) (lf 1777865))) (node (node (lf 13490266249) (lf 3178789) (lf 129754318340146) (lf 13490266249)) (node (lf 6789194545579406164104) (lf 7600833256674315042832) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377182341) (lf 1008919578443251790) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 7674584201973245181964) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854093) (lf 3244397) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228210727) (lf 900814488306286620) (lf 4228210727) (lf 4228210727)) (node (lf 100344827939109294114947084) (lf 139651399532616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 6789140490831622602772) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12282159239) (lf 100066498166814) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091751) (lf 8264916051025648255006) (lf 105015777091751) (lf 105015777091751)) (node (lf 941365585509941392) (lf 1044957718626762766) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131093) (lf 1098976176351641650) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4630585349) (lf 1139548160517701820) (lf 104464745218086) (lf 4630585349)) (node (lf 127005875314855) (lf 1135023662652096547) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200686117023) (lf 7822284272944942678060) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826971) (lf 738678308946083848) (lf 1826971) (lf 1826971))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 9003056046445689634876) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 9150449830861283524624) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 1135043457754038392) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 9002839847275296391180) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697059469) (lf 3416479) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477585) (lf 139650191573020) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132676) (lf 9372062994310682837068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 9002857866071852417044) (lf 16846282987) (lf 16846282987))) (node (node (lf 972878684649324680) (lf 11275624488) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362543145) (lf 8265042151815214858270) (lf 4362543145) (lf 4362543145)) (node (lf 134704738771093) (lf 1004393987374891044) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523817079) (lf 1062977066146562152) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221798021) (lf 9408965512754617893054) (lf 8707709972986590625834) (lf 13221798021)) (node (lf 57728185999399) (lf 16643981379) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691421881) (lf 8265096202707324796972) (lf 106115691421881) (lf 106115691421881)) (node (lf 6241755165) (lf 6494001586253917896712) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835723) (lf 3457357) (lf 134155988795496) (lf 112711552835723)) (node (lf 59927477723149) (lf 9150593946049359642640) (lf 59927477723149) (lf 59927477723149)) (node (lf 119310502109321) (lf 9298077853035035983936) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 130851279847436) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844690577) (lf 878307490117713936) (lf 114910844690577) (lf 114910844690577)) (node (lf 1466419) (lf 927853678659469340) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 139652204838996) (lf 131405532717255) (lf 131405532717255)) (node (lf 130307497500845) (lf 1098968479770247204) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164998020038606860) (lf 113262785380430) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819341491) (lf 9298167906335885885470) (lf 12819341491) (lf 12819341491)) (node (lf 974919) (lf 1004417077253636134) (lf 974919) (lf 974919)) (node (lf 66528306077753) (lf 6936741473815424745508) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 40134926016521) (lf 3375377) (lf 9002857881465015205936) (lf 40134926016521)) (node (lf 101716705222823) (lf 1116971880478375952) (lf 101716705222823) (lf 101716705222823)) (node (lf 1597507) (lf 1008911881861857344) (lf 1597507) (lf 1597507)) (node (lf 1826975) (lf 78074720927756) (lf 1826975) (lf 1826975))) (node (node (lf 5301854223) (lf 3375457) (lf 5301854223) (lf 5301854223)) (node (lf 130303739076749) (lf 954849988058529820) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 9298276011418640646208) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 103363622961166) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704491029) (lf 112161125400604) (lf 5704491029) (lf 5704491029)) (node (lf 4094107669) (lf 16912449564) (lf 4094107669) (lf 4094107669)) (node (lf 53331750395977) (lf 1004399483054063624) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407344877774) (lf 1044928582776586282) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 855787295240175770) (lf 9150449844055423057960) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076798002143725928598) (lf 1071979318672736304) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1121531562716496056) (lf 9002812838871671652388) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1335431) (lf 14020088513050675216444) (lf 6936741474914936373286) (lf 1335431)) (node (lf 3020234789) (lf 954876383787122766) (lf 3020234789) (lf 3020234789)) (node (lf 139101174472877) (lf 9372080988917983051816) (lf 139101174472877) (lf 139101174472877)) (node (lf 761883) (lf 14966882372) (lf 761883) (lf 761883))) (node (node (lf 2885787659) (lf 3309861) (lf 9002857885863061717048) (lf 2885787659)) (node (lf 8560118009301034123400) (lf 9150359758868735950864) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412670170696942895236) (lf 1144027567264612430) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 6494019602851450667020) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398543) (lf 3482023) (lf 44533509398543) (lf 44533509398543)) (node (lf 7449600043) (lf 11543085084) (lf 7449600043) (lf 7449600043)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150634525732254580904) (lf 6789149498030877360148) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12416458903) (lf 1008895937332641822) (lf 12416458903) (lf 12416458903)) (node (lf 105015642841255) (lf 954863187164561438) (lf 105015642841255) (lf 105015642841255)) (node (lf 696403) (lf 1004403881905946644) (lf 696403) (lf 696403)) (node (lf 139104664576213) (lf 1044936279357980728) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483200005) (lf 14093884496544902529118) (lf 6789194546121779052586) (lf 2483200005)) (node (lf 1035920284480454790) (lf 15033172003) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1144019871287656606) (lf 9371810775139363586092) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1663131) (lf 828750301493657608) (lf 1663131) (lf 1663131))) (node (node (lf 24740957921293) (lf 3506497) (lf 134153036005436) (lf 24740957921293)) (node (lf 33538124898317) (lf 109960827043856) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874249) (lf 7600959383852160712768) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 8560136003903971360780) (lf 7852630117) (lf 7852630117))) (node (node (lf 97317584773263) (lf 3359103) (lf 97317584773263) (lf 97317584773263)) (node (lf 35737416572945) (lf 1008911876090232860) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854107422429315212) (lf 9298113889528636407886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 134150351650836) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080612379) (lf 864785697394393132) (lf 2080612379) (lf 2080612379)) (node (lf 1405189058732695592) (lf 9150503881753393463326) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 9003002018649834406084) (lf 1004403882979688484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130803) (lf 15839002732) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2617319431) (lf 3293443) (lf 9003074050948594499626) (lf 2617319431)) (node (lf 57727649128485) (lf 17047249022) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691389089) (lf 123156845821996) (lf 106115691389089) (lf 106115691389089)) (node (lf 16980386013) (lf 8560081958509419560968) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552835717) (lf 3457359) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577771) (lf 138548129792016) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 9150512907644345892928) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 765699907113009166) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7674638256168252850312) (lf 13087408144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1089971177395601554) (lf 1135019264605519900) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092566125297862) (lf 138553498501216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1067481769849749676) (lf 801732003874881574) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10551960965571011592206) (lf 1490979) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685041835) (lf 139648580960286) (lf 12685041835) (lf 12685041835)) (node (lf 1827033) (lf 1004399485335765034) (lf 1827033) (lf 1827033)) (node (lf 13872496543862660726840) (lf 93469494558756) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 9740205152083120300038) (lf 3178773) (lf 8707908134668730171440) (lf 9740205152083120300038)) (node (lf 128105521160359) (lf 7084261372214724771856) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663171) (lf 1144019870683217984) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 792721504743063564) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 113809185431687) (lf 3490145) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707709974640019669132) (lf 1144001175226662940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8634004080183119200394) (lf 112163608428616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 738678309751390228) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 116558232961156) (lf 116561319460892) (lf 116558232961156) (lf 116558232961156)) (node (lf 7852204053) (lf 1144052852273938460) (lf 7852204053) (lf 7852204053)) (node (lf 12396576851988690042896) (lf 1004392886252634124) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577896691) (lf 801737501433020464) (lf 16577896691) (lf 16577896691))) (node (node (lf 106113677910161) (lf 12885450816) (lf 106113677910161) (lf 106113677910161)) (node (lf 1126003272882405530) (lf 8265060171711282511912) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 8120901717) (lf 1099000916571226162) (lf 8120901717) (lf 8120901717)) (node (lf 8389615731) (lf 9002839860469435924516) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 1597579) (lf 139105067245757) (lf 96768163708966) (lf 1597579)) (node (lf 774711505958748292) (lf 1135020368882270286) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8523358271) (lf 927841590339813420) (lf 8523358271) (lf 8523358271)) (node (lf 104576584825608356753915930) (lf 15839518828) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10403029131) (lf 3162411) (lf 127555697705016) (lf 10403029131)) (node (lf 11611234443) (lf 1008906381753581584) (lf 11611234443) (lf 11611234443)) (node (lf 6912860231) (lf 1144030865799495764) (lf 6912860231) (lf 6912860231)) (node (lf 1892515) (lf 93467883945996) (lf 1892515) (lf 1892515))) (node (node (lf 44533509398537) (lf 3424633) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449403407) (lf 109963377180700) (lf 7449403407) (lf 7449403407)) (node (lf 114912724033677) (lf 123158993305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255283307) (lf 9002812830075578630164) (lf 8255283307) (lf 8255283307))) (node (node (lf 12416360585) (lf 100066833752104) (lf 12416360585) (lf 12416360585)) (node (lf 135802505322663) (lf 1135007172259708958) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728659) (lf 122606553661476) (lf 1728659) (lf 1728659)) (node (lf 139104664461525) (lf 1044938478381236284) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000343173) (lf 115457101795695841518534718) (lf 9002803834970951778346) (lf 10000343173)) (node (lf 26940786663461) (lf 1135030259721961507) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356228145) (lf 109962706092076) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321749) (lf 1062937482117349384) (lf 6510321749) (lf 6510321749))) (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 114362363281476) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 9298077826646756917264) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 9150485886046581620800) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 103363488743436) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316510998665) (lf 3506559) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766673) (lf 1144019866924613660) (lf 106114751766673) (lf 106114751766673)) (node (lf 100948774286038799349235726) (lf 138552290541646) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 801730904363253796) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1302683) (lf 1008913530458210348) (lf 1302683) (lf 1302683)) (node (lf 12416639145) (lf 113260301500446) (lf 12416639145) (lf 12416639145)) (node (lf 9003002017000365523092) (lf 1062972118612672548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 6494001601647080685604) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13355786375) (lf 3227913) (lf 8707664940288851722288) (lf 13355786375)) (node (lf 31339370061833) (lf 756683904920027152) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557105825) (lf 138550008840236) (lf 106115557105825) (lf 106115557105825)) (node (lf 1135030266232471756) (lf 9002857859474782650376) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 918828891648401546) (lf 3424597) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125901) (lf 9372080975723843518480) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560226109437932765320) (lf 9298113881832055013440) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 6493992582353198022670) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 107212987154460) (lf 12013707411) (lf 12013707411)) (node (lf 7852204083) (lf 1117009263874179100) (lf 7852204083) (lf 7852204083)) (node (lf 8781650092016033906830) (lf 9372081019704308629600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1062940782262845478) (lf 1957999) (lf 1957999))) (node (node (lf 88521357615247) (lf 138550680248444) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845873323) (lf 94569274638376) (lf 16845873323) (lf 16845873323)) (node (lf 1728711) (lf 950360688256548912) (lf 1728711) (lf 1728711)) (node (lf 136905641238745) (lf 7231916400593078714404) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11342520455) (lf 3473693) (lf 134152230699056) (lf 11342520455)) (node (lf 128104984289445) (lf 7084306408210998558736) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115941660810297348) (lf 1117002670965456968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764496) (lf 1044923083876270092) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 711647915559436422) (lf 3309923) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288686607) (lf 927833887449874460) (lf 3288686607) (lf 3288686607)) (node (lf 59928551710733) (lf 9298113886230101524552) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751456828358694338600) (lf 801728704534691860) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1237139) (lf 1597468) (lf 1237139) (lf 1237139)) (node (lf 7852040213) (lf 8264898036627138740254) (lf 7852040213) (lf 7852040213)) (node (lf 123709085573321) (lf 1004407179904008204) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056519836713138) (lf 1044931881311469616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15100813457) (lf 1135012670153392192) (lf 15100813457) (lf 15100813457)) (node (lf 4362575901) (lf 9150512894450206359592) (lf 4362575901) (lf 4362575901)) (node (lf 15101272277) (lf 1004410481660166204) (lf 15101272277) (lf 15101272277)) (node (lf 17114833147) (lf 8560136017098110894116) (lf 17114833147) (lf 17114833147)))))))
set_option maxRecDepth 524288 in
private def p38937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19642dd52558b3216ea929c4830b6d49462be84eb0a61493e45b91e703b549363618754a497073c0588150a49316642db524791f223da8d7c727235d491632b882ca4870cbc22452418dc21b0c38a523f8cce039c0ee523d81be02e475f523b8b8e19d28fbc59723ed482e200920aa46b199491a5239927223ba8ffc66523fd48de337842b031a07a291ac67511de24e48ffc885126e47fa8f7c61123dd485e3329216a4031944900521b8cd2486a919c933246323e444081cca45f06f407881e6a45b4394223922b91ee48a647c88b6a44f10048e85203a4062372912c8ef244724e449b5221880e474290fc16f2411487647790e4a4031084900521b8c06194c3415219907224dc49c88b1088d485e32191d1240a24b42e2892f11e219d290ac66923f1484e25084e2a207440c40b5211925e24b2907d10f0b51483649888df0b51231e46e892f118d482e40b910321c947ce30883c923e5237e49088dea413192c903c5970be616a488790e4a40b19943fa91d1107224b4901c92f1275480633287f523a224b44978887127647fe0ec85d3107147f640587b923f719b42148848a3f318248f051f78b5247d646f892110fa07328f9c1f3030206b28f8c8170cea440e881892ca3df06140d651ed8c3a205a8f5c781102d47a63c987990d55479e47c888aa3cb1ef43f551e3925e21ea8f0c6570d05477e3ea91dd91ee23e449151db888e476644291d7927222c28eac1850f8a0e928e9c66d0f7221228e8c7f5102d473e0e691cd910a472e49c8878a3930604875475d8cd21d728e3c6030fd547160de81e8843300ec10c51c38cb2120c2dc51c1814244fa8dfc6f10dde17ba8dec7330ed9466640587c5109145f610786f122f9445e1079117072a17bc3789198a22f083c11a83cd0f76445a8ddc6a50d32017411b51b9808a03828dbc0a101b146d636885b50f5546ce3618712a3631b1438951af8d861d5a8d6c12d01b1244e4898890a2f31b9c8bc51ab8dda1db2071c6cb1059037e06f800b01c546a630685eea29b1bb4399914d0475469e36186e704e61c4a8d2c6d10f45468e39382f6a3431b9c13991648cfb17642ed867ca33f1b843b6519d8ca616ea8cdc60d0e1e1fb28ccc069046d0e6e1cd85eea32f029c15245178c76437c28b80e0a32b002407f519384261dec1ab48c391da230a8c8c89b111d14b607085198a3214b431d518f8dc61aaa8c6c4550695462e2528024a313025c063518788e2168c23f518582be05da8c1c095021e02fa8c0c6010bdd45fe3628714a2fb01a411c51178de217ba3f8c04d222d1fa63f485db0fe1241648c8904a2f7070c0e08024a2f3018c11d48679252219a8bbc42d0ed921464288006a2eb018c1528699047545ce48c890e893311cc29584988d7b11c435e85a30901436e10690daa2e3149c28a863aa2df18d429a48338d1a242c49388fc905720ac3138832a2db11cc24c516b80d217ba8b4c6e10e29459e370871285d7083402382eb043d45960318236922724a4451485990b2244a44dc9271135458e106804f0daa089244ec90b0e81215642a889ca2c31d4c8afc7290e5618ea8aec6ab004a08c435580250f8e456e0c783a8a29f099c106915904461a3c348914ea2b3002400582370d320a928abc72d0549219644f8864a2ab11cc02786d50929454e239804f0daa125a44fc927113d45463968756a29f08dc8a6c013054914e62ee83a88a6714e43128532a297031c8a4c91110d723b4435514790d2451648c88c0a287083402786d50445450648788939232224a89fc73305491d7632985ff0d011d663ac86910eb90b9e41082e70ea944f6437913b9272221289cc6c70e2144de3668828820f18dc2984105820a004c083513197a62b540748d3c95b72b6c8988abb0ac62b1256dcab719ee159c67c4acb95961e4456d51318ae215ac68a50c3a26212d486151359822303c3c48c02a2671c4413f86c305ed44c672e87cf1cd144be3d787d7225b112c895c91f124222d233ec6690cfa211c31a85568e371c6c5d848c9922e2322894c6690c0e162c340471b97021bdc5e947198e361a3c38c5127865230ca892c6690b3217fc2f74e4b849608fc72551238cd2182434151218cd215ec2758558a1f719ac87d511f8412081c1058fbca23b028416a80d8a237133425f85ee9aff1ccc3b74d7d9afa35fc2f747358e6a0a9288cc80f101a1aaa272c1bd0049137e27285d909bd445e23985b50da2126288ac7310e5e18ea889c60f035d444630781b0a21f23c4886c92f11b91c0e1ff8cd28e031c0c3448700a217192c2d381cb2213237c490887ca20f19140e58673220b21ec881c92f11e1440633685ef108218ea87cc6070cd215fc87c86250cfd17362e985cd107143fe33584a109d615e42ac50fd8cd215fc87dc4a10ab943e625086690afe156287bc80b109543d633485850caa19fa5c1c80510611dce1e483c517051dc63b986990ee143ce1e18611036143c641c888b11f224fa1f8c7c70d5506ce39b863a835306cc2ee81a887df0fc431c83eea1df1b1438850ed8e8a1d2c355474d8e8e1d3435550eb837e07a2874c1ab035a439e04483cca1cb19842f9863f0ce9438e32086770ae62b52870c6410ae6142a86fc09f014618ea86ec6a50d22436e0258226a1b3057c1ab50d7840e086286ac04501b5) (ReplayFast.packedGroup 6 0x270e10891569373195c47bc66903ea4a822ddc805137216ec5c789c317be2e241d783fb0c22306c8e98b950c8a198420f92e3116622dc49788f910f623dc60c4c1b9372106c2dd8b8f138618445ef8b89075e191433083fb0656110c45988b7125e23e443d88f7170e10cc5ca8c198cea43942e28b8d243230bc0b3915c93872f7c5c483af0cc20fec4e18b928b7726e460c8c1b137a2f7c2dd83af037e19bc0c08611186247240f781f118421ef41e18c2b0751457630e86150399377e0b3816f185e313a618cc1b0862308260dcbdf0b760ebc60d84310f7a063493292cd0cde18441e181f1074a0ea41098c2b97be0d0c19591651bbe46fa60dc5bb0cde201460d91d3239207c45ef834306564b746144c1b837e10d461486450cc20fec5ef83af0836111c45b88f911ee19d42fc85c50cee15844588939126e20f43af832b1856078c60d4c2f8b3249aa615cbdf075e060433781e725ae0d0c7c24c19937230ac2dd843117be0fec60c926503e230bc6188c5a9bdb165c2fb816f0f1e192c2d44dd58b32494a61bc0b90ace049261ac599238530c65ef92df152530be33784312331306660c8c5c985b23ec45c844c985726e42dd83fb17be30846128c198cc20ebc4e14a898cc24afa4e1d27711ee23e445b915c936f0cac83445bb8cde16ec21a9199183116ee6188c37183249940c68431259a19bc1fd8bdf03e22a242dd8c350c221ef41e183a507520f5c54489b717be0d0c8b2832d237e1bb46f28dd5062e37b22ddc6450cc217ec1d987af23be19d461788f111ee166432d8605125e23e443d89230fae1f5437b8781185616dc2dd848302ce30b405c81d2937326e433689c325522e1a834c66125b1307e24385b69387201421a81bf07e60fd4109866d037e10d40c081ef014e0a9439990f6937326e460f8c65172a06fc4e18805030230a421892cd0f7a0f0c1f983f507520d448344c1f937248ac60f92e117254b8e195841f08954b865ef83af25c218441ff90991c160674798816f171a49ae3cd926aa5c30ffc7d25069814e018c8ac91650d3a009260fcc1f20d14b7e19b834325bb107c83a50698cde47240f88bdf06860cac20f83ff20d1307e2188c1f18414b6e458844a983f10c40df8bdf075e191420d866517be4b6c96e81e30656112c45888b7127223e449b88f70cea19dc2e285f90ac220f43af8c1b983e43ec60d52dd86862f7c19583ff1ef54b6e0c086450cde07c40f392d781f2307e3328c1f06561d9422588b1116e24e447c893711ee20f42e28674a45726e45c48c35037e201496b83f518324b34053818d0f7a26dc152869922ca0f0c1d449b997be26e461b8c5b076a198493b88f711f222dc1ff915d865611324dccbdf137248ac96d841f0cca2e3c93b88f711f222dc1da915ca5b7199496d9265083e07c45ef92bd116e23e447b927715260cdc1ff834320d14b6e20f8bdf0cde19948e481f118420ed493b88f711f222dc2258337150d48ae5ef83b50cca106c96d8431171e49dc195922aa5b7106c3328bdf076a0cac22588b711f223dc93b8c20a5b348ac93b515d8656112a4dccc31171206fc33786450bf626dc4dc87af0cca20140c0867511ee23e449192d707e647241fa81ef014e30641a983510766477c3eb87d5185e1bdc3c085990cb618142dd85b7185618ec0ce8175090e1cdc8ae52d7886230628edc66723b524b63d787f5083e48621d1c7d5074624b2927c667065e039c9278448a1e3199487852d5a52a1f5290cc66524314b4e21692d18cda4662967c7f525954b36337818d037e07ba965c40d0f1647c2964c5eb0bd20e92963c0b903954b16275863aa58719b495452c182e600928efc5fb21ca1e3c8ef52bfa4ee23dc47c88b7257b0ec495dc3ff088d489633086430fea489295cc16f0c961e3c8fb52b7884a19a48cc43a3925e24721d0c3a10bda0e8a95ac88111f224ca959c6690c164782878d0f103b14ac63e29280a55f061430281aca50319b494052ad8c4e18a41f952ab8b2e1e242d452a988664662953c1d923b3476422552a58cd24a82951c54d02094a863058682a53f475c224529d865e1132932c1850cde499294dc16f23ed4a6620e8446a52f022c8885295a21a2472949c08300f60092948c3b1251f1e3c3ea51c5877606c40d6803f23894a363d79204a3e319842fd864323e14a2e2cb847b0b49483e2cb863f21ca1e3c90752898f7e1f0c355522ba456112a943c6050b754a161b08f40917322ec45c5283927a235e48b88d6a5031ffc424527f8bd2138293ec0b91d0d49ee3c587d4a4f310a42098468a4ef17ec3228674a44b20e49128674a1d719bc21a90eaa4eb167431d52738dce1c52938d0df0049497e209925ea3ff1b2411051cb839a472c8ff526d839a472c49b52378cde49b28e2c66f0856471402d81eca38b19bc2159237238a06ec012526f8bf215d4339526d884e43aa935c65b0b7548ee45888b7127223e444288f7247607628cec5992339223645d888ca4d33e4c7d183751e85499e32a85890d01499621890eaa4c70dec7f852618f761edc35551dba3b6076292fc8051059497645888b7127223e444288f703b2185c33a51d7a3ae24da31cc66d085e07a431c8848a47348e4442525b8a9a1dba914c809100e1aaa445c88b2452112292bc59924ad496624d85eea4af)) (q (ReplayFast.packedGroup 6 0x482a497c66124b924a6330923a924f165c88549218cc2441a48fc63f240d24662039200922f0df4981433186622e2248ac66124dd08663608218921b194491049098cc249da47fc21122e923f6108914c85cf1ca417348f98492392a45dc32f224d19e6108915883b7199c0ed429d8cc219e2105c20b053911f6238847c88ff11c423f448188e2120229fc6630a7d16a62cb85a88b4b165c2d245ab8b2e16aa33bc6610ced20e6332883883af199c0eb41dd8cce077241dc665107520de3328836907f199441f45458cc615122a1c6630a8514f6331853c8a83198c2a048ab917622aa440c8f91101001e48c800690bf246442f48bf925222fa448c929112123b6494890c919f245c4674873922e21ca475c921123d229e49088a690a724bc42948cd925e2332473c93911cd228649c88a0915f22bc48448c5915e2312430c8ed10c122b648a88ac8d1b249c3464851924e2142346c8fd0d1923a647f868c8c3f23ac30f48e791ce187a429c8e90c3d001e42980068ce71b74115c2090455076633381d88717198433941618ef605841c583569bab180432c8dd4a62706040f4483d8cca20f260fc65b183d499e3349266950f18445434c2f8c1e30ba8f7c3c323dd472633791c8a3c319b48f046bd80721af28bcc20f22f1465e1089196a2cb083c8b251c184224702988c6ed1afd1cd61088734a1ef19b487b4227841a089a112c20d044912462398490892f11cc24b477f8b3a1dfa0b2c59f02c90886106822084470834111421f841a087a11cc20f047108ee107823a8d0b19a434246838cd21a0a340c6690d0119fe334867e846f083c11b4235841e08d2119c20f046516fe2cc85be8b7316642dc45bd8b3216f227bc47709ed124e2398492892b11cc24a45598cd61562343c6690d0d12b623a84ac854b0844152455b8cd6156a2abc66b0aad1576335855c8abf19ac2af484f8cda213a423c66d108d212e336884a86af084c1ab50d984264362879c18521e507b633781ec83cf19bc0f341e98cde07a20f5c66f03d521263368848909b19b442652fb8c0e4bea966c4312599474e3ff91d2a56310b495851a1841e46828a7c2d1229d43d630390f4a61f05fc0d541ef8cde07ba986c4a30bdd4c2e250858109c54c262758534a60f48bc0124c1f8b321e7c60f53058cd612842f7530386ee0dfc7f95301835a06c40b99292a45f19bc91752ff898e17ba97ec431031a0e92906c79124194bee33486550b0a1a028b9c741118345cc46052f9836e4bbe3c892ee91a324cc47c88d0a41b165c328840d24194bde4718932a5eb1b2438a520d902e05bc90644b9918e12e2078c0f101ea0092979c4df09ba1b143728712a5e3022c26e52ef8ca2103494d50eb830243aa33ac6610ce94bb62f584e2a5d707d40d652e98caa15ec29752e783ea4992972c66903ea472296bc7af0fea1944206878b0746205a8ffc20d23fd4b1e8eb844aa4d7059c92a52359006200435551f9a552110a441c8bb110543c61fd882c985f06040f8808b035524de49c8665126e20e2615c66923c12a4691a85c70b8a43c2543c7bd07861fba442c0d30049169e2cb85a690f702e40e745b78b6e375424387568b7730cc43d85bb17be49ac54883af17be107433491f903fe2e246178669150e06dc333888511612a4643d866924d647e40ff860b186616ec5ef842117120d349638b89075e2a4461552c7875e06dc33392c7110b24e444280e703b54b1e4588c2f87fe110a548c16702de30bc54852a78cce4a9a954d1e3116549ae43d860b0b7630cc32b8669036e1a0c0ff92a9258e49ac96b52e18e4e4a22935c87b0c1619a432b868303fe0d345ef8c33171216ec0db92a924d64b1e2e3866717be10840ec8885127222c45c48c5d076a112a954c87b0c16195c334868303fe4b1c95492d7a5ae3192954c87b0c1619a432b868303fe4b1c1a68bdf18662e24935c3b525c243d4833926b25520f32935c0df24d63a9a970cbdf076a2e2438c8c3f152a1bdc03790650346395a543ca9b25522a1a963c5bb186621ec5ef842117120d3496390f501be2e247538a950172310a963cbdf18ba0ed489792bb8dee30fa950c8d310dd377e32792c6985307fc89448dd8c0630ba43dc5bb186623745ef8c290c22377c1ff83af036e30849618c5b08424a848ed88b30ba624bc90c887b22b947de32591f69853237461985bb17be4aec61492dfa586318296ec7ef0dca17ba96cc7b90fd530a632281b7075e0ffc95d8667100a30a48e9841b065648ec22152bb8c8a06dc33392baa57f05bc0e649b786d60d940e648dd936e237460cc66d2552308246ecbdf0b7630cc4db8c59076a316c21087af036e0ffc95e921923b622cc45a86150b8e24bc490887b11ba247c0e68c190faa059c6278781250d215e00388ed10ad26de4db92bf18ca19b496bd2a918494afe32285bb186606dc3338bdf2577108491d92a1875e4aea89fc211227d4a1e2cc865b250d26de2dd8c3317be0ed420e89b6a4d72a6c05c8c48983b2a1c05c8c1ca4a7059c0e6522b84ca39328e1c3b30fad46660d481ab030a0f3260cc59702de30628abc60f011605640ab809d01c2012402284dd186317ac0d54c2b9e3206748334c1ba3c621c22ddc5bb13722e42471c8f911c530663c785a890eb22ec43a48d39272234a5c4c3371529) (q (ReplayFast.packedGroup 6 0x52660c39236a55b18a495683f5292f0d5c00d82a4a92b1974a49c751105d4c562f9864b0ae602e41c5892111e2186c466910d0a1e4c542d454918dfa01cc4308906a91f15342c8548d801a464aa45c40d216d4d9e2fb9366a91305bc79754878cae503694087ff0f7e20b4a06882e8c734e2434185db0bba18e29c4c6290c4e10bc9c4842f10915216303858b0d0d520e47587d6a5ab4b542d254818d421d5a999c64708f64ccaa3fc7a51f7551262d49449070151f64498868a8f71cfc40c5475a8ea51f4a3d903905923a5aa3ec2a9057e0af474c547b85620acc7505475a8ea3f7474582b71f9151d6a3a8e8905863f3aa3cc2a905820af4827547785620ad48365475855a0aac7465473809651c63698226a8df01348b6546d8c2a19d2a35c4d3098617baa34c6e50dc617baa2ac63f0b5150ae362942aa8a70ac415e9040a89f513c931d45324c6422aa29c36506d24012a27d013289e42da6fbcdf728a94e3e3c7938ea87b50f41c54df79bee0d94a2954678d9e0bbc113546581f2079a9c7c63f271d51567d194551f1d518e2fb94618f1e191c9c7545f88f6169a97bd2f723a142e639f847b217151763ea91dda3ba0e2aa2dc77b21b1516600582a4a8af2014417945107ed51561b08f4ea8a70dec79f4df79f120da47a14df59b6a381c6dc83691be936d6a298df706f636d2a29c36506c2370aa28c2df1385504e0509412a89f0d84848544d86760be2a25c2a10d55512647188a8a88f181c34154458bf62482a21c645121244149e45441811e0efc0c29110a87f104ca16543d926e23baa1dc413077a50b2a1cc6e7047550de1a987a8a86b18248f2c3bd23c950ce1398346a62b1e0498a5431a6024392a17c04701b123fe05388fea85b1094232542b8d8620aaa14c7f5284f108c54854258c4a19faa11c0a1054930e62b985751871508623b863aa83f491c872412780de049a91fc423247d507631f838aa83744ec4778914a4531b8491448098bda07ba403c849109a4b643f78809100e1b8436286aaa8331cdc05682a4a82f011c11354158f5e1f52a09c69105495046384870d0d55503e41786cb25024b84425540d8d961e9aa05c7270d5523a647488c308f950268a3847ca73b03a49ce8540a80f1c3c3f7540581d2048aa01c0e903ad50061118009046d4ffe12a9066a7fb231444c53fb8ed21d9c35553f9a4aa4924414817527ef1b3424a492788f605bc49353ef908e21243af841b27de150a9fac8d30a7d4fce0db81d8895b12b42f753338b4a4ccc28853f18b4a4a5694a87d0a7df236444681daa7db21e489d88d3273f4e7c0eb53eb81ce076a9f4d13b03b54f9e34d87a2a7cb17d497753e38bee4bba9f0c4ef0a6d4f7e9e493dda20a19d29edd2470ce91de63bc87a2a7b3027406c53d791d61f529eac18503614f4e2508556a7a348d441453cfa72a23c2991d1e324224c8a9e6c6190a1d4f2e1b99004a79306dc0e653c789d2239a9e2c5db0bda06aa9e1c04909254f062f681aca77f127491d532d8c7e17cc2b7847b26594cd699a85a8a77b125c3668534a777018c11d4f998f9e3e6244ed38710611a36346889ca77306dc2f992eea76f02240d453b58ffe4ece3dc8846a76302240d853af86a61dfa9d6c5d90bd606ba9d5c70b0d554ea60bc81d6a74f18441e581aea74b1b548b653a38bda06c247ac8d711e94e860c081b0a73f174429f539d8c36075a9cdc4a10b214e663938756a2b317fc8ac53978caa448a9cac0b926d54e4e0368120a7231b843b7538fa5aa16a29c6c04909291df63be90d8a6bf4d7c49e538ba21a16a29c4c5ed03d14e1e31a8536a70b08bc3e386f2a70703940f75381919e21fa9bfc70f0e1612529bec80510514dee21a9376a6f31fd49065377901621229bac8d711114dce91a863aa6e3174c3ea536f808600f4299536d8cae19fa9b5c64f23c623340e5861b0a154da602280d8a6cf37b43c792d4a6cb43b4276852ea6c7186441b53618c3a20e2476c71d0d5e1bf43a088ed12054d7e46b8540a6bb1fd43d78836a6b711e426d48c7901618ea25ec4bd118e16929acc0a7227d4d5e3d78838a6ab1d9441e526b8f0249aa9a9d1150aa613da9a8c4a10ab14d3e2778530a44b1ebc912534d8086124a9a5c4ed0c754d2604e80e08313063c0c45347a3ce07729a2c6090cfd4d0e3d791dea68344ec4778674a67f06fc0f7533d8c7e1e24872910fa21e1692410c8210c754cee3228675036e4ce6477913b03ad4cde8e681d6a66b44344788674a667233c47053318c7e1e3c98c532f8a864a0c41d532d8b4e4434995c8f1071512e6323847b0972169a994c7af264f1fd441c5325837e079a991d15d102d488691084e0a6431b4424a531fa52a16923d5c4eb0aad1e963d586930f494c7630486869227435c4898338a637186c29f53198716443c2d453178dda08ea98ac73b1055215e42b88e8a6071b1c24a530191e244346f6515b845a456a94dc0a101c149de32985ff0cfd21de4288876a4df013c36a8226a4bb1ffc423523b89d214f2910c5e90fd9482e2f487eea40f013424a52018caa19fa8bac89710d603228acc6530d05453601f80430b71017e02f85eea267122c924512782ce16f2885c04b0b7906260c48024a20f44cc38c50e38c0a4c022dbc5990b6d392e33090e29713192c94d49398c86) (ReplayFast.packedGroup 6 0x1aaaaa5c86b017d55263fa8a90aa8f08c41d3554584e2550e02e95418dda08daa9fc057045554f625b86fcaa771494a474ddb9bb60bfc6c84dc98db61bf26c4c66b0cde0c04183830d1b923624031809d0211364e6ee83191b251d263a486aaaa6f19ac33687332a6d54e60db8645039550762f9941caa6f1bb43ba553590be2292a99c66b0cda1dc2a98c6ed22c954be335866f014e018c0845529aa5237e46f082571b6d54b630887eeaa570dbc1b99002aa5354a46f4825b1b6554a612982611b79549e01a847d228e0302a92c02d21ad548e03480630ab1548639682d7232d547e35d951d228345043a054a98db61ad4a54951ca4b71c9c376925aaa3b00cc86b551b89964552727c6ed08e6084489f9235001602ac0568e4f0c751a2e344868b0e8154660399517918a218a78dd5171e360de47f4551786c60d8478755158c16499e0ff9266aa271d9441d550f893a15a429f54fd8c1608040d654fb8bf617e468554f38bda211c42486ed073a08eaa62c69b0f2a43ba68ac03d0252531267cccf919ee15a468a4cf98aca15bc67c54e98e4e1d4aa6cc1350b2952ee799900906e64272a5cc6030cb61e6c92453738cba4dcaa4bc4d10d8e010c24b52218c1a4882a02c5672809521e2d491091bbd4cce2fa9332a81b17e42b4838aa5c305740528024a57717e4a5c52ad8bf20a72940c5c30ba20e2c91c81d88a7b24f449f88d7248e14f42e1838aa32b18140418175035541367508fdd059a41b2821c0430d8e134424a4fd38e5a1b3c16d87569fa30b6402380e09d6f04f40a585309c8f0b6ca6e474ba5021efc8e984131d6e20ac723874b0d2a1ffc417865b0f4d3ade723874b0d461a542098eb70cba1d5c7e8833b2a053f46723874b08e64a042ed85e923a61ffc42587c323663adc32e86950d461d5c2098019003e11dc32b85ed0c5253fc3b78fd308d211940fe81a31fa13f4e16b94ae9d6f3adc723874b250211cc35180230d2a104c3df85db23a64ac4a0683570b7253f43ab82d707dd3f4607f84e10b2a156275bce470e961a8c00f8751054a391c3a5928100461efc958835729f5393e32d865d22d9391e108841304260fba722ce4704ae092c1318e449c8f391c12e82451c9d1d2e3ff84132a1e1a448e9884b25021efc3e18fd108ca4aec1e294f11d6e1d2c416882b0e9a3f4a81dd03b209a41c2723d0431c8d41367f382c91d4d40ee81d9005057e3afa81dc2bd05863a523a5c7ff08261d2c348846508d24a043e185e90bda176c42591d30d961b44417948729d2189431494ff034613843b785950ab23f4c17982f90142465406d4fd388264a043df87ff25624ab275bc7c30f7e3adc41587270e9a536275bc6d30f4d3a8e751904d1ffe0aa48354ea39d460aac15e8fd29d473f84158903a9d233a447ff8eb7057e41aa748d2e11d460af474852e185920b0c7f052bb8cb64b827e8c41325021f0c3df87ff25623f443a6833f29e620ba825c4af08f91d2e32e874b105d3ff65ef92bb18b93f467e88413295e4b827e8d50f0ffe4a042098691292d3ad62ac876e9d1f3a3c7fe82b31d693a3e15b82b11d1d3a6e8258e9b05923f42a4bc7bf2562525ca5d550f88264a043ff884b2a1e4a22a76d51329da3a6415a8e8ca9db0aeca7655139d724004159904eaa23544415b82c91fa9544674e82b11d25543e3938733295e20baa86c177035d415682a82b12019542e122824b1fb9077e0ef80a501fd542600f801101c1536636794d90445541e3678222aa0b0cec23253198be64c62a81c3c508c9307660e8b0caa0321d447d54ff83e607a2a79c65d0cae196c6428b2915423284a798c9aa9fb104c234819d08c953ee20983eea9f315ec33f54f7840230aaa7ac6d3044153ce0b79314870b1e3c1c254f1a8561c4aa77ce75056239c2a76c2cd1f9d53ae023821ea9d307f423452e188264a042ed87ff1096474ca06882f226e4b82a73d0df26d14186830906706be0d741ad907f1e3251cc7f351378cb61e7c89b9248a65744140e748aba3c64caa1c2cded02de23944558384a9cb3f9c74a82c7201d538e1ad8fd6a3bb414c83a82a9055e0ab480390bb28ce3b0282fd1dd0fad410e1288fbe9f2b3e541ad8f449fdb09f410f48a9a0c23fc4160908e87030e0491888a89f973f2c821905f05523fb2821c2af056a3f6281ac01b02ed3f2e821903505823f2aa70d0df09ca0362a6fd4df29c23fbc1bb8f0ca9c30dd41b98f1ea9bf420c78d837f1fd14ae62fb92b8a9bb1b3c11054db808a05daa6cc00f00224a22a6bc64f017a07429ddc6ed2775074ea3e90d68393072430b81d2a9ab1b8c3e454d38bf619d2a68c5410c260e2aa67c6410715533607e94cb81f60092a64c0df1d0d531e02494c5813a036aa61c20f041a0a4aa60c04b009e16e2a5fc69d0d461dbaa5ec40f039d52ee1f783f303860a92a5cc643071552de109821107dd52d636587a2a9671d3441754b18f461b442dc54af8c4e18a41fa54ad89e6009261ac60118691df630084e289cb011402485b881e3061c07841eb87ea1df41f7418b8d860a4a078c0f1030e07b40f5818b09c9519e0239466a957027408151fb901647eaa54c6fd294f22bc44c54a5837e07aaa51c5dd0bd61382a50c58709bd527e3c78fbaa93b1a843d341878376061c0f453358c7e4cd2a4dd3fd08f9)))) (q (q (ReplayFast.packedGroup 6 0x12842ca44fb89f6204ab01c2171ea15276348949cac0315bc55b45b78c0216daaffc61d03b557f68a681aaabf7100422391db11661874afcd2112bef10043c58816a58f107c9639328abeb002400580feabe7181c2bf9212a3b3039c20e91d903b944be21095e50b8e44baaf8c331066a2f7aaf7d3750a7d57b61fe8335089957ae21091db2bd3187490c53cd903218549e655e78f8e129c89255e58f5e108422592a71162187449b55e3a276488c0ed861d26ad57867f194772079577e3d78c76abbb1e2c3c78cdeabb711d42cd85eeabb32d1c37b8b04a63f032c0688024a61f18140b9930ea0f317dc98f5057a3661b0c6cf503fa07e0b041549056a07f41e415a903e82cb05fc0b253c18bb64f02aebc18300d55756a6e82210da620a2ae9c7af25a95746109820f074d30c62ec8c30ab5f1294035559f811656bcacf55cf89c61374363916cab9b016c01e8090a51f183c0d581ad011e0f324bbc5f7251d25d62cb864710a51f664ba8977004901e64b28963004901de03b800100f11f4e3e985c50fb1572e3d7864d0f161004902531fa63e1f62ae4c18501120efc0d8498f931e264401255c7830602040d552d58bfa191c23d878f25a957163d784212409570e3e287bf06ad57062c186810bb217742ac863703cd517e323945eaa9b083caa65565841e5592a8fc2cd2a3d21ee327887aa66317ec99844b98bea12e249cc7911271493e20e924e9b331cb46cc53198c7e4c62a95c3772a5551de1549476a67b17cc99e53c98c8a4f2248cc1b7123156ce33695b29bd71b446f555bf8dc246caa7cc65529f153fe0c094fea9e7019ca794fd181423f427f6c0411fd908661038218a46f060491b4e078bfe381aa7bc60b29ed18e60fd8638a68b195c9a24c1f8c02307aa7ec3bb030a53f2adec5f725dd56d60b795b495231fd42108a90a95b222c0ed455d8aba156c25494acab7708048ac523783e648da8c0c5992301153e2a7876ea6a718ec054935287471ebc1d191d0a5df4bbc30e920cab7306fc33788050cba18eaadbc1f1030206c49179292ab6b18fc2f993deab67166c23a86110f7217baad8c9c114a556be34e86950e2528ce3c7878b146556b60448714ab57179c31d49c1941a1cfc4e052e988e611dc97455a98bfe194c92455a388ee1a8c23a869d0b06568aad3c47308ee19542c4852e89b711cc23a869d0d2a181c2c584db09ba0234389558b8b0e562aad2c4730d4e1a5430287a32491568e3b68556ab43537c793835b1e25395e3b6855e9ca709f41114e458eca295a47cce451cae23e47e282551ca5567e23984751d37183c2704e8f9d1e3a6aacec8392b37174c0ec5599882e0cfc2365597842a53b4165951087cf0f9c31d559591060742ac9c5f517115646402882eab1f19b42cd847527571f149d5558d82ce18142dc558b88e611d4ac4c08b0c1e137272bce451cae3f84121901ca65718fc995941cab0f09fcac055858c0616e2aa4c6110b3611d43de93ab830a17ba9aad1e310f5366616b87569b2f36546cc836d1b2d48e6113833b0449478607984f30ab1381e32985b89bdf02dc05c8b8a9bd716d424b481b8e0e4eaa403c6090f72201a40ac8150c2a206a6f1c60b23c1376633586690cde2e3c0778c4a987719ac3348dd91876312c2b58c3c987715b42ba8c3a9bb319ac3348a93151e15a45454dd7836e55226e8c6772472076a6d9c88d12824d526c4cd891bae37bc18c8d8a9aef35dc7008db19b6637446ec82bd1b6137461558dd09b67378c6d982b11bad36fe7038bde9b7b36f46df82bd059637aa6dfcdb3058a36fa24cc0490d9a1262703cdc71c1e0af46f94dff9b32381c2d18dfea803002c0844dc18dce099c36494009b0336041648dc0ab0703bc3b28d90a8a3084c10883f69c030284a284d6f9ba6371c1218d749ad735ac6b74df98896475c41e4dd1855236e26e6c00f01c136f67008de3058236e26d7cdcd1b5e36f41208dd09b5f093c12d8dae9b9b37346fc82451b6d541e0239506ab031b24abfc047044535b612c82411ad955f66e38ddd055237caabdcddd0566360a6bdc137020935e637382349aef55dc6bc8d7b057a35daabbd5771b660b0c6dc557980260a92abbc2bf0592378aabac6e7071e08d2ab9c2cd1c3d55c636482850082088aab7c2792add368e44b886100e1368643088969b3f1a643ab4d739b3e36841208da29ad735ac6b982551b7935ae12b8d6a9bd3135c0484d6f9b6635bc12e8de89bc31b9c11c44418882383a6e5d5711bc236cc1208dcaaae355c46d782531b9955c6123823f1b6d55be3738d8f80ba08e26c6c62f0c5a0fca6b5c2631ad5361e37682349ad308f46c68d8704b609646c795611ad155b60318232aad755ac6e58d6f048636caab5d56b047e09246b5556b9ada09546d755698e3a1d02ab3c03f01215596373954c9ae354a4ab38d711bc2090412c9564aacf54a411e8db31b6e091c12f8daf2ac235aa6b8c23d047e094c12a8dcd2ac235c2ab2c23d2a52372cab08d6eaac7017411b4ddb80ba08ca6c4cd891bb5558602e955f8dce08daaaed55d2abe36bc12b8dd0aabf092c11f8dbcaabb36cc6f482451b95556e335866d18261d945fe5559821a555e02a8070aaab2f9c2118b78aaa717e465c5551a8fa02fa220cdfb088237caaa7c6690cde0812aa6c2370032) (q (ReplayFast.packedGroup 6 0x24d49e64d138ac64efa644c4e92702142a5b4c5fb2d5526de32492aa923b101c94c40ed87621f2c48e8f9d2c7203b46448421136e1e947dd878f2d7a2da468d49b7923a322421083b11f3a58e407685a11a2626dc5b4c5fb15121ebc59683bf161224943ea87d70f021bdcb5b49b788423e9c1d887af16d206dc1ff92bd1f4a4f5c90c88b3079e18548f189b71f21344e2108d2315122d5a644c3b10f96322448e8f9d2c7203b46988d5f1a261e94a4f8d529a270ec43028b7707fe2424a218cb311e6059c1df88eb186a495c60b8d130f021bdc3e954a18906022ca50491dad3e58e46449159076203b468d8d310f5e25dc48e910d1bda2d5ab71c16700da06aab70cdd50906022c2c392f2adbf33dc37b8bf8adbb03540ac56db8af61a02b6bc58b0eb95ade5b08dd516953226b1c8c892586329420e8a89165944ae89584468ef318d43138dd509061de4365852ead57190c33a545d8c8617eca2e53e9a7d222c2b51c8eb0fa53226b1c80ed19125a7e32a92a499134b0c6445639883a4dc2afdc5892c714dc6200878b0762111c45a88eb26e257ec30b91daa6e3171c9b84a2f945e476aa41c5d3290546962dc91a524a95a1e20e81daa7db4ad40e74d3781d213a49f681ce81db03b420e84010f160ec4b438447145f22d42e396b681db03b45178cff883a2a22517c0ed0c8217ec33a88f311d60ec447d88b9145e3e745968b770f5e10843ea84471f4e0d941c38f90945f4b0c59640ed81da45645174c9d87fe06dc2ff83b1257a476c45988b50ba6478c47587d52d3e0732518c1b7249d28be1d88b69147e290c1ff8ca52586357c05a878d8b8e5aaa3c2c167035503b607685fb0c8219d447d88b90f0a0ec420092988f0b5b6c07686410bf619d447d88b916c2107495e416b883a0762076c7cb0f4a5b54b6d80ed19fe28c45178b610bfa327469b80b58c9e06dc1ff83b10f5e10849eb96ab257a48643c2878d02f605f445888b3116a1ff491191e311d620f40e681cf0fae1b6c0b580b510ad47de2fb878f23ed03b6b6b96db1a8e2d843278c9d01da34de9618d5281db0ffc0db83b1145e28c43d7842127ae57ac22392190f0a1e340bd817d116222cc3fe92232d46578c8f1883d1a6e07343b180ed02d6215ab6dc7cb2db31e94a4f51f7836e05bc1ff91f6adaf1f2c3d296d58f163eeab69c3b317d92fa61d98be8ad9b11ecb6655e588425792b68ccbd20f22fb2b67c57f19795b362fb86470b4957963d795e50b8e44b2986c7c726195b2e07384232bc55b268a681aead8f1f14219884c89231b3424856c5830a0efc0d756b581ca5ad2b61c4a10b02573a9ebc4210f5e57ac22385c727ae22d2b60c185011e0efc88956bf877e4edab5ec78b0f1e351a9f8c5f727e15a8e3d792232bc65a8c41e56bb8c0e15fc33f56b1a2aa5ac424a512da25a1f5239bc73709ed5ae61978124ad6f23ac9b852c7865e4b1ab5ac32502a146762ff919cad67181c250857f09b9462e23a918aad631b3417956af82ce381ab56c5ff09ca594ab41d2352d055aae3d795eaad5301b4af956a78afe3352b52c86710b957e6afc891cad4703943af90fcad4344f4092569f82ce1e048ce450988f21422b4ec5830eb95a6e1549004ad331b0c388407d80fa0d12b4bc421194d5a561938c56ad270cac60356918f12205a03ec07d00495a3e3e1884ead1b108c994568b8f3e4952b44d0d907ed249621087af1236249489d9223117220f49ab844b061a57fa8ecc32f23b15a1e32695faad0b160487d407d831208b403e80f7095201aab41c82f105a1e5c3a656818d2e59fe35487a2acfb011cb0f53e78d1e4f9ab3dd09706f23fda78dcf1b1fe642041b38f22acf31a5435387a2ac2b0834b0a56778f161e3c6a65675a37e08e2b1fc68f2c7d1f2634e86a70f92576ab39d4690e2159c614791790531395e34e84750d4611dc72b566f8d1e51bab36c09d2cd159ae0c283a8acd3016c07f5667878a0cec23653a5809e4e92b32c6910d321c4ab31c04b0449598626b8718acbf027407f565d86ca4212b2dc7c70f821d32b2cc6970d4a1d5ab2bd46923655956119823500ce46fab29c5ff233a4c847035651846e019c1d2564f831217bab26c80507ee3804417564b88aa3e9aa40c69329015926aad8e20ac17083410882f08a230a64a0890ee8a1b14343098510a1df0a6414786e721dd1a0e214960b0d055916b2286cd0c76203c3a9530389924c0a955c5f72555591e2a4863aac8b1b343958752ac871b3c11256418d8a4f9c389563f8d321d4ab1ec73f18c158ee2ed85dd074958e62c184f6ac6f1a4435087a2ac6b03a429f562bac5652d2b19c7af17cd58c6250855eac5f0b54b12561dac5658722ebc5d70c7558b636586cd0b7d58ae34986a10ea514f627485650eca14f441e54cf8aca533ab14c6cf044d589e07b8156ac4b028406e5623853e0fd2b10c73f08162052b0fc6d30449587636587a0ac37414482082bd1fad115e22b8fa4ac3319ac2509180a0f31bdc323847b20f1585e21490f6a21f17ec320878f221d585610882f28a73176c29c56138d1e08eab08c56519a9583e3d78cacac1b27644ee8024a73713849cd84deac17176c9bb560988f642fa4bac05d012113ee908910d0c9a17dc3c485a509f625d2887c56f08f6443c1c556078da61e8ab02c55b0abe) (ReplayFast.packedGroup 6 0x10f4320912f0cea23c48868ded19b52fc621e8bf118d210f45f895df01164c3c30785fb0976190458e8675100a23c447991e311d64d943c091930faa3e441ae835927914d9632d9255105a059c9b24bf1887a332c045860f030a06ac0b39297075a12ec60f865b00a2510411285fb087a190459c86751c863d4447888f323c623ac9e4837b0faa1f4c3d7825d17e114f6320853ca6cb0fec9e45343887a32f2985c16f28c14b8e88293c8a54f25dc66d5253a586483e21e8c70a25f10f459c50798bb64e8a834c7d70fa20dc41bb81cc9e8b059c9e441cb82ce072a6f5c4af2df134063c094149803023419e924a97e719742c3808d1baa120c3cb84df0e124d94a084b63a4aa16fc30091548ef30a243bc49a78d9a45b23c2c2b51ed51c0e7a8823f1ec510f65f983ff17e6269c38185fd1802340421e9515190a32b44eb89db016910f604481b7076210f48ed844702f2174c45b924712122d8c65386050f0a327221ec1b708425a5c3228909288647dc47788f111f6059c64f913b23c622e4302844d03564ea421e4d019802269c5f995c92d7e182c302816728863d143d784210762327690c9703088d31e60af804b02ed30065f984bb1bc64b0c67f8ca097e7269c5f98b650c1657245944bf3934e1c0c2fe8b292b925afc3028167241e2d725a2c04d1bd52d0e116806a96030b347c049c9916e491c95649b18faa248e48d8d01124526b636a84968d131a24a9f49a796862c044e489a70e0617f46039515136226b460980b517f12d0e58089a70976378c6034b0199fe27224e5c5b9264249524e4c703095e1f2c38c95d91f6524964928446934f1c0c25787cb0e321bdc7d949a5a7b622da492d1db290622d23e6c04b043d1e363c7907882d744ec0b5470389761c0c32b95150c16378c89487cd2b92249464083b118f2272c4e4878c924b1c0c25d865722522d1a3e6c70309761f3432b91292e262d1a3e6c3b109761c0ca8a8de30cae44a45a38d0f124a0cac3e64925934a269c5f9878d816a0ffc3c647cd8842579489787cd2dbe193c64e470396862494600870328825a5c0ea96e68e07183c04587cb076246640b38b65168a2c047a2842106564b8c89788b111661bd491195e323c64c2c9ab80ef0e0645727a2d1f71a913426459844c968b06dc3e5808b0c1e46640b383b10976307c32d8051044a2d14b4b83cd1a124a5c71b8f4102f209549534b458976307c32d8051044a022c2cc87cb0c1e46640b383b1030a4a5c20e8d09168a0e3c6d2ce431ea2090c7b14d09ae163032600c92516863004a208ca098031f2c1d88c0099f705440ac8581021130069618cfa96c747dc64c4b01a3ee3002492cb431a123d1459485fb0c1e022c0c29441252e06ac1d681671b4a2d8c3d78421124a38e43ea92e30f1e2c0271cc5fb26852d8e2fd947f16c623c431f878f271536960c29297075a510420e8da52532112a6d2c5fb116222d445b892f244623ac92385d30faa19d43c086150c8237549ab8b58968b36945a28e389a132d0c6848f459e8a2424477913b036e022c1d69297035205e40b396f49e8b2424477913b11e2478c0db808b1e8a059ca9c80b1083a41a4b5a81da9eb71eb42f74f45836e183cb7281aa9a134b0c59440518c1e05d40284cfb879a3e725a2cf45222e090c7ad4b4389762d0c5a28c7b2586342492991f719f5494e21087af036e196c30283b107fe4af49eb921911661e0430a91e3169b494c92a4b43ae2a2d0c0448cff0bf62d3457d8421075e4b8c9a1c8b1116e340691192472ddd2d0eb8a8b43163e32042108a8896875c54b8b8b43151247dc2108d0096872d0c5a683b126855c5e0c287cb0c0a57240d581670e323eccb6e95d8ae2b4b0c63e5713a3ee33f2b88c35102ed5c3e109820f07555c360a8815901ca158429f570b87fe4af43d792192e0722cc8f1915cadeb510c21d81d8adbb0ffca2156d18f2e4ebaa3fc90921ca2d8a925c5872db910f6192843d24951de60728156897703b467587cb09761e242d0947e897703b466d84bb01da31c225dc7cb09761de430280ed2b925be465e47798b0e1de2b3fd19500491de661a81751baa52843bc86c52cfd1de630286590b3230d4241808b0ef205cc26e85e52316437c27796f49193108c0ed44bb81da332c0768c712e06182c32680ed030a5724b8684af0bfa5c2c3c4847b17da5b442d286f7075a23840d888c900da12eab86d70301da521465e570bae1603b466d53f187664b5a25dc5fd27e2173c25d570ba2b25c0ab84c06304715c1e9878024ae0b1b343659248ae075c0c0768ce325961fd467692c318e14ea607293a8ae0703b459c48d991b222340eb57018d9a1d52b7fc651081e1cfcb7492b510315bf63c085bcadf70cf461956f98f961c647d996f78dee2fb2901c6990ea926de9949203136d5bd62c384830a615bce22492a9a552073ab78cb61169611ec5ab56efa8da4d5a9ded3bd0a615bb6044833d03620a64147818328715bae30981ceadd3193c05e81ceadcf10dc7d356e582f205aab50d6a103b528be51784468917122c2df56b789d615f429a569f91721122af8c57f19210cc619895f11505527e0db8407249d4f361928156a77f02dc0e7538180c603fa955c4e501b50146244914d09ca5304028529986562c12445c88b03b1346e43f8883119e))) (q (ReplayFast.packedGroup 6 0x20269a98808a107425c7f7908906da420a84bd73d20060d6c84b573d86b20d847fb56e5841a5b9491c49378fea10840db8407111611242e98936853b17ec14e4df991a6488c6fc54b18c0a1964a5892568e531cb439483f4ae77155c2ad84a901fd5ce630887eaae6f095ca8e5735812a030a7facfdb1fea092c7e057339e1e0dac7fb504dae66413415e82bf1d714136b998ea505924132b99c2cb059a0b047504e8dae663a3474582cf20993a361628e8cae673f8c74982c3200149168df84ac8fff1ffc92248778822118a0b8c87702e14f1e0c081f322212fc6469913b17e14a8632085730ced30de3318641278d1506274856701d615049508c369e6f3cdc852837320255cc62cc859d0f515c0e0fa81812649570604795f2900f10cc403536388721212427c7c5109d37e62a185410b9e4d8a58ec0f92b8207e431286290ab217ac0f348d987764a5a41fc765083e0cbc6fc45d18ada2c74477970311b115160ee81db0ba2174c30d861d0a8a4a0c41f572f830207d40f6572d9016211a9d1c38f27455cae01486af0a0e5ca625a847cae4f0b6cb1453a384d208ca793c10b2746338a791cf231e4e0dec78750dd8826497c32e882b0c220f243f587e90bda1eeca15972703fa116406f87570e5a51d4ab890dd035d5c9e2f6846d20f20a2c1a392970e295c9632d879b24bd5c8e2fa920cae431714902571f8e5a465ab8ec1fd2b915c6e3228674aca30e8434d87c12ca1173621085ccae332714689c1850f7a0f0cae845cda44644ec2e64b1d91a644ec6894127866e049a2e1c889163a235c2e1854291b319dc14e861311b15c5e3218676a6eb15b498d88ef26e9573600b801d01fd44ce3ce8603226557060fc95c0a8ab17cca2a538f83824e3a9d7c7c1275d517e2fa945eab8f04a4ae655378c1e571aa43c64b290d53862cc94e0a7f3196c9fc4a918c862a42727d5371c9d12f62fa84bc924f17d44935701ae0214c2b8ac79b1ba95bbe30196eeae271dec3d456f991de48fe211923eaddf1e6c8f2520b8bb2482ab1ac42121ca1d94b7755ff8dda46f291fd13b2bfe48fa9bac0e90ada5be414e86170c26170c0ed93752c695c2e053938091b3171c46c55ff81ce57fab81c6170ced236607488d90a81331e074856d2df219dc20d88ef109e44ec469875f198d5a7eb4f88fa8b9b076c0ee861d0b994ab62ba92acadf315b433b931b11dd5bd62b68d40926f24dc45856ef91de51b689d9223107620f430e959a925f108445888b7125e488c923946d0b99590e17a964305e148fe911913b0846173491f4e8d858e3a32b73c7bb0fdd380e47786769b0336047015493900a524ab72c0110d555b8640d8298adbf1b2486d56bf8e0a1fbab5cc6cb0f51122ea38848b044d5ad61a883a48a6f11dc2398536ad2f1fd440c534788464d1aaefc0ef19214d1e3fa9513268e24fc2e392472d554d1ea89893f01de4d1aa68c7650fea20eaa41c60324ad51fe3fa84232a254c6e469913b01d207740ed85d1263551861978aa08a131cec28449238bf6248aa21c0e72d7150860128085275950462cd9420a7bf0cd409253dd83360a5a552caa50ada32da9d1d3a319794f5e2ba856915514ea603f96c4a74715d4556539fa186433a9cec64323a14e3e1a88164a6870204889530b8afa4bce275855aa58b1d4441852a7876230b294ac33518454a3e2b68c909be30d246f8527b876249ea202c335080a113293ac06d035d494e33592c4a41f15b4074912991a644ec30e8619273d123624685b8958f03bc5634deba1fe1c42663ccc71bd5443e45f89029bd715b49ce4d1381d24e74663c5d10a85330e275857927a532e603696c498031aac88c927497e713a45f8c0e9273d2c76444913b11ae23bca68478d8c8a4f7a242c43d090a1e34a8a8ce2890b10f46388485087a57243028b392862336a242c43d1bd6121248dc409039d0fc63e083f08ef319149ee953889774a542d444858f1a545421e891b18de246c3c693430b0e12ec21e87cb0bf62c7424281b70c8a300433a8c3311de23c489d91e30ef22fa60b3840927911de6307808b251e4edc618817909c61de40eb491b8f1a545421e8ce32686022c30781850356059c94b83ad0f1a161c25d843d0bf62ce40db86450cea23bc47888f32276478c47595390162054c07281d70ba64a9a242c60f01160f348cc92970bd605fc26e848502ed12ee3c6843d09761f2c302891b17d2022cac585871baa120c97989c517e52fa648d843d18cd246e302878d0f965724b7093428f1b10f4665843d18e22fa448d843d17e2182cae48cdb17da5b4c3c64bf1998e10f46714be9923610f425d8bf10cae182c6f19129198632d465c8b3118ce17dc3d795c917d24c2a48dd20f087a332c887843d198e494c671875d0b064e3c48d88d319da33543b28d12a71f10f430295c9221e17f49c787af23862fb29c7d253087a33b29c5c4a70bdd4d9620494d6a4a712ec21e8cc71bc6338a887c4bb087a196c5f891291979331e929843d221e331ca188b32a21f10f43388bf124a6443c66d51c38dee470a929c43d24a631c26fbc3fb1bed494e21e867117e21814ae48dea97e310f45f88ce2a25f51a43894bf1a4a610f49a18bf1225e31a25f8cbf10c1e022c2fd843d030a4a5c0d583ad02ce44bc6688cc70f5e4e3a897cbf10bf6) (q (ReplayFast.packedGroup 6 0x22c0d49111030a05fc07b860f04365bb20c3c0f703fa022c0c383c5222206a40bf8b0701a205da583c18703fa022c19f80f7160d086e10d8176960f0f14888818302fe4f1c0d489b599f6002c0bb4187931a03dc0fe808b067e492cacf818702f206040bf8183030a4c7c4da8b0716562f4c0ac856102a203943bf4b078bf607f4045833f249603dc4c6959f030e060c0bf931f136a05642b0815101ca06140c08179071623c48868b071bda2ca2583cb9726762c924dac63f0c8219145a848c78f2252223bfc1b7267219da0c3c18700120cfc0688773801607f4045923719f5172e8be82390dce138224dc0a72c85061e0c381fd252e0eec5944187811607f419f924b01ee1dfc30796c30d2206ac0bb801b09ee52640c3866d02ba167c33892790cbe231a0c3c77f0d1e07f494b83bb0116183c0d580f702ee005411c801b030e0cfc9258167075a126c2fd85cb16461de22e5c77311f2458c26f85610b951dceb198b7d28c62dea2e5d3311789126e3bf868f03fa4a5c1dd808b0c1e06ac07b8177002a08e40c3833f2496059c24d80e502ae05442b080b117fe2f4a24dc6450116183cb6181fd0356059c94b83bb09362c9c0db80b102b2158433b88ef2276324c89481d70b9630dc643449b8c1e2edc5e08773178e13a42b288f9283a5d54477849b27e9061e0fe92970776022c30781ab0efe1a4c348868f067e492c07b96c30d921b0c36286c702ee005400d823909ee26d40c384c3160e055a593c7790b8e4cda583d2370211061e30781ab02ba167c37a83bb09ba15842f794d5160e36940c34b07882e20aa0c3c59f0bde1eb41dd86710cbe2be4880818708d20fec32283ad20be1dccada8c04936b55ac4da91351c4926d63168621082e20c23bfc1fd252e0eec1d6808b0c1e06ac07b833f249651bc112877f0d36128c3d384e109ba1bd43738561164e3224a34866d2ad62c1c4da863f0c822fd2644c59f02ed2c9e37386f507761a6c86c83ad0c8a05dc2cf94690cde19b4ab589b5180a1dcc6da95b4936b58cc82f477f83fa4a5c112808b0c1e06ac07b8177002a006c3bf844f030e07f4045833f249603dc94b83bb0472183c0d5946f02ce1c4c47c84df0ac226d4591c0b119f526d61dd89b48eff07f494b808b067e492c30781ab01ee51bc0bb801b0b3e05740af877f0776005411c8225016207f4045833f2496183c0d580f728de059c94b83bb0e2623e426f8561025e079c4dacaf9181e2e6c0db94448eff08940fe808b067e492c30780f72d86567c4c682f92c861c4c39684e109ee1aac3a985e90bca20043bf88230c75263607b81fd01160cfc925860f0d2e1a7c0078021135645b44558177035522ae0458713294503de045833f01ee26ac0fe96d7115626324d5c20d041e0f14147498d841a083c34f869713561c4c47c48aba46e03dc106820f0d3e1a5c0fe808b067e492c45583c507761c4c47c899e91570834107869f0d2e084c307911103520a3c2f581670e26528c27188f90fe215844c689b512c237dc45540f783fa0cfc07b959f078a5d32243cda1043103de0fe808b261e166419f924b0c1e121c06880cb263e462ca9b8183252e0f141dd80f7082e307c32d974b0fe22e0c16f8b2700c62c8a593c65b03fa060c94b83bb078a022c98785990c1e56bc09784e323661a6ca3483570c5e5932591d6551b0e3622490c64f0ca2348a07bc1fd067e022c925848701624c3c98f953702ce060c94b83ad077603dc6b58c89164e24840fe8183252e0eecb6b8ca0924317ec59181b712412c8e59086410bf62cb459180ef09d21e2c1c5945d11de173c9fa505f8bf6417a593cd6b01ee022c0fe833f261e121c98f8c890c1e54dc06880cb2316060c94b83bb075a059c05896d7249615842718b270bf61de4591856516414cde0db93372a712c9e65286f5164e06dc328840d0f160744b51887c9ad7022c0fe930f090e4c7c30780d10196462c0c19297078a0eec2cc95d7173532262c0962681ef183c04581fd261e121c98f80d10196462c0c19297078a5d5419f924b01ed2ffe322953917f7478c478867681ef07f40c1929707760f14a9b816701621664045860f2bae590407b8d8700c6595411a96850c4219a437393e7249235ac23c8bfa81ef060ca9b81670162022c30795af025e03dc26e875d08f22fec6438ca3192615947a38f7d04aa38ea5fdcc1517f62ffc5838c090c9a15942068c892791575e33780f52caa575ab20c1fd03064a5c1dd8b9c890f07f4045930f067e492c30781512cae5d441e296410822590c053918b2eaa0be43968753090e58fc8d984e0aeab458c11286c909c15d4e2068b28ac83022c3078489232a05d42de964129455d460fe974f867e5d32455c5fb0c8a22ac9e4533b8bf64cea6e8c1b71ba15d36208846cacaf022c0fe833f02a2183c20b8c1f0cb601442368417261e16641e283bb044a0be417880a7004a060c0318be32ad6595c47c574b8116183c26e84e1025e1c4c37395d6ae934a84a80d501024947ae8f5919cae8f1acc25a80772a2e11f2ba2c61107924b860d881ad00b600fc970574380825d063648224ae7f4edc04490db051d209e2cf859902ed20864138820abfb18140ba95fcae7b0154014810d00e54d4e35786dd2a79425e6f6816f11ca220c0e4504d8016040a746d04d1d19) (ReplayFast.packedGroup 6 0x176c594891d18e253b4971c167010e32ac5b4975325c553b62ed85ed0f5a1ee4654891d18e207f459493c103560f140458be318fa1bdca76491d8bf62ca448488f311f623ac45c83b10faa1e04bbe92550cb62474655577d9652059cb6e52f98f7232a42fd8b2917365df497c8caaaefb19c45cd977d2f02042c0438204af035df43dc8ca916522a840fe91f718e15df63dc8ca90bf62ca4b8d88ef22765df45508b29036e021c63893eb883a4faabbfcb29036e106c9f5577d810e1212bbdc41f0a795de6a308448aeef171cb55577587fe56d244ec65d0ea22272bb9c60d09c55dc628f94c6aedf15343b8519b8302466a897c6c9225d5db63699662aed717bc26381b0ab87570c8fd57698426083c1d057298d665ca2bb3c5e50bb217ac2ef94690516131c38a57658f5e20f282fc3b50dee1ebc82f568f846a361cb4757638d861d4abb0c659090614babafd0b520a25d76189902caeb745640ce919caeb31ef41e18611150e1fac3629712aeaf51d41788c32813f027c06d5755842608441fc5751865e2b5268cc7911a3128b65198a2cae9b0ec45514bc98152040a5e3cbc917b21e445e34bc98f161e3c5e4574ba28e031aba2c4b52a4d4eae33693aa80bf060c02f572f85763f22901c68f24052b2e56595dd8f1e2b2252cd5dd19de1e4466e4a2d945a1e4452c5677acee35843c88d4a92ef1ebc4bb56ed8eca3132b23c1e52c8d5b6e19781b701ce52b265cc0b91bbe04840b38cb8adaf13ac3d5973b0bbe070c92956c3884206dc3fa84072432174c8ed4e6f817239bab51c60b03fe5722a3bc6e328d2446c24b86030e3146a638a87130f7a46a20f3c143025a079a7e7cfcf28f251dc81c4fcf9fba40041578fcead0b180c32d917cacf7473495f566fa1324014120902cacaf42dc3e790b09e4709641268fc2922f3c8c48b967a9fd30dec7f4565386ca420a840d08106be0dd47f550819fe60da4840564d84fe47fa3a5c42521b1021e214874a810302040439623804a45ecb1144bd8ae211ec25e52bf8c964afab21c1f121d559060fa8e5e9af7078c6bd563384ee3782b13c02b0d6212d42d1847f2bdf443c37f55d7834a065c2f75191805a54fc8c890d6ab5f0b847f64db59b6a5952acfc6bb059a54729afc76501d64d7c41b5595877a1ef41d255398e7e3142a9bc4092dd154460c283a4a9e31954b6d54ed8bf606dc322867511e223cc8f188eb20d153562119224a94747bc879803f02ed52663de8425079206141d2861123ca2a1c3629436a9131a3c37387a90fd9518e2128466a8bb1edc86c5457817a103c39f8eb883db5d140f65445885a429aa07ce112caa40baa00d40108a2113c8335401a136116c83a53f588aa429a8e9c43523a54f6e20f8a88a44b17ec91249a5934a11229b0c5c527b54d3e3c0890ca67310849b847ff8ffe195c402940ea5c307d487552dba6961aaa940c57b25e5466e0fa860b23365cba93cc069046d492e3dc937aa3374b840f4518b8796466a8c2cdf911dd24be458892f1252488c2e29360a2fb20b43f487eb0dc648d289ac18301024442894d0b3200a445e15a9050a15f1d144175089900a1054417506fa29a272a815c653229a594a06bc6c30fd1033e06780d7004923a623888e8a0071ee44264fef8dce4592790cf211e063e8c1bb8f929e433c8478083711e0d3c861b7837d1f353c7e28084b308f9397e30586869c4b1c6436281610ef61c4ca3486010f4d15de29d85769c0b51ac38c4df78bba0e4c6444df5828e037a6dac393222d36960c2860f261935ae04b8cfb8e46082a644d17d0472019c2f74c378026002c0484c059912301461b837b06c23c7a644cc8919f6400c1b58fea99f70d8c1be8fee99133c3478883651e2530de6028f1d06d23cba602c37f06f20d9c8444bf5a9da544416782b91d111f963f284d30e31121e017848700e52f067d28fa708a23e125dbc1f929092e5e0ff92a496fb183c8c58025010213725bdc1350376079a5a8c20125492cae469913b036e2fca58ec58316392c96077841d03b64a04af74b23830607c407a81e6936b022c3078659090630d42c3805109ba05cc8c580cd269d2636210923f065e4b6a3b9c77306e60d9c84247739e520d6c79045cb8486095480f449b830e4e6c2ca421b8436126c78a83631fe1126e1bc83611e41086e8028f3106ce422a0c9ce61096a42a20c3c60d0c1216520aec0150036040a07bc4b7156d032e04581fd067e03dc10d83c5246e1044065815102ba22ac67d415d8016126a065c1fd067e104423494850ee6086c1e2959f0776061c4c680f70116492c30780d101962c8cb6181771156064c2e5859f02ba2f8459283f70c5a20143d28ca32d7a2d944da8b27881a355a592c2a107d23f4427b8b250c42197c47c946929e12c96a2b863b0f4a37d2455c009002a05dca9b477384360f14acf83bb131a03dc0fe808b067e492c3078b25164e54dc0d5817f06ae1a4c34d88ab0ee645b2593c08b03fa0cfc07b898d04360f14acf8b2502b216040a892370776492c307815f21b21a4c34d871328de1384252940102ed2c9606891851647022c3079537035605fc98f4b07ab2a23922e5c2392cde172a4dace051cbe41bc1318249215e40aca34823884370cfc0fe808b222205fc4c681830436567c98f93c7035203dc4da421b83fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3284a7b8cab039632a43fa8b290ca2080489e866525f632142cb83ad2ea61e2c96b91d10b8217dc4958c9b11ce1d7427495f08b2f31c42f58ca104024bec64280f3195a53dc65581cb19521d9c55087f50c1644f433289d913ba165c340875d0c4a326c27d888711aa24ec9ab935d08361d7c8cd93d3173632442b38bf28b2f31c42f58ca104024bec64280f3039632a4b078cad29ee32ac3b38aa10fea15842bf8c9109d24d7a0e5c767154203cc6568c710bd63284a7b8cab0fea2ca432882010c1644f433283c92436326c5a886870b2e195464280b90fae31f42bf8c9109d2187c44181cb160f06a49e084d72a591f5e3b38aa1165217ac6508c7116a2195464280b90402486c64d94f7195644f42fa847b16521944ba9879102de2c1c2d2476781e632b463885eb194253dc65587f504022ca43b3921b19365214b918c7c8ecf32a43b387d719351d9e7a680b119521d9c63880cb18fa17f419f85eb194254546428b2929ee32ac328820101e632b43ae85832ea6324496b878b07664744274849d17c624ac04488d32e193d366388ca90bd6328459494f71956194489e80f3195a3746ba9878b27da47423ebcc710bd63284a7b8cab2b7a2ca23b3c5eb1942545464280f3195a31c4a7b8cab0fea44f459496ff184517ae2f58c711e9a1d9c8f1910d1ba2437465485fb16521914a6988f311d6308c3eb81fd1f3a102465481fd227a2ca40e68167276e0ecc5f147d781e6583c89e8b29075a0f143eb8be30dea37b420491c319365ba463e94a119093d360798b290c8a31c42f58767221a374486e8ca929a623cc47588ef2c1e17ec0fe833f019631f48f084171e9a488c079960f18e232b4231841b107a48dc5cd95e306320c347b28f7b1ef20f841ac8f76a3c332a40798cad16524b3c65550dd83fa0f24ba79237173607f45948645227a03cc65690dd285232aa86ecc2307922ca420984672e4a437464d878123c1374659486451542374463e928f12294cde07388c89ba33744594864517d20e2c947c8ef01e632b491b923f173537463b38b290c8a44f40798cad0cca171c2e085c50bf217ec2f98c7d1952326c5f48dd119561fd4429867709ce23bc91b913b24462e6ca01883719221d7cb184dd196525c54a5c88dd190a11e40b3939497d315cc94790ff19091d9e91b8b9b11e2221c594864501e632b433a85c708464fca2f5cc71227a03cc65680e50bd6221c4648dd08bd72ca4322913d01e632b42f58cab0fea48dca138b9a8bd717ac5508be919521d9cb928c9a97d32ca432280f3195a17ec33a8be911dd1d9e8868b290ece0f246f68ca897d35b2c6e847679652478c89e85f301ca19145f4841b246e1d9c5cd51e182de515289ecb29036e374691b8b9a97d32ca45f481b5036e53fc5cd4be98be62ca4072864501e632b46e8846703e62fa45cd4dd196520fec95f45eb81ca2ca432280f3195a17ac91b8b9b084637427a6c3ad078a1f5c37b8be28bd70394594864501e632b42b085eb18fa17e42b48c9101f22e6c0db8be988461d9e9a081da8bd707f407280f3195a2ca4307808b0ece32a41e4929703524f1c89a81790bd605fc0b38b9b266e138c26e81b701621c3c02681d702b25834443833f23c2478c611914319221dc49e482c90eca3d323b3c08b0c1e07f40728b290f9617ec0658c23246e2e6c99d971b02f223c40d591e317d103ce0798767246e31c23b3c0f30ece32849aa937b0f7232a4a308b29121223ec45c913d185b0ec422643b592120ed46165355ac8603ca97cc32b08854b8e36294690e292dee0c081f1245e2dec949513d87fe2ca248ed5010ced1ffe31185ee8ed3039408781ef083611223b3d2e101e72ca45cd876718e203cc650860b036e1da4550891d1956195c33f85610ffe308c05b8de3a7d644f4a2147ff8cae2ca44ec89dd082a42243ff87512efe321444480b910e6510a48ec76917361d9c48e8c709a6f06dc05c85671a6d2476594840714622a823b4c80b16522e6c3b38c7101e632840db81ff1bc603b465487b91cbe52142b0858318fa3244aef849d27dd1d9e0798ca116522e6c0db94f7195656ec64d91fd27c632a2079c91d23f603ca244c0b7297903ce5cd8c7101e6059c5948645036e10742448cab080e073443c91e3227623c4bbb93f28913059c2448611083a2ca432281b713b227749da83ff039a21e48f1913b116623c49f981db27d6171c07295df15420e2c3b387690ac247a496c83ad033a067c9e68442891310749718b2881e731c45948b9b036e03cc655841d09124b8e5448ca889132ca430888dd19360ffc2f992bf1712478c3c088b325b20eb41e5844306562f8a079cb9b01e64ee459440f398e22ca42038b9b036e03cc9278aa081e7107464d86051652101c32281b713b224a42238449075a0c9497188872276478c47781cf2e365c5c05885f90ac231f44da808b190a4eb40d781550aca13740c1817f19221224079960ca5c72ca42038645036e24a422383ad193618149f98179035e02241d78be2923b19c45cd8b290bb61eb43dc8ca90bf64be464d891d25c631c410289092efa4f0447983ad11d61f543c092550cb603b2971c91d15421ee43df92e3165206dc9aa808719554d566548b290c8a20445b49753296223c49aa8c84a5c71ee465492e3165124763dc8ca90f5a) (q (ReplayFast.packedGroup 6 0x2ad6281811b15692af655e8f3b05923daa55ec2b705663d0a356c2a728e6436c35686cf157934c63e78a10957b0a9cb26802900962af410f823d04ce349415d8faf1f522eec7af86dd00ae1bfc4818907117e218423e80bb00e534967b88f6f1eda3d4cb9584b50dba57ba68ec8252c6e1d6a508ca11016e02ec5aa4bbb9f5e12d47d44b598c0a492255ec2a716b2012c86d86c90d9e087c13d8abc96b3012c15382bb1ee6436c364821f1ede09ec560c7cf1ed12af67da8f991f5d284e3c58a7094232af405e8a6e941f443c38048d791ae0b1c15d8f6491af3dc41568f808fa739dc74082af1ce9174e04488d681db03b45ac40f181d206dc05b8335024a21bc4388bf123c65baa076c3ff01e210e40768bbb02d628c4560416b83fe1212078c0ed177633fc69240ed96b203b456083ff02d6349448488fb11720ec494e40ed83e205ac692890911e244340c080ed1a6228545088a891bda106c68e80f10cb657f20b5c0ed137234c2076cb59102205ac07685d282d70ec43c5816a8f63450c2de45d3991649945dd440583f249920b5c16b03ea2eec0ff8ac10ba647620b5c407141e284c692816b0bf624248f88bbb11e223cc47d87f90fee07c490888eb11722b0440a87d30faa101435787b10d1932b60fa915882d7174c0b58d248ba7171c2e98cad1a4a242447988eb24f532b640881b7080e03b40ff924f158105ae0db890902d623ba655c42128d932a6303857f284a4f4a64dc3ff0891324630687bd0782501a642c6c108fe31f69fe82189847018c0814bf3840a060499f4be98f7a1844543917f0fd52f8e1dd87c50751235e30888d68a8712742b5854297371d949974b298eca24f68c2941c91af0f2c0d845698bf615a4594950f11a6235c477893d071618549ab4b298bf61ebc30c8613287927264e4844a911706dc44584490ba622c4459922323c6457441c4aa18ca2103ca3d4a918c8a02dc19a891c93b7196c2cc88dd0f3652e4414804d22e24fda4ecc7892669275e3dc93769273080c8ac48d191a220623f3c41f2409187e0df925283d302e4595886f2809072e387977281eb196c31d40f381e632b40e5841f0c3e03d40e5843916520ffc0798cad195607a485384191942485c41f8b9b0fea24e464d92cb19521f9c0f8946120ea0d2c17083cb200e0dd484d461f965203cc65681cb01ea32ac0f48ca1107e2e6c3fa893919364b2c65487e703e22a8432883ff0836078c30f94612d3e19da3f3c60507fe3e948e4841b079e485c7c8878106d60da41af8f091ea232747ce81750f5a0f2cba087e6907f06dc54841e9907e326c8ac80f51956072c0798cad165207fc0fa8aa103d22e6a41fc0f3195a03d465587f503962ca432883ff241a1e442e28919240a2e6c385c41b25c907a632883ff084206dc49b96c31232165c0878377239e076a07ac9d703962ca407a8aa107fe03cc65681e9194219a43058657242a1c2c3408ca91736583c1d8880525ca5c0c20d883f193a32440b796470b32326a0f4cb2901ea2a8432289d9193607a44848915254232a463e9715190907a64ec8c9b165219144eb81cb01ea0ffc47888fb23c622e44ed88dd02ce4f240e68b9b036a06040f4841b2ef1276e4eb81cb165203d455083ff19520ec47d295ed082a308a4ebc1cb165203cc65689d703ea32844ed93db1951276e4eb81f51942276464d8b2901ea2a84a5c88dd08f2059c4ed8c85254215cc9e749db93ae07d465089d9193623740b3879b0cb616640e58b290c8a060407a8aa107fe375463e891511de23c447d88d323c622e40e681c9036a186c3b488052a1e494c64849d983962ca432280f515420ffc2f990e502de4824478878123c644340e485a7016202dc05c84791846321444ec4151139275e0e580f508722e6c385820491ab182c32b867f0f3652e446e81752eb65ce43f487bb26061b1c28e93d08e17195c59481b7039603cc656842101ea2a841ff89d913ba23544588879257a112422392bf19520cdc94a83ad19362f8c3cd97390fd21eec3db870b0e9a4f4246ac60b165206dc0e580f3195a108407a8aa113b6275c89d946d03b2076c3af85c701ca03a44028c91250243f46428c7d016a02e44938ca919361e6c9fc40f59652072c1ff80f3195a03d43eb8ca10c8a23540f88b9b084206dcada8c9b11ba059c9e4887923c644ec47881d90b8e19d246acb29039603d43eb8ca101e632b4322861107fe23545cd8421125e56d42238c9b075a0ebc46e8be302ce02249e481b110f205e45bdd13b27e523560798cad0eba03e43b88c9110ef1d947dc47d783fe485207ac1cb01e627644ee8ca92c1e0ec43eb8ca10c16195ca8a81ff18523214340936318fa2e6c96a8181245e2decb818c9b261e03d4b3f47d7839603cc6568b291512106c2108b9b0ecf06fc0c081f103d11d760c081f126491a1e32e87512111187e5f4857518f917060ff8e5e8b2f06dc2108407039e21e489d922327e6174c99341cb8b82072c654859718fa17f40798cad18e217ac65094f719561d9c55087f51652194410097530c3e1e2c96b91d1016e0ecc4958c2317c6488c19d9357083621da30fc0f3195a31c42f58ca129ee32ac0e58ca91652194489e8dd08b83072c654859718fa17f463885eb194253dc65580f3195a2ca41d692d68b2f03cc6568c710bd6) (ReplayFast.packedGroup 6 0x145e8af88288917147c981436b8092145a1a1c6c7271908ae3e784b704ca1c02013ce3f1ea2009c3568faa83431b7402b93531202226c115402b805601d2013c36b05760abc71f82a70916009c0d08f51068639dc87e8f7e868709ecb2682eb1cfd068671f8f51034201b4013848b06d60aec15782a706863dfc73f8f97008e51c47d887d321b61a4c175826711ae0d7c7c648d7a1b20f3c83c966a8fa70a9c02394711f623e5c1bb8f0486870dac15d873b054e0d0cb2687d286870a9c87e41a1804e122c1b582bb055e0a9c73e81a11c6a389cac38e3c83430a9cab895af1efd009e245847906d60aec1578e3f054e009c25784b5096206844d6834311ae0bac10f80411c4d235e13d82811c690d0e79e8e711c5e116c46b83428343068479e8e711c5e235c02280d927b230dc76983111c6106860259473158239dc71a8f7d0282037c06c8523003605dc0d09248958351cc02595af1c4e38ec46b80df01b2148c00d8b5902ed26b601384b509160dac1578e3f135a3bdc71695af1df926b671f8f51004e12d4245836b055e1cec5dd89ad15820ddc7bc4ac1935a56bc1bb8e36935b3e0cad78e4091af04fc0a38e3a804f122c1b582bb055e38fc01388d71e7a0bac73b48d7804e122c1b58e7d05760a9c17588d71cf611441a248d7861e0c5c18a8e731d0654c47354399827e037a013c36b057638fc1538399004e00bc46b8e31135a39c4717813f27b20c4476949ad91ae38c415d82af04fa0c4456048d785760abc79e8e3504d634941888f5487330dac15d82af1c7e0a9c46b86dd135a3cf473b8f55008e09a413594711ef23e0c1bb835f282e3bf47bb869302be43641cc81770c0a06c24d6c8d70dba0dac15d8e3f054e38ac4d6827b04ce3d64739804728e23d841bb835f282e3be47ab869302be43640bb860527a926b671f836b055e0aec46b89ad0dba38c402a823d0d720a9c7388f7b08fa3c7c27c8df51e8d26b67198f510dba0a9c1338e73135a3b52719c6dd054e3cf473b8ed91eaa0834023809d00c609a4a388f791f060ddc1af94171dfa3ddc34a815f0049235e11e86b906d60aec1578e3f054e39d446b8e331e7a39dc6928f55008e2b0413494711ef23e0c3e796270dfe461477e4e339cea235c11e86b906d60aec1538e7d04ce38cc7398ed50dfe011c04e812d1206037445f8fa89cfb38fc7a84e75847a1ae41b582bb055e38fc15383111cea240c48388bf10c211f427c8e7d1c620154039810b1dae099c06f8e709daf037c7394e7d86d60abc7c24e75847a1ae415386ff1cea3cf473b8f55008e09a4a388f790f9e3e0a73acf511c6709ec1338f591ce61f3c02394711ec138c67158e3104ce38ba715c27104fa3ce2692c2a71e7a39dc76c80412279235e11e836b05760abc71f831111ae2b047c2827d1ea12b061538e2f1c6a389c71589ad808e3d7a46bc8d71f32240246bc6b90df9122e1b582b91f490dae4d68f6915823db435c848b1c7e3cec39d82a717760dac140827b050638cc46b8f6f1cfa1f4c7b28fb486d73dcc35c84af043e0884006804b00821a4c3648efb1c663dbc76b88bd11360daa4d6ce3f1e761cec15389ad17763dcc10f804b06ee3bea4d6ce3f1e761cec5dd89ad1ed60dc47b949ad847a2b047b686b9091612bc71f8f3b0e760a9c4d68bbb2c9a56bc1338f731ede38cc7a987cf0dba349437f96271cea3d964818efb008e3d9a4d6ce3f1e762b047b686b9091612bc11e873b054e235c3e9804728e23dcca0b86c91ede1f3c3808903117e3b5c77d89ad011e38ca76bc039230d2b0671f8f3b0d5b0a9c937448b9c7e3cec153848b24de3db2245c73b1c7e3cec76b848b1eca08f413d827f1ede1abc1338f530dba38cc25a84791ed20a9c5dd8f7315821f3c02586ad0dfe39d48c2c9031ecf22fc4d64f65891638fc79d82a71eca59347b74f659c7e3cec15387cd1dae38cc71f8f3b054e450c7b68efb29d639d4b9588bd1136087c00694f504423dcc3498ac106d70dac7b3835707123d4c02b86dd04a208aa560cefb06ee3da2245ce3f1e761cec15388d70fa6011c10f82a71c7e3cec39d88d70fa6011ca388f730d6e3b5c719823d0916436c36486d51ede3db425a89ad1186241c7da8ac10e0126b601784b508fe5ca42d084f902ee006c8dc448b854e38fc79d873b11ae1f4c0238ed71c663bec73e8f6d22aa26b4294848a9cfb00ac11e82a71c7e3cec39d88d70fa6011c7b288c510c639f425a8f6f21fb1b24a0b4fb5847a09a41418f531ede1b7425a86fc9ecb00ac1538e3f1e761cec46b87d3008e51c47b986b7230e12d47b786c9044d3b5e71f8f3b0e760a9c0208fb511ae3d943e990fd04d63d4c1828ed7227b04a49ec50fd854e4376020821e9f6b38fc79d82a71fd90d0e14383429f5f004c06c4fa989f211f27c0c27324e53d7e04e91ac9cfb01d403b805502164f6476b4e3f856a3dd25ddc2a729ea1b4ca389417047a009c02780411cfa235c71f964d04ce3e045dd8faf1ebe1b7402b807510b63e6644d953e9f030aec7b68f6f1ea612d4b9580571ef7231443180749cfb08f415387d31d0239f4713964d04ce1ae473f8e73096a1b7402b807510c622bc37e4f719e763d2c15c8f429e9b168c7d547859e9a0b2c3c24f4d9ee20ac47d04e3f9c7e0aec7194e538082394a6e8c04327ed))) (q (ReplayFast.packedGroup 6 0x6141e186110f7a1a74220842503fa309cb8e9563075121deaa48621030a0f0c308847308ee47bc75b81ae888303cc3de867110ee41944e790fd0c2255241e189a30d3a1a8c3ba801f00320424310847308ee1104298852f1c023622220c1670ce2273c2b0867711e2478c9e483fb088227e24d1c621030a11cc23b8325134657240a781430a61268e0db80110d3a1a5400c82370752106c49482251ade326c4d14d6f8c4211cc23b8d731d6e35ba464c0ef119143f643b899ca1d71964ac2506590161a8c34e876f276541360fe83c908d521de4b986a30d3a07c4925877524ca21dc4f25023880e5a5a2c4c47308ee162432a8530a03f040c96650198f1208047dd500381aa1d527fbca350f12296a7f4ce451db53ed64ab84db14793ec62b68956941713a45054fa983e2060494b4ed59daa30aa7cac0e91de93e368289071055e42ca7c1c6592b493dce2cd84750c0a4eaa76ac5db297e49725face0728e656a20f7c10303dd28867bb89d4943f3b54a6f835f06d25cca50ed59717e927ae84189eb1fd242024f5d08306e242024e7c9cf12f6194432589ea939f190c4e745d383e2174a4e7c6450c7e273a50dc1812b65285e0088023003e006403c49eb88e62914a5c8a26939f11cc0088023003e00643ec94b9130d26ee32b89a9900a365a4cac6030f7a576a4b9c9cf1376286c3349549143a25cc4d489eb143e28847c68995084226ec50d847323ee2e4cb578a16943f11d42cd89bb1436182c9d589ce9377273c4dd8a1d0c2225cc4d489eb08e6166c23a87bd27563dcc5108995107e0ffcada8a1f2972285a4ddc9bb1f0626547c6c9cf003e00647c5d265259a07c40814f83943e26a4b1c89ea937725cc40289bb1b2e26544d489eb08e647dcb6e958d142d365e33781bf282126ee4b9890911e2443432d8f8c9353365c50e8f83143e26a432b865b143625cca188a169353365c50e8f83143e021c51087af08e648dca7b8995143617ec4e783bb12e61914a1881b72e36285c47888f30c0a478c47592490b721e040b387d5039a0ecc20489a913760ceca1f4f839b2e28744b98f8b11e244347c18f8d9bda285a7c1cf8b11e248444b98f831436190c6cb8a1d0b3611d43c5840d23a2273c30293ab14413e2e4b98d97143a3e0c4848a1a93b317ec4ec4f839022365c7b789cf1ee30044011817729f93dbe32995a49dab537cad0835d06ce3fda6cbced5139e3dc41de8f6f142e1a8c353869d0d2a104ca1f96e512e605bc6cb95489ef31a7400c8f789efb0ef47194ed59ede004476a4f7b850a5d0a7b8c9cf1ede285c50f86950d4e1ea4a1a8a1b0be64bbc4b947858f0a3dc27bcc341046d3dde3de8f729edf180c4e787bd1ee6265423994b9143e56ec7b74f738cde0634aed4f6f9436190c8fe8a2112e6375e2118dd69edb18cc31685ee9a832b645eb80e91a813dae0e78123036a4e0a7b4c27903613d9e32d92489ecb104c20887589ec3051406f4f5d8d961aaa7aac6c523510b4e16983449ea7444430792ec9e8f1b4cb894f3b88ca11b40988f0583c659a277ec11d06713bee1688e529df3012c1114ee782ee00248264ed988e652e276bd6ab0b8a4c9a76ac02302ed3b4e2fe92d69d07094c80f4e7f851e50e414c45d38302174a73ed41f127d276e40289da952f2a5c0794e7b86923a9a54bca9725bd39ae38c8ffd1f6537be120906497271ebc1d88dee952f317c5c98a969c63195c5cb4b93972653dcb518cb98b762c5a5c9cb1725ce2a54a7b85bb1866195c5c8832f083e182c0db96cb01ce4cdc4378879111a32e44a0976526ae1d7cb7687f3188615ecb6b4a9798be38c4a7b8c33083e39ec54b8b1925ce39ac5c94e7ba9ee48540fa8c33152a107c58b8b911cd70ffcb6d4e3198be53dcb5187d71c61390e20f909a9bdf0ffc64e4c638f820d4c1d243f987f24a82624c0b9254244140e44c3fa9460d44aca4c2787764f5260eccab24392a660db8a98961b15c454cc0b91bc51f4e0db83ff23b50cc607292cc83d330fc1988b17290a2a5497d81e9246e37ba0f4d2fb0c161f4c1dd8185036201b40f48c47189907a6621856703d11f4e97d8e6a866330fc3058c330fa62c3458b8c2718564bec54c89370ca2165c60e94410661309e58b8b0d18664bec614858b22ae022c21e8657064a24dc63190f3184d2c3658692fb290a2a5406f927d18851f4e61f94850c1630ac61f92fb01be1f4c62491591cbe3a1c3ac8fb70a0e3eac9d284c909963d447d98e4304ba1ad4a8e889710c201dc05c8b16989331248758b8a8fa71f4ca428a948fa730cca23865725f6311c0858b170fa639d62038c5e9ce73e547c54b0d95c64b9c58648cb9196143a623c57f1cbd2a6697d8c47290a037c93e8a989cd7042c06f8c1d1d0d37be08580df1bde3a1a4d6c9ad269a06a2728c65516a130e6a609470951b45ac9224a8b98722a342b78a8a83b306dc9e491cd03b1390646f945e87f3441443d41b383660fe271fc2792ac138ee7ae825b1e7138de7c392851f2538ce20994629c6316ec58c4e2d805e5ca2715c1fd2761389e04482049beb408c12b90189a6f3c8c7284d258f72400c91488489777406c773831120712b061c78d86935b013424945b7a2be16da25ec6470979235e9f484428fa72c5c54a8c43189a1c063278d368d5b0cbc2a0c7650a81) (q (ReplayFast.packedGroup 6 0x1e40f780f112fe136c0ea87cb0d4e007c34a80191ede1e840b581010a7e28044f7894f0f123e5229fca530f963dbc30580f31466563c48c8a5689b707bc4bf80f100f225cc26d853f0a8a1daa331c3bb030a1814715454583fa06dc331890911de44ec2a288c914b515160db81fd0cc61f2cb3c890911e2478c2399431259610343fa915d0a8a28d2331c7cb2cf2198c5228a490ca210343fa95bd0f16289c8e88da91f0624ac50588e68ed701e43e580f12cf214fc26d897f03de07544b9801f003204043b58a4512aa03a43c58ef48ed7242447787c914b6256c90792ca8a8b1814893453fa97e585a26dc6a701e21a5403c87cb09b63dbc3d044db88e656a47b889d108e656a40788f7113c2406403c449f8d461a542a2443d877650fa084c60b26d903c640281ef00f225cc078849f0212021c51e89f912fe10f43228957198e1f14079410981e21a8c34e876b03de07544b9801f00320424722853e893f03c424f84db29ee27e226dc6a30d3a1dac0f781d500f225cc00f801926c604044ab80e91fd1127e0788ed488df3dcc8fb8a2681e3205451e897f08de195c40881ef12e6136c5038b970c16127c4ab936d01e2163c3438a9689b725fc51e81ef03aa01e43e589730022007c00c90f509b63ed450680db020203a4737446f88de27e243bd2c3138d205640a8a5710674b0c079481588de07bc03c8973106a27e44bf890911de391465547c98bf606dcb8d88ef22762322237c1fd0f9207bc043846f12e51f26a7b8a3c88df11bc4ad8e450ba111be7d8846e8eff21e46ef453d81d63bba24fc56b12ad07be4ce866f00f21f2c0c081ef093e182c97387c8893f267424f853d093e26740f8801f0032407c4ea41ef83de267224fc99d246e26740f7849f00f219bc3e5801f003206043028f8b0f91197e32d89a8893f01e43bf849f0d4e1f2c34a89a90f4207bc40a89ef14021e2432f481580f21ebc4b9881511a6261a40ac0790ff3107c912477f893e365c3f98079135207bc5028a5b1fee1dfc4c5465f92e61a8c34e8814893f18f40f781bf0ce201e43e5897300221a8c3538023003e1a7434a80190ff21e8432f84f9093e21dc47a898710661f6247ac7af11a724244779223107b1d9420f883c90ef25cc03c81bf03de18f43fc86710cbe13e424f86a70f961a543d086a30d3a27bc50088338f1220563ba876521a51fe603c85fb12e611dc2cd95b9102a27a44b487f913dd205623b859b2b7207bc03c8973102a20cc4b89431141120ce03c87af2ef625ca40ac4770b3656e42fd8a35142a262c3fcd301299d127e35387cb0d2a1e845028945146a296c7fb898b03023eec24f81f112b51fde5f994a48f0f01b409141ef886a06fc00f80190302590c0f7477f880e47c23b1c76526b916261e28e2a8a8b569c80185888a7f03bc76d42038406521203cca5100f219a4aa480110046007c00c960c82f306dc0ed40f1880603c203cc07902f2292429f843313a914fe03c8a5102f2275c524417980f205e44cc883514a225cc351801f0d3a00644ea954902121dd4ac1417980f214fc528817913a914fe0fa853f14a215143048f772246004400f865501b6285c93e89cc8a8b18247bb894a8a7f294429f86091eee277229fc1f100f214f693289d4888319540fc912280f329442a2866f00f2552429f407980f211042a28a0d12e6159432087650b9e5dec29e841b0ec603943b4cdf91c051d8e96694a503ee271a2e7c5650c8217142e7838b11ea48ea2a2c079141a1514a5f96c701e515164b98565133a11bc52b44e181161382220c07914a215142204761817639b2220c6710b22006400f810112e611043b080e913391d862b68ef28a8b294403c924b12e6110433880110d46007c34e80db02f216443b58a57139a15b42a28a168b874c5405c83fb0391151605c87651d8d11064a88441246e254422089730aca47f44ad894908df03bc3b284230b861512220c973129e11bc4a485650c8213a44a381b7164905e6337954880f3294403c844108e605e44ac94b915921d844a4897301de1d8c4a791fd12b63ec4594476388821d844a4897308e605e44ac94b915921d8cb1a895a8ec71104961894a82f30064220801f0ec204044a4867112e603bc9a3895b02f23b723b0c44108df19bcaa4894a80f32944220867108de01e40bc8a570ec225cc3b285d08ec311bc4ce4179a3fa081203cc0190882007c237810112e6004401180eb1b0a55243b08179131e25cc075856d0ce20044011801f0032273c3bf80788ec325cc23780eb0032110400f81010d3a1a8cad987751fd111be2208973003e00640c0846f02064c92237c61108ee166cadc8f7713c211bc3088f770a7f286c4f2449f8be6101c2b6867711f622e44789211221a23bc46985a52632205c40a80390c3a18643fc87f70d724cac3b4950f0a7e127c474446fa46e15b433889cf0cee23c490888ef244619bc30881812bb61eb47bb84f90fea20e420d8bf301ca11bc23980110046007c00c807913a2271c32c934f249111be3fa856d0ce2273c33b88ef244620dc3b1876111e2484423780110046007c00c80791286271c811890d15221adc3a0878710651106338897320ca03cc4e790fd2b1611044c5896b281a23bc43b89690eca32aa43bc18507861ef421283a91ef24132220c0f310ee) (ReplayFast.packedGroup 6 0x211e752903d056e41b2420c841057e0b1c1568fd49083210474982a91d39210615782c11d111ce68aa976d249117b61ff888a89b727ac66844378802485a1f4c68f0d221db210ec57519ed065681990cf04a239a204fc019003e03fa030c7a50151005e6bd81950a9201840f18137032257d43358459040a182c33d857b0afe0d241a583e909b617841f38017086e0efc3e0839f013e20141ea821d052a281c0cd82f71436587450f421d8c1609f48aa96072d8a56a40bb409f89b6078c22c819500c204dc6bd82050696182c1f48017086e0e7c3e083bf0bc20d242bf857b0cf615240c895f50cd618ec0ef83d300fe4ea414a915505ca08740bb95a9105e1e8a00bc1e308b235ec335854b026e081433d85e10c1615242f683e706960d242bf857b25460184afa8cc70f861efc42081df07c6027c1e980170032018c03f8739052a0bdc0ce874d13961e94602473985ca087439c928889b7078c09b81952546116426d972d086d136e0f1845900c204dc6bd8195040a0d2c30583e9069219ec2a592a3032257d43358185270a0efcae895db0bde44942ce81772d8a09f450f87a50e9a42220eec5f52515065654c806103c604dc22c8d7b064a106c0728195086e2a1c0c28847040a042493b89170c1653e433f863d09b607746688ce1156633cc59f80b90bee1e240db948703b6059c44481af10e64e4a0eec1dd15622cf466781b701724cdcb5088890ae221cc66096a902410776994893b127e44348f381db03ba06dc2e38b33166a2f8c3c48b310b4a12849ad44db95ce2eb45d584db17462e8433293290fea26dc49d921109f607148e84847908e33c26c2d6f921c9211e5578ba9040a2cec30581b729f24cdc6668889017221ccb5081210ae201b4af98cbe832b2a6403081e3026e57d46bd866b08b208140848d8524ee182c1a594f90cfe0fa458684930c4a189c42288470aaa575c2f7819514b21e9465e939f19d12c36307808f24252a6603081e3026e57d46bd8459064a106c0728205021249dc305834b29f257042498a98908b17a4422855687d30f2c1f487ee95332c346d48a991762527c5a34da994da29ec6cbc407036e52b254cca99176a2f142b8960895332a64a4f8b52953315c454c960916b92c365b78d2917aa2b5c68681b71619287e33e83cf143d346668c8ec5217e14148604ab589662ad22a8c66b0bbe154431d4d73a13a42ac1b890ca9a33346486385031d99346628085071d9127ae0768d2e922f078c22c8437026e0efc8c6467d922e3464a958f1106ea3cba054c67d2102420a030c1e3026e0644afa845906960a2c05483d507a6081430580610ca605dc413d6c501e5064600a801b01fd018622c813703c60814305834b2bea35ec3358061086e5b1441381910c75018622c813703c608143058d7b0cd636146b9863b00c213cc07f467daca627aa030c06100ca19f46634d898eda46f48d14d19922e54ac1b683711e25331e88081918a9219fa054c459026e0d2c13f828905160d246bd81e3040a182c0c881af0bc601840ef80ff013a029c05482f70d86331c68c419188b204dc0f182050c160d2c13f828905160d24afa8d7b0322027405380a501520bdc3618cc7104e34620c8c459026e078c0c882050c1635ec07f8065002a0d24afa866b02ee209c892865328d20fa433f866b0a9215ec2bf83e701b6441a6c2c6330bc2188c22c813703c6081430588471ae74a8c33f4d19840a182ca7c82050cd6346433d86530aae5cec9d68d6f801640d268cc63b100a458236fc6df2321331e36192a30cfe326e32a865729d10fa63de87b9086d0f9e1f483e691b700a408d80728aef2854259914511b615da642c7c1231d308e1978acc97e712c44a24ac781ce2b1a5f1c7892d9911fe25a847e96530274097854d184524be210892e964b17b46fb4a91823e03da52dc02f2e8d251601d894494a700a4aac4a458ca2408a51ac0a71e0928ce01d8c84944f06145f14a1b8bfe40aa50ac6b91e3d283615f9736931f19744c744818d821202505c727249928260979770940f04a4b3649e584ee55d2490c645124125ce406897293c3395c03c49ddab4601e24eac2e32b0d1cde1779506815b02b439b49d18cb244ca4e7d2e900f1268e8b28699232d1446b708510897717dc25d498f8826524a4c3c5fd238525ce3e096d0906f194cb564481807612022a1c8372506150a4b8c7bb0dce54b24b5c5732e91256e0db848892b3100c9df4957807a4f624a8c80d275d252601e80a1028203623d8d4f50f612516360949b04311df6866900f04ba399a24cc049093214ac3be93f692871aec86b48f591ea51f4acf48f58066141408880c291a70b041638e70891b1964246481591a620547fa8247049e3f82469c8d31bea094c12d901c91a73f047df82611f89205611f82451bdd1f2672e82431ff11dae3c58d188a8b1aeca92453f9d92431c166900889b72eac5d18789175111be04493a683df0f2430881f3274103c60bb80250306438a03cc97300f207bc078897f036e136c237890911de44ec2a2853f1401151603c897f12e607bc26d846f121223bc89d81b70a8a14fc4e3454592e601e40f7897f09b611bc48488ef22764b0c2a29347140915160db853f81de5a1a237c07903de03c44bf84db0a7e27cc52289d508de4ce4524453f92e6)))) (q (q (ReplayFast.packedGroup 6 0x18ec2a88bc898fb31f42404e079c0e147c93b5157a8ea0bc45ef5133808e5d02848ce61200a09748584247848e2052841c1f12105267e1d7899ea107060407c9324a0c701e43359410a09f44f4a6d4e69a0fe404c12a8e689fcb3c2c1be8fe49aef35dc5ef4ff18c0a067c837436986d242147f88375212140de0fe83c5276d0da68418ff906d2429280dd56d1bb6054280ad62928e220aa11cc2391fab002400980e09d07015c36e9490908f20141fb42c3908e41441618e9e848f091c7ea956f1d06419c11f90249d07090474142479ff23f9c12f82471c9a55bc7e34fe39faa3fe47f3825f1c993f567ea8e5d04a639627eac25927fd0aaeb0d82ab2d3641c2155d45305563f9a2abc47508ee155c03c4fcf9f9e40547f182ab058a3f527f1cfe305723f2280acfcf28f20b2caf04fdba8b2088a7e6c8010d553efe469913283bb191c0ee4fbd9f7a3fcc82282a920c53ef67de9037057a3f327dec2b105563f6a400c65b10021e5c4164e9d9f7a3efc1558fc29d333a6480b82a920353a6615e82b1202937362099590911300746e64847855a0aac75f42af908e0abc74c82ad11113a66157904f05863a72157c2c5058e0abc74c513d8036003407040f58b3203d2899cbdf1f0a3d8c381824b23fe3eca381c7031f09449e175821f00820542888cfd71e0a3f9a884c00f004205da883c16f1bda44249b25105877611aa880c015001205da73bc60518712c0610f87cd0b91234e58088d31e960afc7404b019e7a2c0473b452d908214b261cc65b24de30e47b34f8f8cb616fa78acc3924913c1615482af201d3a9615482bf1d3d3a5e7c78fe69d171c9c8cf452d9d4a14b4166972e8a5b3a2c15a8e9682c700340b1852c8ee71dcc7828f14a1fb023c3878298a0830b0479a4f9b8f0247927cbd4690e2d3e4600d800d01b13e3e82082b31d4d3e2683d8f4f859a3a9a79fc0a123713cde74a8fe7055a3f5a790cf371e073c0c1ba83771e293c0e794837f1ff13bfe36994169def418482382a9055e0ab47fc90a128ce3ac276ec26d23fd38ee30891e49c6f02dc84b4df5864a539416082bf1d9921367db845f20f51f0e8fe84290e26459c3e1884c837b1b9cab181bc944f10b45134b85970a38ec7ac4b85970a3e5c1208f48970b09141278f40837b061487991110e31040e02d8105020606f4a7f4a45a37e558a346c1bf07e90646346842508a2064419d8df5148a2e14a468f20948b37d43a5945b0d26598c5224df59c6e3b747c48df506da0dc479f976d1f1d3b761ad835f06b20d747d18f432eda3c0a71bcf931f0e38dc1b183651e025db47cd4df59f0e3e241b78efe970b3c84b0f8b84982f5db47bd87e8970b2e147c98f4306e63c0a5c2cb851e820de47804b8586da0dbc77b4a45a4d229141bd83711e8129167cd836d1e9d24de40288538cba4b123dacb850846305a3d9cb7f08463032346c1910822119a1b0c7911f750646b25845508b60cfc19d83bb1f4a48dcaaa880b2d1e3d8c187831b1eea3b7416881911ea2570c1b08f908ccb53fc31488f68b9307f404181a88b2f060c9a144ff88424c9c3d987b50b921fd43328651036e246449b8df50b2e221c9088853148a1c8435b82c709fe1a326fac1b71be907b60f9818103da4c4a869c65927c1431e2c0876e9dcf07f404483412e7e0a3c364829682bb0574773503d879640f49d345c38ae650740b788f123c6170a81ec1a903020812752c8411fc640f41598ea4a183112445888b72446491c76b50bf865e107c94f9328a11b2a341d34443a552110a4acd1f912b1420e1ad835f202513862f485db09c14206152906da832070c31d48f5859a23d2404c5e11011419632d968aa09b0ebc97c50398ca24c8a81ad5a9240e4672819c3ff02de4afc884945ea057016c2a68135204540a635c803508f9408e0538102a03f1ad412e90d6a03b217c46d501980ae090c0394d9f8d1e367a801c3e927313fde32e85349feb04b4a554fe98cb2494a7e2c65926113f06364827f0e293ed6364827f0e253ec632e85309f5b183426e4f9584da54c2176c6cf05da436a5fdc64517f60722468c61b0c3a23442874f8b9a2a39827bccadb1f593ddea00900706b642327b9d3d9001252aa5bdc8790b8e2dea7b8d0711e5f3bbc78fc30520593c4e68989d29e0b3fe41ae8ff09deb1c648584ef3845e0ea21d5c185151a0eaa76dcb23260d3b5652c8e6e9d8f51dc38a4e89877a3a248f24df79bee0eaa75bc6c70d8a49224efcd1313bd23660fe818511b1245632289149d43458436782f09d270c7c8164e898d8a1fba737c7a5216d06ae94981aa9cdb1fb40d78f7b0cf9399e04495629caf18148d24e45a77640b2715c1a5033a4692701c311063240a20c5c6cf031537e6b8087589bef0efc6da4df5884237beacd93269b53111c90c9361116d35ee1b8836f123d33de0f181390409334608c80c8988b1f3c6224cc78e3a141c3a04cc184d22b025d0c291102a2f7a59fc6af0e812a661c7956c943f230c48889070d161bf250dd10f0df927ae02189a6936f1ad412286dd0df9166e370859a8b3b1e443c58c528b3716742cd86c3281524fe393876e922f015408980728baf09c4ab044938c62166431193bd092517562ea85d68aef0454280857691130aac75c4847908e222474b82b91d41222616782bb2071) (q (ReplayFast.packedGroup 6 0x17b414dc30d195508a60b78a55083e16846f780f3147a28e40dd8acd07861ef40c083ff037e10c496683a901ca08a42248805116222cc45091e30646072414d80b707ea105462b4def9846174cb494a57888a475c41e4a55a51e35641ff816f0be6295452b864b0b42439448f88f10f02478c88681c90b4e02c423c80f303762b6462480b718c2227469541bb87860604337861103e256dc6f781bb28c948763de95109a831ef40c2921c971347d41d341d797ae06dc1ff92bf01e621e4907913b0f022e242e385f503ae343c2bf8d40a51f3564bba8bd6a4f3060c03d81b0a4a319749284f698842222a3f3cf690fce20cc93c8d6515ae0ffc6298bd5036e4a16b3d93368bdb10840b785ec8f5715ec3d552799ed220cc8bf84070f22314c94a8bd6a3eb17bc8df9278a2ff107c62a508da50a43dc54b503382de4a3a7b4c7e70b4210e430880f30f7a0f0c543920f0d8a0614a1b92fd074e08147b44b1d83fe19a458e8def830218443de83c323de528c7d4859f02be42326a5cd4b01e51fae3f5917f0fdd3156203864b0f225c849bc47e78fce03cc2028c55030a0f0ca8a81ff252e2f540db8d292066343262ac7e701e61014419864b0b42101c0c283c32a2a07fc8f7929702ce2f2420d91f518aa06dc0e688792276488c6f74c55976217d462a51f5880e192c5eb8d2b1a1e06dc8fa945e97930f0c0c287bd179116a697b85a897bb1b0c7c047e790660ffc07987e72b6a10745bd92a70f22357a3f3c0f302de2f743f392b79a96247a3f3c7e7230e2f3a3f3c64b0f224bbc2e287e697bb4adc61f918717b94ade8c38bd0a5530c342e652a79aae352c48c529d8f7a06141e1975907494a5620e8b7aa51f1e4481c528b8656303a3a7c0e502f11d263a78748a50b100c2038a96887f429c21f9098a5071b3426f527d91f2455a934c41505421d3417a51db858641c2274c56709d130de01e8c3701b547360d18fa4a35b0bccb3e82f4a207440cb5551a38786344caa48806a31f29ec1ff8b7b836e4afc5bd8b889ed33da40de4de5a7f604126a5c781241d2e7e61f8b9e99ff12dc7414c55a5de2f5261fc5f325dd2ffe2f58bff187e314e97380f2987f352c66d8bc717892ffe6a585eb19b635145ff8bc5187e4f6c6a74c3fac8637925ffcd4b19b633fc6a24bc782d64584564451185e20a842884b2b8aa217ba2f5c5eb16b91a0e10084668bd748dc5e28b2b0bd61a0c5958c3f178e0eec0c2842523b6345c5648573017206dc04392a117fe23c447991e311d621ec6a7918f1a9530fe59585eb03fa2cac0db8683178e021c2098d170c9e0eec21288d9187e118c67e8341067e19dc47891e32a6e314c62a518f8bf6473267ec56f19f92f1e5959237178a463c59585eb0d06345c5958bc715924a8447891e30c9e02e40db81cf07f647f441a91ac978f2f1c2f58b2a978f07f42128c3f178e07f42128c3f106a468a8edc6110f7a5654a1f8a8707520d44373827323b52cae59594f71a892cae0798b2b084a49a461f4b2b965603ca6a8c18303612cae5959269178f10941dd92370d06345c23384111eca35446a687a52a7242ec8688423178d35463d28d531aa21e2cb1e90d0a4d308046a24b2ba56e35120f6d54903d9232eb7c92a089d302e432784e91656232a924c2a12ac925ae05c896aa48b58142c8519fa44a0c2c9ae4e738c4a18d441647b78fd21edc3d44683a33e491492492fb0caa1a0ca8a80f30c1653f41dd8425184e00fc0bb801506a202441d0826b1a9e108c73952498402491627c89291a8948ee1d38e3f150d48a68388459214d487630883c30fda06bc71f83a8a41f0f0c3de9738a41b07c47d25209816e0cd4b79503d811e40f2352c6a5004947e604595ac925324a45ae4c3f830a30fa8c3c1f124c9275e21689d6926f506c99b49299a2e461c49480f3126e336c5e2926503e23796564832f23f2352a49bc0f3126e0f0c3de8bc52eb24bf249bccdb178a4b0c402865d07861ef46898611030a19bc4d481bf24ca4b3421881f107522b242a8832f0bde24dc6f2841f1a9d24de40283490696105449b822f07ea0a848f44c2d87fe30b28fcc90907fe4a9a8f3c415126d24a68c389291a2d479602596c4a3c31b2436987ec9cdb18448f192111cd924a607992c31251476e11b956300125432494c929231f463c6a7492999b60ffc0db8645083a24a4224832718a31a1c62851d9a076473e70082aaa39b0dbc1be9414a387157c03c51879a2e461c8cfd2371789461e8c385eb233e4b0c6a7491d816e24728d6d2c30f4a35446a9878b2915468e0fe8d4d25861e94b6a8d50a0d3012cb884c5391e623ac47891e3036e19146298ffd0bf641a28cfcd4b1212108c477946d2bc648fc3af876501ca2b249858d34a30f17ac21281852b2a0d44a5181fd230d39b60e691d102ce1e04736518f9bae35328c3c3bb030a10943de83a92b2a2a1cbac898f286650fa8c2c1fd08cd17ae21c85eaa2d723c4b8d4dd78c8a375a834c7af20d122160668884a1ef02dc0e4491b816e246a6b9cd73215642741b6836f20125db47994435901610d2404c5fd27e110d60df866f086a4dec40490f6a2c306dc1ff924e97935ad4a5145438eca150a5cdc0ad07cd2d8e1ce839f151917260ba85c8893b127421180ef17351ce6a6087392c3e2d8a2a8c0650bbe) (ReplayFast.packedGroup 6 0x13fe32881b72d86246427f837724d91ab60eb80850d5a353407983c3030a184449486450f7a0ffc5e2883f1a9e10cc8ea8bc907520d441a9948913b6059c0cd8177279201348f188f10cee15842b28cfd1a6a12847d649db9cce06ba356c1d71a890f962039038810b314c04241dba3c648448f6887a810b076c1f281d7010a201430881810d5a166432d80f3064706fc33783228d5b2b2451c8d44810b06fc0ed83e50cde10e452a85990c0602140c086ad13be03cc3de8431259a265454649c98f02485a356c4070302180c2cc866f01e61ef421892cd07860ea48df91651392276a042ca550c0616640df866f030202147898a21148e32943de8431259a0f0c1d285ef0752018c1a88353237e459464089db1a461e7435691191a76154407d85b32841291e04283ff0302180c2cc866f01e61ef421892cd07860ea48df9165148e276a042c1810c0616640df866f15a225544a98a9f0fea1ef421892cd078617bc1d483a500c61bc41a89165083e276c3c0879d121a44644958551244616cca8996c5010a2b0a51cc929254223ec45c8a38948f1e0448689351172206a30dd2a118920fe430d88f102ce187423c92112dfa205a30dc0b925420fe4478861b119a43820edc3e503ae076c5f38a4686471ef41914a4787fe291a617c0650aaa408a523c1d707ca076c9258a471916324c2b980b90302191430192a1189223c447d816723c62334908887510f6186c30e850b08f216f43c08817196610c46174c93a4962b62647d469190132368df8c809917060492586030b3206fc33780f30f7a10c44ca970f0786483c96e8795190234aa524d2cd01e5291e0ed924b0c0616640df866f087229245238ca70f7a063421892cd151b17bc03283c325fa0ea41a891bf23ea276c3ce91190aa216cc81e81af010a2a32640c59913a21964632d11925b5203e3dd926122324d2a2e9d253101e4464930938a83b7076c8e98d4e83b72b242e9924b03b6352464f864f017215cc62492a1031a10c40b388f111f6478c43a8611185f0f0c93a8f6a94ab295407945d3880e492c6a943e587ca173e20280f287cb0f940eb85d30b9d27263c0899f883e485a2e9c9c907fe30bc32281810ba607c48c39083239248bc03c841b133e111c6d488b1116e1fd49119247192a19d42e2883c933f0eb44cf90e2985f0ffc8c385d303e2420c8e48def0836111c4589223194a53446474b4d8c5206d45a649db8f7a0f048e349c98cbe1e6c4ed8dd51391173e6328d17185e461c8418c8d0eca173cbbd4c6589f224a4617d18719310f961f28c2f03f24562617c1d707ca492c58e8c9e97cf1e6c32d85990cde06fc40289db105a20a420a85b69393166432d88dd297201340b986a5830207c4917866f037e20148418b230c761a9427b43e5a4960f940eb89c893c7344caa483c321c527260df8c65192606042e981f1230e1d9c8418b23245e465420d80791916278c5f38c97004a0ebc195856502e627246178c809927461c6534c65a30e327a62ac31120a12a8e188902c888349bc88543e588820f924edc66f037e276a1f2c1d7030207c491785d30c2213e4337964303b636ac4e88659232a08940df91870eba1d9c8418b232caa01e43b88f631f722a8c0b9930f02ca16e4a41813302520f3c1f283e122e246b47df4aa3804a0c4c1088f74913b08b48fa45ed9baa1c522d3d15f0ea9076e4948d4883af22740eb81db065e17b20ebcaa303ae2f4c4dc85a69547227455181d719252a8e44e85a703ae4b9420d8c55154530560b381c895472f649738cae83b722742d381d7182a0ffc55192e714fa06dc21081da982b0ffc2d381ff0c1630ac44e8c65084206dc44e85a703ae315495f8caf23c65a8c459904d182931962d381ff0c1630ac44e81d718ca324e8bf8bd898cb169c0ff889d03ae461c8e4841b18aa32ba5edc47b2151227641981d71ac5169e1ff9033113a4394477841f0b4e17cc0eb864b134a3bac5e9489d8b4e40cc0eb88332eea2f6a2d3c3ff206617cc0eb864b0b4e107c91690e5134a23bc478832f2446478c44e91872ea122760eb889d21065d3244ec41f03ae05bc8ae95131925169e81981d7106605bc61f8d671962461c56e85f30c96439448f8c4911e21e0469791e3221a07242d380b1016e11e444e8c64a067075c6aa4f2b85420a7c35580250f8e551a775d2a91839389e71396c49ceb0f441eb83a49c830224b624def875e2f82684c0bd15712dee1668e7896570c9c4d24085810a532a52ac431253928e61ff881a914340cc684481b883e490a3f3d29f107915062fa93788453100c73a41d790661f9c114881b0fae4d1421c81d7083e05bc1ff80f3241e1e048c78b7b065e22845da854101722efc0e4857f10fa39045d848a18af61a1c3b88105177e0d2407587651dd5206e3f389b904510c8e59592cc84530c8c11488330fce29541ff864b0be603cc1e18d130c22107c4d2832506560c9c0b787bd21ca23c48f1891f03924f243c080b1133a2e045c887ed12a2206c3839268864708a441987e714aa107c2d0866f030203cc3de8d13078655240dd843125fa0ea41a9835107fe439447d88b90be6192c2d089a524860c94195832715062a540b7822f082a3cac3a694db02ee012c17c422990661f9c52a841f07fe08a45e581b703b74afc43c913b03b6))) (q (ReplayFast.packedGroup 6 0x2f5c1ff83b10c9e02e422181d6853732b40eb8439066e03cc961829b02d62b7214dcb2b195a0a6c40885ff0ca6021453d83ff03fe5a8c39c87190e362e047cf8f49082a085c54b433789fe0a6c59580f3258632b440881d717ae03b41ff83b1036e21ec8f188b3185a57b419b8a97182610541df9098965743d465680f325862caca8a8adc96572cac27fc5ff195a194c27f81d70f5e2ec419783ff0762107c2fe8c9d24d644b2595c0f3258654546568ad922c22f5a592d44b07e92b7653d84ff15b12b1e1638efc9587090c8c8455d8aae1572546c6af2ad115de017857695131ef4744447f8d6611fa47ac09511e91ec63e687b094ab04eca4743b5876a075a2f1c5e31649293e128935285bb0b7479f4a4d805a407a525c5072051255e0948956946b04c451a4a15805e2852523c0632745283635a8a0c947747dc0eb4a399512075a51bc5eb16691236302848c891701242454a319212075a042c7cb010928ae09d92a294534ce40eb4081a96e0202510c60f2ed5267e34d9488933b384ca07499b8f365a124cac64d1a35256e0538f3a92331f84712490d8d963472476c6db11d9235e328895a85370a6c8ac48b5877e0d2a41fd0df255512268f1848888871ebc197841f2bd2110a413d2bd03ad153e0e184ef1801101e777830520e10a6e0fa829b080e35945ea84ff8842075c1d88b93257a1f4c0b388b50b8e46744758d00880f0a6c0fa81ff080e153c27f8a3115b1153e20381d717ae42fc53d429b81e6075c3e5843910163dbc32985ff0cd21664b6384330f8a4eac0c286eb2e1e0a6c1a991a502ea06741d4806922f618ec88a854e900f49bc5fa41d783ae03ca3f3ceb70e210eae2cc8c351cae1dec1d54769835e5b0483744ff880e19440db842112321fd43c0919d02ce472a1f1c173271d075e04281d707c62ffa237c5ff24cd0f8e27f8827010a0f8c20392c31acd0f8e3f38827010a35841f18807010a2b521f1c3e3010a20fc20e846f0ed234f40778d96907f02145e944ff87fe20fc41380851ac202145258a4f09fe2f4a445c65123c6484460a91ea907f32b41f14827810a075c5ff83ff010a0f8c4dc88272a2a201c56a4827810a0f8c41389b90cae10e44038ad50bfe5a8c61481ff20de4662413c3ff104e0f8c042883f0cae2e5c9618adc907f1f9c40348278fce059c04283e30ed20ffc042841f11162f4a403c08514622f4a3f3d2e707c51da6ba896a325151c3e33587c72715187e1a9829a88ef15b43b2876887f30bfc82841ab830207c491781aa87c7075c0428bff0c0a20cc6aa8d630c8a107c1ff83e317a624bc4ef8a310892059c56a928b0112209a1f1c3ff010a358c20f864514a229340eb8bff0c0a1664337818101e6461cba884492182269445b8d610b8a53ec923865b0fce4c3460f8e4b1a7a446430f8d26870311d423b91c2853706146fb83a483b304145638ef0810b07643048669010a0fe42cc80f30f7a1c3c0db818507860f8c3c0879b0536108448c83ff070230445c491f5075e0cac1d488d707c20f3c822831120410e063cd878112320ffc0db96a3249e2b5a14dc66905361e6c3c083c3030a1c3c0db87bd0b3218241ff8d65083a19444038c13171247d41d7832b069e0ea41c088d707c20f3c0b380e501ce2eec7c981af02922b62403c1b72d46493c56c47058c1219a438243e381e61ef41fc81d9030a44941e186530b321824334919d2b521fb40ba8eb7097e51a41f1478d831e08b41d3470f9336267438788d517a91c3e1ff870f0f020a6c5eb890d126a22e420f881b209a29ecb518b808e1f0f0c0c287bd0ca616643048669233a56a43f681751d6e51a488d83e3892a0f8c38a4705990212348bd43e3aa920f0c68981850f7a2544640917b22b608b41f183a6836744640d986aa87cb0f9445946ada2f63202237c1ff2d390fe60ec808503ae0fe45e281b70fae2b249a285611bc602e405b8c511a2d0fe60eb8d4d03ae07640798085178a101c33495490786344c4038a2b145213fc6a7429b8cd2468a0ecc6ad010a075c079829b11ba059c23783f907fe07621fcc6030cb61e6c3de83c30fda3adc0c2864525862374a5c804d0b322f5c1ff83f918722e443828b81075e085c6db911b1d8d1c163878bb10bf2107c595446f85364b0c46e8167179635641ff8f692d2a0fe6301865b0f361ef41e187ed1d6e344ca5c847311ba25cc20a91e71706481c382874c85372f140db8d450c8a4b0c0c28d4f07fe108449783f9088e11241d78c0308de059c0e6829b10f11ab607980850d5a075c51b92c30f1a0ffc41f8a3115ad20fe518883f15b11e3621c820507fe3e9420c82a7178a180c6d58dad0f7a29ec0c283c323de43cc9078a872ed6059c0ba85b500be3dec0488c491f563d4411e8c7c87f32b241fc89288b9b01e4335899485370a6c2e646ad8d5a021451b8645133e20cc079818514423594210892f07fe41346088c9108de34340b385f90f192886907879d0f022a1c1e181850c06101c51c91f9083a06bc0b38a2083b34f248f188f12e3610742e381d8933f0ffc41980f3241e1e045eb899f17a928e654383c3030a1ef4301859912e251a41d483a7079e383a246c175091928de1ff808510662f2c6ab8a37147613fc6ac49dfa79207648f189de944307641f289df8b8e45aa4edcb63074d) (q (ReplayFast.packedGroup 6 0x19541e187bd030a182c3348599088627441e983cf21ea174c4ed499798e605ac54e498d8f22256695f892da56a10aa492c2ff1ddd237e3b28cd4916b13acbb048a1a2322c920fbc1f724c9219684c885788c23e921ffc3a907fe20f62cc8c8c8ffb1044a1647fb810a31b220ec08518d10ffe3e0835325f907be20e87fb07fe20f43fe83c90c22105c7058e0f03de265c4cc8b99030a1ef4b778a87241e2a242f792dd17861e4c91a816f0e9a525479890b317661fc4854847b0a022ebc26190aa83df383c70583c90c2207cc8f981ed03de11b419d81912caa305cb37483d883a1fec2e343ff883a1fec32783fe90771c641d9909287ff10743fd808518662e940428ce507fe336463791871556425c05c868719910ffe0df8805030219bc04289f30b32181432d83ff259a461c21889730aa217bc3e383e48ff726e4a7b8448883b021420e8c330ff61ff691b8b8e8ff7107462f808518660804add81e9246e2e542a08b8c8fa756ec61947398c0a061472b92550f821dec1d247058f5e4d9a358c7910f1e359a341c791085719448e8441d81e6107434141ed877610acbb4866f03d91a0e2e3864fa46e2f2a2e3c08519c5107620e8425077610443414449810a2e9a222c3c30f7a1fd432881850c1619a42cc8443083620ec49d91e3242247443c08951169a323c3f644438f7a061489285990786182c33483a507520d4c8df80690e09107604292e7174d100e91b8b9887ff0214637432b8f160caa1e6cf7b1cc10e6e3c88cda865719449464327810a31da0ebc08519d906d620881a584023e920bec7c71de505ee85a8e451ddd03b64328cfa810b03b404240b5877e181471392ae810b03cc96180b51472021420f8bd681db02d420e8a38816b069407681d707620ffc05a8421036e075c3d781b52432111caf58c9d145e18543fe87fb116222cc2e3817b02fa059c3c08cab2bc6478c49286db039e1ac40188095250e28ec5118a2510ad02d62108a29036e075c0da8a3f14860ffc51d87d3172628bc6a385c702ce1e0430280b524ae348a0d2c1b5010a2f2a076c0ed258606d46ac40ed836a3282042c0ed0c9e03b40d28085230e0c9c20f840303ae06d422488b124464d5c30e861524122b32042c1bf083e100c0eb87af106a06041d8839b03e248bc8418229164602141938a56810b075c0da83b1010a10e450c9367065634ca1cdc1d7036a0ec420f8403064e1114458922326ae187430a8443153d06960d280ec845301e407c89e0834b06940da8229230e2b32195d0e305c3439c450422983ae06d41d881bf034a1ebc0c082e1045226f44df8a9326ce07c49178089164622846274229834a08a420a83ff036a483454f42e1834a08a421c83cc845306d41ff81d70762107c3d78447125a22c45689223210620f469d41a583ae0ec41cd81a5077e10c472141a5873610e40d285bb082a10c420f83ff214d06960da839b03ae19bc1ff822924ca10c4085832b0872107c963909b214e41d47088c0b034606941708e631b6a401c121902e8453075c11490bf18bd0e6e1cd81d70762107c1ff81b518ae075c3d792190c3a111c45991e310f606d43438d1e8737075c1d8841f07fe0e6c22343cd8b760ffc20a808508720f340eb83b121310e6e0eb81b5083e22c49119329194903b60768739073522868ca9706904f4ae45ff4817816e34221dac0df0cb253821cdc83301da0e6c0da8439064e100c153866f15a60d2405b90711d4e037c7c281b503ae10e420c83b1104e201432e90671a920694a70439ba30e237a14dd3f705f103b607680f325860a6c8c38a9b230e10c496681bf146223ec45c88f311d623c488681d70bf6060433783ff076228e46f68c2d076a2b24185830305fa2a142cc8605077e205c40284150cb60fcc81085510735205e1d88adf2146411c93d8c2f1eb50a6e1978a3111f622e414d444d833a4f7214dcc2d03ad03b607680f283b7002c14d40ed81da461c96181b51846075c21c8c5b082a0ffc1d89071116a4262076c431230e06fc33792c3036a0ffc0eb808515a6357c19783b10f162284328844d1a9222cc2cc86052422076c81c881701da059c3f983ab8cb2495c92994b10f820eaa46fc1b5194d209e0eb83ff212d0cae197832b15011ce651888fb1172075c1938c2c8e370ec44c6464f883e28e21dac32b076916a6325864f1a2d13fe93280f288870cd44ac43e5882a4224a5b874c866f17dc3c485a8853713bc9de41b5853606d451d8439178e075a0dac1b503ae0ec414d8085066d06d61f28657036a26e45cb8a7a87cb06d41f283ff0536075c0428bff0c9637b495c88df0c3a24c4afb8bd487cb182c14d81d7030207d497092e725ca106c1f28ded11ca22e441343e583ae021421c8ac91aa643a43c5816707ca209a0dac1d707620a6c04281b5066f1ebc9b38bfe836b06d427f83ff03ae110c84b80b9066e03b227fc3ff03ae110c3258ded2572425c46f861d017224c407695f725c22ee2221c29b010a2ffa19bc657086a2ed20dac10b03ae0ec41ff829b010a2ffc2fb864b02de1e3c6f692b92892239446f81b50c3a0d3c45c8883126257dc8468337100a10541f9841b104d0cde3d28bd50c1607d4b8194f102ba3c1a14dccad0ca60a6c61480f325862b748b0829b01e64b0c3298c29165632b40eb8a7b176a) (ReplayFast.packedGroup 6 0x1584a78951503aa2b5c69f80b701d203cca7e8c2702ce01b40e48c1b02450756100860b0caa1a042b094f125f654543fa81d5156e127456241d58fea080430586550d021584a78951503aa02dc224888b01e61e2c4388c2722621e1a20cc78b089106aea7b81ab2b7617ac0b784190c9608043fa93790d060cdc2e2892b1266488c44088390836110c98e86650ac22ed405e873f064d110e3328bd2883356ec2f5820125f64e5c0d5839b82de192c9bc83370bea342a0d5d23717a904960f781b5054e06ac1cd8125083211143eb9345010a332c55684430e025a9a222d345054e161420c8443836e021465e8cdb1a96564a20cd215100e221c46e879b042606741b44125824a021420c810b0f2910660428aad036e021446a4125824a106220ec9db039d10660db8826824b11bc1cd89bd016e049415385ff0cd23afc40283b4824b0a9c4038085083204945564419904a56a428e8108824b17fc33482a7100a0ed405b85ff29f220140db8669010a1d3c66a80e90ad6106443c887f17e221cc273812501ea0f74420441981d202dc0db891b0c262fc44378df502490e6e1538085083a0e6c3ac8a31088a0a9c20c8443010a1ac42548cdf199e05bc05e8f2d209e3ae2254c5a9036e1fd440c8933110212a2358c1ff07865a8c87991ef2946425486e815f20020d6c84344a9810a31b4634816f26c911161538419088a110e153808511110e6ea8a841d036e0214221839b09522ac21cdc1b7010a0e6c9428cde8c3f057ca6d444389fa110c079441d854e1064042841d021605aca8a81ff19de33348ac80bd14b21e943bb8ebd209e231a20ec2a7083228641538419010a3b5430592010caa4a941538419100e123420e9005016e3afc29280d92166028488b4449925a235a20ec1b7010a2abc558861f132d06ae0f781b5010a1ac40d5921503ea2e9a0d5c449010a2e9c15384190c1202144cd8b1d2a2a27743ac8a31083a02f40d58eb893370a9c20c80851336222606f88890eb23ae4518cceb0e7e332a4cdc1f50c1253c44cd4a1981be222475f44498892194c0fa912293370a9c20c89bd016e0214b818f73133526f60428aac8d631ac40da499b91be2862444c08513791ac644486b113364aca50cc7711d75266e04281f503fe2ea453b8e371745222635882a7010a106452c87a513363e8a0d5c889227a413c0d549bd816e02f4553499b810a07d45d48bab2b7a2e8a358c6b122b1265674694752e0a4542358c1f5089107be0da81ef0d6235624a0c9d11335234606690e302fe060c44246b1836e075c3588201263a158490d85eb272e53dc6b2816f1a5602f4a6b873f1329227639f8ecc911b0a9c08580b729911ac6a7b95bb0f4a17ac10081b702de1ac443d888d220e535c6b38883126a5882446cad92a2a34aa43dc2a7021602dc7838e850ba73e44a6d41ef810a07bc5e8923719cd16ae0f9818123890c9e46894d683df07bc91b8bd683df02145d692e7064d06d60f781b5143216ac2e98c5b113a1094308887b23de2f240b3972518be22347cd842a911b19440db923290f706143de83c9084a0e941a983a9137a06dc0fe8a93266e48fc446887912824afc43d85eb18825c9441d8c5f28fe312a44ec1b51842174e50c81b503de03cc2e98d58907719ac0c286110f7a16642e6848d0e1e227435646f783fa11b22d5ca19036a07bc2d58c5b18b2308421283bb146207f446c8c3d0bfa1bdcb8e83410c0a118c2f5841326f2317a37bc5fd17be4fc437b8c5f082620ea518cc210776109462c81b715264ae42f58a311473104c0e6483b90762f7a518cc5918be1e2c21589bf12661964440887b188128a622b9098930f341c4c38c0a94470cac84d83b3181516ae50c81ef036a03cc21285ab1445289621181b706562b4499b923f111a21e44a0887b26ae348c8ae865902ce1ce222bc457214d199e1dd81fd067e199a511cca7084a0eec6ae8411144654146064a238766426250cc1b50b8d256629a815309de4a4a0dac1ef036a53dc4088a970cae19a404280f312b218243de81852e320f0c90795490f2610548448e0b25ba1d324acc95903ad209e042882719d1256604287951022256454b483f8b3220fa4acc1b7010a1a1c46aca191995221e76c88d48f2b33a40b58aac8e9f43d465e46678822109423145d3884a16ae20881cd8846429a0dac1ef036a07320e8c3c9030a1ef46139759247506d6add85eb040206dc0da8c5f27ca07a20e6c08501e6075c0e88ceb036e07341cd44a9931a2b221cdc08519b60e6c4ac41cd8886111404281cd155911160ff921a839b1ef40c291250ca6166432883c31a2619a4aa48609036e11142d596192bce12a42e987810f3a1e5421591190d5624cc27888810c7607348bd81672d91174e3298609206a3adc3f645ab810a3352222c0850e02332a221c6692a92344c221841b0ba619441e181850f7a06dc04284451cda1d7c46f88870e9e4a020e8c0f303ae074427ec08519d507463fa8651036e199c0428a2314b21e945ff842b1c4605bc9bc892b1266239c19b85f51102238c65f81d10b5643d427e4a23a2b206dc042861f19d1286643d89dba47e21e227ec4fd19991dde66e816b1591187e2cc860b0cd2194c19589bf0836067472b919d0eee187a4dfc65106561e2c20d842b0e7224cc0b392308ba7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15068598491215114c6139902c89773bbc7c58ebe88df2c5c5a9873f16dd112684c90052cde0964aa28e6086530ca46ab44439fa61b3c82894e9083b0c0485a43298652315a20cc0b7017a2afa201c6930d421d521eac18125d50e6e1ad908a86a33e845bd8f4286531cfc68f4327854a009a151c5330a6218dc2d341b5ae0a169a092c2491f8d012e86e821f009606a2091c441043d00fe09181250792184401f80f30f7a10940c288d92e3a06d41d441ef9ae247d20dac97117d1060e8f090da824700fc092812303de06d40c1841301e610940fe83bb08c60d0415185eb1aaa1ebc9b383b3180d0a8e1dd8413084a07f42318341030a52dc0fb8805054e181473b9195184e01ec09989e122f60fd4a0c80f51bfa36e410b87b2839b0a9c4ca4183824a00fc0c181f7084a048c0f781b5054e0eec0e681b7064e0a8c580971d206e1814834963a864f236449083270bd605bc1948337220e348a193c8d9030a0eec0fe8605255e16240b383271ab634843fa94d7256a2a82193c7af064e535c43e888311d624d42c28986864f348c67a880917ed0a8e0f78123024a00fc0c181b505460c9a194cd5b0a823412193c5eb02de192c3d288d9077607f4790836906a205dc041804d184e17c49bc8d5b1a0e1ebcb5e90c309750a8e21283bb2ed206140fe82a70c0a0f8c7c188d121c61964613846b038613bc0fe8133029a02bc4ac82a31bf1073646c8bcf179a2ebc2fe937927e217ac3318b7e830700fc092812303de06d41539237064e0ca42f581cd03060e6c2019185078a108c75994eb07a9100e30282a7080615ac31386291d7e49bca0b8eff1fa21a4cb4485bc8807100c22a90051d7e41c415582c11c0242ca201c2a72132401475f837506b644f485b919321150e6e0c181ef0246049401f89d3065217ac0e681b5054e19647c189b50ad60e6c20e918487ab3fec10b8c0b065630221cdc6590b320a9c1cd84550556383c201439b83fa234475f418383de048c092803f065217ac30281b5054e0e6c3d883c503050e6e0da812502460f5464182a707360f146528ca317c21e2c39f821720262434807439b836a049401f81ef024648dc19383290bd618141ea841903fa0e6a20cc2a7089e0f441e7845108322c040c1d0371dce162486d81832c25106615390611dee0da44868fcb1e0a538a1eac1ef0246049401f9237064e274c19485eb039a06d41538659136a15ac1ea8419083b0eb46528ca31da631ea20cc3290bd63e0c4e981fd11a2108c76043d59f06123432c859903fa113c1e783d307aa1dcc1b481732d0203c446884ef1b0618ea194c64b02de329419b8ca2839b07bc0918125007e48dc19381b5017a320c15385990cb20ca42b5841d039a115420c441d83fa119c20d8419064a2f0220cc0b1054e55dca3a8403a8320f9a194c1ef0246049401f9237064e06d415386590ad60ca41d68ca51946274c96b89b50bfa31ea194c60503fa0ca41cdc46b0682108c4ce90072136288c1208c08865302c415383d1079e114483082bf1e6d0c9e0918b98807f03cc2d4803f024a07bc2128a3883b348a47d241cf9d523ac41ad8e94807f049409181ef036a073c01f881703b20c9c20e8ad0864f06dc40b87f5064e107455c8a9f154247bc499816711024d92193c7f5036e10645678ab91542441c4998a9f0bd622041dd92af02ce535a0ecc123024a076491b8bce83b3048c092832703b207b45e5432783de1fd4091803f124206d440b82a701be073c09281d9246e29e41dd82a7179a2ecc3c5873f15420ca449983b31102238c5bf8ded288217ac5d792af0ae2059c19343299d5e3aac4868eac807f073c092812303de06d42218611007e2b4491b8bcf194a06141cd403f82462b342378125024600fc91b8a78807f110c0e78125024607bc0da8403079218440f681851a2643cc8f7803f084a2f244cc87bd084a56541d4835300ba45ec41e866b177a19ac194876501d604146c895451b15110e09181ef08862b3c568832b084604940918443159e07bc568878b085624cc4718ded0bd618144aa895314f216ac0ec4443839e049409181ef036a11246ad9237179e06dc95c8ca50bd606142214449836a07bc22485a9824a048c32741d982462e6491b8124839f049409181ef036a11140db81d9102e24840e78883126a10745688ab90fea51ea20ec921036e10722c2c78b085510660db87f52dfe106469041d982462b342c28123024a11140ec85a9293232922d4c1ef036e04944c685ea83b304942c281ef024616a42228ca5030a1094aca835307921ef41d48a4103e620ec21181d88b5306d409281ef02461124222458583de048c0928445036e16145678ad1153e4ae41dd85eb0cb226fa2c2c1b503de048c0928445036e02dc2c285eb131a425c6ad458583de048c092844508de356c65283bb084a28922b5c605095349bc78a446f836a07bc224c9db11ad11160f98bca888718141cdc0b7247e0ca4073886f10f20484b7181c883ab108c6d988c883573afc2e98f30824b171c091c1ef036a0494a7b81ab0c160804091921b03a203ca091c201036e048cadd85eb03aa080c1cd8d29220e35820eac5eb02de0a9c06f85a90f4a22345658ed1017a284419b8abe82470804a8a92fb024617ac3d2967702de0e6c43d8ad68247080430586550d02) (ReplayFast.packedGroup 6 0x3bba4cbc13501212656258847c8e2f401410c8a0d047a094c11f90b1213240b4361956f0dce1c5c1c487e1289d263675f803520e2026c33890052076263444b886b23063bbc4ca94d92155265608e80d10191263610c8a0d047a08fc858902d0d8649ca0a5c14b1f49261e135954292b31b8414292f483a73afc01490710232401481d82550d82074c064425fa15600a408c809b0ce20b1c35c8507019221a4436914510be21647168cc7216242d42c6854d1dde0c14184902d214e279484c825f14a5255600288da92a71c8c828493584c60c04828872d096a1acc6e48903120e22444308a0d2e7a401477782db232d24b6b008aba921b12c4486492181924524ab4491b829a1652486c5030d66549a46ac6af0a0e5d123bbc097012a1ddc828488d8ce21654855811b0a0a2aea43fc6cd2719181e25b84b321620d0c854458985fe1616777843582563e9213dc1491f4904f618690b481a3141428190b31ba242a204dcb650136034413d8c29290a162c329813d21563afc21a8b5284f7034404d827b1d7e0a8609e8fa484f7034443f9071013609ec2c181351dde22341fc40d190fe41c404d85850c0e30a4a42858b26da194c8558589054204ac0688eef21f2573c25183f91afe42d4221c53b16b50a8685590711d7e19ec85988d508860a8417848d58ea65d8c941467b8a0a2d4a2c2ce610b0a19ec75f48c98eae1cb4155467b813619ec463c1451f492236182830d205a4c4485a467ba4ee42ac9e190a909662d1a2c2c87f016216142c488110cae2014416882f152e1b2c8a891da8b0b21fc838827b0b0a414417f83011dde42d40bd92c32edd161673080290136042c13d82a7016221fc838867b027245645a9876b05b6124480290a904aa086444b886b017e00142c284868cf7026c2c1887f20e2382c7078eef02a219ec5cd8309214d09ee13d8b5291170c6485a487f813621fc444c14f1f4921fe2e0809a90f710748284837946a0a7e18590a681372d9404d907110f60a7c06f8ebf106e29848ed903b058e0104b9390b2906f0a7c06f8ebf0b12204454b854981762d4a21ac7250a0642cc4f590a8853f29b404d9071022e42ac21a809b10f6152475f803d01b60a7c7d296b1033642a441b8b53168e161623d8b5c8a93026c8388117215616140878eef0a9221ec02d8fa50cf602c47058e0f03be18ec40281f52cd20a7c75082f490f7398443d8ebf10fe29b221acfa50cf610d243fc09b20e2044c7d28eef013a036cafa81fb10fb0cbc59c487b813641c47308873823229b2413c42923791dae05890b305f2141c40347258a0a141c855864f899642a2314d0510a830c5c85343f785ca424204dcb650136162432b8b510691082ebae90b4834b3984802909104861b0c7c0902c820b0d2c8c684592cde064204dc09b034a0d2a04dc2a7047a026c16b82e905ca414475f9005012e0fdc21a86570ca652bcb1f808f0416269c3668009193642d46548313020a40b4218823a841742a4b598219127e223c85a889f0e4a082a1fbd051047a382c707858507ee39842a090a927ee124400491590c9e194c3148eee8c9f04345364629802e077c1fa88052c89150601980970432223c44b889f10d6082c41c80c70e4a3bbc28190b50a9a42aa1fbc03320a2025c11e828b04e242c481686b52a3a225c188886b1dde031cbaf854d04f749dc2a090aa813742cc04d864f108210d431386290cae194c1fb882704f609fc17193a51e8e42649108ebf215242dcb2b8b730a0e1daa413c8411cc24144859823d054e401417b8545111e227c67d80930132036c777800900925acc7fa4435ad76041421a8771216a2d6c3b28b708c9f026c25790b3047a0a9c16882d5200a3afcacf88971132230c43088af149642a43278e612e7a3bbc439887b0a0a209a439c607095e5aec33f90230992018c29e82948c9f12bc1458271216226dc816409ba166193c04d865310e60bdc9e18b53168e2f6c5ae48738ca6193c802823d054e0b5475f80332b3e225c44c886b118621644398e6114da046c43dd0ab0cf63e92439c28b269a42c48548507149612c40638a8d21560254404d0b520563bba04dd0b30c9e401419d823d054e202482888411cc215145368b39111e23dc44f8af319f6026c927464f85c6455475f90a90c9e141c5a04871a15228548554841a0a209f413882f7205a345441ec3111ddd202611e82a705a20a7c16a90051d7e00ccacf889710d623dc30592a50cfe202473088391dde28ac9c08017216a40b441dc31d214d20260cd966920de3bbc9a68095101242a241cc095021a02fa413c11b14d1206618d8eee902f0e24a2748098a0e031a403d15521511e565518eee8c9f09f413f864e8a83141428185408f0f09448584777aa423bba3b9c54d1afd1d3e00b8fa48d63036c05083f88d07078c7d24681860e40b2332d02d0cc70c7c85a464f832642c2325c2d70c2514f611e8289050e09ec13790b11cc2401481686b52a4a529c4db44bb8602414208bc11d022e047c25d4105820a14f2309c31920a10f36125823f049242c41e69004820b041477780e701de29aa29ecaed14ba041429e45f195d62ba423d8aee8ba7005c77745c786323bba2e2c2b31d7d16aeaa2902c82f70bec17f830102f516a659d8789146d16263ac846f2165161656d858f2155)) (q (ReplayFast.packedGroup 6 0x52e0518ebf2166052c150c67b2155097e1828eee82970a8412f814b1cc1097e2b082a10216028c75f90b320e20b1c2b6825f095e269c85484c92162098c1a1c34315423bba12fc0a31d7e42cc12f88068adb3afc01490b320e20b1c80282552b3e131644b886b10723bbc1a1c1391f490a8683880a31d7e42cc15090ab022e141453442a18542398483880a31d7e42cc04d867106860be4a8d90a9021e16521a1c2a11cc2028c75f90b320e20b1c04d867116221c942ca42a181463afc115c87320e1028e859809b0542028c0a3812d027e42ac7778e6104563f4417189d520a242c425b8311205a099c8a190a909be14045a0422b9cc2401411582a7056a4144050913f01c242d402485772151028e15090b3013619c406f82d505c6414480280751a2a00f442080db186e028c1a190ab098a15b485882450b562c922b6d0ab0136410c26390a90ab214045a7856d14d1131652f857315f90d0e2628abe80eb037c1719005054e19c4730822b005a42ac2f18545112e21841a18eef00aa165425780748687037c15382e3200a151444c88af0d760b548288a55216a0c4c2ca902d095e46846e490b085430d0c15083431a2a3bbc01e86b120e10d0e83883431fa2011c8288589118d2cae492953108392bbe7ca8aec883b107483848c795de036a1a1ce6120e242cc802802d04aa0b042a288971186218459588c720e20d0c2578585922e1612595ce61216641c480282c104aa151444b8861118600b404d867101be0bcc05080db008a012479890a9142a42ac59590b5291e165477784af122d2cae73082c104aa151444c88af0d760c1c186902d1dde2cac85881931b912cae7f7827706e64262592c88b1ddd2c768e6909895db0bec81640dda0e200f40a08aed2c4a03748288aef813a2492576c67102820b7c8288301216a523c49247e58d8642ac3ab93990e564f4c3f24adf84aa121c02a858495bb401435a8e6100aa41c412a802d2152064c48b848710c60aac4578dc915b7470485a4ad38d861d5c9cc872d15a3184c85a4acf871e429a566c6b504aa00b444b889910c222bc48b8dc91dde523c85a4acbae3e3bba464d00520e21b0c56582a711912b2e24590a90d8219c42ca84af04aa00b4a92889710c2245c777948f216a0c047009050898b08f409f803d1c16383c55d90b104b6091484c902d033201740d380912cea13141ca85ee957f00f409f962f20a20ad435d8abb2162246c25784cb215228c410c90b5113222bc6e44abb89ae246a548c47d00723cc24a9c03d028237a2496c50112890876496857304391f96621856518990d0e83890b32156181c50a891721523bbc1a18fa5216204ac54845e3a00a39847058e0f047a42441218259205a42642c885950dce1f942f184a112a617ba115d0051cc2382c7078561157642a4024822b047a424412182590686133425f902d2132573c37385e32302254e1ca9654845701242b086bb1cc200b42a288971132218442c88af12a62afc34786c70da242c485b84b7149e08ac039902d2132014c29e8236957f0124730938d22da12bc300807300a6015402b8eef205a46849098ff492a7042c2b9962f12a61d0255dd0051cc2382c70784b30a02251411e90910486096481690990dce178c6bc8237071201a47aa944e95730c0485a8ab785fe0bec777902d04d654c2555c0bf0ae6031a4aac02910d621844aa80be954300a441c96a5122d2a168028ebf1cc200a43668473095e2a6c542811b2156082c26486b521612a6e80282b3152736648284a859d7e1ddc8028029017e21a4449885f149a42c45428eef234240648164a859b3241448028ebf2e7a0c6411e824304b242d4816909922ce1b849cc820f158234946c44031812e1c8c79887410062452a540c245136e529cacf4a779cc200a42579005059a29dc838811904aa151444b886b14f3218405f800500e529de80282cd1cc200a4257809b0ce229dc85584c921624244526889710d620e47778a55295242d253bd005059a1aec73080291c16383c08d85051242032485a88691126435c11e90910486112436391670dc240b42f187dd2235295e8288a571dde04d452cd48f0839295e1828301205a261c85a4a2393a64142087c4af0e4a1ae452582c7134e230c51c8a25021e244485580971dde288c8284a438d9e0b947294a419496230c48886b9013619c45128a8d012a42d452a8eee947f0b449ac4a3b941a095c44b889910d622bc8c18dc91dde42d409a948e947300d408e85032812032251ac11112190e767058e0f062640b418b827122ca55b4853839d237d28c652a95450f29289601a974b08f9288e26b902b21622a3485a4a1984c6241442f8dc900e6245c85a80571dde496c8164a11895e398408c89a7216611e426f89db93a63f4c82849d385f640b417f86e704da26fe8b28eee934f00d416385071496451c064499d9d7e41c408c8035200a40ec12a8219090e225c002954a8a830b9423c964d09bd082e04d8671041642c4526889710d620e47778a552a423e9485a9051002e1502105c777013619c47058e0f0d863664828820b017e21a44499525047a090c12c902d2132469c37385e30fba51aa105c10b021a1644777854d2342082a4cdc11b0a06549a4ccd0051cc200d42838a4b059a25144629091048621b481688392342) (q (ReplayFast.packedGroup 6 0x19c416d8a568543088c115c26b0d01037625f8043a0e202fc051809b1c16383c80280dd2156082c75f903b006608ac854847320861b344f58dd1008642c430084af09821ad450682572952225c44c90b510d622bc3939183155626dc37e8eef012640b436c820f27761aac3e0964e845740140198117017e028c360850314720324257886911261c5a105d071017e345477780a31c020fe206ed00520e202fc051809b0ce2037475f903b0066082c25784d721621ad451d420b813602fc05180dd1ba226348544161a0a220dc7d240bf8146398405f81610d9e0b949cc90b504163afc11590ab0aae0f042a090a9274a450c300827f04ce138c81684a306260d5c3969050845702fc444822b14da028c05f81610416152475f422b817e058405182e5162d082e36782e527323f44023873720a23d7c1338e031ddd058605f8e610146026c802820b215608ac75f877702c242c415084af150a42a4360899a82c3398410590ab04563afc08d80bf01461ddc802890d02c242a43668a9a85431b0c7c08d99043a40b48288313216a46bc19e92408457082c05f80a305d2037c0968eef04560a8426f80490d9a03849cc80a115a10a8677790ab014646bc85a90fb088508ae243820b9cc2401401680bf014604bc75f822b095e2a1485486c104160a9c1598a9b2902414436586c32a4242dc85890911dde5cf442e8863117e22bc1ba837f08fe1e3ca2790991e621bfc86c83890dba40b2115c0bf013619c4444859482c300b4aa88a4c825f051c17480de817f3984051809b20e204bc0b08ebf068642ac1e0822b2162137c1318473274a180490984e3094602fc1ab82a10e5a0b0a05fc3c1095e046401480a3017e21a442f8076845739840b08ebf0686028c838822b02aa130c262971f0585131658b84c39cc204bc0b08ebf068642ac1e0907101461b3c10682db142241448548473274a0c0485a86e129d220043a643c1a2aa42a428184b316810d0e730907102c23afc09780a3078212bc25f90b104c6130c7e991db0685130e7309071025e058475f83c1097e42c413184af01461b3c2619399216a24d493790a88987028c04d8671054e0b6c550905114b23bba25fc0a313b641c21e0ce6120e2058475f81190052028c09786cf22aa42a41e090b103261acc50c8869017e4e6449a90b4817f0a9c16d80bf012e41421e0d0710146026c3388fd30b1a414418090b524821534136879486af1b3c1068fcd0eb50a86588856516250586838812f1fa2414405182ef008e4d24492412fa0e239840518e0b1c1e401412a82a102160f04257812f2156130c75f903b133a2554854889708e61b34506951d21621afc26684bf216e1fc4798821b06e6084c3bd90990fc205843d385ef28d216c41c686ab06ae07048af44c39cc20a841e0812f095e401483884c32162137c02484c5054e4a6c15544c584aa00b42628a4c898704bc83880a30136473c257900504aa00b47058e0f0fca130c8548473098a549435f90b70fe23cc410d837304261dec84c89190fc21c243a6962a898b225c43085848987042c56f412f895e042c838900504aa00b4051812f1d7e40ec4ce90a9099242c435a8a0d1432225c4348a78825f41c48028255005a04bc777891710ba218c44888af098642c435a8a4d1b920a9c56d82aa898741c4802825509162b4c85482a704310f061e090ab09232d1c04d856f16a5121e8558e610c0e2d1a1e0c2a11cc241c4802802d0146121c75f903b078242c42628a0c8783028c150848720763afc7309071200a09540168e0b1c1e1b0c262951d04321afc85490b708e612449fb9207298a16b40068f3104360dcc261835721322f7c6cf83c12271130ea6286c32c160bc439697630f361c64b3981610a21121e0858e6120e2401412a887f025e42a47778055098642c40c98add054e121a261d07115a60b7c1fc42a19cc241c415088731d7d0a868388e610146026c06f82a7054212bc26190ab022e29b2261d00520e219c446490b1159a2932150d0711cc2026c26190ab022e181c5334197a2c642a20a5c1371f49028e85980a31d7e0a840a580a31d7e42cc04d8671032e053455d90b10d5e134c802827d0082546c85480350a0e25b457e856d095e292c52088c3054e0aec4838e5320a21b4c8a790b7105640b45ab86dd0e7a1be43c188e88adb024402e902d049e2c72269c09b0ce2052c0cb8abb2162028c75f90b3059a134c25787250996290485444d38ce2246a0cbc14b111215b40518ebf1cc2052c85984d3095e065c777810d14d2141c85484c9216215dc11e91628aef1abc086802914be099c741902c832f15b4730814b013619c452a90b5032e42c42bb826504a242648168a47229e18a22bbc14b013619c452a90b5032e42c436d90b30d5e134c257856d1cc2028c75f8dc91202240c44d88bf149642a436a804f0aee0a9c11182672a7e40b22bbc4d3032e052c04d867114aa42d42b690b121661abc2578dc91202227c0a5857717be099c7d2902d002e20ea2bbc14b01463afc85982d11ad64142269c09b098719c42ca41978ada39840a580a31d7e42cc04d8e0b1c1e09fc8d0888d205a132426184d32152141c57e824d1f4a4264aeb81970fba44ba2b6c0a31d7e39840a590b3013615b4444888c8adb052c0518ebf216612bc53b89992151) (ReplayFast.packedGroup 6 0x1aec02184f9216a0e64ab488ed0db604a448784af096202444498905215209d44a186fb213200dcb2b8b451e6110fe838900506ae40b408b9071047e013c1e09099051a2c121e0c303073b429c1f0839a873342d4855804306ff3bbc105d2f3088502fe8599071200a0b0402184f9017e3afc17c8033041640b41ab90b104ae2834a8f88970e3a1c8c43590b520a2031c049913e841700cc83882c10d76013c02184f9047e250c44b889910d6216417d820a86af38fc027420ba30655a44049050817f42cc838900505821aec027804309f2147c854803b011a42c412b894318fa22642d08859115e1a2c3a186fb10221f2c3c48e6e811b401401d90b320e20b0435d808d205a08fc4a1889910b255a485a80a3822e40ac12f408d80ba09e44a9404fa0e2010c27c8e61011a013c05182a7017e42ac08f817b1d7e0b0c396820b2162098c25b8343232e3bba1a1c029012a5cf4b5280c0841739840219071011a013c05182a7017e42ac0bd82c3041640b417fc30705df42d49ac825e84171cb4367826d1fb505ee08f84f90a561cdc854823d096605ec52d90b082f700bc11e826d205a015c039885b10ba226c45f868908f902fe153804309f2147429290a91d7e0b0c0178119017e42d49ac8eef012a030443491451c5a42c41058f1e817f010c2928ebf0a3a42a449a90b11dba1a02051c04f011a3984838804309f2028c855811f02f63afc01480c910d2217c05f90b104c612dc03b40bf811a41c405f8a2284171b843938f9504da49040e9d0ff0edd02fe0278043011a41c473080a302f6074c16d9359017d074e83890b5097642d48388e612156047c16d971f1dde0554979853b151d05ee73080a32156010c29582ef0e6e42a4259817b09be2c3a0bdc26d205a0c1c0bd90b48147010c27c851d0a4a42a475f802f0232032443491451c5a42c4051902d060e42d40e98a22814709b44e98e4720a1013e0468e6120e2010c27c90b301463afc01482c702320324434886d120a451442f88590416414402790ab0a661a2c17f90b10d5e098ca9e42ff9d7e0b1c014804309f20464064886d10b221a442a868b05fe40b4124953e85ff09b48b1420b858e1c8c4e98b3f2161013e27c82c7009e42d47058e0f03a642c41318e2d2152144c28d820b205a08ae18180d08417082c5298eee84171bb4399854d27764b0c3ba41d38dc21dcc05fceef1e3e1b84364931104da43fc38a404faad20c1c54686b90d6e40b485890a9216e09b4027961e814742cc046907101460a9c7c691c1216a49bc85486b91cc2010c27c80bf2162098c06ac1931c5a443c6e440bfab0209b434040a3962e41c473080bf2156047c0518042817f42cc0468e6120e2010c27c851f21521ae406a80bf2162098c0c98a1f1c5902fe83890b3017e42d4ac0826d205a05ee8e0811785f6414206ed071087e119461940d58086147c85486b9011a398427c82d920a21c8c06a90b122e638b206ac08d05b2414402180d520e2398405f90b501ba045c11e9132822f02348388a5f04da2bb206ed071011a39840898aef1ddd02fe28f90a90d7213e4ab4890f228a0c1c716902d21621b9c136958105b2414417f89be811b3984838804309f2382c7079005005a095404680bf1d7e40ec0e981192152032423985270a2a1b344348893141a549485886bf216e045c06e90b50e4e282c370881d0416414417d902d02f6083c7458c8523d253cc88d96988417382c9ac8e4f1e5d037618080dd20a1045e28a852708e641c405f90052c160bc43a880dd216a1b843a4877b2116086c1ad91b50fc2426206ece0b1c1e0c2c068c3e7214d02fe838900504aa00b427c85250a5642ac85486c10966251423e82a7055623144318917159502367309071200a0954016804309f242cc1608943112e21ac0468cd11d7d023602184f920e242cc80286bb0582398401682551286226442c9569216a0234855811f0e821c8c82891c101470354536408d808613e483890b3200a1aec1608e61005a09544a1889910b255a485a808d01463bbc17f91c120a1028e83893591652026e5769050811b010c27c90712166401435d82c1005a09544a1889910b255a485a88971186147c8548e2d21621b8443082f30ee63bbc08995568087028c05f80431486010c05180bf011a3afc3bb900501a242ac248809b01ba42c408b82b320a254847778111146a42a43669399216a43ec29d827b14d5045e04d8b1681bb03448558491095e401402180a3017e023475f87770d86410c6cc90a920a20acc06e409b81a242ac24884af200a028c05f8043011a3afc01987770136382c70782a705ae2aac8288869112603748549043099e42c435a951d047a091412d902d2132551485a83191dde45940cc91be81bb1b042818a2481a302fc021814d14da010c051900501a21d6405f809b0ce2246c26590a9011a3afc06e82b3017641446cc86cb183e42dc68b8fa50b46066c79840dd962e034605f809b0ce2010c051891b09aa0b5c8288a31216a0e742e3408d85d20e62021c0bf014641c402186cf008208ac855811701a20374111808d14d9037602180bf014641c416d8ab920a103461058ebf045642ac06e90b1008602fc8aa80d1215212c45a0422b817e010c02080a30d9e41c41a19399044608ac85a4343817e010c05190710136)))) (q (q (ReplayFast.packedGroup 6 0x3bbc85391a121621ad4526951d1cc208f412d8133231a426201bd0b5000642cc01b82a701b204a482882b51fda4012094c2a70252394c8a78691205a465c0984129a166401416681291d7d036601b82a7216a42cc001804309f203640d5905105763afc02389d521621abc10580d505df08f410f420ba286099cbae41ab9cc242cc001804309f2453c81681ab21621abc12880d504163afc1cc941905dd0e6601482510cb2146c8a990ab095e046c74142ef8006453c8168e0b1c1e0f9c41d41ab8006453c816804313aa09fc8a18533026204ec1a340d99cc200dc15390b52166000c02184f9200a1aec1668ebf035640b412180d921620354105c20b0261036685a824300ae42cc01b82b520a20b3475f82a70262000c021812d00560a241a3402b9c1e382c105812d01420364015420b80923d7a015d0ab216642a450a84b3118a4da4431802b1e6103668cb86a30d421a643489419025a0844050852306920f9c632846701b200240ef41aba16600dc80282b520a20b3475f86bb1cc20a9c85a8003008613e417790b121221b6c0d58eef01aa147c10590aa81ab398406a90a8835742c475f80a1054a1a6434887352832382c096806322ca408c47f938104de56e421881bf2132494c1f986590a5250dc0d590a9216e595cb1342ef806e0a9c85982b520a20b3475f80a100060a9435186990d2208447058e0f04e635e433c8237031201a48d44037a16a42cc001804309f200dc8588a8d121e451417783991cc210fcbaf827d1df60b4436986d5216e42a435e87cd1e6110fe020827d1c16383c8a7805d20a20c64777813322ca02446ed81850c1e46fa1ccc2ef216a010c27c8a8d122221ac4879145120a382c7078e2d21520e648168a4f21565d7c18e85130a3603421ccc003008613e4133914f228641441718ebf012e00a406342efa16a010c27c8a8d122221ac4878893000640145268e6105de414418c8eef06ae3afc197975c86af00cc8c4432f84e2016c7fa8cc32b8d0bbe02184f9151a243c4499005149a398438e800305de40b4122959f063e3afc77782d512ad0bbe8028a4d1cc2000c02184f904e246ec6ed82a11d7e547c12d90990712067c10d42a185aa508a01bc037021f000c85a810f04fe0b448ff4037a16a000c0878043000642d485980371cc2175c8168131051604cc02d80a72cd2408c661956701224dbcb3091f306950586460847c825304fc01e911c806f401485a80371d7e0584094902c82c3000c18f831d1dde1d3c8534129a00a00b40018e0b1c1e468413986e71dde08dc6bc883900d2019c43488932b3e09648d490990d8a205a01bd0b5000600dc087d0512ebe013e8d085c6806f1aec02184f9006e40b4121952511322164ab4403780060b548d082731dde2f7c6bc825921320e3c01ac321214d000e8388035006e000c02781290d9e010416d9359021d04a655b9050806b000c8ec900520e210fc8588257006a42ac001804309f204a209ad17b22e100de001804f20e242d401b82a723b2010436782a0806f41c485a84bb006e000c16d8b16806f00d4855800320e2010c27c9005006e42c412b8129865e3afc29580a397e642a201bd071006e3bbc1ab8f1e806f41c485a8681006e013a01ac003009e41c40218525006a01043678129054e0b0c111826b205a028c1774131863e3bba094c003006a013c02185251d7e1474854852120e213e405190b5017e42c4359812920a2025c51284af130e40b41828eef026a15342c988f7254504a60278035014642d400186cf008241c416d902b021f088c777826b1e3d028e00180350d9e013c02090710602414416d82a0806b000c02185251d7e14748548035009e41c427c900520761b0405188691126451482587168147028c85a80030086149481d8ebf0a3a42a401a804f20e213e48c180c71dde025c81590508147000c02185252076401475f851d215200d4027907109f2043c85880a31419043e00180430a4a40ec75f851d215200d4027907109f2135c38b80a3912e21ac8c180c71dde025c0b0403784f23fba001c04f20e2010c27c90b3006e11fc85880a32156043c75f82c7023a000c85a8987205a0c147778a6d018b04c47d240038d5e2a344908911000621ac062410fa0e200dc02784c1014641c401b804f216a043c1538f8d02521a021bfc9571ddd04a685a90ab008609ac4d1837e821f42cc85a80a308fe41c4858804f006e010c1cc81290d02016c85a804109f209ac04884af090e065a051d071006e013c08790b5130e028c816410fa166010c027803708fe124475f810f20e20b1c85884f9151a244443586810082010c27c805d04d6115c0488eef02160254062410f809e41c4087864e892313e428f849120e213064c3902d05f6414425fc2d92381124685490b120e242d43408141008242cc838805d04d602442578487054e25247c644878d5e23b45468261121e42648a2819f152111fe01b8f7b009d115e02d8996817f135c4ac4037a16641c402184f9200a0b0405f90ab087e42c401b8ebf065f04740199175141900de8029071087e42c412b804f006e40b41828eef025229b4582832f06060a4422b8b38806f4014838843f017e42cc027804326de0b0402e803708860bcc58b44438dda1ccc11d92c30ed900de027805d20e242c412b90ab0582) (q (ReplayFast.packedGroup 6 0x13e40038e61018e42ac049905101b23afc01982b306ae21a444990d704321ad485490b10516134492040d9aa8a40b441e82e912ad024e00280370006010c7058e0f05ae548470089c300623bbc75f80930cba149c0888a0b2152243485840c7800a00dc001804309f2382c707851d0a4a14848548ebf00624144159835728fa0862018c72705ae4204402880b07d21d52003c00300da001c816803120a202fe188820b1ddd00c600280370006010c7058e0f04220b5ca908e01138650647778ebf003e02ac0b486c30dc24dcc505400780da00dc002872700861bb449f876d09d6001ca9192c30475001e0018005006e1bb449f80430a4a496c2bc8ebf1dde2f740b44005806e000c02184f92166001c85886af00023afc00280bf047a036473080c70a661b548a18efb2cc60a9c0189050818f00dc00180d91cc255148168005017e08f406340d9817e08f40028003006e001c858825104ca40b484c9531229e330477780d1a0a2032618a90a6817f00140218003006e42cc00390b100021abc27c80bf1cc2551413e8041205a1b7406485330daa450c77d82a720a21c8c18887411dde243c099805b120a024425786fc81935514816827d018f05340638eef18aa0b441a340c7829a1534515976f069610bc08140bf8086000c01b90b3000e42c40008ebf0d5e00a405f902d018e42ac08d8cfe818f001c85880bf205a010c00180372166000475f8e0b1c1e031c7778095021a235485485130a360c4418d80d120a1031e0018037008642cc00390b100023afc014800509f2382c7078a2b2ede28fc828839310d24514716830f2152429c289851b03ca210c31d40bf8086000c01b90b3000e42c40008ebf000a099ca98914f1dde414404c810d11aa065a002c007216200dc0019005000a424412285aa800b010c00180372166001c85880011d7e00cc16684f92b3e223c44b889b10d60d5c06380c920a2001404a8eef009e42ac08d8e612a8a19cc816404f94561dccbb786e926f500060009005008e0b8c1778001200a0b8c0d59051009e3984aa2902d06220dfa027c001200a0b8c02384f9005e40b40d5905106223d7c777402f80da1bb413382372286014c85481931c5a00bc462886301b201ca000c1ab20a21c8c27c82b500763984aa2902d048a551481681ab20a20ad439186af0e82242c487889b1126250c000867280771abc27c91411499001e85980370006010c370804f205a0cbc75f803b000e3f0405f8003006e08f4364839920a20aec04b804309f200a40768392800f00ec11e8003006e013c816832f200a090c730800720a20bdc1888eef02660d1a003c04f205a00ec80282431cc2010c0018037065e3afc01990b3059a112411e86e109f235fc1a18eef21fe016404a8715018e1b1c434800721510d0e6bf84eb237a04cc02d8773014e0d2c07f853508c24e2201dc043000600dc027902d065e3afc37090b300764014364827f1f820e648288343017f398405f84d10a650d0e02184f900ae00a41a1886907250e6616887331fb50e4e04b82bb018d0d0e257914510be292c46d90a9099242aa01dc043000600dc027902d065e3afc37090b309f20b34019959f112e21ac1ab80c9018e414404a8d7f1dde15347e290ab0a66046ca4b8e60800f00ec003432f8356414441e81ab20a2082e7d28017040f0c3c85341ab8e660a82027c0370dc2000c0218e0b1c1e09cc6c3823700d2019c8d4869107d21dbc3e284eb2a4647d43088e04806f000c85a8037009e40b4087c31f1dde5484baf40a38db6398427c852b2152064c3598a1b1c59013e05190b1000600dc0278a4305ca010c27c82670e6e450c75f90a903261ddc359952701b3042c1a340a3821e013e01b80030086401402780a32162036481682071dde548482882b31d7e149429581ab215642a446184b1120e26da103c0d90cc906ae35a84f90a4a14ac85590a90076265206cd0b5014642c436d90050d6a013c01b8003008613e406c905105663afc292852b215642a401d84b108fa230c48383190dfa3bbc197909081b3028c027900501b200dc85a80032a423bbc70094191d7e05a413895630de2157c0d590ab0a76085c57f41ab829a0d1a0b4d0b1008613e47309091021a0d0c25b81930a3a42aa051d00501b200dc001804301465d7c0218003006e401406c80a3205a42d4a90813081471b0c85a91a11f023bbc66180790c26469c3738273041e1b0c396924d2a9a35e48f48950809f401401b804309f2013c85886b502d241440d5902d048a028c75f835728fa5472051c4f90a4a14ac05190aa835700dc0d58e61216a0364001827117be096c84c83191dde0c5c567956c8357010c27c8a4d112e21ac46183571c5a06aa0b4d005009e036401b90b50006548477781691d2506ae854852b1d7d05a680290b10d6a010c27c8e0b1c1e38044e18ebf0026024c01980c710d2224c86b823d2122096c11b8233213204a63778393034e47d2027c12920a25d7c001804f216904a60018037216a548477781290bae3a4a003d145040e11c4240800702d2067c7984129808600dc80280d900061cb4926865d2a423bbc10886c3216a383c7308129048606948168cc30dce01e42a789c282532f7c18f853081b300dc85a8003008613e415382e905ae3afc828835710d2224c18c975f062e) (ReplayFast.packedGroup 6 0x90e859902d20e20c147778003010a08f480282c118660bcc1048e61051a0f0484c42098d760b040018085005a0c1c48990b5023e090a059d02d0412000c04290b31c123834017823d04fe0a2c8028e6100ae081c75f82cd18660cf40594223a14e082e67b8fa48373567c44b886110d60b3401688f5012a42aa059d59f111e0b34016808513ee11fc674805b0c8a17ec05c811b01660e2c01b885111de1c8438f81b911cd081e81681df025a081c82882d50691081e816820b03bf3bbc197866282cb0a044ad414181420b64a1740d9896a283c71640c5884a03ca04ac095021a5cf406184af09f21652046c02d1b46151202dc9bd14d900be02d8003010a42cc8169071011a42c41258bed005e0364020814117be059475f82f5018a0c14777902b08ae42d4257872511d90316838824b1d7e42ac08e8305150603147774165a0e242c41258bdf000602145f6802f02ca03620a0c05b205a0234858802f20e2092c001808521662fb406c8041054e3e34163822328263afa06cd071049642cc80282c117be0be4049c303060a429c7778427140d00be838824b216626cc001808517da26bc35786dd1cc200bc0498bdf060e42d406c8ebf05ea04640148733060a3a0c77784b7032642ac36a976f251247ea06cc24b08c1024e83890b3054e3e341638ebf282655fa017ce6121661abc8388003010a40140ef82c1005a00bc855408d80b640b40498e611ef6024c73090b320e203641e68bdf200a0be410390ab09ae05042458c37215213e4046420781b2081c25784d1125a42a2049c00320e20f34859824f087e42ac18390b5072612bc26490a909663afc08c80932a2e292a259c0d9079a11860b28bde887f0f3406c8085023e0c1c19c90b5114a0e4c42f84af00ed093e859907101b20f345ef900505e6093c2a284af112e230c18390b50dc245a436390a9142a0e66855877304bd09ee18390b4849f015c83890b3200a0bcc0168545112e21841838073122e42d408f8eef04871b843b990aa840f571c12f41df9cc242cc35790710006021480282c1005a29345ef891311320be408988af1dde1bf4504819282cb0b6408b40d9854e0b1c1608ebf2b02401202fc7db0fbe4bfc02f40a782ca4a4a02dc20721663afc06c805b014e40140ef8105800602145f640a7800602141668bdf067e2fb202dc0d9040e3afc8168003014e016c3e580d9000602141038ebf21664014166959f17be2254456834b032211841db909880b703640018085040e016c0828bed03bf3afc859833f17be0aec2489050820b3afc8168003014f0c9405382d120a20d2c2598190814f2f7c05b8a8280b703640018085040e3afc81690b3200a0b34acf8bdf112e218402d810b067e2fbc053843f0127015c04940a78006021425796f71de9016e81680d9040e3afc8599005059a2f7c17b959f111e226c44b88c3048639841a581050322429c18d8eef00b6029c0ef94ff01fd090e5ef90050d7640b402b8105214e0c7485a8ac30ce60c6c36c90b11dde1c4c3b986c710e1036681680d9048639841cc827b049e090c730832509620b448288fa5069612ce1879228873340b41218e61239a59ba121c24304a2093480290b121321b247d2824f026e3bbc18f90b507323152127cfa508c20d2a06cd02d049e036421fc27b1cc103661218251200a42c406c90b51f4a04dc098424fa05a1304730834b087e12cc858824f10c912ce36480d9096510fe21f834a8983383c705824304a2093480290b121323ed437286e30977575c7d244b39df65d7a10cc7b9109208641a344b19ca655c436987e885df50643b891bd26b20bba248c221043e1a44a2c44878c4e45ba23ec627270d081e10381ab205a42d423e82d5068d081e103902d20a204b441e448197da0214582447f99c602145b24207a05a41441a382e3020a081a23ec12d026110fe42b966e885f019c8d443f3a586361a1c9c6c922d10dfe0d5961686870d0c37695311b0e08dc21687c500d2212431a872f1d690d5e09f803d12e90d0e37087710eda0fa4398935122d1086622a845904310bbe37585588433064410c8d372041086610c82431e463fca10cce490482396a0f2c4eb2a45074e22c87848397482c0e541898312074c771830f1dc9074e18d8315202d06960cb8feb06ba3c420cbc35b06e63c720c4ceed204e0c448244169846a08cc34780090445044636e86b50df6529ca8e4103a5322ce2076c6591d6d03663649166818f4b0c47e40c183120e9a049c02900e5017e048861100bd010e16090ac806f1aec8a08544805f047c4894007825611b2002c87d14d9000e0018037000a001c52182e50d9e3984b2690b1005e08f41288223205a0024aa0402f800600dc002800705ca59348588a431cc2010c27c80931d7e1ddc014802f205a015c063851d2156046c25b80c12d4a01ca063c04309f2000c01b8005000e0b945218e610d9e1c9c3aa964d216200bc81680931d7e1ddc7078e0b0cba00c482883252152064c3599527061e042c0ec83488127290c73084f90a56275439b90a92162099c716902d117a1b747cc4007806e000c00280431c16383c8028007047a11240198e612a8a40b412290b10d865d9c92095bf09b21f740cc85ee80674014393806d048642440d2902d0dc246840e94007a00a001401b80030086))) (q (ReplayFast.packedGroup 6 0xd40d08037009e42c4609876517fa025c75f82cd2a3e2f7c05c833f1505025e16a803d134650640a3855a80eb00f401d404f800e00048598e0f1c1646842eb8d791dde398404d869101220a8419f81b91d7d00ee1668ebe806b04140039005009e426485a8e0f1c1600d484895630252376a01ad1a113ca00d47774037a00a01d40034001a0a2000c04290b3000e00ec000823d006e099c135826920e23e34730846d08ca02cc77781e302563afc04b811900520c0419c90b51146219c0618505215604e4951412b8256059201bc001007642cc8288723000e401415a806720e20c0485a80370332017413a8465084a4c5a01bc003010a414411e90b3056a1aec838872304ee09e423684651cc200b4059803712263bbc05c810b02ca3afa0ccc29901660ee49dd8eee80cf08f4001827106760d047308a95006e13e491e404180ba06641dd81a72ce900060009051000e2cac838400180ce00ec82890b31c1e382c00382070dda5514a9882371cc208d477780092162000410f833f05c63afc0868a8300820c549fa4001854e0aec75f80011fa9081e00390510076019c85a82070412215c020ce0f1c164264105833f046a42c41328e611bb60104ab142358d9208ae04d8d78841742646e090b104ca398472984b10da6595c62e4207a16a42cc82882a705763afc0238f5f0b8d019e8599051000e401415a806720e20bcc5ef825504ae398471f90b080cf4144802803b1c1e382c003820b216a1bb4aa29531046e08d40338207089242441de83951c0a0d0a103c03b20a242cc80282b5041642d400395451cc21c8c5ef8c07006e0bdc19f8206841742cc15a800700ea08261928bdf03bf0644064c317245101d6432804f84b2096c034403ba0a2000c0428007009e00ec133826b20e23e347308c3301660bd4777841d165242ac08f8435155900ee02790b320a21c8c0018085000e401415a8c3305ee0bcc1398271067a42c47308ce3007601d2027d051000e013c83880c92a622492064c04f10f641c2034d0b12ac23982027c1df20a2001c10486ed2a8a54c411b82351dde01a4033804f21322b04064404f9cc2000c0428e0f1c162fb4027820a84130824828420b84ca42c2104d0b51f4a0c5c18c85d3214d077e8599051000602140039005056a30cc17981df0dda0824961823483bf000c04290512166401415a8c3305e6077c17b4209800602147078e0b0dda551411a8bed21220fa404d420789f201d20efd0b506323bbc096834a83430fccb0b416580c6078cb2f4141884a23f2098c3bb08c904460f1970a81ab4b0c9dd409b8dce557c034842e81271bb41f991bc81231a3c3489579046d0106020805d1b4a0242027c6c9235100be562876515b100ae0048fae800f00bc11e90b3205a013c01590710136001c75f80d521621abc1828eef012605940d040d5a0e20c1477780930506119418390b50dc2209a049d07105f2081a003d071205a001c1828eef050241c481680930525001e8599071047a0c147778007200a0824730828d12b5001e0a08283000d026e015809b20e100ae027902d216600bc01590b1017e414411e833b068200f475f832501aa40140888a3f216a0c740ec41119dde0c6c06290a681ab000c166959f1502315c54a8899095e15d405c885921563e945468593245242d42a68818807b1abc8e080df223a42d427c8049007a035205fd02d064a01c618781d88057013c0178341067640b4859823d04fe0a2c14490051cc21aec05f905100563afc16681b91dde4d6436f90b48057015c8e080df216a00ac098404f8006021481690b3005e08f403890b10d5e013c83881111d7e0b1c1828c331dde0be417a81a103be022402d41df823a42ac815827a8343383c7058e61023200a474184af032612dc8a9915521561964289822a8223013c838902d0222068412782d912ae097a0d0c11100e2013c01791cd05210446038804f20e240b40178293049e0b6417f404fa16601c4858902d00060214017823d03be3afc027827d050e401484c82cd18660cf4acf889910b20b34357811108fe016c3e780b92a3e1d0c38f91f0809f077c75f902d00e242c4859802f1cc2013c7308003010a08f4105905105a230cc05b81a12156222402d420b8006021415d8c3306220cf4777805b061e046c853820b2155013e0ef8ebf00e242c40018085205a42cc017823d200a0b34acf8c3311320cf417b8859115e06e45278eef2156013c85a8a8d0172016a0efc0712162000c04290b3005e077c09f827d007a44748029051056a30cc42080012ebd077e816828505c6011c7af81de850b42c48169005052a0a1482881ab05aa42d418f8eef025a0d22142ce610006021415a8723062230cc29e803b1dde0cf4a638192848713e43b540b387f241c2038c0b320e200bc0018085205a42cc11e82431d7e0b1c61982f9050a398402b811900520ce403888a485030b64103d35904f502ce01780b30f96000c859823d04fe0a24103900521323afcacf8895115a02141db40b38006021481690b3005e08f4059907105023afc1638c3305ea0c1c85a86e1065e22945638398865f000c04280b320e240b485982811d7e0b1c017823d18660be41428e610052046402b807190be01c2140c0b3005e090e838902d060a3bbc121824f086a0502127c11720e1) (q (ReplayFast.packedGroup 6 0xcec1a0823d011a42d418c90512832585c01b855b005d00de7308eef00aa000401b84f90a3a42a40c980dc811b3bbc027805704e642c413390050d6a0cec1a0823d1cc2000439386ed02821dbc063905100e208240f28315288a08ea038c02d000204bc75f82b32a3a225c43588610129013e83880571cc2000c000804f2162098c04680712a6206e485a8c070c8a07f45418119023e3afc855867701461cdc7b08129141223c49cd8187200a0a9c25790a9221a303c6f68a32811b41c4730804f2162098c02b800100e2023485a80bf215612dc18090512e3e059470082a7200a52a475f40bf8002015c038808d216a41c4730804f2162098c05f810b02323afc0518a090252183c9cd40bfa0e2000404690b504c6000c042830120a2026eb8f8165054e01d4802408da7760ee40cc846480e341c4777813d20e23bbc02b80010e4e1bb418482430ed9013e02b86e700e2013c8b2805704da09dc0d0404fa16a013c77740719c1e382c000807104ee11942148e8a80e31b0c04d812a80af40b4000808d00ae02fc8588071021e42d2038c3250002030ca90807120a1030e19280011dde030c188831b20a248a470082d702a60d1a061ce6104a20c947078e0b00020c6c18890a7245241440c880310852148480140bf80ae023400080c32a4202fcbaf40c3a05a3bbc3318eef00021b0c02b808d205a1c9cadf92410dc2030c0c590ff094215649cc8635067e0b9410c876c83171b8449f40c380021b0c18880c3152504be292812e80af40b4838827b205a02342038e6120e2092402b8003010a000405f90b1031608d4855811f096e0ce4a9a8072846b0c0c121976e83170a9c9ac82ab28ce0b0a05fc0010d861f0c74540738002236c0398ebf005a1cdc802408d811a062c0009521017e41420c5c08d047a39848168057000602140009071031608d4855811f060e42d40bd824f21620a4c25b946706723afc80e88a4849f41c40008e8b0606090e21490a682f741c400082a726b24e64155817b058508d6000818b20e20234816823529860a5c1d6827b00021c9c2a680792ede4a244058849083628a211ad0710002082e13d82078e4e15349c8408da05a3bbc7b8833b011a081c18d8311214e414421482ee841342ac73080012732037c3668ebf2152137c55a42078cc63bba046ceef205a02343314037806e1d62046d02d1ee20cec04682071dde383c7058001041214840188c5484130cec9cc86cf078a0a52103ceef0002198c07bc6c327321b846f5893e811b3dc41a08eef205a39841e3808d2156045410390b1039603da103ceef0002198c8fe8e8a811b00041e380351ee20cec1a08eef047a40b41038663216239840009399011a13e428e8ebf2152043452d42078002198c19d8e8b010e282a0f1c26705ca53720dcc46d153211a20d0d42d2ce1066639386ed0eda10b49dd416585b65c7a0a0c727235504ae6f080190dce46cc36187150c1a083c393859b2a66498464441298a4a1652088c6ed22ee361a029c0530ade159465b406980d225e2082c7270dc2431c92040e399d202145b640ddaa3238b206bc625104615642ec92d881ab33e46818d1f0ac634e2061c6e1248215e449f40978cda0f9a046c52509361b349cc40758d6a00b44894069810a27c202ec72d100a4202029ccbb0ac6334a01bd245006e189431a80e2806f1d5c3959244806b1b2c06b4007957a39e2000c007000642cc0428001006a453c8388037047a09ac1348e6100a612fc75f82c702320ce445288a310be219c0348eef00ba30cc0a080dc80d30354aff405d805241c408c90b3058e5cf4b9a84af0485014e8598035000e00dc13690b10d5e00048a7907104d63984134823d0006021485a805308da11941868eef0256044475f810b02720b1c19c90ab114a12dc4828dc880a700d40038037216a00048a7907104d24264001808519c60174777830b214e0f84845835d13be1a0c5d34037800e000401a914f006e014c6c38067884a04c2029c007006a000401b914f20e242d40298eef2ada0c2c21290a680bb42d4029d14f009f0c3483840378126453c8388003010a383c70590b517da08d4858830b061a09848538eef148e426201ac001000e00d401b804f00a61bb48de84292a05014e0278037006a41c400390b500a65134185830d214e3bbc095966680a700d4003800120e2013c85a830b061a429c777842511fd013e01b823d200a42cc01a907105820004003804f0dda46f422180d500a601747778e6102260232027c0350006021480290b320e20b0461982f9000e42d4185830d214e3bbc01ec12b1f4900de80290b3006a41c41608001000e024c85a8037007a2f7c17c830b061a429c777956d02560e3c236403d806e40148388e0f1c16094c12a90990082398201bd005000602145f6907104aa095c0344035a00a00040038035006e1bb401e833b018e46f201ed0b3000200dc0d58ebf059a001c37682711cc208f40018085186646f419e80d503723bba01bc00704e642c411e8001216642d438e803700ce0cec1a08074806f001c13990b1216642d438e82711cc208f40008003010a338c01b8ebf059a547ca548c3309f212bc19e888c806f42d4001808505aa00f4a0c812d028e3bbc855855b0a76335201ac0070002024c0038001200a42cc00190b50e3a) (ReplayFast.packedGroup 6 0x29c438595ca821b10e451b87890bee00f48e8892b1266488c47185a52d1a17c205fca7102d602fa02ac0552b7604344088055040217ac3d2836082233c247a68fba821b043402a80d107f604442f594f7040234b472f8113246e2f62089c0b90e0206dc4938d430afe3442088c41316e5043e3c48b510c7a08041fd8003066e47441d68167125606a49119329083611ac2088fed1e41043602a82010bd653dcb6c405580aa038a06bc19b20dd015602a83fb0ce200fc59c4033807e2ccc59e8a370c8e4bdc019405581ba015406b41058762579202ad15903ea0152027c085009e2ba207bc08515e503760428b70809f17f402740d7810a2dc406b89b900ab042c1fd808500aa2bca06bc08507f6035c85f8b6081af0fec06880d70c8e021430580c30f120cdc00195c502ce0eb41ea8af281af02143058b571a2e00f43c48337000657140b383ad07aa2baa068c833014603447288b3881a320cc32a8b9711ee2bcc1fd805516e103261d88421225625da063cb73010a33ba061cceb010a2dba05fcbab010a2bd2059c57b19a9028e338809d87f600fa04dd32918e500f6324803c812f125c15140958e7e2ed2049c791244d02364f3808512dd01d671a8f7f04ba3cf2039d5dd155d01c62cc81b480af05ac573402980522bca02ac4390052016a027c7f50f5e57e493d403d8c9a345a01bc08526722972019cb3317c62cc2018c763155100b63249690805348fc458881a800719243c485f7074500060148001005a00bc0a5834a800300b4014802f068a398400190ab006642c425b80291dde00c402a802d00020a9c1729005212229346d08072806700a4016802f068a00043618eef1c1e382c16b905104562a8a001ce6100523bbc018802d005e000c0428001006600dc1a683f714fd00ce730802900023bbc018802d005e00cc85a80370c960d3201bc889005100ce0168029005e39840018085000204141a68a7f05ca00cc2f1402d805200bc7308003010a0004016810b00623bbc01b803d21563c9c08d84df1d7e14aca63403d806e42c401480011cc200b40188eef2a424144085802f000602140978ebf016e02e46198fa505ca005c80290a7149a225c4618e2d21521474a478317216900de7308029005a00c4777810b005e000c0428001051200dc8558f2702363e9475f820503c20ba404e9369222500de73080311dde468481680012a4241441898207216900c60468000805b00b4014802f000602140a58aac805b00a40178e61000602147778031205a09cc858804f216a00b485584b70a7632f487d8cd4805b013c0148031205a09cc8588267200a1ad4730802d1dde08f4000803d20a20b5c4448036809f00a4018902d04ce401413790991dde00040a0804f20a20dd418a837306b642dc8538f3121160e5ca2d404f85ae031a01ec0290002000c0978ebf047a00bc730808500e20accb7d40319dde08f401e90b10cc63bbc014802f1cc2000c0428e0f1c160004188905105ae06ac0188c331d7e02f452d90a90d9a149c6cc403d9dde198c777803d00520a247078e0b00021c9c370831120a20b5c0188a0b01ee3a2c06b876e807b00a400086c31c1e382c18f90b50622414401885211b3100a60149071005e39840018085009e00f401480571fde40b202bc02920e200bc7308003010a09245f6403d805241c40178e610006021401e804fa162098c5f6403d805200043618f711c16383c1154029a0e200bc7308001005200f40858119023e3afc8558fa52a7633dc14f90b4807b00a411e90711cc2000c0428001007a42c404d805720e200f4858823d1cc2000c042804f04d240141558074809f00f402790ab20e242c40178003010a398425b8cbd09be11e467180010396038c0498cd50aca332c295848305862ffc619933d0ea233aa049d0ab2162000c04284b7161a32f202bc001007a013c8559071216200bc00180851cc212dc65e84df0d9a00a48168293060e42d40bd8c3305f60b6c828403d809e00a400086c300ae083c373826d04ee401484c803d0e5a45e496181410aae1aac1a9839a807b41c40178003010a4144bab82fd007a429a02bc0010d86013c855802920e200bc7308003010a383c705902d060e42d4370817b18660bec82882db1afe0a3c2aa85531d160c0c85388450975013e0148001009e496c85a9071005e0c2c111404f805241c4000902d009e0a4c0b28116809f40b40008029041641c2014d071005e3984001808500023bbc089804f216200a485584b719c62ab465e815509be14ac24c8ccb09425842014d0711dde04f47b8804f216241c47308eef047a382c00080b32bfe4c4470080c70a8e3afc15382db0052401414c8309141a429c44b838f012e21ac43093170a420254b9e80090b024fdc0c9404f9dde101c816826d04ee4264802907101660c241ce402f809e0c9402b8e0f1c160004017809120a2024ca9891a103c642d480290910146077c1a340a3825a0cfc75f82b317bd024e0008e0b1c1e015c027802f0122024c82840918e5a0b5c0488d990eaa197402e40939dde222c017805700021c9c049811101a100be027832500ae0004017952120a2028c85a80c91f49028e00093bb02820664968402f809e39840008eef005e023608a810d215604bc75f402f9dde398402b804f04ce401401682732162))))) (q (q (q (ReplayFast.packedGroup 6 0x2144fa8072813718149438f6702ce11e49b5407381f601cc841809a80e748dc0428ac900e6487a04dc0fd246e461c7d4809b075a02143828c7281fb48dc04280fd155e2b240f281e081fb48dc042875d0ece461c072841b18e605542b48c6681f703ec8419237137903ee016814b010a48dc5548ac90eca03ec5538565127a0cc454e40fb810a48dc5548765159205bc32e8a9d01ef201430892cd030e05743b88d9a818f06040f88eda805b48dc337808501ee00c40168cf319e206fc5b488f123c6031c2cc8605081a4b2c63b915d03f61fcc21881670756136a063d237010a00b467980f719e256f4670402d805a48dc27e402d805a00c407b92cf246e021432280eb19ae27f43028c73259a0f8c07e80fb004a1234666840d03f500b607b8031246e0214086802d018e50c466f402d895e042c91b86450ce219843fa81b90f5e2da491288ef11e2106c91192110fee4d740728207267a27643c4802d02da071440981ab09f61ae40b041b9a46e02140f18cdc821b03dc01892370c8a0214086867511e2443409080c71bda337a090c6450ce248dc042810d0cea23ec43a88f311d623c490888ef2446042c33087f503721ebc912935d08361fdc0728207267a276401687890356071c0e287d1121e13ec8a28e2d233e0482103c929233e25aa0dcd237010a04349bc8cdc806303dc91b8085006206e450281e9156506e60429237037200c407b81e9155e4b3c55841e9837e06040f8922f230e438c59182e0806348dc07b808500622acc8c38c76806300c484181e9159100c691b8085013600c4558918718e900c691b80851cfa00c204dd2371592461c3fd4031813600c4557409b8ece461c20d809a83f7191430d41f98ade4aea0f4d237010a17cc84193791561059633781bf0cb227440b2861103020f0c21883fe83c717cc9bc40eb81d611da07bc085246e07a408580f30c221f2c0c0866f03c60f0c3de920f150e10c41d486c5253a03dc13c89712e624e9c88c85b3030d07a691b8085155a052e0a580f283cb4f5c55241e3aa9227f20aac08518d5052e0c081f1245e19bc0aa9549029507860b7933083bf0fec23340f18012005407841d1881243da0e5c5991fd1072607b83a8837b1e0432d90f08377455414d41b98452253a0dac0b7081e07220d5c40f16d223cc47588f1242217ec32286610f12276440987d1038a13ec54641a1861e3dd206bc60501ad01061e2804083330f2c87e419786da065a0c7c18f168504a63cf8128832709c41ab4191878648720c6c52b10fd062e1088f2a830f0634191417b93521a920b2c5e1101d058e00d816282ab06144f1414b9a2606ea0a0c1bd1af104f63dd899e825f17942a8412b9d323a72094c48f1f1d043e210810e823f25ec04289f2823714a41b54119a9ca37d47a7884c822f37d47c494e4822b3a5c7528f3682273a7c1668fd6821f22c4497913b2446185c30a959c821b17ccaa9410982fe51a2080c643220503de2cc860323e903462ba85731969028e3288b69091223c202bc45f1f75009e0138fb6809f0ab482c40039066028c5b880a3009e03dc001805701a20fec080810d22b217ac0848b47006e485453880bf1659042698e8561242a2d045758b5714d21fd42c1849d169d0406027800300ae18241fd810d22b248542f58101021200dc0e88b1e8213040402b8003021a456490a804f01a25bc41e489ad0822042c06f8759152e11bc08441018006015c0869159242a182406881d11641013e051804f00ae080c00186092b7653dc10081d114c5013e051810f1022013c086805700064564623931d040603dc5798b5b079244d458380e91ade040402b8203095e03442088f6501be11bc3b081e8821f000c086921516dd04361008056821302ec76140f7a46e015a064c58b0b81015e051800300ae1f5c0648b2f000602fc02b40c98006015c06883fb03fe4564a4280bf165a2c8458f803716b902fe5cb862303fe52143048669150e483c0c296a325c5015e59c805b00ae013c40880d1082a037c54b80bb066a39ea049c0e9263621bc05d93de80af016c5b88057009e2dbc0498b3907f600a2049c64d0006182433483fb2c824b94b81818111ee106c2a586230ca617bc3d69327127648448e8879116b9015e5b88b3918a6000c0278b6f0c9a015c2b08af308422d6c98d892b1a96489a02bc04f16de314c93b80f716b61084326856726362d744958092806f193401b405581762272027c0d116a5000e05183fb01a201540018a6f1c622d545b9864d16ea038c101893916922d7c01bc47b0bea1e4497b85a48007000c20980032b76013c001805501a20fec2f587a5006e2dc4101810d16dd013e5b8800303f645642f587a5021e2dba01bca73021e29c2019d07d1d9e0ab482d400380aa03441fd8003006638c41fd80d100aa000c01980bf006e07fc8ac4037807a015c01b816b15ed00de0ff9485090a013a019ca6914ba29cc53284210f5e00dc1d88a710cae04242b080c92432111c56488050c3a185430c88b3145e23343c095a90a1220a2001c05501a20fec0898405165e2edc0fc9159022e045433880030b5200ca001c1f922b20ec40018b5c822f07e461585dd245e195c3429159037e20142ea95fb293a1cac4144115967a2d2c5bb8b5716c20ec4ae9411381a229a45398a651372) (q (ReplayFast.packedGroup 6 0x36142f541e98e0e5b9a0f3c7b70fdd079603f8d5082ab297453994d514dd0056079801506760552040d2ad168d005600a8c11039208040f280f3002a301c21281ab0101079600a8b0482bb1034000415583561ff200ac4110392080400a40678f761834b5f401580ce00540aa80f313ae2c9c01f415580ce184400a81ab001a03cc0c2842502ba17340aa406780ce06560f981c880cf07946aa81ab0392019c22c883303ca00540ca803f081a078c5e741e581e60054006815f03ca10940d580811ac107960f28bd7259e2f520f2c425035602046b281e38766108c84d406780ce03ca0afc6050b32057a0f0c2411c9900560e482010356072441980f303e607840c28165285a11640f186110f7a2a1c9078a8907523e04aaf8009002a165c0aa817683c72bcc5b28b6f084648945b641e190662dc20efd00d213e096473241d7813a119a0e8cb71247e2bca0e5c00308cd07260d5841128c603ca0e2c573176905ee2b98b5280eb01d40bd8e2f04c63d220ddc04d037506e6531800d153d04960e281b90b9604920e3c671030d07160dc8e4d047e39520dcce590b963f9a0cac195007d06ae1dd80f2832b10346af4187881a00fa0bdc07504ae095471e416d96b62bcc2e88a6c82c339a436481948103104400686050b3201cc338818507c6199c0af816502c2119c0aa816d0c0a19c431386590b6606bc040821d0b2a35ca0b6c16d0e7105560aa8185296e052c3de879d0c5e0ea44b888a082cb027c4f04161801a10440b081650822119c338867d02db066c206802e82cb458c16894af16b10586208846482bf061433687c523ea289a0aec15502961ef4310862d0c5e1fb41d483f51d6e49220aac3532ca1052e3de81c8827b52dcb1140fd93c204e408640f783fa4aba068c66d030a289c3e2971d23e900360068087018d00362f585f30c8a003433a88f1221a23bc06880731bda2f4c91f8d6281a30f2406385eb001a104c043810b00e603ec068813d1ade440488480ff13c205bc48f80f70f02436435080fc81a3031c0068087021601cc09e8d6f2202442407f89e10792031c2f5800d0b8605bc20985f300e6191433a891f11e21e048f1925f105603f4068865d0e8e2e2a09ec3c9018e17ac0b78413123e3ca41b88f3081fb5ce43f4942b24c103ee1e4842528761ef40c28a870752032ca1940f782de56d448f8d7b2cb9031e2f5816f01ee00343228c3f123e1e04b3b85eb0be647f490780c681ef17ac61f80d780e62f52063c67511de48fc659400d8bd60034063943115a9032e1e48611084a1ef4a1d8185150e2a2419d83a90dce557c38a91010b2d031e06385eb02de56d448f8d7b0f020d941e492b72e723ca4a2e9084818f17ac039800d02de4adc53a401b884a4412006c00d0bd6006c063816f286256d448f83fb08121e0406b8805184a214c0658c87029631fa06bc5eb187e50c465740c78bd605bc1dd81fd084a17ac00690e511e2478c0ef93c8803700342f5816f2b6a247c6bd837b06ca07f41e48f871e8231e4780400d8bd6003400d807302de247c3c78b9c803707f41dd8e330bd617cc0398bd526f24b0c5eb400d80e6003420980c703fa18441e4801b08da49e41a0823300962e1c5bc84092cdd031e00683bd018307f4719409b88120002006c5eb001a01cc5cf401b83fa5662006c3c90c2207f493c971d1a26528c3de91ef00360034011815f018204f411b4073906600b2018d43119d100b6016923703ad00b6039809b0c1e06fc0c092370cde19140428031005a201432f8c1f01ea139c06b80eb018e279c662961909e20fc463440d78cb619149508573017223c4466850b0a1e11e439d85b9105e059c1fd8c48805b20d491b808513ea00b2063c1bf0cde201407a8835010a30d46ea81cb09da13bc34394730ee2237c61982a52022416c15982a91d9e41f40f383b480e701cc91b812080e7035c06385c300e5035e06b815c818f20d491b8085005a031c4f640d780e606fc91b84f91252031c402865d01ae494c0858687117637c206bc4f9125201cc87288f1221a48dc322808501d6035c6f68cd681af191403980eb09f224a4063865d021620d491b808511be31ac0b780f681a305bc0e840c78be620d491b8085005a4de44ff409b837e060491b866f0c8a021401880c701f6166430280fd01a219dc47888cd02aa201432f865b01ea139c27884f302c202e404d850b0f3e1e5c23c85b902ce05cc0ba8c4907f651443558025299a129c8df932501ae01aa0b0c0fb018e03f40aec085246e332a0aac8350062031c07d80fd010a48dc302802d13fe279c0fd89c507f610c4a5b40fd8b3206fc41a9237010a13ac0e586592b7220340168213041e2714b8c9265086238ac1d040fba46e03ec07e80850242332c0a5c16f265904860428cda821b1a74351876d0aad03f60428cbc81f7021491b803101fa0434524923701ca1a1c07d410d8ce23c9a07ed237010a20d401689ff2e32048207dc645010a30cc45d891c818f19c4018810b0b2648dc04281e5106a1dc446f90c8806348dc042803121062ab2018d237010a27d403980310cb620143028599246e021407d94b911ba031c026817302f6061c54e40fb80f207a455640c780e612340188079037e48dc04288dd02ca05cc0638a9c806348dc042883513ea00c2039c835246e) (ReplayFast.packedGroup 6 0xac04a8bdf01a20d1c00a84651fc60fec0cd8c5d16d223c49088f0308563182068c015068e006a051c095102200ac0c283bb002a2c5c051842518c61814338856b24de581c2209629044e1b2431086270cb20ed45458595213a431468c8c452195028e00a802b0776109433880951022028c30280d101da117c206800103360614631867102d903b6302802b012a204433880a3002a03441dd8185084a05f46318465034206b4790819b05321c440768a8b0b2a40241ba909c835b42f483f836907ae0bf482e41a18ce243bc0cd816da9622a2c2ca94ba81a310941dd93d50036119c7d3827107423d8c1eb81a0814718140c283bb0b32005438c87b117be3ff4806909f1c3a077c1208a452061020680690b105923b2a015c09510221664015860503fa03441dd8185035a05cc46c971d002a012c8ca93d501461094631801b2ed204cc0a6813f021a438c04081550f162db20aac719160a404c852825b219d02069f39637296a1e8c368876d0a7e434c2ae8cf88057028c30281850b320204015842d0f8a202c982884f0ebe05b2015c095102219c40408605002a102c01596c1011e05d400080550ad649bc11386c90cb24e6a02ac3bb030a51042298c6308be023c00a829902021c3406f87a31ba900ae00a80a3012a020402a86050f6200aa02ac8110f0205546ea875901be01543c58b54805702541dd8185014602042128c6307c65da40e88811002a102c01590b71baa404c1b4845f0eb20f5c81f402b802a0d1c1dd8185084a318cb3c976907c6005408080df00561234a588025033602847f1820923b907463028015035a44d4025817510223e747a881d106ea3eea0e8d679296a009401380a103890206969808082ab284c5374081812a028c0aa8081036b07444774123877606142128c630c0a166400a81ad27aa36b400d84671f7609c47f694b50b660e840e283db29cd04061dd842508ca18140c2801503da04547b28e7507ba19642f380708147181404a81012e3a028cb60808f28824b4c0b3840f10220054338800108be048c3c08dd50eb2037c08c926f21b61b249cd4123881e40e447889091ac64e744998881279206d453e40a3a5a60254338860502025c7400a83bb01461e04091856b088218843138659044e0ed410e85950d92431484e8d311d91048e04a860502025c7405188110776103c091815f08be40141ba909882bf0eec212818502fa1814b8e8c63002a057c06f865929621f9c0cd829882bf0eec2128465030a166400a81ed022a3d9473a83dd28320f7c32c95aa82470eec0758f9c82030eec0c28811084a318c00a8605012a04040fe93d5003603de09f804b01ee0714a5a8fba82030254408815f077610940c28c63002a1814080878127ce1e8cb0394b50d8a1b440518347003607b406f802b296208dc0cd927f07510406408840f0c0a005409181011baa1d6406f81c503da117c859803b200907b608c8464838b3d447db82cd1d0d040600a80a3020203da0c8c3a51cea0f6c1da81148203103c338878b1e06066c000845f1fc6303a07bcf9d009603ae1ba8f50814703ac30e87f51ac6028c56c40eb881e53ec080409583da275c1158015012a03ac6eb8c6081d710943de840f01d61e046a081672792478c4788dd7047503ae20787bd077a375c11d88f123c640e446b816701ee2b6204ac9d7045610941de87bd030a0ea430185990c8600545eb8b91081603ac3c087ed1a823b74373816703222ec40e288f123c64844b4b809504525c740da8a7a838b10941de87bd030a0ea430187ed0dce24540fc8a7b176a5c741144191830a1ef41de801511b2462c1a381ef170103ae00a8b91081610940c8834f030a180c3de83bd0b32190c21581c51266085c9238b812e3a29ec07592ad177e4c145d841c5802a2e442058643085624cc4989247114e0e0c0b392af03fa19d4b8b8a7b0bf2071461a8bb084770614b8d97170bf2343c46c96192dea2b6211ac1752d9108ae5798015162e2dc42058423139238ea114c9d10bd9088e205939d16e10866206832a84132b842118b0a83e7091c6ed8fe2802b104400a41c98cb22d6200ac015067e06ac37b41979e36065c1b783591e1906e60dc80cb03c506e632e87512c2a078a0cac65b2d05036e319862d28d248d2065c01d001e036cb054015832a0054065801529ee065400a972523fa263c0dc81c903e608641048b98843317ac10c8b65194e06dc91f88791a3e05bc6ef42198bd6003487288ef247e2cba0dcc01529ee06e40ca801501975c9406541b9832a0054b9281b8832b0054a7b819483c748d4a594195832a078a105c60522c65304b0f8b5883c703cc00a92b102ca078c5b6820b001a3552105c425002a105ca5b8805030a06ac11141e3802a03cc0e4842525620594105822904560864222833b0356078c603422b884a005420b94b7100a06140d5800d0447166432d860504460cec417965b05ae0ea41fa862f23e908a6105801501e64ac46ac8015256208a45eb80e7087a0c944b586871a5508a600a92b115b1088e21e801484172d94079820b002a4ac45368af303a2232c21188ef16a64dd487292ad053a1d445ad85eb168e158445a4219802a06aca1f80f2841700549588b7084130034572409fab9a027c6f24207a1320de47fc41fba04a395412c8fc683e3))) (q (ReplayFast.packedGroup 6 0x28cc42e8e1711224c0c5068e1c80fb1d440c286050cb616649438b590376017e986862d105901463028599030a1c3c004865b103a4db402685e51be6386c7078dc71b06035408e805106f23672028c6050b6a4bc402d404d8c0a16640c2870f015a1f1c34f869d261a17bc31d89cb095602ac9604009830a181432d859902ea1234028914d2982013402f80090e1e4db400080d520120de47994009801e05d409492870f2e0044004865b009a078a02fc009009a05d494387970252196c008800f03c6166430281850cb657f4028848d0e1e16340ff858e8013013432d818500be0efc1dd860529821394afe848d1022002454b81ff069a0732004c65b030a017c1df83bb02ea2374028848d25860024029cc330b762f7c58a8b1116322c6c06b8b0e801305d446e865b030a017c1dd804d100a20bc09480510b3218141df807d1f2e5304272914d2bfa1234007903b2732027410d83870712002431b81bf07d6081409b814f1d1e156c0c483fd00a62cca06bc6410ade417a04ec409010a424475f80bd17d5013603e865b030a017c0ba800f009a10c40df8008809b05d4943865b030a017c1dd84152586181441280030f020eb446e94c109ca1234026809d162a2bc459b8b6716d637d4af240d180e600fa060ce291d2a0974765407d8cb60144246866b0cd2163406a8e1a8013196c028848d0016002430285b908e641944b98805030a166407a807d0d5606cc278838d095901f634c870f09ed013606080d100fa19c401783cf100a196c1e99063009a0f4410283e31cee18142cc818501b203d489b81150292053c1a280b5077e05d406b85e90f8e0e7c14a871109ba1fc42db882881af16643c695d1074e00948df84f501ad01363028599030a1ef43cd94b911ba0f0c3f6804d074e4dfc06c91f480fb0304068802f0ce2081496183e31cee03f406c807d03860f741ec8115029204dc1a280b5077e05d49649769031e009206cce77030a179c06c9287033a39d4072d57b1b8d03664128dc72ae6360a03ec02f100a5d543388205258603f41f189731cee18140c280f5283201f406c88250a5a053c1a2853f016a0efc0be80d502ea16d406b84f516f9036640286050cb616640c2928716b205d406c80d70d1e4c3424a40d98cb6166428b40d792e6201489b86aa80fb506432d859909e21c3c27986ab0f3e3adcb8286d720ca14b4026807c81a300bc06840c1805e0304068cc33010a2c5a060c8051cee181489b8f511d0e071415f82b31f0a36647ba40a38f36483a03fc60501ea35f41648dba80d701ac16582c91d0101ae73882cf1e9500be969801b877600bc060801a80ab102410b8f42805f006c017834102b900be00d802b077600540fe804b11b207dc212802f0e323e747d38fb31ea2096c3da402f877607f40c28425179236b40a5401ba5a601fc1dc802f0826109400a801b00aa3fb413390150a72479200dd23700fe0ee401784130036109402a832502ca026c5b680a301a2035c2f5878f123e01ac10340d7884a0ee40c28c6302fa48dc20994b70cb63734876817b036a0a72068ca7308462972051c1d921360db4803409bae4a03ea03fc015068e0152035cd7b279501561dd943f005f006c0158b6e803700340398425002a0eec0c286052ed2318c00d8413100a196c017805f087a0c9402a817d02ca44dc6e686ab21da1ca48bd807f22b608b42f4806b01ca2a544b58c4280bf181411a402f801a006c32d8413084a0eec0c28c632ed21814039802f00aa05f46e6816521da1da4338819b0135015600a8413084a0d1c098402f801a006c32d8015100a104c21283bb2ed20f8c30281850b3201cc23193d52bfa00bc0f2827102ca45ec1d4802507ea179c836402f87761094051846280370eec212802b002a19c462f805f003611942338409005e42640cd8fed27963cc200dc02b002a317c21283bb030a318c006860507f6006c068823d00aa49bc2549607088258a431086270cb216f41da841902ce066cb6f8eb11d8a3b347688ecb17f638a428087cf01b1015622f805502bd034600d845f0056005462f842507760614631800d0c0a1ec408080df2962066c7f18c10803700ac00a8c5f001a18141dd93d500363e747f68f5101a20dd4091405f802a10941dd81850f7a0ea402f9433150d017e00680150056317c02f87bd077618140aa80d70332060cb6040d781ae35940db864515ae24dc686415598be1ec42048c11042e3f741998ad680bf0eec21281850f7a0ea430280151cea017c22f8a871dba55f40c8405f8c0a06141dd8599255e4f540ba8a87241e36b413c805e818f480c36191f8805705b446c81fd077600ac2f58811018e10945e487a50f2207f400a846b0682012c0aa416da46e0054408802b018e05b45718a6103424b0c58d41a1805607c20b6d2d3005617ac40880c721ca23c49088791044505760fe801a81db3a348db8fce805748dc01540a3802a0d1a04ac6592e09001e55e94ef000d00ae04a80150c0a00ac05181fd11b25c7473540a3a5a600ac00a8b17014618140c283bb012a204400a8671084a318c076856b24de581c22082270d921ec432c808f273503b6051867101da023ca20816d08be05720b6c0a301da023c1dd81851022109463180150056025423282990e1a1e8c0d6878b18b903b61dd8425002a) (q (ReplayFast.packedGroup 6 0x5c940578f7d03fa026a057c0af162e0214619800d1841036662f8187162d035e58b8085186647f405240af962e02140528c3323fa2c5c0e38a96814b2c5c05680af18be061c0578b17010a035c3e9808518be02943d2859d1f75035e0568c18815f02b44088a9718ad02b658b8085186602ae01780f2814b0804619409d88721004061407fa25201fc80782b91fad01fe15882cb20b1019609780a500ca03fa03bc7c5030a01da03ec085130a26049b8895c80ef10ccb87405f82920d2a029c07312cd01464fa804d810a25f200bc1850c0a196c2cc8051002e4c34316862f009a014c1df8345082a017c16b908880bf0fd41c3884680a7013400b805100a639dc1a2822f011e1c2414a40538012014400b85990c0a0614986862d07c60134029862f09461f1c34e869b0d1e196c02f83972a6637ec37987092a663884105834b1b8e022c6b6955a80a71f1c34e818502fa0ea41188345082a04f2026c5990c0a061400b930d0c5e18b433686690cde128c02887c70d321a3c0048015077648e40178425082605f41fa83a9054254bc37680771b0201343d983211ad10136317862d0c5601fc6fe401780a6005c026834b00a1017e20a818b108d014e00a8017009a0d1c028401780a21f1c34d8185077e08bc0be83a7002e11643a592ae802f0134028818500fa0efc0be822f00a6005c13e820500be3e947a8836d1f3901f61df8185086205f200bc3bf0c0a4f5400b92cd0409014e0298185009a18142cc870f0cb6422430287510b1e4db2029c0510692013602887c7030a18142cc804d067a0efc117817d0112572473b83a7026e0a541f094690dc2364c710404d830a014430285990e1e1f1c34d865b041601340298015256248dc1dd94f703fa00bc61392af026604fc03e83a70e960ea203ec771237e01dc6c0955b1ad234e40778bca80ef2f7c6ec8d6880a71814028805311ba01f4004865b139601343e3818500ee20bc7b680ad090d01f60a1813f2331014e026865b2b22014402980778ea20d12029c65b172e05cc02680510c0a16640c2870f0f8e1a7c34e868f001212546cf8d990b1a03545ac8e1b103a17bc255813d22f6211c1c38d72809b104c05187190cb6061402887c7001218142cc804d0dda1bac2f7807700a64a1c412809c80ef061430289cb00a702ac02f404d809a0f8c057404d809a4a1c41280090c0a196c4e5869f0d3a014425580ad00fa03342778ff6809b12043e3925d0146000c32d820b030a1a7c34e8599001205cc05785e509561bc4012805f033e01dc40f88250b6a437c8698415009a014c3be80c10576044a03bc173030a1f1c34780090c0a196c5ac8077240d02be24087c70cb6082c0c2869f0d3a014400486050b3217bc3798231004a18bc31580cf032604cc16980ae819f371c70e825d1ae902b60a6814f186102763158dad029e050c7fb40778d3e1a7432d85990bde12ac01284ef26fa45ec4104051830a16643028051013a0eeca3491bf0cb60efc105848111f2068c38140518cb602741df820b00a21b64056882500ee033c3708df31ba60c1c71040cf9c3e37cc6e38dd31c3a1abc1608ac31aea068c6d640778dda1b9c6f980771b8d02b604e9287015706746d6409d830a181432d8599013a46fc376822f0dce082ca949648813b01440c2805f8f8e0ea41e783a680a31f1c00481850c0a16640288e7700be02741d483a701564c34a3485ef174212ac1f0869f0d3a181432d859928ea3f3c0c68b590b7220740b9927081571f1c0c285990c0a02741d383a90e1e19a46e580ab17be2e8414786e10e12022461d85931c32379c1838dce81570f846d8409d8f8e46fc11781ef1b7d017e0c286050b32017c8df838f0712363202fc3bf0786014473b86050cb6017c055809d2ad655740cf84d10b71027632d80511cee0efc02f8d77013902ae73b8dbf0e32557202fc3bf0776014473b805f01563a3465c40ab900a00242cc8605030a1f1c2f784ab0d3e1a7432d90df00f9017e0048051077e16643028185261a51a43e385ef0956017c34f869d0cb62074055818d21be4b042dc40ab801201441df85990c0a061498694690f8e17bc255805f103a39dc32d80ab009a3fc493e40ab9cee1a7c34e86050cb6166405581350b7102ae0cf88f920762f7a02fce770d1e196c2cc928716b205cc0cf920711f22f7c02f852b00ba455a02fc69f0d3a3a3444280ec80a3014432d805f013b18b4417405f8012166430281850f8e17bc25580510d3e1a7402f82f905e6028403ec3e30049017e2cc8605030a1f1c2f784ab237e51a434f869d0cb6082c1df82970112017c03e8173019e201441f407d830a166430287c70bde12ac986869f0d3a002432d89cb07c6033a02fc605030a16648df83bf0f8e0e9c0be805107c20bd2028c6050b32061438780090cb61d44028820b1fa60efc117805f261a51a44e58297089a02242c78f7880bf37cc6ee82fb1ba501463a88009030a181432d859900a20b7c03e8b5900be5ac203ec0510ea21f1c34f869d00120614302865b0b32207403e90df261a17bc4e584ab02e64c7c86a407d85be37cc6ee95330602388203bce210bca4e1470e82572ab5014632d80090ea20bc403e881d009a19a400a82a70c0a16640c2870f0b4201442c8858d0216022c2578dc71b0637cc6ba825500ee) (ReplayFast.packedGroup 6 0x15e02280270cb2005404d82ed00d601cc2d7845f1f3a03ac02b4073ae0a01c43aa872d01c901ae176804507ba008622f80150042026a029c5992406100c36594b50b5e014c2d340698cb243aca5a85be808b009c295801508060114a5a81c8808b009c29586590b32117c00a9203080600d4ac282e71b5a00440228659001e1ab4a7390df01e1014e2f387ea809f07ec3e4824d03c10136228801500e6026a01dc03b0562171201dd005056e3a5200ec01d200a3a54167900e803b007401d90b2803b0b2c1648ecc803701ac1a8400b802a007400d821f00160884348804d064e026a013c015009a000c2098026809b00747b28fb6803b006c7b2800307f6005422e801d109a42840268f3528e6436cb6f90d10d2643343f4835f0f9e423c86c92c3005e00fc5b3404d802a026c1bb835d21a2423c77f83d7009e3b3200ec413002a000c013401b9eca000c00a841300360074013c0ab0651007600a809b201e045c83d82a920b20f5c16e801d1151006e7b28069009a117c2288003002a026c029801f025a5294b0180150136006c1bf802680d311441928015013642ec7bb9007056a0f5c829401baaaa006c3d940539eca005406f801e809b00541a080df1eca007a00ec36720823c62007c04d010e003cb8c89fa801f021c026800f00a60134043899300d227fc007820d0426259ca18890913da23c48f180790f02007403b4079a50e059c9e483fb289d01de02680871326003c3388a03138a1ebc4b3890911e623ac477913b286227b42fd820d041e084ca0a87d1075a0ecc37a97691342106c05a829502f251b40cd831f01ad01a6043804d001e259c00e92cf140500867ba8f5105663a1a007c021010a003c03b89628043003c043801da5862712007c087001e038400182110426259c00e899301a210344ff81bf108d00760708003041a084c10d80e1001e021c03c896700d200844fd821913fe195c952819d001e021c01089fb01c201e44b38069043227fc32b816b129a00741068213007e102404d90890d0e0ba404680b9039d00860439719001f01e403480e1003a003c042895d064a008404f807d1301027e001820d04260ec493195e480fb000c10682130436513c3cd91088043021403e8d1312c5003e0fa915900060834010800f042605dc04f8c0480f3021c5018085131101a6108821301c2000c20d83ee803b02f404386a90422083434b821300d2000c05880b701b203b46028079003a1e9c3f19345015e05140658f60803b000c05b800f003a381c06240d981b203b60ce91592211036600180b70d520834007801d0d2e084c60287a91c0e03148ac40bd817a084c10680e1000602a4b4080d91a2602144b140bd81c2000c05b820d042202c433482130cae03b4054881d01de44242ff8b97017a0ed2077c20d0426065c0d240ed800608341088fbd0136195c05e40e1810e01a206cc08712ce061c4ff40c5a4ee03840a280ca817b0044354869f0d2e2e5c0dc40b784220834b059475013502c61798fcf0135027e35486970f5248543d34087818a03cc1dd976880f31aa434b921522b21e9a023d4dd043e011c06c40638466406c0b480631faa3f3c2928156802707f400a83c5068240dc044801300f239fcb0990da8027004400980f080f30a5cb6f828e80e711640034023802220ac01a86570c1245f200cc4f901761cfc3ac80df1d71004600c809f002253dc086897a80330064008865b08e618142dc81670046021c039809f005e2642011c09f010e00bc01185fb002a026c008807908e61de405880b7017a252c92889cc810f004404f8087015b005404d80a5881200fa04fc97f010a27e2008c0ff13f2005400c80ef00223e0ca844011802a00643518695002219640764011802a004435186950eb6089c00a80ad003f005404d810108be071200cc0ff013e00645008015003e1a8c34a8755139e56c4052409f81ea046404f80fd003e01e435184750d3a1db43d5409f813e044a07ec6a701de1a5400c87a10d4627a43a980fc813f007c00c849f013e18e44fc411989f2044e4fc869500321a8c3a986a701de1e8407ec01513824342011c0ef14a1007e011801f01fa03fc4b4943113dd03fe042897e81fb03bc4c1808513f9008e08f801f803e008c4bd40f5803203bc51640a58d4e03bc34a80190f4228b48684023803e043200cc019010a27e400c80f5003f003451e401981ea029407e80110046007c00c898b0fb2257c4bd80ff021b00bc4b240ff9b0a251c077898312d2121460e875f0aae04e41c040f581fa27740b280a5814a005400f86a30826201407a40a5814a26ec08f40a581fa0044011801f003201cc4c587d901de01cc4c185fb12d2439447988eb0149027e03c86a708ea1a543d5809f224103f64bf8087010a21da07ac2a5084e1a32077c0f5002a007c351869501de1d5ca8480ff01f9040600a8119013503fe07f91fd01e903be07a80ef00f21a8c34e857d0aae47f43b640ff821a03bc09d89e081fb0a9400a809b00221a54113852c81f7003401f40ef81ea48dc07740f580f219acaa480f5010a271a07ac0790cd6552450b40efa3fa0592076c7550a6d02b6351801f054a02b206cc2af05ea026a06bcf591eae0d6c79c40af8a4a4802056c2f7143a026a052c7af2521026e05680d7162e02940428c3301b2)))) (q (q (ReplayFast.packedGroup 6 0x45ec0038759012a1964012955b0b4d001e00885c9010e07f43029279003a005404d8007001611444688116804b004432c848d03fa181493c801511a245ec01280712a66369a012c0150136001cb5b845107a21dc40194021a3fa00840fe8015013647ec83c87bf01ed00860fe842908d5007e605802f17c900760fe80150095006e581802f15f1001e00386f6801f54541a08001002a026c608945717f1001e008834103fa00540258007027e06a4007860502e6309c012917b014201a40f5400f83fa04fc0d480150682012c0bb861f02fe06c43088060800f07f400a809b0682012c00d4001802a001c00083c903fa18440d4823d20f200848f08ef88003001c00f823d001e00741dd80011cc2382c707860b0192595438c878720590076003823d03fa00540258020801f009c00e81470072001c00f81fd002a00d430788d909be3d4c27184550bbe179461884a500220124007917b03d6028439a811b237100d601c8035002a023404d401d807200d4003801f004e07f400a809b003a08f400a809b22861f346188e9b0119007611e80cf018200ec00e82c91c9a37147eb825101223f1a01cc007003e009c11e81fd002a026cb268719007200ec00e90570b0e054c10b95211fad00e611e9665004e0054b26801f01360164150807e806b009c11e8015013600d401c94eb201900e610a82cb20aa433439682a0806b08f400a809b1d960b3c16490cd29ba4032003c01f004e08f40fe8015013604fc04580070792437402a87190101001e013813f003e07f400a809b000e3fb400d4007847a022c01a8719004e07f400a8a43000e480cab18b84800f00440038039004e290c11e808b006a1c640a681fd003e119c041807b027e005432e8fb1277a124c400800f21da005c1198daf00ba0132003c027148607f400f813f002a026ca0c80068073004400f80152cb252043ac8d9f00721cac7ae8e728073009c521814d0b8207f400f84670266022c09f80390d9601041f080a88083007c013814d0b8207f42338133011604fc00a809b1d1e03542ad842907d100e600a809b273236640214035804e05342e08133011604fc00f8015013612c401c803500821d5c9cc8d990e56010e2ad80d51d1d01060088027003e022c041814d007200d4308813f002a010406391f90cba1a7c4a093bd03b618c4315810925250106013801f0116053401c861103fa04fc11e80150fd21fbc9e08b45008252e432c810700a501063f48a870c221fbc9e0945b0bce178401a80830116010431286372832211c04b40418fd2022c30887ef27822d1401a8fb103cd00e600a84b1027e007404d401f83fa009c22d8015047a012c00f8021847a013c0a081df0042096c12e8e5c804348ac7fc401f804e116c00f84130041007e013813f002a07f422d823d0096007a013c0390826005403e823d0086537401c8027001e0f241dd8403296a010429581c9008e004406680d303fa202c8fd804503824a4c0bb93c4808f005404d8057008d0106020807d079200e40138043002a100ca5a809b047a537408a872d0eaa1b340e480570776011e10b807320250106008804300fa0f2400a823d29ba07f41dd80390006009c227804107f6003c1d6809b1016212c42487270bb64a24366809509c217ac10b804700c64032023c0150136085c00683851aa9010e00a809b0086045c0fe807d07760f2401c8043008e0054013823d228653d489390dd0442072434797092cee0582023c027047a005432e8047228611f4aea4047802a234c04d4043802208f4021807b0072009c06680d305d6005403e800f013645ec10b806b07ae4442021c1fd00fa00e4013823d05d600541dd83c900ea0106007823d23fe1c6404589b5115658cc092403980fa0f2411e81fd002a010438c808b0072016482b858702b100e600a803900fa08f402091ff01363a3405083c92cca0a92020c039047a00542488011007201f400783c9002a026c03b80a1008e36f404c808b2526167c0208043042e0234a858fc28087027c7ff804320d5027e04f82bd059641da04fd00b058a3f8204cc1fd00e90236204806280ef00e403e83c9047a07f400a809b1d22015447c89a302a10156045805500c708f4aec8b6c808f004401c807d001e0eec0fe80150142018c03d8083252645ec2cf806b07da0d54023955d02c5011e045818d034e067c1e483bb047a005404d80471b1e188434785b90f4e17ac10b8dff1b860df46ca4063847a005447c89a302ae14946cf8238807308f403e8015013600e41dd81fd00c5011e008800f077608f400a807b0082363c2cf88851b3d00e600a809b047a01f402383c928ea02c402c8ea30256092c01c4059a366415c38c84a30a561494ac44039847a01f400a8047013604ac88f80b128ea0f241dd8ea311f20914a85808b033e571c7e48409031a3c2c03b8edf1fbe0d8c01c86cb00b202642388fd923261dec0ad87a70b4205c2031cddb00c501f611e8015160205740f94079802a026c20780fa80ef3f947ee40738bd61e44596406b8022067c0534069816200540e9809a80af0fec07d40458bc2179c28c4021802a100c22f80212d72011493782ed022217aa022c01508060084b5c800307f60da479090d9005e4b4c01f8b648043005420180270cb2011402b962d00d21d54937872d0041) (q (ReplayFast.packedGroup 5 0x274973802880230214028888716da1c6c00c400d80560044042802316de2d7400a8051006e00642108033001a2db2019c085003200543c78104803f007c04d401b8036026a005c00b0135008e00a87f5010a1954305867f11ee43d4a7c856115e62d1c24e8b5a803b000459c801d030e030a00ec0011672004405286870135004601780010056008c06180111672332c32b80330006201401a8ce9268a20b441787810e7600744dc8ba6806b05bc6f688e518e2220c9738ba7036e377a008c033002a01440428b53006a004438d80e2806f021443e4035810a0062011c001006600ac00a8669102200f401a8023010a2bcc5a9818103ea23dc972862308360274ae58791006e038c90280f3168e1eb41e18a21150d00d6000802b005e008c0798085002a4ce407181850c162d4c019810b0cd21ef490783c3150e1e0437a86c5006a06bc0b3946f00722d1c2b8847b0972385492c4039830a182c1e181af241e3244240976d06963f8a01ac6f50cd201b425e8b4709ae131c3ff867e804700040c38b38803b02e42b084e926665b3c66a400da68a15843048657010a000c87a857b168e2d6c074931b10de049c58283cb03d2008c0068803215d00469a285610c12195c0428003006a2d1c23d80f307860614543920f0dea1b143c08793097a00440ee806f105e2384582873b119e07a4286801d0176026a01ad3450ac2195c2108085000615fc5ad8093013603cc1e18a87241e019c3628793003900ce0908b5c805f00bc000805b005602fc079402f8002016c01581ff005600040718485005e02142e78af2805f038c24284ff174d00664dc8af2802b03746764001805602b491b800116e253dc5798b6f14da005404d8003081600645a986550fea182c100912325f653c45b68b4716b61ebc0748542805711fc00a809b01e64b0c0528b64804f00142254025810a439495092ad16ba2d4cb8a8b468043195c41840118022036a00fc0110329007600881e2803700441f2401380223192007c01122f5003600891e8801700443a6400780221aaa000c00101120d044d5815d002500060d581fd0002005404d84091f4a104c00340018002001ca7b801a800f00040058939000e003c584400783fa001c01081d70002002c49c801f005603ca005c007004207f400581cb001a000403c8c0a80170004584800b001f2c0c0158af880170044010800116162c244b085eb000e07f400a809b040654548cd8afb0eb226b457e8ae1084642e2003c001084a001c57c9515002a1d6400186f70b82051c0074007884a000457c8007001a301a003c011002a07f400080210b32181493c80870b92) (ReplayFast.packedGroup 4 0x1e002800f0f022ce42188ba7036e106c00a80510012003432d8973002e1e6c2da800719d21ebc009801119961d1427681d5016614ba009c0051672014423f89df07f6102400f4011800a2ce40db80150ce200bc07395e30efd0036002800c8013001400787810012003666d891f00390026007818500a21664302865b11ba25cc00480170b724abc0d78ce9001a2fb4b6982252362558c78b8f0f048a3c92007c185167201440b3816f19b61664302865b11ba25cc00480170f3e16e495781af001a2fb411291b12ac6017c40a400d8112023c9d4954f2642003c0094005802a107c002802f010a00540068b6d010a1fe45b783b10bf61ebc4918e3923be1f542238b5d100a06f2006c00d002a001402d802f00220214079801915e6043c081844a8033001402d8085002a10c493292cd020603e409b8b5b0ee21d94839400d81e60014017805b010a003400a4011810a0ebc0798b05001b18449078e410f02059c21b891f16de028c5ae4005810a0054085800d00220ec41d780f316da2c149078c910f022d1c2fc92ad11f622e400c843716de028c5ae863f1af600144d240198876206a008c00d002a042c042841f00322db400880268033042c0428e39004d004604288b1116e488c92380251dae2dba006c085002a00ac006801101e6))) (q (ReplayFast.packedGroup 3 0x195c4b98017014a006a004c015000a33a43d780030f02001c59c8671005a17ec5d3971b286223c44798cdb23c623ac32d8973002e1f5400d96d308123d1405a4003900a001459c801512a2000c0168ba7241e108c0044007900a001420d8431174e001c4a88003241e00263388005167233a4a188cdb0c0a4a1c00b913702ce004a001c00516720144015801d0006008400b80a50015001e0028431174e106c0c28805002a1e040048007075a0efc1e18391071e2fb4674800f005600bc00e865702d64494073832d002e082c8c680651dbe46c477082451dd1003e3d785fb136100260028b390f3e1e6466d80310039) (q (ReplayFast.packedGroup 1 0x1459c800319d6103401f80051672000c6758015005a375c5d3400381e6001459c80030f02001c3cd8cdb02de0032003c007000a2ce4004802b003a) (ReplayFast.packedGroup 0 0xf32586000c05580008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38937 : (runProg 6 (evenMask 217) (s38937,get4 s38937 0) p38937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h56 h64 h76 h78 h87 h90 h93 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3137 109),Z7457,(R u1 Z3 1)⟩,⟨(R u76 Z822 76),Z4584,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u26 Z1532 26),Z5403,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u107 Z2270 107),Z6588,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u76 Z176 76),Z3456,Z7688,(R u76 Z176 76)⟩,⟨Z1029,Z4794,Z1029,Z1029⟩,⟨Z1756,(R Z5679 u27 27),Z1756,Z1756⟩,⟨Z2483,(R Z6928 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z348,Z3793,Z348,Z348⟩,⟨(R u23 Z1152 23),(R Z5082 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1955,Z5806,Z1955,Z1955⟩,⟨(R Z2653 u56 56),(R Z7178 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4178 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u26 Z1330 26),(R (R Z5204 u56 56) u120 120),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2082,Z6092,Z2082,Z2082⟩,⟨Z2946,(R Z7339 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3193,Z7522,(R u65 Z31 65)⟩,⟨(R Z931 u90 90),Z4672,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1582,(R Z5449 u27 27),Z1582,Z1582⟩,⟨(R u109 Z2313 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3536,(R (R Z7765 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4845 u27 27) u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u107 Z1815 107),(R (R (R Z5698 u27 27) u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),Z6973,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3861,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1168 23),(R (R Z5130 u27 27) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1983,Z5829,Z1983,Z1983⟩,⟨(R u49 Z2687 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u76 Z606 76),Z4274,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1407,Z5269,Z1407,Z1407⟩,⟨Z2155,(R Z6240 u16 16),Z2155,Z2155⟩,⟨Z2993,(R Z7366 u16 16),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3250,(R (R Z7577 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z991,Z4702,Z991,Z991⟩,⟨Z1636,Z5483,Z1636,Z1636⟩,⟨(R u45 Z2331 45),(R Z6777 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z269,Z3635,(R (R Z7829 u64 64) u128 128),Z269⟩,⟨Z1108,Z4882,Z1108,Z1108⟩,⟨Z1867,Z5759,Z1867,Z1867⟩,⟨(R u49 Z2532 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z392,Z3886,Z392,Z392⟩,⟨Z1244,(R Z5157 u78 78),Z1244,Z1244⟩,⟨Z2020,(R (R Z5849 u56 56) u120 120),Z2020,Z2020⟩,⟨(R Z2757 u56 56),(R Z7297 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4356 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1448,Z5295,Z1448,Z1448⟩,⟨(R u43 Z2210 43),Z6340,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3041 107),Z7401,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3357,(R (R Z7642 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1007,(R Z4753 u78 78),Z1007,Z1007⟩,⟨Z1668,(R (R Z5505 u56 56) u120 120),Z1668,Z1668⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6855 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3712,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1132,(R Z5057 u78 78),Z1132,Z1132⟩,⟨Z1887,Z5778,Z1887,Z1887⟩,⟨(R u113 Z2602 113),Z7083,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4126 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1312 26),(R Z5181 u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2049,(R (R Z5869 u56 56) u120 120),Z2049,Z2049⟩,⟨Z2801,(R Z7318 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z755,(R Z4508 u27 27),Z755,Z755⟩,⟨(R u93 Z1503 93),(R Z5358 u27 27),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2233 107),Z6456,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3093,Z7429,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3145 109),(R (R Z7478 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4628,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1536 26),Z5409,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u107 Z2274 107),(R (R Z6597 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R u76 Z184 76),Z3464,Z7703,(R u76 Z184 76)⟩,⟨Z1033,Z4803,Z1033,Z1033⟩,⟨Z1772,(R Z5685 u27 27),Z1772,Z1772⟩,⟨(R u49 Z2490 49),Z6933,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3800,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1156 23),(R Z5086 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1964,Z5810,Z1964,Z1964⟩,⟨Z2664,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u107 Z554 107),(R Z4186 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1388,Z5212,Z1388,Z1388⟩,⟨Z2090,Z6120,Z2090,Z2090⟩,⟨Z2958,(R Z7344 u16 16),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3205 u128 128),Z7536,(R u1 Z36 1)⟩,⟨Z936,(R (R Z4677 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1602 93),(R Z5453 u27 27),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2317 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3569,(R (R Z7781 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1096,Z4861,Z1096,Z1096⟩,⟨(R u107 Z1828 107),(R (R (R Z5702 u27 27) u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z380,Z3868,Z380,Z380⟩,⟨(R u23 Z1204 23),(R (R (R (R Z5134 u27 27) u56 56) u78 78) u120 120),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1987,(R (R Z5833 u56 56) u120 120),Z1987,Z1987⟩,⟨(R u113 Z2712 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u76 Z612 76),Z4288,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1411,Z5274,Z1411,Z1411⟩,⟨Z2178,(R Z6285 u16 16),Z2178,Z2178⟩,⟨(R Z2997 u90 90),(R Z7379 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3260 u128 128),Z7597,(R u65 Z68 65)⟩,⟨Z995,Z4708,Z995,Z995⟩,⟨(R (R Z1649 u16 16) u64 64),Z5487,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2335 45),Z6784,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z273,Z3656,(R (R Z7841 u64 64) u128 128),Z273⟩,⟨Z1112,(R (R Z4890 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1875,Z5763,Z1875,Z1875⟩,⟨(R u113 Z2552 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z396,Z3984,Z396,Z396⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5162 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2026,Z5856,Z2026,Z2026⟩,⟨Z2770,(R Z7302 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R Z692 u16 16),(R Z4477 u27 27),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u76 Z1458 76),Z5301,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u43 Z2217 43),Z6352,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3047,Z7411,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,Z7652,(R u65 Z130 65)⟩,⟨Z1017,(R Z4760 u78 78),Z1017,Z1017⟩,⟨(R Z1675 u128 128),(R Z5664 u27 27),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6883 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z309,Z3735,Z309,Z309⟩,⟨Z1137,(R Z5064 u78 78),Z1137,Z1137⟩,⟨(R u45 Z1892 45),(R (R Z5783 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2612 113),Z7113,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4152 u78 78),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1316 26),(R Z5185 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2054,Z5960,Z2054,Z2054⟩,⟨Z2830,(R Z7322 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z773,Z4560,Z773,Z773⟩,⟨(R u93 Z1507 93),Z5373,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u107 Z2238 107),Z6476,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3100 u128 128),Z7434,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3158,(R (R Z7487 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4646,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1547 93),(R (R Z5413 u56 56) u120 120),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z6626 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩⟩,⟨⟨Z190,Z3489,(R (R Z7732 u64 64) u128 128),Z190⟩,⟨Z1037,Z4807,Z1037,Z1037⟩,⟨Z1778,(R (R (R Z5689 u27 27) u56 56) u120 120),Z1778,Z1778⟩,⟨(R u113 Z2507 113),Z6941,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z357,Z3816,Z357,Z357⟩,⟨(R u23 Z1160 23),(R Z5094 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1969,Z5814,Z1969,Z1969⟩,⟨(R Z2675 u120 120),Z7193,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4208 u27 27),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1393,(R (R Z5218 u56 56) u120 120),Z1393,Z1393⟩,⟨(R Z2099 u120 120),Z6160,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u26 Z2965 26),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3209,(R (R Z7560 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z982,Z4687,Z982,Z982⟩,⟨(R u93 Z1610 93),Z5468,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 Z2322 109),(R Z6765 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3614,(R (R Z7790 u64 64) u128 128),Z247⟩,⟨Z1100,Z4866,Z1100,Z1100⟩,⟨Z1849,(R Z5706 u27 27),Z1849,Z1849⟩,⟨(R u49 Z2524 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z384,Z3876,Z384,Z384⟩,⟨Z1212,(R Z5148 u78 78),Z1212,Z1212⟩,⟨Z1991,Z5837,Z1991,Z1991⟩,⟨(R u113 Z2719 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4299 u56 56) u120 120),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u26 Z1426 26),(R (R Z5281 u56 56) u120 120),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2198,Z6300,Z2198,Z2198⟩,⟨(R u43 Z3007 43),(R Z7390 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z87,Z3317,(R (R Z7604 u64 64) u128 128),Z87⟩,⟨Z999,(R (R Z4712 u56 56) u120 120),Z999,Z999⟩,⟨Z1653,(R (R Z5495 u56 56) u120 120),Z1653,Z1653⟩,⟨(R u45 Z2339 45),Z6797,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z285,Z3677,(R (R Z7851 u64 64) u128 128),Z285⟩,⟨Z1122,Z4896,Z1122,Z1122⟩,⟨Z1879,Z5767,Z1879,Z1879⟩,⟨(R u113 Z2556 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z400,Z4020,Z400,Z400⟩,⟨(R u93 Z1292 93),(R Z5166 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,Z5861,Z2035,Z2035⟩,⟨Z2780,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z696,(R Z4492 u27 27),Z696,Z696⟩,⟨(R u93 Z1494 93),Z5306,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u43 Z2223 43),Z6384,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3073 u64 64),Z7417,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3393,(R (R Z7659 u64 64) u128 128),(R Z162 u12 12)⟩,⟨Z1021,(R Z4766 u78 78),Z1021,Z1021⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5668 u27 27) u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,(R Z6917 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z328,Z3759,Z328,Z328⟩,⟨Z1142,(R Z5068 u78 78),Z1142,Z1142⟩,⟨(R u109 Z1930 109),Z5787,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4160 u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u26 Z1320 26),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2062,Z5992,Z2062,Z2062⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7328 u16 16),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u76 Z808 76),Z4570,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u93 Z1514 93),Z5381,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨Z2242,(R (R Z6490 u64 64) u128 128),Z2242,Z2242⟩,⟨(R Z3104 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3182 u64 64),Z7502,(R u65 Z27 65)⟩,⟨Z906,Z4654,Z906,Z906⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5444 u27 27),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 Z2309 45),Z6664,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3496,(R (R Z7740 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1041,Z4811,Z1041,Z1041⟩,⟨Z1782,(R Z5693 u27 27),Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z6962,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z365,Z3854,Z365,Z365⟩,⟨(R u23 Z1164 23),(R Z5099 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1979,Z5825,Z1979,Z1979⟩,⟨(R Z2679 u120 120),(R (R Z7237 u64 64) u128 128),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u76 Z599 76),Z4236,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1400,(R Z5253 u27 27),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6200,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2983,(R Z7358 u16 16),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3234 u64 64),Z7569,(R u1 Z44 1)⟩,⟨Z986,(R (R Z4694 u56 56) u120 120),Z986,Z986⟩,⟨Z1625,Z5473,Z1625,Z1625⟩,⟨(R u109 Z2327 109),(R Z6771 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z262,Z3619,Z7799,Z262⟩,⟨Z1104,Z4878,Z1104,Z1104⟩,⟨Z1858,Z5755,Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z7005,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z388,Z3881,Z388,Z388⟩,⟨(R Z1227 u56 56),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1995,(R (R Z5843 u56 56) u120 120),Z1995,Z1995⟩,⟨Z2731,(R Z7293 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u45 Z625 45),Z4332,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1444,Z5290,Z1444,Z1444⟩,⟨Z2203,Z6316,Z2203,Z2203⟩,⟨(R u107 Z3031 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3328,(R (R Z7629 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1003,Z4724,Z1003,Z1003⟩,⟨Z1659,Z5500,Z1659,Z1659⟩,⟨(R u109 Z2360 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3688,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1127,(R (R Z4900 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1883,Z5774,Z1883,Z1883⟩,⟨Z2575,(R Z7056 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z405,Z4044,Z405,Z405⟩,⟨(R u26 Z1308 26),(R Z5171 u78 78),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2044,(R (R Z5865 u56 56) u120 120),Z2044,Z2044⟩,⟨(R Z2784 u120 120),(R Z7310 u16 16),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4498 u27 27) u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1498 93),Z5310,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2228 107),Z6416,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3078 u64 64),Z7423,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3451,Z7683,(R Z167 u12 12)⟩,⟨Z1025,Z4779,Z1025,Z1025⟩,⟨Z1731,(R Z5672 u27 27),Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6923 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z335,Z3763,Z335,Z335⟩,⟨Z1147,(R (R Z5076 u27 27) u78 78),Z1147,Z1147⟩,⟨Z1943,(R (R Z5798 u56 56) u120 120),Z1943,Z1943⟩,⟨(R Z2649 u56 56),(R Z7174 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z512,(R Z4170 u78 78),Z512,Z512⟩,⟨(R u26 Z1324 26),(R Z5196 u27 27),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2076,Z6056,Z2076,Z2076⟩,⟨(R u113 Z2924 113),(R Z7333 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z812,(R (R Z4576 u56 56) u120 120),Z812,Z812⟩,⟨(R u93 Z1518 93),(R (R Z5393 u56 56) u120 120),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u43 Z2247 43),Z6552,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3113 45),(R (R Z7452 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3139 109),Z7459,(R u1 Z4 1)⟩,⟨Z823,Z4586,Z823,Z823⟩,⟨Z1533,(R (R Z5404 u56 56) u120 120),Z1533,Z1533⟩,⟨(R u107 Z2271 107),Z6592,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u76 Z178 76),Z3458,Z7695,(R u76 Z178 76)⟩,⟨Z1030,(R (R Z4795 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1768,(R Z5682 u27 27),Z1768,Z1768⟩,⟨(R Z2484 u128 128),(R Z6929 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R Z349 u87 87),Z3794,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1153 23),(R Z5083 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1956,(R (R Z5807 u56 56) u120 120),Z1956,Z1956⟩,⟨(R Z2654 u56 56),(R Z7179 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4180 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u26 Z1332 26),Z5205,(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨Z2084,(R (R Z6100 u64 64) u128 128),Z2084,Z2084⟩,⟨Z2947,(R Z7341 u16 16),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3201,Z7526,(R u65 Z32 65)⟩,⟨Z932,Z4673,Z932,Z932⟩,⟨(R u23 Z1592 23),(R (R (R Z5450 u27 27) u56 56) u120 120),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2314 109),(R (R Z6709 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3546,(R (R Z7767 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),(R Z4846 u27 27),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u107 Z1818 107),(R Z5699 u27 27),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),Z6977,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3863,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1169 23),(R (R Z5131 u27 27) u78 78),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1984,Z5830,Z1984,Z1984⟩,⟨(R u49 Z2688 49),Z7248,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z608 76),Z4276,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1408,Z5271,Z1408,Z1408⟩,⟨Z2175,(R Z6256 u16 16),Z2175,Z2175⟩,⟨(R Z2994 u90 90),(R Z7368 u16 16),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3252,Z7584,(R u65 Z65 65)⟩,⟨Z992,Z4703,Z992,Z992⟩,⟨(R Z1646 u16 16),(R (R Z5484 u56 56) u120 120),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 Z2332 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z270,Z3639,(R (R Z7832 u64 64) u128 128),Z270⟩,⟨Z1109,Z4884,Z1109,Z1109⟩,⟨Z1869,Z5760,Z1869,Z1869⟩,⟨(R u113 Z2549 113),Z7018,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z393,(R Z3926 u27 27),Z393,Z393⟩,⟨(R Z1248 u87 87),(R Z5159 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2021,Z5850,Z2021,Z2021⟩,⟨(R Z2760 u56 56),(R Z7298 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4366,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u76 Z1449 76),Z5298,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u43 Z2212 43),Z6344,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3042 107),Z7402,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,Z7643,(R u65 Z126 65)⟩,⟨Z1008,(R (R Z4756 u27 27) u78 78),Z1008,Z1008⟩,⟨Z1672,Z5506,Z1672,Z1672⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6862 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3713,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1133,(R Z5058 u78 78),Z1133,Z1133⟩,⟨Z1888,(R (R Z5779 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u113 Z2603 113),Z7086,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4142 u27 27) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1313 26),(R Z5182 u78 78),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2050,(R (R Z5870 u56 56) u120 120),Z2050,Z2050⟩,⟨Z2804,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z758,(R Z4510 u27 27),Z758,Z758⟩,⟨(R u93 Z1504 93),(R (R (R Z5359 u27 27) u56 56) u120 120),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u107 Z2234 107),Z6460,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3094,Z7430,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3147 93) 109),Z7479,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4632,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1537 26),Z5410,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z6598 u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩⟩,⟨⟨(R u76 Z185 76),Z3465,(R (R Z7704 u64 64) u128 128),(R u76 Z185 76)⟩,⟨Z1034,Z4804,Z1034,Z1034⟩,⟨Z1774,(R Z5686 u27 27),Z1774,Z1774⟩,⟨(R u49 Z2495 49),Z6934,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z353,Z3810,Z353,Z353⟩,⟨(R u23 Z1157 23),(R Z5087 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1965,(R (R Z5811 u56 56) u120 120),Z1965,Z1965⟩,⟨Z2669,Z7190,Z2669,Z2669⟩⟩,⟨⟨(R u107 Z556 107),(R Z4188 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1389,Z5214,Z1389,Z1389⟩,⟨Z2093,Z6124,Z2093,Z2093⟩,⟨(R u26 Z2959 26),(R Z7345 u16 16),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3206 u128 128),Z7537,(R u1 Z37 1)⟩,⟨(R Z960 u27 27),(R (R Z4679 u56 56) u120 120),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1604,Z5464,Z1604,Z1604⟩,⟨(R u109 Z2319 109),(R Z6732 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3570,(R (R Z7786 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1097,Z4863,Z1097,Z1097⟩,⟨(R u107 Z1830 107),(R (R (R Z5703 u27 27) u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),Z6992,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z381,Z3873,Z381,Z381⟩,⟨(R u23 Z1206 23),(R (R Z5135 u27 27) u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1988,(R (R Z5834 u56 56) u120 120),Z1988,Z1988⟩,⟨(R u113 Z2713 113),Z7257,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z613 76),Z4294,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1412,Z5275,Z1412,Z1412⟩,⟨Z2180,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2180,Z2180⟩,⟨(R Z2998 u90 90),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3261 u128 128),Z7599,(R u65 Z69 65)⟩,⟨Z996,(R (R Z4709 u56 56) u120 120),Z996,Z996⟩,⟨(R (R Z1650 u16 16) u64 64),Z5489,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2336 45),Z6788,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z276,Z3671,(R (R Z7842 u64 64) u128 128),Z276⟩,⟨Z1113,Z4891,Z1113,Z1113⟩,⟨Z1876,(R (R Z5764 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2553 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z397,(R Z4004 u27 27),Z397,Z397⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5163 u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2029,(R (R Z5857 u56 56) u120 120),Z2029,Z2029⟩,⟨Z2777,(R Z7303 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R Z693 u16 16),(R Z4479 u27 27),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u76 Z1459 76),(R (R Z5303 u56 56) u120 120),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u43 Z2218 43),Z6356,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3052,Z7412,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z139,Z3378,Z7655,Z139⟩,⟨Z1018,(R Z4761 u78 78),Z1018,Z1018⟩,⟨(R Z1676 u128 128),(R Z5665 u27 27),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u23 Z310 23),Z3741,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1138,(R Z5065 u78 78),Z1138,Z1138⟩,⟨(R u109 Z1918 109),(R (R Z5784 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),Z7115,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4156 u78 78),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1317 26),(R Z5186 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2056,Z5972,Z2056,Z2056⟩,⟨(R Z2834 u120 120),(R Z7323 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z774,Z4564,Z774,Z774⟩,⟨(R u93 Z1509 93),Z5374,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u107 Z2239 107),Z6480,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3101 u128 128),Z7435,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3179 u64 64),(R (R Z7488 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4647,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1549 93),(R (R Z5414 u56 56) u120 120),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2299 45),(R (R Z6628 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z194,Z3491,Z7736,Z194⟩,⟨Z1038,Z4808,Z1038,Z1038⟩,⟨Z1779,(R Z5690 u27 27),Z1779,Z1779⟩,⟨(R u113 Z2508 113),Z6942,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z359,Z3817,Z359,Z359⟩,⟨(R u23 Z1161 23),(R Z5095 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1970,Z5816,Z1970,Z1970⟩,⟨(R Z2676 u120 120),Z7200,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u76 Z594 76),Z4214,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1394,Z5219,Z1394,Z1394⟩,⟨(R Z2100 u120 120),(R (R Z6168 u64 64) u128 128),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2973,(R Z7353 u16 16),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3210 u128 128),(R (R Z7566 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R Z983 u87 87),Z4688,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u93 Z1611 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 Z2323 109),(R Z6766 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z249,Z3615,(R (R Z7793 u64 64) u128 128),Z249⟩,⟨Z1101,Z4867,Z1101,Z1101⟩,⟨Z1850,(R Z5707 u27 27),Z1850,Z1850⟩,⟨(R u49 Z2525 49),Z7001,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z385,Z3878,Z385,Z385⟩,⟨Z1213,(R Z5149 u78 78),Z1213,Z1213⟩,⟨Z1992,Z5838,Z1992,Z1992⟩,⟨(R u113 Z2720 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4300 u56 56) u120 120),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u26 Z1428 26),Z5287,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2200,Z6304,Z2200,Z2200⟩,⟨(R u43 Z3011 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨Z88,Z3321,(R (R Z7611 u64 64) u128 128),Z88⟩,⟨Z1000,(R (R Z4716 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1654,Z5496,Z1654,Z1654⟩,⟨(R u109 Z2356 109),Z6801,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z286,Z3680,(R (R Z7852 u64 64) u128 128),Z286⟩,⟨Z1123,Z4897,Z1123,Z1123⟩,⟨Z1880,Z5769,Z1880,Z1880⟩,⟨(R u113 Z2557 113),(R Z7053 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z401,Z4030,Z401,Z401⟩,⟨(R u93 Z1293 93),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2038,Z5862,Z2038,Z2038⟩,⟨(R Z2781 u120 120),(R Z7307 u16 16),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4494 u27 27),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5307 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u43 Z2224 43),(R (R Z6400 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3074 u64 64),Z7418,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3395,Z7664,Z164⟩,⟨Z1022,(R Z4767 u78 78),Z1022,Z1022⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5669 u27 27),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),(R Z6918 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z330,Z3760,Z330,Z330⟩,⟨Z1143,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1143,Z1143⟩,⟨(R u109 Z1931 109),Z5788,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,(R (R Z7162 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u76 Z489 76),(R Z4164 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u26 Z1321 26),(R Z5190 u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2064,Z6012,Z2064,Z2064⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7330 u16 16),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u76 Z809 76),Z4572,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u93 Z1515 93),Z5382,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u43 Z2243 43),(R (R Z6492 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,Z7444,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3184 u64 64),Z7503,(R u65 Z28 65)⟩,⟨Z921,Z4656,Z921,Z921⟩,⟨Z1572,(R Z5445 u27 27),Z1572,Z1572⟩,⟨(R u45 Z2310 45),(R (R Z6672 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u1 Z211 1),Z3498,(R (R Z7747 u64 64) u128 128),(R u1 Z211 1)⟩,⟨Z1042,Z4812,Z1042,Z1042⟩,⟨Z1784,(R (R (R Z5694 u27 27) u56 56) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2512 113),Z6965,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z366,Z3858,Z366,Z366⟩,⟨(R u23 Z1165 23),(R Z5101 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1980,Z5826,Z1980,Z1980⟩,⟨(R Z2680 u120 120),Z7238,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4238 u56 56) u120 120),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1401,(R (R (R Z5254 u27 27) u56 56) u120 120),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6222,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2984,(R Z7360 u16 16),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3235 u64 64),Z7573,(R u1 Z45 1)⟩,⟨(R Z988 u87 87),(R (R Z4695 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1626,Z5474,Z1626,Z1626⟩,⟨(R u109 Z2328 109),(R Z6773 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z263,Z3620,(R (R Z7814 u64 64) u128 128),Z263⟩,⟨Z1105,(R (R Z4879 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1861,Z5756,Z1861,Z1861⟩,⟨(R u49 Z2529 49),Z7006,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z389,Z3882,Z389,Z389⟩,⟨Z1238,(R Z5154 u78 78),Z1238,Z1238⟩,⟨Z2006,Z5845,Z2006,Z2006⟩,⟨Z2734,(R Z7294 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u109 Z657 109),Z4344,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u76 Z1445 76),Z5291,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2204,Z6320,Z2204,Z2204⟩,⟨(R u107 Z3033 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R (R Z7631 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1004,Z4732,Z1004,Z1004⟩,⟨Z1662,Z5502,Z1662,Z1662⟩,⟨(R u109 Z2361 109),Z6839,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3691,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1128,Z4901,Z1128,Z1128⟩,⟨Z1884,(R (R Z5775 u56 56) u120 120),Z1884,Z1884⟩,⟨(R u49 Z2576 49),(R Z7065 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,⟨(R u26 Z1309 26),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2046,Z5866,Z2046,Z2046⟩,⟨Z2785,(R Z7312 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4499 u27 27) u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1499 93),Z5311,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2229 107),Z6440,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3080,Z7424,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3452,(R (R Z7684 u64 64) u128 128),(R u76 Z172 76)⟩,⟨Z1026,(R (R Z4780 u56 56) u120 120),Z1026,Z1026⟩,⟨Z1742,(R Z5675 u27 27),Z1742,Z1742⟩,⟨Z2476,(R Z6924 u16 16),Z2476,Z2476⟩⟩,⟨⟨Z341,Z3764,Z341,Z341⟩,⟨(R u23 Z1149 23),(R Z5079 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1949,Z5802,Z1949,Z1949⟩,⟨(R Z2650 u56 56),(R Z7175 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4172 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1325 26),Z5200,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2077,Z6068,Z2077,Z2077⟩,⟨(R u113 Z2928 113),(R Z7334 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z813,Z4578,Z813,Z813⟩,⟨Z1519,Z5394,Z1519,Z1519⟩,⟨(R u43 Z2248 43),(R (R Z6568 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3117 45),Z7453,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 (R u93 Z3141 93) 109),(R (R Z7460 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z827 u78 78),Z4588,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1534,Z5405,Z1534,Z1534⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6594,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩⟩,⟨⟨(R u76 Z181 76),Z3460,(R (R Z7696 u64 64) u128 128),(R u76 Z181 76)⟩,⟨Z1031,Z4798,Z1031,Z1031⟩,⟨Z1770,(R (R (R Z5683 u27 27) u56 56) u120 120),Z1770,Z1770⟩,⟨(R Z2485 u128 128),(R Z6930 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R Z350 u87 87),Z3795,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1154 23),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1959,Z5808,Z1959,Z1959⟩,⟨Z2662,(R Z7183 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4182 u78 78),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u26 Z1333 26),Z5206,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2086,(R Z6108 u16 16),Z2086,Z2086⟩,⟨(R u26 Z2950 26),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3202,(R (R Z7530 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z933 u90 90),Z4675,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 Z1599 93),(R Z5451 u27 27),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2315 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3547,(R (R Z7768 u64 64) u128 128),(R u65 Z231 65)⟩,⟨(R Z1091 u87 87),Z4859,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1819 107),(R Z5700 u27 27),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),Z6978,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3864,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1201,(R (R Z5132 u27 27) u78 78),Z1201,Z1201⟩,⟨Z1985,Z5831,Z1985,Z1985⟩,⟨(R u49 Z2694 49),Z7252,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u76 Z610 76),Z4277,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1409,Z5272,Z1409,Z1409⟩,⟨Z2176,(R Z6264 u16 16),Z2176,Z2176⟩,⟨(R Z2995 u90 90),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3255,Z7588,(R u65 Z66 65)⟩,⟨Z993,Z4704,Z993,Z993⟩,⟨(R Z1647 u64 64),Z5485,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 Z2333 45),Z6779,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z271,Z3641,(R (R Z7836 u64 64) u128 128),Z271⟩,⟨Z1110,(R (R Z4885 u56 56) u120 120),Z1110,Z1110⟩,⟨Z1870,Z5761,Z1870,Z1870⟩,⟨(R u113 Z2550 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z394,Z3970,Z394,Z394⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5160 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2022,(R (R Z5853 u56 56) u120 120),Z2022,Z2022⟩,⟨Z2768,(R Z7299 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z677,(R Z4474 u27 27),Z677,Z677⟩,⟨(R u76 Z1456 76),(R (R Z5299 u56 56) u120 120),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u43 Z2213 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3044 107),Z7406,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3372,Z7647,(R u65 Z127 65)⟩,⟨Z1009,(R Z4758 u78 78),Z1009,Z1009⟩,⟨(R Z1673 u128 128),Z5507,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6877 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z300,Z3715,Z300,Z300⟩,⟨Z1134,(R (R Z5061 u27 27) u78 78),Z1134,Z1134⟩,⟨Z1889,Z5780,Z1889,Z1889⟩,⟨(R u113 Z2604 113),Z7098,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,(R (R Z4144 u27 27) u78 78),Z455,Z455⟩,⟨(R u26 Z1314 26),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2051,(R (R Z5871 u56 56) u120 120),Z2051,Z2051⟩,⟨(R u23 Z2807 23),(R Z7320 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z764,(R Z4512 u27 27),Z764,Z764⟩,⟨(R u93 Z1505 93),(R Z5361 u27 27),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u107 Z2235 107),Z6462,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3098,Z7432,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 (R u93 Z3150 93) 109),(R (R Z7482 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4636 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1538 26),Z5411,(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u107 Z2276 107),(R (R Z6599 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z186,Z3467,(R (R Z7711 u64 64) u128 128),Z186⟩,⟨Z1035,Z4805,Z1035,Z1035⟩,⟨Z1775,(R Z5687 u27 27),Z1775,Z1775⟩,⟨(R u49 Z2505 49),Z6937,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z354,Z3811,Z354,Z354⟩,⟨(R u23 Z1158 23),(R (R Z5090 u27 27) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1966,(R (R Z5812 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2670,Z7191,Z2670,Z2670⟩⟩,⟨⟨(R u107 Z557 107),Z4190,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1390,Z5216,Z1390,Z1390⟩,⟨(R Z2096 u120 120),Z6132,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u26 Z2961 26),(R Z7348 u16 16),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3207 u128 128),(R (R Z7538 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z970,Z4684,Z970,Z970⟩,⟨Z1605,Z5465,Z1605,Z1605⟩,⟨(R u109 Z2320 109),(R Z6748 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3585,Z7787,(R u65 Z239 65)⟩,⟨Z1098,(R (R Z4864 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1833,(R (R (R Z5704 u27 27) u56 56) u120 120),Z1833,Z1833⟩,⟨Z2522,Z6997,Z2522,Z2522⟩⟩,⟨⟨Z382,Z3874,Z382,Z382⟩,⟨(R u23 Z1207 23),(R (R Z5136 u27 27) u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1989,Z5835,Z1989,Z1989⟩,⟨(R u113 Z2714 113),Z7261,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4297 u56 56) u120 120),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1413,Z5276,Z1413,Z1413⟩,⟨Z2195,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2195,Z2195⟩,⟨Z2999,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3262 u128 128),Z7600,(R u65 Z70 65)⟩,⟨Z997,(R (R Z4710 u56 56) u120 120),Z997,Z997⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5490 u56 56) u120 120),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z277,Z3672,(R (R Z7845 u64 64) u128 128),Z277⟩,⟨Z1114,(R (R Z4894 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1877,Z5765,Z1877,Z1877⟩,⟨(R u113 Z2554 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z398,Z4010,Z398,Z398⟩,⟨(R Z1253 u120 120),(R Z5164 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2032,(R (R Z5858 u56 56) u120 120),Z2032,Z2032⟩,⟨Z2778,(R Z7304 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R Z694 u16 16),(R Z4484 u27 27),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1461 u90 90),Z5304,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2221 43),Z6364,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3066,Z7413,Z3066,Z3066⟩⟩⟩,⟨⟨⟨Z141,Z3380,Z7656,Z141⟩,⟨Z1019,(R (R (R Z4764 u56 56) u78 78) u120 120),Z1019,Z1019⟩,⟨(R Z1677 u128 128),(R Z5666 u27 27),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6897,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,⟨Z1139,(R Z5066 u78 78),Z1139,Z1139⟩,⟨(R u109 Z1924 109),(R (R Z5785 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),Z7137,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z477,(R Z4157 u78 78),Z477,Z477⟩,⟨(R u26 Z1318 26),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2058,Z5976,Z2058,Z2058⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7325 u16 16),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z775,Z4566,Z775,Z775⟩,⟨(R u93 Z1510 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u107 Z2240 107),Z6482,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3102,Z7440,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3180 u64 64),Z7489,(R u65 Z25 65)⟩,⟨Z883,Z4648,Z883,Z883⟩,⟨(R u93 Z1554 93),Z5415,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2300 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3493,Z7737,(R u1 Z195 1)⟩,⟨Z1039,(R (R Z4809 u56 56) u120 120),Z1039,Z1039⟩,⟨Z1780,(R Z5691 u27 27),Z1780,Z1780⟩,⟨(R u113 Z2509 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z360,Z3823,Z360,Z360⟩,⟨(R u23 Z1162 23),(R Z5097 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1975,(R (R Z5819 u56 56) u120 120),Z1975,Z1975⟩,⟨(R Z2677 u120 120),(R (R Z7201 u64 64) u128 128),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u76 Z596 76),Z4228,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1395,Z5221,Z1395,Z1395⟩,⟨(R Z2101 u120 120),Z6176,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2975,(R Z7354 u16 16),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3211,Z7567,(R u1 Z42 1)⟩,⟨(R Z984 u87 87),Z4692,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u93 Z1614 93),Z5470,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2325 109),(R Z6767 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z256,Z3616,(R (R Z7795 u64 64) u128 128),Z256⟩,⟨Z1102,Z4868,Z1102,Z1102⟩,⟨Z1853,Z5753,Z1853,Z1853⟩,⟨(R u49 Z2526 49),Z7003,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z386,Z3879,Z386,Z386⟩,⟨Z1215,(R Z5151 u78 78),Z1215,Z1215⟩,⟨Z1993,(R (R Z5839 u56 56) u120 120),Z1993,Z1993⟩,⟨(R u113 Z2725 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z618,Z4302,Z618,Z618⟩,⟨Z1431,(R (R Z5288 u56 56) u120 120),Z1431,Z1431⟩,⟨Z2201,Z6308,Z2201,Z2201⟩,⟨(R u43 Z3016 43),(R Z7393 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3322,(R (R Z7626 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1001,(R (R Z4718 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1656,Z5498,Z1656,Z1656⟩,⟨(R u109 Z2357 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z289,Z3682,Z289,Z289⟩,⟨Z1124,(R (R Z4898 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1881,(R (R Z5770 u56 56) u120 120),Z1881,Z1881⟩,⟨(R u113 Z2558 113),(R Z7054 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,⟨(R u93 Z1299 93),(R Z5169 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,(R (R Z5863 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z2782 u120 120),(R Z7308 u16 16),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z724,(R Z4496 u27 27),Z724,Z724⟩,⟨(R u93 Z1496 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2226 107),Z6402,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3075 u64 64),Z7419,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3399,(R (R Z7666 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1023,(R Z4772 u27 27),Z1023,Z1023⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5670 u27 27),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6919 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z331,Z3761,Z331,Z331⟩,⟨Z1145,(R Z5071 u78 78),Z1145,Z1145⟩,⟨(R u109 Z1936 109),Z5791,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2628,(R (R Z7172 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u76 Z500 76),(R Z4166 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u26 Z1322 26),(R Z5191 u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2067,(R (R Z6028 u64 64) u128 128),Z2067,Z2067⟩,⟨(R Z2839 u87 87),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z4574 u56 56) u120 120),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u93 Z1516 93),Z5391,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u43 Z2244 43),Z6500,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3108 45),Z7448,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3189,Z7507,(R u65 Z29 65)⟩,⟨Z922,Z4664,Z922,Z922⟩,⟨(R u23 Z1580 23),(R Z5446 u27 27),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2311 45),(R (R Z6688 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3501,(R (R Z7758 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R Z1067 u29 29),(R Z4839 u27 27),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u43 Z1789 43),(R Z5696 u27 27),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),Z6967,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z369,Z3859,Z369,Z369⟩,⟨(R u23 Z1166 23),(R (R Z5128 u27 27) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1981,Z5827,Z1981,Z1981⟩,⟨(R u49 Z2682 49),Z7239,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4240 u56 56) u120 120),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1403,(R Z5255 u27 27),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6232 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2986,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3236 u64 64),Z7574,(R u65 Z62 65)⟩,⟨Z989,(R (R Z4696 u56 56) u120 120),Z989,Z989⟩,⟨Z1627,Z5476,Z1627,Z1627⟩,⟨Z2329,(R Z6774 u16 16),Z2329,Z2329⟩⟩,⟨⟨Z267,Z3632,(R (R Z7817 u64 64) u128 128),Z267⟩,⟨Z1106,Z4880,Z1106,Z1106⟩,⟨Z1863,(R (R Z5757 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2530 49),Z7007,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z390,Z3884,Z390,Z390⟩,⟨Z1239,(R Z5155 u78 78),Z1239,Z1239⟩,⟨Z2017,(R (R Z5847 u56 56) u120 120),Z2017,Z2017⟩,⟨Z2743,(R Z7295 u16 16),Z2743,Z2743⟩⟩,⟨⟨(R u109 Z659 109),Z4350,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1446,Z5293,Z1446,Z1446⟩,⟨Z2205,Z6332,Z2205,Z2205⟩,⟨(R u107 Z3035 107),Z7398,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,(R (R Z7632 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1005,(R Z4751 u78 78),Z1005,Z1005⟩,⟨Z1663,(R (R Z5503 u56 56) u120 120),Z1663,Z1663⟩,⟨(R u109 Z2363 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z296,Z3708,Z296,Z296⟩,⟨Z1129,Z4902,Z1129,Z1129⟩,⟨Z1885,Z5776,Z1885,Z1885⟩,⟨(R u49 Z2579 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4122 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1310 26),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2047,Z5867,Z2047,Z2047⟩,⟨(R Z2786 u120 120),(R Z7315 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4500 u27 27) u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1500 93),Z5312,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 Z2230 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3087,Z7425,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z173,Z3454,(R (R Z7686 u64 64) u128 128),Z173⟩,⟨Z1027,Z4781,Z1027,Z1027⟩,⟨Z1754,(R (R (R Z5676 u27 27) u56 56) u120 120),Z1754,Z1754⟩,⟨Z2479,(R Z6925 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z344,Z3765,Z344,Z344⟩,⟨(R u23 Z1150 23),(R Z5080 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1950,(R (R Z5803 u56 56) u120 120),Z1950,Z1950⟩,⟨(R Z2651 u56 56),(R Z7176 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u26 Z1326 26),Z5202,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2079,Z6070,Z2079,Z2079⟩,⟨(R u113 Z2937 113),(R Z7337 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z820 76),Z4580,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u26 Z1530 26),(R (R Z5399 u56 56) u120 120),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2250 43),Z6572,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3119 45),Z7455,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3143 109),(R (R Z7467 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4608 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1535,(R (R Z5408 u56 56) u120 120),Z1535,Z1535⟩,⟨(R u107 Z2273 107),Z6596,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u76 Z182 76),Z3462,Z7701,(R u76 Z182 76)⟩,⟨Z1032,(R Z4801 u27 27),Z1032,Z1032⟩,⟨Z1771,(R Z5684 u27 27),Z1771,Z1771⟩,⟨(R Z2486 u128 128),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z351 u87 87),Z3799,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1155 23),(R Z5085 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1962,Z5809,Z1962,Z1962⟩,⟨Z2663,(R Z7186 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u107 Z551 107),(R Z4184 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1387,(R Z5210 u27 27),Z1387,Z1387⟩,⟨Z2088,Z6112,Z2088,Z2088⟩,⟨Z2952,(R Z7343 u16 16),Z2952,Z2952⟩⟩⟩,⟨⟨⟨Z35,Z3204,Z7531,Z35⟩,⟨(R Z934 u90 90),Z4676,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u93 Z1601 93),(R Z5452 u27 27),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2316 109),(R Z6715 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3566,(R (R Z7775 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1095,Z4860,Z1095,Z1095⟩,⟨(R u107 Z1827 107),(R Z5701 u27 27),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3866,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1203 23),(R (R Z5133 u27 27) u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1986,(R (R Z5832 u56 56) u120 120),Z1986,Z1986⟩,⟨(R u113 Z2708 113),Z7255,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z611 76),Z4279,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1410,(R (R Z5273 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2177,(R Z6284 u16 16),Z2177,Z2177⟩,⟨(R Z2996 u90 90),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3258 u128 128),(R (R Z7596 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z994,Z4706,Z994,Z994⟩,⟨(R (R Z1648 u16 16) u64 64),Z5486,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z6781,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z272,Z3653,(R (R Z7839 u64 64) u128 128),Z272⟩,⟨Z1111,Z4887,Z1111,Z1111⟩,⟨Z1873,Z5762,Z1873,Z1873⟩,⟨(R u113 Z2551 113),Z7024,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z395,(R Z3980 u78 78),Z395,Z395⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R (R Z5161 u56 56) u78 78) u120 120),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2025,Z5855,Z2025,Z2025⟩,⟨Z2769,(R Z7301 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z688,(R Z4476 u27 27),Z688,Z688⟩,⟨Z1457,Z5300,Z1457,Z1457⟩,⟨(R u43 Z2214 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3045 107),(R (R Z7410 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3373,(R (R Z7651 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1016,(R Z4759 u78 78),Z1016,Z1016⟩,⟨(R Z1674 u128 128),(R Z5663 u27 27),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6880 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u23 Z308 23),Z3733,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1136,(R Z5063 u78 78),Z1136,Z1136⟩,⟨Z1890,Z5782,Z1890,Z1890⟩,⟨(R u113 Z2605 113),Z7109,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,(R Z4150 u78 78),Z459,Z459⟩,⟨(R u26 Z1315 26),(R Z5184 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2053,Z5872,Z2053,Z2053⟩,⟨Z2827,(R Z7321 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z772,Z4558,Z772,Z772⟩,⟨(R u93 Z1506 93),(R Z5362 u27 27),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 Z2236 107),Z6472,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3099 u128 128),(R (R Z7433 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 (R u93 Z3151 93) 109),(R (R Z7485 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4645,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1539,(R (R Z5412 u56 56) u120 120),Z1539,Z1539⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6600 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩⟩,⟨⟨(R u76 Z187 76),Z3488,(R (R Z7729 u64 64) u128 128),(R u76 Z187 76)⟩,⟨Z1036,Z4806,Z1036,Z1036⟩,⟨Z1777,(R Z5688 u27 27),Z1777,Z1777⟩,⟨(R u113 Z2506 113),Z6940,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z356,Z3813,Z356,Z356⟩,⟨(R u23 Z1159 23),(R Z5093 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1967,(R (R Z5813 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2674,Z7192,Z2674,Z2674⟩⟩,⟨⟨(R u107 Z558 107),(R Z4206 u27 27),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1391,Z5217,Z1391,Z1391⟩,⟨(R Z2098 u120 120),Z6152,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u26 Z2962 26),(R Z7351 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3208 u128 128),(R (R Z7545 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z971,Z4685,Z971,Z971⟩,⟨Z1608,Z5467,Z1608,Z1608⟩,⟨(R u109 Z2321 109),(R Z6764 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z244,Z3613,Z7789,Z244⟩,⟨Z1099,Z4865,Z1099,Z1099⟩,⟨Z1837,(R Z5705 u27 27),Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z6999,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z383,Z3875,Z383,Z383⟩,⟨(R u23 Z1209 23),(R (R Z5137 u27 27) u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1990,Z5836,Z1990,Z1990⟩,⟨(R u113 Z2718 113),Z7263,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4298 u56 56) u120 120),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u26 Z1424 26),Z5280,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2197,Z6296,Z2197,Z2197⟩,⟨(R u43 Z3005 43),(R Z7388 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3263,Z7601,(R u65 Z71 65)⟩,⟨Z998,(R (R Z4711 u56 56) u120 120),Z998,Z998⟩,⟨Z1652,Z5494,Z1652,Z1652⟩,⟨(R u45 Z2338 45),Z6794,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z283,Z3675,(R (R Z7848 u64 64) u128 128),Z283⟩,⟨Z1115,Z4895,Z1115,Z1115⟩,⟨Z1878,Z5766,Z1878,Z1878⟩,⟨(R u113 Z2555 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z399,Z4012,Z399,Z399⟩,⟨Z1254,(R Z5165 u78 78),Z1254,Z1254⟩,⟨Z2034,(R (R Z5859 u56 56) u120 120),Z2034,Z2034⟩,⟨Z2779,(R Z7305 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R Z695 u16 16),(R Z4488 u27 27),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),Z5305,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u43 Z2222 43),Z6380,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3067,Z7414,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z160,Z3392,Z7658,Z160⟩,⟨Z1020,(R Z4765 u78 78),Z1020,Z1020⟩,⟨Z1678,(R Z5667 u27 27),Z1678,Z1678⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6900 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3758,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1140,(R Z5067 u78 78),Z1140,Z1140⟩,⟨(R u109 Z1925 109),Z5786,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4158 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1319 26),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2060,Z5984,Z2060,Z2060⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7327 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z776,Z4568,Z776,Z776⟩,⟨(R u93 Z1513 93),Z5379,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u107 Z2241 107),Z6484,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3103 u128 128),Z7442,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3181 u64 64),Z7492,(R u65 Z26 65)⟩,⟨(R u26 Z894 26),Z4652,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1560,Z5417,Z1560,Z1560⟩,⟨(R u45 Z2301 45),(R (R Z6652 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3495,Z7739,(R u1 Z200 1)⟩,⟨Z1040,Z4810,Z1040,Z1040⟩,⟨Z1781,(R Z5692 u27 27),Z1781,Z1781⟩,⟨(R u113 Z2510 113),Z6959,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z363,Z3830,Z363,Z363⟩,⟨(R u23 Z1163 23),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1976,(R (R Z5824 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2678,Z7205,Z2678,Z2678⟩⟩,⟨⟨(R u76 Z597 76),Z4234,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1397,(R Z5252 u27 27),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6196,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2978,(R Z7357 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3232 u64 64),Z7568,(R u1 Z43 1)⟩,⟨(R Z985 u87 87),(R (R Z4693 u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1623 u87 87),Z5472,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2326 109),(R Z6769 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z261,Z3618,(R (R Z7796 u64 64) u128 128),Z261⟩,⟨Z1103,(R (R Z4872 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1856,Z5754,Z1856,Z1856⟩,⟨(R u49 Z2527 49),Z7004,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z387,Z3880,Z387,Z387⟩,⟨Z1218,(R Z5152 u78 78),Z1218,Z1218⟩,⟨Z1994,Z5841,Z1994,Z1994⟩,⟨(R u113 Z2726 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 Z622 45),Z4330,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1438 u12 12) u27 27),Z5289,(R (R Z1438 u12 12) u27 27),(R (R Z1438 u12 12) u27 27)⟩,⟨Z2202,Z6312,Z2202,Z2202⟩,⟨(R u107 Z3028 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3325,Z7628,(R u1 Z91 1)⟩,⟨Z1002,(R (R Z4720 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1657,(R (R Z5499 u56 56) u120 120),Z1657,Z1657⟩,⟨(R u109 Z2358 109),Z6824,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z292,Z3684,Z292,Z292⟩,⟨Z1125,(R (R Z4899 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1882,Z5771,Z1882,Z1882⟩,⟨Z2574,(R Z7055 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z404,(R (R Z4036 u56 56) u120 120),Z404,Z404⟩,⟨(R Z1304 u90 90),(R Z5170 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2043,(R (R Z5864 u56 56) u120 120),Z2043,Z2043⟩,⟨(R Z2783 u120 120),(R Z7309 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4497 u27 27) u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2227 107),Z6404,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3077 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3412,Z7678,(R Z166 u12 12)⟩,⟨Z1024,Z4774,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5671 u27 27),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6920 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z333,Z3762,Z333,Z333⟩,⟨Z1146,(R Z5072 u78 78),Z1146,Z1146⟩,⟨Z1939,(R (R Z5792 u56 56) u120 120),Z1939,Z1939⟩,⟨Z2648,(R Z7173 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4168 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1323 26),(R Z5192 u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2072 u56 56),Z6044,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u113 Z2921 113),(R Z7332 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z811,(R (R Z4575 u56 56) u120 120),Z811,Z811⟩,⟨(R u93 Z1517 93),Z5392,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u43 Z2245 43),Z6528,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3111 45),Z7451,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3191,(R (R Z7511 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z930 u90 90),Z4668,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u23 Z1581 23),(R Z5447 u27 27),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2312 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3517,(R (R Z7762 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R u93 Z1076 93),(R Z4844 u27 27),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u43 Z1801 43),(R Z5697 u27 27),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2514 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z372,Z3860,Z372,Z372⟩,⟨(R u23 Z1167 23),(R (R Z5129 u27 27) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1982,(R (R Z5828 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u49 Z2686 49),Z7246,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4266 u27 27),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1404,(R Z5256 u27 27),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2989,(R Z7365 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3237,Z7576,(R u65 Z63 65)⟩,⟨Z990,Z4701,Z990,Z990⟩,⟨Z1630,(R (R Z5477 u56 56) u120 120),Z1630,Z1630⟩,⟨(R u45 Z2330 45),(R Z6775 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z268,Z3633,(R (R Z7822 u64 64) u128 128),Z268⟩,⟨Z1107,Z4881,Z1107,Z1107⟩,⟨Z1866,Z5758,Z1866,Z1866⟩,⟨(R u49 Z2531 49),(R (R Z7008 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z391,Z3885,Z391,Z391⟩,⟨Z1241,(R Z5156 u78 78),Z1241,Z1241⟩,⟨Z2018,(R (R Z5848 u56 56) u120 120),Z2018,Z2018⟩,⟨Z2754,(R Z7296 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4352,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1447 76),(R (R Z5294 u56 56) u120 120),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2206,Z6336,Z2206,Z2206⟩,⟨(R u107 Z3037 107),Z7399,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3353,Z7639,(R u65 Z118 65)⟩,⟨Z1006,(R Z4752 u78 78),Z1006,Z1006⟩,⟨Z1665,(R (R Z5504 u56 56) u120 120),Z1665,Z1665⟩,⟨(R Z2381 u78 78),Z6854,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R Z297 u78 78),Z3710,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1131,Z4903,Z1131,Z1131⟩,⟨Z1886,Z5777,Z1886,Z1886⟩,⟨(R u49 Z2588 49),Z7070,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4124 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1311 26),(R Z5180 u78 78),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2048,Z5868,Z2048,Z2048⟩,⟨Z2787,(R Z7316 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z752,(R Z4506 u27 27),Z752,Z752⟩,⟨(R u93 Z1501 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u107 Z2232 107),Z6454,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3092,Z7427,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3455,(R (R Z7687 u64 64) u128 128),(R u76 Z175 76)⟩,⟨Z1028,Z4789,Z1028,Z1028⟩,⟨Z1755,(R Z5677 u27 27),Z1755,Z1755⟩,⟨(R Z2482 u128 128),(R Z6927 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z347 u87 87),Z3773,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1151 23),(R Z5081 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1953,Z5805,Z1953,Z1953⟩,⟨Z2652,(R Z7177 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u26 Z1327 26),Z5203,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2080,Z6072,Z2080,Z2080⟩,⟨Z2942,(R Z7338 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z821 76),Z4582,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u26 Z1531 26),Z5400,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u107 Z2269 107),Z6576,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3134 109),Z7456,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38937 ok38937)
