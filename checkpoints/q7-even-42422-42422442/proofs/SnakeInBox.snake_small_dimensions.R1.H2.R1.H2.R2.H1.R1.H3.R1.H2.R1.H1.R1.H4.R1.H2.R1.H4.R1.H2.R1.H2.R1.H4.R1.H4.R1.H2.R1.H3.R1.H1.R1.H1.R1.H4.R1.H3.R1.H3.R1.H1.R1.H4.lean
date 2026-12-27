import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s40502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 1062963868517138488) (lf 57349)) (node (lf 8191210140627843104910) (lf 8265006115321614434320) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356211743) (lf 9298167931624653324364) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827027) (lf 846770197829599244) (lf 1827027) (lf 1827027))) (node (node (lf 79791760533807327459983364) (lf 3260741) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999369) (lf 864783491727163420) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 1004396186398179364) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 8781587005880947834894) (lf 1876069) (lf 1876069))) (node (node (lf 43431850270727) (lf 3219847) (lf 43431850270727) (lf 43431850270727)) (node (lf 12953428137) (lf 112160789856286) (lf 12953428137) (lf 12953428137)) (node (lf 130306960629901) (lf 134154580099188) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501029) (lf 1044949473497514064) (lf 8389501029) (lf 8389501029))) (node (node (lf 1237015) (lf 837769597188259894) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 123157382692916) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728707) (lf 846770197561163784) (lf 1728707) (lf 1728707)) (node (lf 9298262528114529304756) (lf 855787294433984550) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1204363) (lf 3473693) (lf 1071984267280367720) (lf 1204363)) (node (lf 319523) (lf 756688302966538264) (lf 319523) (lf 319523)) (node (lf 175926223028280) (lf 950373879711924232) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820749) (lf 882808890453426188) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187435657) (lf 3490127) (lf 110511187435657) (lf 110511187435657)) (node (lf 102815948431499) (lf 954863182198259740) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035269) (lf 116011094556710) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 765703206855852070) (lf 15906676933) (lf 15906676933))) (node (node (lf 927828394321764490) (lf 89620398440472) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 92487031301390908245950482) (lf 102265856147496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967695) (lf 1071986468652433516) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135037413930401964) (lf 765702100364902436) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 6715326495144419672198) (lf 1135014321366990912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638497305) (lf 7822347328837284118582) (lf 31339638497305) (lf 31339638497305)) (node (lf 729111) (lf 1062952875280138248) (lf 729111) (lf 729111)) (node (lf 8389615675) (lf 8707664936990316838954) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 99517145063557) (lf 7084306412609045069848) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 122606285078542) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 765699907113009166) (lf 1827023) (lf 1827023))) (node (node (lf 10403045515) (lf 3375457) (lf 10403045515) (lf 10403045515)) (node (lf 1351139264859242508) (lf 1008918473160097820) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 13893214411) (lf 1062972119015325738) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 1044928582776586282) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956873) (lf 116559171977244) (lf 9731956873) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 7822230229749414133804) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465225) (lf 6272532570977943535624) (lf 5436465225) (lf 5436465225)) (node (lf 202317522337872) (lf 936838887815708708) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1269787) (lf 14228676692) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 116560715481146) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023623) (lf 6272532573176966791180) (lf 2023623) (lf 2023623)) (node (lf 139105067245757) (lf 8707800044979138199594) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 10134610055) (lf 10134610055)) (node (lf 127005875298439) (lf 7600923333064909127704) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172896167502018) (lf 14161281080) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 8781415869095107444750) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3342701) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 92369580261406) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 127558314950712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 134151156957240) (lf 1925227) (lf 1925227))) (node (node (lf 1466515) (lf 10603487262) (lf 1466515) (lf 1466515)) (node (lf 1098981675319574692) (lf 7084369478396991160372) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709085573325) (lf 6125057697579801018376) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549875) (lf 8560226089090658467876) (lf 16980549875) (lf 16980549875))) (node (node (lf 1279072873654468620) (lf 6198817656675055681552) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 103916399665325) (lf 113262583201856) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101272217) (lf 1071944681640542220) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 9002947954557074407474) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155655) (lf 3408145) (lf 1044939579771912254) (lf 155655)) (node (lf 106113677910169) (lf 8265042144118633463824) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 123159127523406) (lf 4228341791) (lf 4228341791)) (node (lf 1728715) (lf 8781415867995595816972) (lf 1728715) (lf 1728715))) (node (node (lf 92918464454791) (lf 3424585) (lf 92918464454791) (lf 92918464454791)) (node (lf 11342766217) (lf 11274616860) (lf 11342766217) (lf 11342766217)) (node (lf 99135754527527676485877828) (lf 122606552809508) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258149) (lf 747687708834709540) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301854223) (lf 3441021) (lf 5301854223) (lf 5301854223)) (node (lf 105564660367504) (lf 9298113863140357341214) (lf 105564660367504) (lf 105564660367504)) (node (lf 8707854109071898132620) (lf 1004417078864248894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 1071984265401319528) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691192343) (lf 12215148598) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220161174) (lf 7379562420672666271798) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762974726248130400632900) (lf 7674647250169005228040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023655) (lf 1071960076548161574) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3408159) (lf 8560172060188781084734) (lf 1597587)) (node (lf 1368227) (lf 900803493189877784) (lf 1368227) (lf 1368227)) (node (lf 175926223028280) (lf 116009215295500) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241755165) (lf 1071960074803331084) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379382255801213173892) (lf 3424597) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837764100167843978) (lf 12482723868) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128106595131529) (lf 1044957720237375526) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 855775199403425830) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 878307490654584856) (lf 9346855575561) (lf 9346855575561)) (node (lf 133602945179827) (lf 105564391079976) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532684431) (lf 6124949611188743929864) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407344877774) (lf 9002776810074652622884) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1261056275853262856) (lf 13422362659) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11511025036863824265240) (lf 123157516910646) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038938879508502) (lf 8560145008904202862600) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315707) (lf 1044928579018096682) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1351813) (lf 3244331) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 7600833261072361553944) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 116011094360078) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1062937482520002574) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624500363) (lf 3490145) (lf 13624500363) (lf 13624500363)) (node (lf 15906218155) (lf 1008919572671741980) (lf 15906218155) (lf 15906218155)) (node (lf 13893197963) (lf 1099000916034355242) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 97867272749106) (lf 1908841) (lf 1908841))) (node (node (lf 88520417976457) (lf 138551552344092) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412517) (lf 102266124582956) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465169) (lf 8559928836122088685576) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 855787294299766820) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959660571) (lf 15033172035) (lf 3959660571) (lf 3959660571)) (node (lf 105015911211163) (lf 7600959383852160712768) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 8707502790911056789516) (lf 6510288981) (lf 6510288981)) (node (lf 16980484317) (lf 8781713122063677227050) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 13356032135) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 113259898847256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 122608298491966) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 103363622928398) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3441009) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228210727) (lf 7822239229252087496734) (lf 4228210727) (lf 4228210727)) (node (lf 130305886871749) (lf 116011228954686) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 127555966599272) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295441555) (lf 837761900606865448) (lf 14295441555) (lf 14295441555)) (node (lf 34638441930791) (lf 102266661453876) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573265) (lf 7231862342004387381256) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104664576181) (lf 8781695104366632828964) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399830) (lf 92368640737296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472885) (lf 138551351017536) (lf 139101174472885) (lf 139101174472885)) (node (lf 761931) (lf 846766899294666764) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 104466221613112) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 1044942878306795588) (lf 1138821)) (node (lf 106113677861009) (lf 112159850332176) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691372703) (lf 138553498501216) (lf 106115691372703) (lf 106115691372703)) (node (lf 1663131) (lf 103363488710668) (lf 1663131) (lf 1663131))) (node (node (lf 110512261111943) (lf 3391821) (lf 110512261111943) (lf 110512261111943)) (node (lf 15637749925) (lf 864790088797028380) (lf 15637749925) (lf 15637749925)) (node (lf 99135754527527676485861384) (lf 950373881590972452) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564549) (lf 103365100175396) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 12886278288) (lf 94569274638376) (lf 12886278288) (lf 12886278288)) (node (lf 61028331806735) (lf 1099000917376532542) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 6567788577942053109796) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671562903) (lf 13087752250) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558581) (lf 8265006136212335362102) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368581) (lf 936823494652919816) (lf 14564368581) (lf 14564368581)) (node (lf 2023669) (lf 8560226090190170095654) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 9002947961154144174142) (lf 2483101701)) (node (lf 29140078370853) (lf 1008889885857382424) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575613) (lf 1004396184787566604) (lf 12953575613) (lf 12953575613)) (node (lf 16980386013) (lf 8560226075896518934540) (lf 16980386013) (lf 16980386013))) (node (node (lf 7379454317793767399556) (lf 3359063) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1053944578863022218) (lf 12885426204) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443769540) (lf 122608164356138) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 1071947981517602854) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023080250851340) (lf 13087473688) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 102816619585683) (lf 113260972589096) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 7010393326728413020168) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040902862) (lf 7231925407792333471780) (lf 16040902862) (lf 16040902862))) (node (node (lf 10805780631) (lf 1135019269370642508) (lf 10805780631) (lf 10805780631)) (node (lf 11585104751532957909018) (lf 8265006138411358617658) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023641) (lf 8560226073697495678984) (lf 2023641) (lf 2023641)) (node (lf 14020088513050675347548) (lf 882808892466692138) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 7084369463003828371480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 1004417075643023374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305041) (lf 8781388847497343172622) (lf 15101305041) (lf 15101305041))) (node (node (lf 42333143932939) (lf 3309923) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739125901) (lf 14227767324) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 122608164421682) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 1062947379332612146) (lf 15638257865) (lf 15638257865))) (node (node (lf 14026940557) (lf 819744752982736926) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995749) (lf 9298077842039919706156) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510223437) (lf 747685508200841224) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1062952877159186468) (lf 2007157) (lf 2007157))) (node (node (lf 12550660251) (lf 684626310076760080) (lf 12550660251) (lf 12550660251)) (node (lf 7010609527555859234970) (lf 109964048269376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510288921) (lf 765699906978791436) (lf 6510288921) (lf 6510288921)) (node (lf 9335178535360133824700) (lf 855787295239290930) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 40133315338247) (lf 3440961) (lf 40133315338247) (lf 40133315338247)) (node (lf 22542605918217) (lf 756691601501437980) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 127557510103144) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 1044938477173276686) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 3539313) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600043) (lf 7527136360068471586846) (lf 7449600043) (lf 7449600043)) (node (lf 130306155323589) (lf 116012436914256) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 882809991307231294) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295670937) (lf 13087604776) (lf 14295670937) (lf 14295670937)) (node (lf 34638307680295) (lf 8265006135112823734324) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085524113) (lf 6272640657369000624136) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549813) (lf 7010564480006927826982) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615255) (lf 7084369458605781860368) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135012671898730676) (lf 7822347338732888768584) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 614427) (lf 9002749775282748817420) (lf 614427) (lf 614427)) (node (lf 3211529) (lf 129754989428792) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 1062963873886077008) (lf 1138823)) (node (lf 1008911880453079192) (lf 9298167898639304491024) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 864796144299327646) (lf 122604673761288) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321749) (lf 1044912086343680012) (lf 6510321749) (lf 6510321749))) (node (node (lf 92919001325701) (lf 3359055) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 837769590141796380) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 1098994318561935396) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 1044925284241702948) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124955783) (lf 9663963152) (lf 113810124955783) (lf 113810124955783)) (node (lf 30240126951443) (lf 7527091329569755938856) (lf 30240126951443) (lf 30240126951443)) (node (lf 100949364644900102929432590) (lf 1062965524495695952) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 7674593222366639472676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159251) (lf 954868685058244672) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 7822320307239519846454) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 855787292420718600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1908953) (lf 8781695105466144456742) (lf 1908953) (lf 1908953)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 8781695128555888640080) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 7084261376612771282968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559201) (lf 950367282910494732) (lf 12953559201) (lf 12953559201)) (node (lf 794719) (lf 8781695091172493295628) (lf 794719) (lf 794719))) (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 1135017065582231580) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 950373881993625642) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 103365502828586) (lf 16577798375) (lf 16577798375))) (node (node (lf 88520417992845) (lf 107214597963804) (lf 88520417992845) (lf 88520417992845)) (node (lf 6863008549520194945170) (lf 138549740404776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412365) (lf 8707493781512778776584) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449944145) (lf 8781451909986754379812) (lf 7449944145) (lf 7449944145))) (node (node (lf 14563942553) (lf 13825761358) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 109963645616186) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728663) (lf 8781695088973470040072) (lf 1728663) (lf 1728663)) (node (lf 1711436585663037532) (lf 1071960076816597034) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 9597689991) (lf 3309875) (lf 9597689991) (lf 9597689991)) (node (lf 6912663591) (lf 9297996766251510611992) (lf 6912663591) (lf 6912663591)) (node (lf 125908377215173) (lf 122606553661476) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101206689) (lf 8781397854696597929998) (lf 15101206689) (lf 15101206689))) (node (node (lf 42334217707533) (lf 3342697) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992653) (lf 7084306415907579953182) (lf 12684992653) (lf 12684992653)) (node (lf 100344827939109294114947140) (lf 14161510456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241449) (lf 114359947362360) (lf 15638241449) (lf 15638241449))) (node (node (lf 7674566190327676371080) (lf 954870333990141982) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685058213) (lf 9298113870836938735660) (lf 12685058213) (lf 12685058213)) (node (lf 53331750363153) (lf 936836692550746120) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329300533) (lf 8707718976887310499876) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 156132597514252) (lf 918813493921284112) (lf 156132597514252) (lf 156132597514252)) (node (lf 9224218816401005428890) (lf 112163071557696) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777877) (lf 882793497290637324) (lf 1777877) (lf 1777877)) (node (lf 1843393) (lf 1098981675117740082) (lf 1843393) (lf 1843393)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 954849988058529820) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 130856850292846) (lf 15503777927) (lf 15503777927)) (node (lf 1925283) (lf 8781505941087655018510) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401546) (lf 3252619) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449403407) (lf 105563719991326) (lf 7449403407) (lf 7449403407)) (node (lf 130306155323533) (lf 129756533588076) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 936856485370658884) (lf 15772246187) (lf 15772246187))) (node (node (lf 116560313385106) (lf 13087637548) (lf 116560313385106) (lf 116560313385106)) (node (lf 105015642841239) (lf 7822347327737772490804) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322158224) (lf 7674593206973476683784) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104664461525) (lf 936839987327336486) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014166282383) (lf 102264245534736) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244535) (lf 138551887888456) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810643) (lf 8560036924712169029644) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 1098982770468175928) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 1062977062656868408) (lf 90117)) (node (lf 8191210140627843072142) (lf 105562780467216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592287) (lf 123158993305676) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 7010528436916257636364) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605864921497911300) (lf 3293509) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342766245) (lf 900812289282998300) (lf 11342766245) (lf 11342766245)) (node (lf 44535120437257) (lf 950357388916310052) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 8707908115977032499214) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080514063) (lf 3375485) (lf 2080514063) (lf 2080514063)) (node (lf 11611218065) (lf 8265069173412979130398) (lf 11611218065) (lf 11611218065)) (node (lf 8707854109071898132676) (lf 134155385405556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 1062963872007028816) (lf 8389501005) (lf 8389501005))) (node (node (lf 1677910035) (lf 878307492667850806) (lf 1677910035) (lf 1677910035)) (node (lf 135802505322663) (lf 138550545711156) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990867) (lf 7674611221371986198536) (lf 1990867) (lf 1990867)) (node (lf 7986798647) (lf 936852087726800934) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335435) (lf 3490077) (lf 1071986466303623276) (lf 1335435)) (node (lf 352291) (lf 810731499300290584) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 1004417075240370184) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369941) (lf 936852085981970444) (lf 8389369941) (lf 8389369941))) (node (node (lf 110512261177481) (lf 3539279) (lf 110512261177481) (lf 110512261177481)) (node (lf 129205167038635) (lf 1008906378532012060) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455598217) (lf 122608164323366) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 801732003874881574) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394321764486) (lf 107212584484888) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 92487031319405306755432466) (lf 7379562412976084877352) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532717255) (lf 1099008065611399276) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135037413527748780) (lf 846770199440212004) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1253401) (lf 12886237248) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 113261912113206) (lf 35737953443865) (lf 35737953443865)) (node (lf 680007) (lf 1071960074534895624) (lf 680007) (lf 680007)) (node (lf 16980599027) (lf 9002812842170206535722) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1155205) (lf 3309863) (lf 1155205) (lf 1155205)) (node (lf 125906229469349) (lf 9297915701458217795608) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 1004392886386851854) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 103364831592462) (lf 1826975) (lf 1826975))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 11611234469) (lf 1135019264605519900) (lf 11611234469) (lf 11611234469)) (node (lf 15772262603) (lf 1071972721200316458) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1062942981286101034) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 116561319460892) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 98967589650476) (lf 1482805) (lf 1482805)) (node (lf 44535523123217) (lf 846754804398145544) (lf 44535523123217) (lf 44535523123217)) (node (lf 202317388120144) (lf 1044925280483213348) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 2080612379) (lf 1135030264486920288) (lf 2080612379) (lf 2080612379)) (node (lf 138001394393259) (lf 123157785346106) (lf 138001394393259) (lf 138001394393259)) (node (lf 1630359) (lf 846754804666581004) (lf 1630359) (lf 1630359)) (node (lf 16980549869) (lf 8781587021274110623786) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 819747502366670982) (lf 105563317338136) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7822338331541218279556) (lf 14966587448) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 846774596010393614) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 129756532932664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742795) (lf 104466222415934) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013723795) (lf 10940039198) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 7379517383576880857140) (lf 1499191) (lf 1499191)) (node (lf 114912858316945) (lf 6567779555349635563528) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443662549) (lf 8707800041680603316260) (lf 16443662549) (lf 16443662549))) (node (node (lf 156136825397260) (lf 86871082516496) (lf 156136825397260) (lf 156136825397260)) (node (lf 139100906021045) (lf 9298113881832055013440) (lf 139100906021045) (lf 139100906021045)) (node (lf 1777865) (lf 1098966279404814348) (lf 1777865) (lf 1777865)) (node (lf 3227907) (lf 9003056040948131495986) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3440913) (lf 1062953978281427006) (lf 155659)) (node (lf 123705863954585) (lf 109960827043856) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228309023) (lf 138552290541646) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 801717703244398604) (lf 2056403) (lf 2056403))) (node (node (lf 110510650499207) (lf 3457353) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637749927) (lf 918828887084204060) (lf 15637749927) (lf 15637749927)) (node (lf 99135164195684672269221896) (lf 116011094540324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852630117) (lf 765702107344224292) (lf 7852630117) (lf 7852630117))) (node (node (lf 81605370651179753903570950) (lf 3473789) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12886311080) (lf 116558836432926) (lf 12886311080) (lf 12886311080)) (node (lf 8707854107422429315212) (lf 1044957721847988286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824868412175078228012) (lf 1099005863165591656) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080563219) (lf 12214362166) (lf 2080563219) (lf 2080563219)) (node (lf 1107986125593821334) (lf 7527136373262611120182) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12544200349672429731908) (lf 9002812823478508863496) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023607) (lf 7674701309857208188966) (lf 2023607) (lf 2023607)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 8560226103384309628990) (lf 7158066364012550996100)) (node (lf 1400995) (lf 918817891967795224) (lf 1400995) (lf 1400995)) (node (lf 21475369016) (lf 122606285062156) (lf 21475369016) (lf 21475369016)) (node (lf 8389369885) (lf 7674701295563557027852) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379454313395251101828) (lf 3473749) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944578930204834) (lf 918839882200645660) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107668971721) (lf 950357389318963242) (lf 128107668971721) (lf 128107668971721)) (node (lf 9003074085041038983332) (lf 936839992696242214) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898509) (lf 10200834072) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816485367955) (lf 7527172394363048755240) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297862) (lf 6272523563778688778248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040935654) (lf 801730897383931940) (lf 16040935654) (lf 16040935654))) (node (node (lf 1261056277933662230) (lf 13423108168) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 11511056563710617518104) (lf 138550679928886) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777875) (lf 8707718961494147710984) (lf 1777875) (lf 1777875)) (node (lf 16846250171) (lf 1062942977796014122) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1613957) (lf 3391789) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855906) (lf 94568200896536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734412161093) (lf 122608164126734) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 1071944681774759950) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 1135020364117164060) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 116010422566962) (lf 15772246155) (lf 15772246155)) (node (lf 7047258185) (lf 103366039699506) (lf 7047258185) (lf 7047258185))) (node (node (lf 9731940489) (lf 1335324) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 105564659515436) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 8707502788712033533960) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 882808892064038948) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959676955) (lf 15033983072) (lf 3959676955) (lf 3959676955)) (node (lf 138001528610987) (lf 7822320312737077985344) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385289) (lf 8781289767206029213708) (lf 5973385289) (lf 5973385289)) (node (lf 16980484285) (lf 103366038847538) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 116558433779736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 116011631378500) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1071934784022183950) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 3457393) (lf 95117487743109) (lf 95117487743109)) (node (lf 2886000655) (lf 100066161770526) (lf 2886000655) (lf 2886000655)) (node (lf 112713566560397) (lf 122608298721342) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 129754989854828) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295670931) (lf 878307491728326696) (lf 14295670931) (lf 14295670931)) (node (lf 65425170178103) (lf 7379562419573154644020) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709085556937) (lf 7674584199774221926408) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706483601589) (lf 9003074047650059616292) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399822) (lf 9297933711458680799248) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 139100905971885) (lf 7600977402648716738632) (lf 139100905971885) (lf 139100905971885)) (node (lf 1007709) (lf 7010501415318493364236) (lf 1007709) (lf 1007709)) (node (lf 3514795) (lf 107764756545592) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 1062957276816310340) (lf 1204357)) (node (lf 123705863905425) (lf 8265069165716397735952) (lf 123705863905425) (lf 123705863905425)) (node (lf 105015911309471) (lf 116009215262728) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056347) (lf 855760899175546892) (lf 2056347) (lf 2056347))) (node (node (lf 84122371432581) (lf 3457357) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447385737) (lf 1008905279020367900) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 1004417077119418404) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564517) (lf 855774099891798052) (lf 7852564517) (lf 7852564517))) (node (node (lf 113809185431687) (lf 107212047613968) (lf 113809185431687) (lf 113809185431687)) (node (lf 105564660367504) (lf 98967321215016) (lf 105564660367504) (lf 105564660367504)) (node (lf 100949364644900102929465414) (lf 950373883738456132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590605) (lf 747687701855387684) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893319) (lf 900827140743299136) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813353) (lf 9298023804341949300790) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832804037) (lf 1044909887320424456) (lf 14832804037) (lf 14832804037)) (node (lf 2023657) (lf 8707800042780114944038) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 8781713133058793504830) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 1134990677302804504) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575585) (lf 116011094343692) (lf 12953575585) (lf 12953575585)) (node (lf 14832804045) (lf 8707800028486463782924) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 3408215) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 918844280247222300) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 950363986388828202) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986864231) (lf 1098969579281874982) (lf 7986864231) (lf 7986864231))) (node (node (lf 1225023080250851336) (lf 107212987154460) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 133603213631667) (lf 116559507521576) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 7231754255613330292744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407344877774) (lf 7674647265562168016932) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268893321) (lf 13691543628) (lf 10268893321) (lf 10268893321)) (node (lf 11585104751532957843482) (lf 105565599039546) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777815) (lf 8707800026287440527368) (lf 1777815) (lf 1777815)) (node (lf 1711436586065756268) (lf 936852087995236394) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1543577607) (lf 3522863) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 7600878297068635340824) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 1062972117136277518) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304993) (lf 846767998940528654) (lf 15101304993) (lf 15101304993))) (node (node (lf 15944059559941) (lf 3342691) (lf 15944059559941) (lf 15944059559941)) (node (lf 12684992677) (lf 1135030259721961500) (lf 12684992677) (lf 12684992677)) (node (lf 44535388872717) (lf 1062965522482430002) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257833) (lf 1098976176351641650) (lf 15638257833) (lf 15638257833))) (node (node (lf 10805715081) (lf 878301993499017246) (lf 10805715081) (lf 10805715081)) (node (lf 12685058227) (lf 112161729380396) (lf 12685058227) (lf 12685058227)) (node (lf 53331750395921) (lf 765699906710355976) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329415253) (lf 1071960076413943844) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12550627475) (lf 7084234350616960499728) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 7600977398250670227520) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973286937) (lf 801728703997820940) (lf 5973286937) (lf 5973286937)) (node (lf 2072801) (lf 936852088532107314) (lf 2072801) (lf 2072801)))) (node (node (node (lf 22541666164743) (lf 3473729) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727112241189) (lf 819741997224149020) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 129756533358700) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 1062952875682791438) (lf 1892515) (lf 1892515))) (node (node (lf 774698310208405636) (lf 3178869) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449436175) (lf 7600923336363444011038) (lf 7449436175) (lf 7449436175)) (node (lf 114912724033677) (lf 122609506680912) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 936853186835775550) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295670917) (lf 918841537910636588) (lf 14295670917) (lf 14295670917)) (node (lf 93696104730989123407855638) (lf 105565196386356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322191048) (lf 747672308692598792) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443547861) (lf 9002812839971183280166) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357615247) (lf 7527091316375616405520) (lf 88521357615247) (lf 88521357615247)) (node (lf 1135012671898730668) (lf 8265069196502723313736) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1007643) (lf 747674507715854348) (lf 1007643) (lf 1007643)) (node (lf 3227913) (lf 130854501072952) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 1071971073140834384) (lf 1204359)) (node (lf 1008911880453079184) (lf 123154966773776) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105565935583390) (lf 116011094310920) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510321741) (lf 1062926485121597452) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370117) (lf 3408207) (lf 110511187370117) (lf 110511187370117)) (node (lf 3959791659) (lf 864791188308672540) (lf 3959791659) (lf 3959791659)) (node (lf 114912455614601) (lf 1099000915631702052) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 1062939682751217700) (lf 15638241477) (lf 15638241477))) (node (node (lf 711647915559436422) (lf 10939924496) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 63225610018867) (lf 8264961092519480180776) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912858300559) (lf 1062972121565462608) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413930598604) (lf 8560036937906308562980) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671546503) (lf 954870336271843392) (lf 10671546503) (lf 10671546503)) (node (lf 31339772715033) (lf 109963377180726) (lf 31339772715033) (lf 31339772715033)) (node (lf 729171) (lf 882808890184990728) (lf 729171) (lf 729171)) (node (lf 135256306680024) (lf 8781713119864653971494) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 8781713142954398154832) (lf 9463472261)) (node (lf 99517413531813) (lf 7526983234382605828120) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581245) (lf 950373879980359692) (lf 1581245) (lf 1581245)) (node (lf 778319) (lf 8781713105571002810380) (lf 778319) (lf 778319))) (node (node (lf 10403029131) (lf 3490139) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 13422362652) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 1004417077522071594) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 855777398426681386) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956877) (lf 107215269134364) (lf 9731956877) (lf 9731956877)) (node (lf 8929061901273753084066) (lf 6862999537914772619308) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465229) (lf 8781280757807751200776) (lf 5436465229) (lf 5436465229)) (node (lf 7315726417) (lf 9002812838871671652388) (lf 7315726417) (lf 7315726417))) (node (node (lf 14563877001) (lf 13826023502) (lf 14563877001) (lf 14563877001)) (node (lf 138001528627387) (lf 112162668904506) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827015) (lf 8781713103371979554824) (lf 1827015) (lf 1827015)) (node (lf 16980599029) (lf 7674701312056231444522) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 10134560903) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 102264782405656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 116009886548010) (lf 117111478853765) (lf 117111478853765)) (node (lf 8302034753247350751392) (lf 846770197963816974) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42333143932933) (lf 3178861) (lf 42333143932933) (lf 42333143932933)) (node (lf 15906349229) (lf 7527028273677414498334) (lf 15906349229) (lf 15906349229)) (node (lf 100344237589254090412032012) (lf 14966816824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 127554087092280) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1204243) (lf 1204243)) (node (lf 134702859460773) (lf 116559775957036) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436416017) (lf 1044923083607834632) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 8781505953182282924068) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1279072873654468620) (lf 927820693310242832) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9224227823600260169882) (lf 7822347334334842257472) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368537) (lf 936836692819181580) (lf 14564368537) (lf 14564368537)) (node (lf 16913268928) (lf 7674701316454277955634) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 40134926016521) (lf 3178821) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 1008893184392282140) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486430125394151096454) (lf 134155385176180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 7674728318260832927758) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3277175) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449600015) (lf 7600959365160463040542) (lf 7449600015) (lf 7449600015)) (node (lf 130306960629957) (lf 129757338894444) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1044942876427747396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087250788484) (lf 878307492533633076) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 135802505322675) (lf 113261777895476) (lf 135802505322675) (lf 135802505322675)) (node (lf 1008921229187940496) (lf 8560036922513145774088) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664461493) (lf 1044926379994841126) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 105014032031887) (lf 7379562399781945344016) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592315) (lf 8265069198701746569292) (lf 4362592315) (lf 4362592315)) (node (lf 1810635) (lf 8781397853597086302220) (lf 1810635) (lf 1810635)) (node (lf 3178765) (lf 936856480001851448) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 1071986461069115448) (lf 155653)) (node (lf 8191210140077751713934) (lf 7527172381168909221904) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341815) (lf 138552156323916) (lf 4228341815) (lf 4228341815)) (node (lf 2056415) (lf 7674611223571009454092) (lf 2056415) (lf 2056415))) (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 918826688060915740) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 1004400584444756004) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 8781695092272004923406) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789811215) (lf 3391869) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953428113) (lf 113260301500446) (lf 12953428113) (lf 12953428113)) (node (lf 8117504253868195217548) (lf 936853181668393022) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389500973) (lf 1071971071261786192) (lf 8389500973) (lf 8389500973))) (node (node (lf 2080579607) (lf 1008913531129298998) (lf 2080579607) (lf 2080579607)) (node (lf 855784546461073558) (lf 7084387493895012302902) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728659) (lf 8781415865796572561416) (lf 1728659) (lf 1728659)) (node (lf 1684411689229664310) (lf 1044938478783889446) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 1597579) (lf 3522845) (lf 1099008064067895404) (lf 1597579)) (node (lf 417827) (lf 819738698689249304) (lf 417827) (lf 417827)) (node (lf 175926223028280) (lf 1044957718224109576) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820701) (lf 1044938477039058956) (lf 6241820701) (lf 6241820701))) (node (node (lf 110512261243017) (lf 3375445) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204227498123) (lf 12214255644) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107668906181) (lf 1004407181648838694) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 91270202982438) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394254614662) (lf 878288798956634136) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 102816619602099) (lf 7600923341861002149928) (lf 102816619602099) (lf 102816619602099)) (node (lf 113813078204559) (lf 1099008066416705644) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 7010528450110397169700) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301641) (lf 13087801408) (lf 31337759301641) (lf 31337759301641)) (node (lf 94298575369917379513745432) (lf 8265096208204882935862) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 778263) (lf 7231979435594699227144) (lf 778263) (lf 778263)) (node (lf 16980599019) (lf 103365501976618) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 92369177608216) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 950352989393338382) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 855771899660582926) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3440993) (lf 13624270987) (lf 13624270987)) (node (lf 12684992683) (lf 13690830876) (lf 12684992683) (lf 12684992683)) (node (lf 13758980235) (lf 1071979318270083114) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 1071950180540858410) (lf 15503777959) (lf 15503777959))) (node (node (lf 10805715087) (lf 123156241842204) (lf 10805715087) (lf 10805715087)) (node (lf 31339638579237) (lf 9297978762848117375020) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223439) (lf 7010402333927667777544) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 1062939679261130788) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946378259) (lf 15033172003) (lf 1946378259) (lf 1946378259)) (node (lf 105015911276715) (lf 138550948364346) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023575) (lf 7010402336126691033100) (lf 2023575) (lf 2023575)) (node (lf 16980549853) (lf 8707908131370195288106) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981128999074) (lf 109961363914776) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412634141899923931268) (lf 14161510560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 8781451897892126474254) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3375473) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884109) (lf 98966650126366) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082885) (lf 134154579509304) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 107764757299268) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013756563) (lf 10603749406) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930803) (lf 7527091336166825705524) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573321) (lf 738665109437841416) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662517) (lf 8781587017975575740452) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302559) (lf 6715371526736136437776) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 116561118134336) (lf 139100906021037) (lf 139100906021037)) (node (lf 14564270233) (lf 6567779557548658819084) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 9003074055346641010738) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 1098982775300456510) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 7600977371862391160848) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691405495) (lf 123159530176596) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 8707664920497642422284) (lf 1728667) (lf 1728667))) (node (node (lf 92919001325703) (lf 3539273) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 11543085084) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754491495030974873608) (lf 122608164306980) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315693637) (lf 801730904363253796) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365067) (lf 3506557) (lf 87420906365067) (lf 87420906365067)) (node (lf 11544101008) (lf 123155906297886) (lf 11544101008) (lf 11544101008)) (node (lf 8707854109071898083468) (lf 1062972120357503038) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 1071986464424575084) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3691241495) (lf 13087719478) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220062870) (lf 7600923349557583544374) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12544308438262711230546) (lf 103363220275208) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880247) (lf 8707718977986822127654) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1089541) (lf 3473695) (lf 8707800055974254477374) (lf 1089541)) (node (lf 1466531) (lf 927825091356753944) (lf 1466531) (lf 1466531)) (node (lf 12953575613) (lf 1004392886252634124) (lf 12953575613) (lf 12953575613)) (node (lf 15101305045) (lf 8707718963693170966540) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793297612932) (lf 3490133) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1053936882281627786) (lf 927847081589604380) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035209) (lf 116009885696042) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 1044926383753330726) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898505) (lf 10939990040) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213615283) (lf 109962437656616) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191291231262545068174) (lf 630578718380752904) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131407344877774) (lf 846774597486788644) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10330573028832560988168) (lf 13422362691) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1531963) (lf 7527136375461634375738) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 8781505937789120135176) (lf 1827033) (lf 1827033)) (node (lf 1135045111048913082) (lf 1098971775351849002) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 98966247473176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 1004407180038225934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 6567779558648170446862) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 13825064988) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 122607492333618) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047028777) (lf 936846589766008882) (lf 7047028777) (lf 7047028777))) (node (node (lf 10805715085) (lf 1597468) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460663054386) (lf 109962706092076) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 5436448841) (lf 8781289765007005958152) (lf 5436448841) (lf 5436448841)) (node (lf 16846315699) (lf 936852087592583204) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 16912769148) (lf 10671579283) (lf 10671579283)) (node (lf 102816351084699) (lf 8265042170506912530496) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 738678309214519308) (lf 5973385241) (lf 5973385241)) (node (lf 16980353213) (lf 855781789896474674) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 123155503644696) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 116012436684880) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 882808890587643918) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787525) (lf 3482023) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449436199) (lf 7084387480700872769566) (lf 7449436199) (lf 7449436199)) (node (lf 130305886871693) (lf 116011631607876) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 130854501482606) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147957893) (lf 954855490918711336) (lf 12147957893) (lf 12147957893)) (node (lf 31339772698647) (lf 7600923348458071916596) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912724066449) (lf 8560027915313891016712) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980549861) (lf 765703199876530214) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777367054) (lf 94567664025616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 864795044787683500) (lf 8265060189303468556360) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 761883) (lf 7231862344203410636812) (lf 761883) (lf 761883)) (node (lf 3547567) (lf 114361826410552) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 1071964476071067716) (lf 1335429)) (node (lf 864779649745617040) (lf 113259361976336) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 864796144299327646) (lf 1004392885984198664) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224371956932425629850) (lf 882782497342423052) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92918464454789) (lf 3490125) (lf 92918464454789) (lf 92918464454789)) (node (lf 15637749897) (lf 1135006070465789980) (lf 15637749897) (lf 15637749897)) (node (lf 128106595147973) (lf 1044957720103157796) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 882795697656070180) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124972175) (lf 878301992559493136) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 7084369471799921393704) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 1062965523690389572) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 846768000416923684) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12282175639) (lf 918841539252813888) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813337) (lf 105565330604086) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443482325) (lf 1062924286098341896) (lf 16443482325) (lf 16443482325)) (node (lf 2007273) (lf 8781587019075087368230) (lf 2007273) (lf 2007273)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 8707800059272789360708) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 10200776728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581247) (lf 122608164110348) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 8781587004781436207116) (lf 16980353237) (lf 16980353237))) (node (node (lf 2885787659) (lf 3424599) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 927851479636181020) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 1004407181917274154) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 801734202898137130) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080250834952) (lf 107213658325020) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 133602945163411) (lf 9298167911833444024360) (lf 133602945163411) (lf 133602945163411)) (node (lf 1712209) (lf 7674476113383164837896) (lf 1712209) (lf 1712209)) (node (lf 7449976937) (lf 8560090981101837107236) (lf 7449976937) (lf 7449976937))) (node (node (lf 88520954929289) (lf 13691805772) (lf 88520954929289) (lf 88520954929289)) (node (lf 105016045559987) (lf 7600959380553625829434) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728711) (lf 8781587002582412951560) (lf 1728711) (lf 1728711)) (node (lf 1711436586065756252) (lf 1044938479052324906) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 2617319431) (lf 2617319431)) (node (lf 3691323431) (lf 8264961083723387158552) (lf 3691323431) (lf 3691323431)) (node (lf 125907840344261) (lf 1071979316391034894) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272273) (lf 7674593210272011567118) (lf 15101272273) (lf 15101272273))) (node (node (lf 24740957921293) (lf 3211625) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611185293) (lf 15033171996) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162573) (lf 1098994319501459506) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 12617777208) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14026940553) (lf 878307491057238046) (lf 14026940553) (lf 14026940553)) (node (lf 12148170917) (lf 9298086849239174463532) (lf 12148170917) (lf 12148170917)) (node (lf 5436448785) (lf 87970057486344) (lf 5436448785) (lf 5436448785)) (node (lf 68727329415221) (lf 1098981674178215972) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12550627467) (lf 83572547584016) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 8265060184905422045248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272277) (lf 103364831576076) (lf 15101272277) (lf 15101272277)) (node (lf 2072769) (lf 1062952878098710578) (lf 2072769) (lf 2072769)))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 13745036271621) (lf 13745036271621)) (node (lf 31338833174537) (lf 918821190502694940) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 129757338665068) (lf 15503843527) (lf 15503843527)) (node (lf 1990891) (lf 1071960074937548814) (lf 1990891) (lf 1990891))) (node (node (lf 918813498284261508) (lf 3195253) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228177935) (lf 7822284265248361283614) (lf 4228177935) (lf 4228177935)) (node (lf 130306960662733) (lf 127557510332520) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 1062953976402378814) (lf 16040943787) (lf 16040943787))) (node (node (lf 98966248243332) (lf 1135014320024813612) (lf 98966248243332) (lf 98966248243332)) (node (lf 93696104730989123407757334) (lf 109963242962996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 941365585509941392) (lf 846767998537875464) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547829) (lf 103365233541158) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282395) (lf 7822239221555506102288) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135012671898681516) (lf 116561655005256) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 104576584825608356753915930) (lf 846767998806310924) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260681) (lf 134153036005432) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 1098992670905106512) (lf 1335431)) (node (lf 1008911880453030032) (lf 138548129792016) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105565935550622) (lf 122608164077576) (lf 105565935550622) (lf 105565935550622)) (node (lf 8389402717) (lf 1098955282677432332) (lf 8389402717) (lf 8389402717))) (node (node (lf 110512261111941) (lf 3440975) (lf 110512261111941) (lf 110512261111941)) (node (lf 3020251147) (lf 918834384642424860) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147913) (lf 950352991003951142) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1071946882005975076) (lf 15638241445) (lf 15638241445))) (node (node (lf 7600770206283894702214) (lf 9664225296) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92484965266054652776169490) (lf 100066832859176) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405666967751) (lf 1071972723750453328) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135037413930598572) (lf 8781397866791225835556) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12282224791) (lf 1008911880586788928) (lf 12282224791) (lf 12282224791)) (node (lf 35737953542185) (lf 7822338321638029361206) (lf 35737953542185) (lf 35737953542185)) (node (lf 729159) (lf 936852085713534984) (lf 729159) (lf 729159)) (node (lf 2056315) (lf 801734195918815274) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1122437) (lf 3326245) (lf 1122437) (lf 1122437)) (node (lf 95119098552453) (lf 86871619387416) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559201) (lf 1062965519932293132) (lf 12953559201) (lf 12953559201)) (node (lf 778271) (lf 738678309348737038) (lf 778271) (lf 778271))) (node (node (lf 11476770955) (lf 3539291) (lf 11476770955) (lf 11476770955)) (node (lf 1351139264859291684) (lf 927853678659469340) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1663051) (lf 1044951123436044330) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 882798996190953514) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059469) (lf 109964249595932) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 7084360466799689891884) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 720654014831771656) (lf 44535523155985) (lf 44535523155985)) (node (lf 202317522370664) (lf 103365099323428) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 119307817394313) (lf 1008922877850550356) (lf 119307817394313) (lf 119307817394313)) (node (lf 103916399648939) (lf 8265069188806141919290) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023647) (lf 720654015100207116) (lf 2023647) (lf 2023647)) (node (lf 16980599021) (lf 8707718980185845383210) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 11208302727) (lf 11208302727)) (node (lf 100616656707719) (lf 7379562404179991855128) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377247941) (lf 122606956314666) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 7674611224670521081870) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 3244397) (lf 42334217805837) (lf 42334217805837)) (node (lf 15906218125) (lf 7822176178857304195102) (lf 15906218125) (lf 15906218125)) (node (lf 100344827885064449117683724) (lf 122608297689144) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638012073) (lf 129753110380600) (lf 15638012073) (lf 15638012073))) (node (node (lf 1237139) (lf 1134996726899245086) (lf 1237139) (lf 1237139)) (node (lf 16443220149) (lf 123156845821996) (lf 16443220149) (lf 16443220149)) (node (lf 6510223377) (lf 1062937482117349384) (lf 6510223377) (lf 6510223377)) (node (lf 13724936101522781798452) (lf 9002866882067200196644) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 156136825397274) (lf 1008885487810871312) (lf 156136825397274) (lf 156136825397274)) (node (lf 106115557187765) (lf 8265069192104676802624) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101272265) (lf 1044923083876270092) (lf 15101272265) (lf 15101272265)) (node (lf 3162371) (lf 9002866889763781591090) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926082057) (lf 3195205) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 10603446300) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 1004393987374891044) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 8560226076996030562318) (lf 1990819) (lf 1990819))) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1360147564766511118) (lf 8265042151815214858270) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 121509793800333) (lf 130856045215854) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1062957274937262148) (lf 1941613) (lf 1941613))) (node (node (lf 116560313335940) (lf 12080930868) (lf 116560313335940) (lf 116560313335940)) (node (lf 100617327796375) (lf 8265096207105371308084) (lf 100617327796375) (lf 100617327796375)) (node (lf 696403) (lf 8781397851398063046664) (lf 696403) (lf 696403)) (node (lf 139104664330421) (lf 1062940778772758566) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191075032088930599054) (lf 7527136352371890192400) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356244511) (lf 113263388508236) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 6567806579146423091212) (lf 2056413) (lf 2056413)) (node (lf 3195149) (lf 1062957271447273528) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3375377) (lf 936853188714823742) (lf 90119)) (node (lf 88521357598865) (lf 7600959357463881646096) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638576148511) (lf 116562057658446) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 8560054939110678544396) (lf 1826971) (lf 1826971))) (node (node (lf 84122371432583) (lf 3408201) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402149) (lf 1008898681950502940) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 116009483042852) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 8781713106670514438158) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301739535) (lf 3416479) (lf 5301739535) (lf 5301739535)) (node (lf 12953395345) (lf 8265096195010743402526) (lf 12953395345) (lf 12953395345)) (node (lf 8707800064226900869260) (lf 950373883335802942) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 1062977066146562152) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677910023) (lf 12214255651) (lf 1677910023) (lf 1677910023)) (node (lf 1107989974220161190) (lf 102266795671606) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1744981) (lf 846774595607740424) (lf 1744981) (lf 1744981)) (node (lf 2023667) (lf 1062952877293404198) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1335443) (lf 3359007) (lf 7674728344649111994430) (lf 1335443)) (node (lf 1351843) (lf 864774695634042904) (lf 1351843) (lf 1351843)) (node (lf 21475369022) (lf 1004380791624548364) (lf 21475369022) (lf 21475369022)) (node (lf 8389369933) (lf 1062952875548573708) (lf 8389369933) (lf 8389369933))) (node (node (lf 6198790635083801870468) (lf 3391829) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167022219) (lf 864793387331960860) (lf 129205167022219) (lf 129205167022219)) (node (lf 119310502109321) (lf 950373881725190182) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 103365234393126) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 864780748853870616) (lf 1187857) (lf 1187857)) (node (lf 100617462112403) (lf 8265006128515753967656) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532717199) (lf 720652915320127496) (lf 131405532717199) (lf 131405532717199)) (node (lf 909391) (lf 7674611236765148987428) (lf 909391) (lf 909391))) (node (node (lf 1261038683667218440) (lf 1008916280780783688) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11511056563710617616424) (lf 116560447045686) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 581655) (lf 7674701293364533772296) (lf 581655) (lf 581655)) (node (lf 16980598971) (lf 882798990016839722) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221601413) (lf 3162411) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 6715389545532692463640) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1004396184921784334) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 1044923084010487822) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476885643) (lf 3473761) (lf 11476885643) (lf 11476885643)) (node (lf 11611234445) (lf 954876376337989660) (lf 11611234445) (lf 11611234445)) (node (lf 15772278987) (lf 1098994318964588586) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 1098971778305130538) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940559) (lf 123158389325852) (lf 14026940559) (lf 14026940559)) (node (lf 64325255864371) (lf 100067101294636) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412305) (lf 7674485120582419595272) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 1071946878650089508) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946378251) (lf 15033720928) (lf 1946378251) (lf 1946378251)) (node (lf 105015911276699) (lf 7527172407557188288576) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002143725928598) (lf 8559928838321111941132) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549821) (lf 8781695107665167712298) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 11208417415) (lf 11208417415)) (node (lf 1035920284480454790) (lf 112160387203096) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670170696942895236) (lf 14966816928) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 9002812826777043746830) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 3408241) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 7084369466302363254814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 134155384815672) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 114361827065936) (lf 7449960491) (lf 7449960491))) (node (node (lf 12147957907) (lf 13087522846) (lf 12147957907) (lf 12147957907)) (node (lf 31339772796967) (lf 100067638165556) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858284177) (lf 846766899026231304) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664576213) (lf 9002947946860493013028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960965571011592206) (lf 7084306408210998558736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115557138605) (lf 123158187999296) (lf 106115557138605) (lf 106115557138605)) (node (lf 1777817) (lf 738667308461096972) (lf 1777817) (lf 1777817)) (node (lf 3326211) (lf 9003083062545895768114) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 936856487249707076) (lf 1106053)) (node (lf 123705863954577) (lf 8265060158517142978576) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691405471) (lf 138552693194836) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 9002812825677532119052) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370119) (lf 3375437) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342749833) (lf 819754091852234780) (lf 11342749833) (lf 11342749833)) (node (lf 99135754527527676485877768) (lf 1004407181514620964) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693605) (lf 90170691354660) (lf 7315693605) (lf 7315693605))) (node (node (lf 113809185431691) (lf 3539325) (lf 113809185431691) (lf 113809185431691)) (node (lf 12886311056) (lf 138549069316126) (lf 12886311056) (lf 12886311056)) (node (lf 1695823) (lf 1071979319612260414) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 1099008062188847212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893331) (lf 12483584058) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879364) (lf 855758700152291336) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781943) (lf 9002866883166711824422) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3490079) (lf 8781587032269226901566) (lf 872488965)) (node (lf 1351717) (lf 954846689523630104) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 950352989259120652) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101305037) (lf 8707745985290935238668) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379454317793767399558) (lf 3539285) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633913990596238000266) (lf 954868679756480540) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668906121) (lf 116011094589482) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 1062940782262845478) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361882121) (lf 10201096216) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602810945683) (lf 112161460944936) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125297806) (lf 846753704886501384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040935630) (lf 7010564478907416199204) (lf 16040935630) (lf 16040935630))) (node (node (lf 1261056277933662216) (lf 13423370312) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 34638576115755) (lf 7822284280641524072506) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 7674728314962298044424) (lf 1777863) (lf 1777863)) (node (lf 2072701) (lf 855787294702420010) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3359023) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 6863008534118911098904) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 936826793389326350) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 846766899428884494) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 15944059559947) (lf 3260771) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915460059277) (lf 1135023662652096540) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 116011094655026) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 1044932980823097394) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114909770817677) (lf 878300893987373086) (lf 114909770817677) (lf 114909770817677)) (node (lf 1387172460663054372) (lf 8265060173910305767468) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 44535388905489) (lf 738678308946083848) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 1044938478649671716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579275) (lf 16913031292) (lf 10671579275) (lf 10671579275)) (node (lf 138001260109995) (lf 9298059838636526469184) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 747685508469276684) (lf 6510288969) (lf 6510288969)) (node (lf 139104664527037) (lf 936846584397103154) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13745036271623) (lf 3408193) (lf 13745036271623) (lf 13745036271623)) (node (lf 31338833174565) (lf 138548666662936) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893181639) (lf 122609506451536) (lf 13893181639) (lf 13893181639)) (node (lf 1990887) (lf 936852086116188174) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 3506545) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228210703) (lf 102265185058846) (lf 4228210703) (lf 4228210703)) (node (lf 121510062301381) (lf 122608701374532) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 134153036365940) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295441541) (lf 11275624488) (lf 14295441541) (lf 14295441541)) (node (lf 65424767508519) (lf 7822284277342989189172) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556881) (lf 8781388844198808289288) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549845) (lf 846774597621006374) (lf 16980549845) (lf 16980549845))) (node (node (lf 86441664369572064459407374) (lf 98965710602256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9298023808194401697964) (lf 112163608428616) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1007691) (lf 7674584201973245181964) (lf 1007691) (lf 1007691)) (node (lf 3178761) (lf 127555966140472) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3473689) (lf 1044949475376562256) (lf 1597573)) (node (lf 1008894837821472912) (lf 116557896908816) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105565935583414) (lf 950352988990685192) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810525) (lf 936825693676175372) (lf 1810525) (lf 1810525))) (node (node (lf 110510650499205) (lf 3539277) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044928033423917192) (lf 12080021532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514274869385) (lf 1062972118612672548) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906709733) (lf 936838893184614436) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124955787) (lf 878307490117713936) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439284441139) (lf 7379517376979811090472) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 1099000917779185732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 7010510435711887654948) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546515) (lf 927847087293972544) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558569) (lf 7527172402059630149686) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443416773) (lf 1071931485487300616) (lf 16443416773) (lf 16443416773)) (node (lf 2007257) (lf 8707908129171172032550) (lf 2007257) (lf 2007257)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 8707908152260916215888) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 6198817661073102192664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575585) (lf 1004407179904008204) (lf 12953575585) (lf 12953575585)) (node (lf 16980353229) (lf 8707908114877520871436) (lf 16980353229) (lf 16980353229))) (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 1008916274136809500) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 950367284923760682) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 93469226237994) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724190736521) (lf 100066497314844) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213598867) (lf 123156577386536) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523156041) (lf 8559919828922833928200) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976913) (lf 8707664933691781955620) (lf 7449976913) (lf 7449976913))) (node (node (lf 10805780617) (lf 1008919579315667022) (lf 10805780617) (lf 10805780617)) (node (lf 105016045559979) (lf 8265042167208377647162) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023635) (lf 9002947931467330224136) (lf 2023635) (lf 2023635)) (node (lf 1711436586065690716) (lf 1062952877561839658) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 2617368583) (lf 3227955) (lf 2617368583) (lf 2617368583)) (node (lf 3691307015) (lf 100065759117336) (lf 3691307015) (lf 3691307015)) (node (lf 112713432342661) (lf 116009483894820) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101272225) (lf 8560036925811680657422) (lf 15101272225) (lf 15101272225))) (node (node (lf 42333143965709) (lf 3309929) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906218149) (lf 16912449564) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 1099000916571226162) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 104464342564920) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027071633) (lf 918841536971112478) (lf 14027071633) (lf 14027071633)) (node (lf 16443154611) (lf 113261241024556) (lf 16443154611) (lf 16443154611)) (node (lf 6510223433) (lf 103364831543304) (lf 6510223433) (lf 6510223433)) (node (lf 68727329300565) (lf 7674701308757696561188) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 837756402512576650) (lf 756683904920027152) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150619963546) (lf 9298077853035035983936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368585) (lf 855771899526365196) (lf 14564368585) (lf 14564368585)) (node (lf 16980385985) (lf 1071960077353467954) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 22541666230281) (lf 3522881) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 927828389891653660) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 130856044986478) (lf 13893165191) (lf 13893165191)) (node (lf 1925315) (lf 7674701296663068655630) (lf 1925315) (lf 1925315))) (node (node (lf 7527046280383705464964) (lf 3277173) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600039) (lf 8265006123018195828766) (lf 7449600039) (lf 7449600039)) (node (lf 121510062301325) (lf 127558315638888) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846250155) (lf 1071961175657136190) (lf 16846250155) (lf 16846250155))) (node (node (lf 116558434287748) (lf 11544059948) (lf 116558434287748) (lf 116558434287748)) (node (lf 105015642841255) (lf 112162266251316) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322190992) (lf 7010510420318724866056) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443416757) (lf 855775192826708006) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357582479) (lf 100065222246416) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 123158724870216) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 7674593209172499939340) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 936853181466918968) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 1062977068025610344) (lf 1597575)) (node (lf 303139) (lf 711652306021744664) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 1004407179635572744) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 855787292689154060) (lf 6510321693) (lf 6510321693))) (node (node (lf 92919001391241) (lf 3457359) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884532266470469812234) (lf 927841584031383580) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311039013061) (lf 122606687027238) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443613413) (lf 1098968479770247204) (lf 16443613413) (lf 16443613413))) (node (node (lf 927820697673220230) (lf 13087408144) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 92487031319406406334308386) (lf 8264979106917989695528) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858267791) (lf 1071979320820219984) (lf 114912858267791) (lf 114912858267791)) (node (lf 1067481769849749676) (lf 6567806592340562624548) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282159239) (lf 1008913531800387648) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 112162400469046) (lf 35737953542169) (lf 35737953542169)) (node (lf 974937) (lf 1044938476770623496) (lf 974937) (lf 974937)) (node (lf 8389615723) (lf 846774597889441834) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 125905692598437) (lf 6641584554839210524696) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581217) (lf 1062972117002059788) (lf 1581217) (lf 1581217)) (node (lf 1843423) (lf 747685508603494414) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 1351139264859291660) (lf 954875276826345500) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 5302231115) (lf 1062965521945559082) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 936842191719497770) (lf 16577847527) (lf 16577847527))) (node (node (lf 88520417992841) (lf 112163272884252) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929061900174174208146) (lf 7527082324569524437036) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412361) (lf 6124958618387998687240) (lf 53331750412361) (lf 53331750412361)) (node (lf 202317522370640) (lf 855774093315080228) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 972865490711134344) (lf 14228414548) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 103916399648923) (lf 113262180548666) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826967) (lf 6124958620587021942796) (lf 1826967) (lf 1826967)) (node (lf 16980598973) (lf 7674728333653995716650) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 13355786375) (lf 13355786375)) (node (lf 127005875314855) (lf 7527136356769936703512) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 122607493185586) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 8560054940210190172174) (lf 942183) (lf 942183))) (node (node (lf 80999653353768227677749252) (lf 3309933) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 8264898036627138740254) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 122609505796152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 130852622024760) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1269907) (lf 1135014319085289502) (lf 1269907) (lf 1269907)) (node (lf 16443154597) (lf 138550008840236) (lf 16443154597) (lf 16443154597)) (node (lf 114912858317001) (lf 1071944681372106760) (lf 114912858317001) (lf 114912858317001)) (node (lf 13724904574675183108148) (lf 7674728330355460833316) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1279072873654468620) (lf 9663905808) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115557187757) (lf 9298086860234290741312) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843417) (lf 1062937482385784844) (lf 1843417) (lf 1843417)) (node (lf 3187075) (lf 9002893911361545863218) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79790579942186610048679940) (lf 3227973) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 819747494782369820) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 950352990869733412) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 8707800029585975410702) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 1360147564766478350) (lf 109961766567966) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 130305886822541) (lf 130856850522222) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501035) (lf 1071964474192019524) (lf 8389501035) (lf 8389501035))) (node (node (lf 116560313385092) (lf 13087703092) (lf 116560313385092) (lf 116560313385092)) (node (lf 135801968418983) (lf 116560312827956) (lf 135801968418983) (lf 135801968418983)) (node (lf 1745107) (lf 765686707202113544) (lf 1745107) (lf 1745107)) (node (lf 134705544077493) (lf 1071947978161717286) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8191210140627843104918) (lf 7600923328666862616592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592311) (lf 116561923440716) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 765688906225369100) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 1044949469739221048) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p40502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b46d3912f1af20bbc85b437f9b3a0b146c1822d0e9605841a9833f1bda0ed41bf909ea28306441bc8414a2771a6c22184a500961192892c22d227542de8998d46a1471ba417348e1a14635e485b806311c244946ce51338d7a0a2c86c48e19b2208b425d8d6b04da09f44708266a24b44cc6c182d91a6a02d425d8d6b006a0b6c6d986e50d1e0acc6c8822d043e08d4419883511fe2404423885f053e0eb48928da7080a0fec0b09141216a36dc1a583a6a28336441a183a6a24b0b6c6d990a31af242dc031822d06ee098c135828b0d8636c439a8db4a16f428c6bc91252266360c6a382f31b6a42be361872aa14744cc6c1912f214642bc85b8d58a27f0314292811b227b01842e3513b82c20d5c85a5139886a0c42892d1251a6a0b646ce5125a27244946d95139a266360c05a84bb1ad600d406686e10cda0acc116821f0dfa1a3c1739139075a0ed414f8da7109223e441b823505de0ba41368d4721b235e289cc2b32266360c25d80cd0dfa0b9c0b08d6b0d1e02d401a86e10cea19b46c8822d043e0cfc1a0834307ce0d8c11c8833106a23fc4808d59108e217c14f91391b4e0bbc17483fb1a8e35e486c826d074d44e61bb8d7905d6351c85bc145216d44de3c591358bc61b743cd5133858a3672898c0c3055944be1748da6a25b110426b8450a257133c07051298c2a02fc27580faa24f1f2c1fa4883917e220a869c4bb1ad60ad4869512585b63672891c6630e55448686b8832a23f03ec88ec4ed0a02185288dc471097144661398d78a22f058488ac04302e9444e2758614a2231ac4367510f817a0aa2886c4fd0c29442e372870aa21311f4367510788e600aa882c0b501c5440e2eb85c6a203012c2cb817ca1ff129436f50fd80d209a287dc6c50b8d41fe025907ea1f31ba438e50f783aa074c01550f582c205d23fec9010ff943ce33a872a8fbb1f7400650f183a60f52877c6f521db1adc39550eb84420d9c18f47e18fc20032874c6a30e39439e37b861488d3110c27f8468a1cb089c024835904a1438e27d84e90c29215647f88548fdb1fb440c50e18c1e142286fc44308d1437603485c6a1b71adc36f48f791c623da16fc227008a0b7c12450d980c6099a470c6bd1b611fa63f488e0a1af23fc41f50d5844e0134354824e91a719843f488d2a1a742a46c150d18e36433e37586ed0c294336374872aa19719fc01582610cfe00ac3c790c9833e0e32863c02105420cfa862c2832183089c861824d0cc6199486050c3801e0044133866d055942fe37782aca13f369c1748d7886a3089c1a8909ea17b110c02686a908c9429e221804d0d52119a852c127061d2cfe47f88468fbf351c0a2830e897742f411380490fbe36cc351824d04a20a0c148834306aa0d7c6bc8db11b1236dc34284bb0f5e1c7437486ef1b6a0bb46c147dfa17e1f7a25dc745044a12ec6c847df8fbe34d402490bd044e09241418d79167e360c85280f3029a3562852c0b921452cfe85e8227207e1f7c69a80bd05591f7e37e8049217a089c0668b3f1b0642fc1288249214e199c34e86a90d4e0a0c6d785071b3a135c8528d911af236241b390c316c912ee1368283052235e46d883670eba23cc3ef883f10aa12ec0048320a1871e2c1c585b30f354306133801905592cfe15c8b3f217f0d646ce4b3f819a1bf402490bd1b22089c12882490cce1a7435486a7050636bc6db84d71b3a141c59f83471b1205846f6833f0f160ed43cd850d8b660e32283c50d0bf6141a85ec2d31b3942ee2628508a173179425c50b783f2085246fc70b01c6237c400c8bf100121fe3ff88f910fd42d63a4833ea167089c02686a9049942c618790af88663562856c8f9106d42ae37c80c9055d42a61de8d9ca14f012412886670d4e36446db83471b3a3624852c3bd02c20cfa851c2eb1a8d428637a82ac91b7211c47f88daa13f0ed419c833b0026199c12847238c5a175432d47218e421994391509d900e048e48888268243048400c8122940f281c2ad854d2139281e84f909d0a76281a84fc5550a922faa84eca0d0a82281284dc0c90c29426606186ef0561425e3748732911723b444550958c7e17742b8865aa12718fc2bf85d50b8d424631f8561098214b2833c64120cd129625284950b8d423e37a872ca11b0f141a086750561422e37b82aca11341f4394508787b242163d587a90cfd420e82d82052103073c01544bb8d62096a25ac4bb0b5e12d283fc4430b2e1a94234507d8de61bc430a507b8bca06fa83cc8c320ef241c4535075839e032a839c6250b16076c838c8a911fa207a837c61f03b61924836c81d20d7241c46148a1844e08a414b47eb8fd62282834c64108de13042af852ca0cf11bc298506588de18fc2b2852ca0c71e9c3e847318dea0ac2397c7310cda1cba830c8271222204282fc5e7037d41760e483b087a71be430a43d187a6184c1e8505b832e073410250598e1a1c4c33f50578aaa035c098504f8c7a070c82750558e1e1c5433f505383a207fa828c39107f20c5c1b9504f88024122826c7390e6e407a825c6390b9218643255049831a07a2823c61b0aa6136a822c6390aba174432750438c3618e42a990418ba2191a05fc0bb017e185281fc6790cca01241284ded82c20cf26b4c21f046934ce6b48035006234ca6b4cded005e35a281ec04301e9) (q (ReplayFast.packedGroup 6 0x489e31285cb2275489606b8ddaa32f190c2378567232d488e076802aa44315f42c551fba3f610aa90fd0d310dd4876099888911fa202a90dc899100d476e31491daa433084c84a52178c4a44ea90ac22706c1484e0248176a417482c1b047e5801a22fc3f252118c3e070c418c63d1061428611590a0a41f06140d5520d83aa131430a458d8afa1632905c0490499412631e9048a413434c4044f8f8c523e3a456c8cb1159203e43c880ea40f469440552059b7235bc1398d7c9133244444c52038d6e1ca2900c7a707c645aa85fc03b01e506be11590be834f06bc2d081a6a3ff217443651fd8be617ac0ee51fb835647e68d28870a3ef16842cf8374a32b15fc8ca51f581ae14f409851f3919a21dc21548eb91da23aa7c7c0d703c53dc67b88f8f06923c5a8f8c1892351166622c8598a3df104c8f09157028a08728f6c78b071947ae2e681aaa3d30644321820703fa06fc086816723a1214e43c885290a323b4428519f8c7a467a8a7c4252156453a8c8c63d0206464421351e7a2a221ba8f2c62b03ba460c0d551e382e605ac01551e18c8606740e88204a3bf170c2e08388a3bb18d43e851db81ae076a8ecc4c10c294576308850a91934574464438782da00aa1c2c3850b8a0e1a8ebc823119624328eac5fd0bfe0f528abc64322ad474e050907aa3a3024c043802aa39f15f4225858890bb244442e48b1922222c42d4487790f221da44fc8ed113d473603c81aca3970ffc2125049881641228e4c0d71bbd471e1fc8424a38b0c5c82e46478b9e155c32351c3822a41a28e0c325071546fe2c18614a37b1af436f51bb817e00aa8dcc5a7035146de03c81a8a36b1a7412551af8c8646ba8d9c5cf0ab219228d8c5bd0b8a46be2079052a2ab187c8aa517590da21d448888cb104e23248ba81e8906345540c288cd03d221e441851ad9daa3bbc1a58e90a35718bc2b7865aa353187c2e891550356469e46291a591fa20528d1c7890f0e19fa482c907120a1eda8d0c86d10ea24444658827119207a42f6864aa33f42c40f4519d8e6a3ba28b4d169104d466e02181752333008407d482f905e45768ae8426a32f0454296519588a616628c9c563098214128c8c87521fa07aa8c7c6970e3946362bf8598a317232c464518982c20ce28c3c1c903b946160ee9183a1a6204a8c0c1c3030a36dc0f45061a0c206aa8bfc185229d45f61fd8426a2f70fdc21340b188e6171a057c0af001e02c28bcc6970dbd45de31e810303d945d62d0864aa2e71d943ba867ea27715f489d5171864a0f428b7c7a10f6945b618b8fd0a2d70c941ea4373872a0dca8b4c9111181459e3218411033a07fa8b2c1cf021a07f28a1c5cd0afa450a8b1d04b22c310948afc8c922bb232c43a515b8f1606748acc3250711455e209819d20a545562e8864a90cb072c3d0863d031a0c5c20383b110ca241c41481e8a2a711bc25c5151920e24128a7c63d07fa072c0f4514d921222a42c6514b9186412a8a4c8ad119624343da48a78922221e4538907110d451e835904a915323f445451458afa17242c690792095450e2c681ab2283229c4838812a2771634897c8a911fa207c0ee506ba0d62412891c57f0ee641f433f510f8ec21db433f50fd919620ba87dd06d03b9434e483881ca16f100482790b1884a42ae413891110d942a60e1904f1b6f07746d9c8271222206a6d7c19120a5132e26586148e4718fc3914d83839e07fa11ac039046934d62649064907f020c41f88ff0fdd308e37a872a8d8b08a436290fc98431e2487d4b3d8cea19e40b2833e967719e4336805d04cd238602180fa91bb170c259484790aa20ca41bc6970e3d1b9e10f831d000a08e21f7c13b01e50dfe1b183a681fb0fbc07e88e111b903f625d8d6b167634d401a80fd07de0dfc10f8b3d075a0f148698d83046602d4419883711fe23e442387ff053e1b8437286e71b6636d461084cf01c2049c8584c21a2461c7a59ecd9d07de10b41bf822d1842308c1f98d590f7e1f3459e8d8321560aa46a3c0c70c292cf625d83ef06fe0c2c6d78b3d052d2cee1f7822d06fe2cec8878d831b3a10b46db8d7905d6351c09d830e9b6f0fbc59d8d9d085a2cf61bb841696770fbc470c3b51b3903f61f78d91097635ac137827d1af242dc6d840f981f2004407e43ef9b6e0fba3efc5e30b8d0fbe1f78d831b4e0dfc6ac82ef0fbd0fbe8548d9d1b4e23741bf83ef06a62cec1fd843b16790fbe1bf822d11c236cc1a983eea13f1bbc15543ef88761f2c1f74db7887e3562470c4bb11c235aa6d7c30f061605141458d4705d635e2470c2b70576360c8878d3491bb364425d8daf1ad50dfe6c884bb1ad6087c15988e10346367416282db05b2360c6d98d350d1e1b9401a80b506fe36c413e8235106620d447f8901108e217c14f83ad11ba369c20283fb074a36be1a591251b6d23766ce82c51b060b6469a80b5056612ec6b5821f05b636cc37280350d1e36441bf8db104fa08d441988ff108e0a7c1d6842d0e6a36d420b841b0e5e0ddc6bc829705d644e408a8d4686ff0dfc6ce82c51b060b6469a84bb1ad600d416d8db30dca1a3c47082b31b22087c6108c23213e0ed421690b71af209bc11a883711f223748a0913b1b5e135c897513ba276133c897c70b0f5e0d4c1f850b7845a0ddc35e828b04c9427e6ce82c51b06) (ReplayFast.packedGroup 6 0x2224248528fa51e4c528dcd1b9091d4c56311875b0b194c4e307850a88b3175c3b9845923194c4608181e6a61f137c986c89310414c2e36e86d908c94c2602c80a8a0df0414837530781524c1600d8174a607227c41640b180c202c2980d2330c294bfe3a8858ca5fb010401d8506a5f718a4869889103b617c426d52f9808603ca97bc4c30cfd0ca63c683290e9d4bd605f80f6a5e7074419291e107aa0f443d59130a5e30f3c30a52ef83a20812976c03d01514bae0108174a5d3030c85052e79056227483752e588d64242971c5a709154b8637e873ea5bf11bc29652dd820e3a0296dc1290a294b662628504a5af11b428a52d58082118a969c69f0f354b4634f871ca59f130c30a508d833e4232966c1850386079a965c1231182192a964c61f0c96070c963c8c10246079a930c0a30bc61b7493052c5a44241dc461864aa587112c91084d92583224c45552bfa44241dc4618648910f1884225888724414af63f588eea577057c0fe52b9832e00aa95bc203256b07f40e88416a56747f43da52b18e061cfa957c5d106414ab6036848aa55724243da52a98d921e6a953c6a508c94a966c483451ad54a8e260852aa54312fc28a529f8be2145294ec6891ad141e632490790b194a6e1fb8204a5331f9445c529781fa12ec1b052958d361192949c7350a254a46315916ea51f45040d450c984ba4322946c04d0d520942945c4bf0a254a261aa828707154a1e86988d0a4df187c9375285864a0e12941c0a30dba495425c52818c8a1f6a93fd18d02e6119293ec79b08921b24244527b89b249e62f787b6a4ef012c23247e38fc6038293ac4c10a59498e2f186dd096e49562e0879aa3671c9c28c51a98dba12d28d0c69b08c11f8e3f187fea3031e2c3cd47e181061f843f8517588de12c28a2c795231941061cd9040a25b067c891c05f0b8d431e3bb918ca18711748c6509f8dfa1eda846c1990055420e29d8703111f13642898899111d41ce3b19122a0df18ec93149118bb64952483c39f23f52406374871e91ff18e48d448fd8c72468247dc63d230123e631c917491eb190c84148ed8afa41ca471c63920dd236630c914491a318ac0ee48cf845a4232465c639236508d634a8234917f08ac84f48bd8d1a44b243cc023218d193e11590c283d718f40f543218c72193a112c22506410c7e112831e86470894191431d844a0c7214fc223053d1136220844c889f110422744518882114211cc21f0471145631d85148b1315f42c4458f8afa163a326c6390c9907be31e81ee83cf18f40f341ed8c7a07b228cc63b0a31144e31d85128a2f18ec28b4237843e08da119c21f046521a643c8868916f232c45b48239196208a3f1c8f90fc51fce47c87f28fc324043f048bb920223d243ec90110f920d64808834912723b4449484d91da2132406c8ed101916a647e85a89167241c4594891920e224242dc90710b5212e483884a916b244445a48639222218a427c911109d21ae43588d8910b21ac44247f7917e1fda3c2c8e30f09218647188608fbb23fc3ee480591fe20123c2c8fb0f09198646786609173234433045f5917a17d245bc8bb0be922d645b85f4916722e42fa45a9916a16a23f3c8b30b5100363f3800c8fc71f8c00652738d62096e110825a8c8f18e43235271831a07a631e81e8a4df1744324c6390c9146562eb8633232949b60c881fe8b3318d42cc51ab8c7e46aa6c1c6431b05462611691889b5f190c6d75131845644c286cc22921b142661159098a16b08b485a508b8456422a398c22b0e6109461138250849f089c127446188861182233c44308cd1d3e2c1874e8497089c125424d844e0932124c227049109a6114826884d708a413542a984560aa232dc63f0cb5099e114826684cb08a413242638452098a266c4470999118e221846288cb110c232452d8c8214b223dc44508f50ac611582b0855708ac15542af84560aba156c22b055914be320852e8a57190429545318c8214c2299c6410a6535ae25d8d6a9b1303f46c4433f845a0cfa1a0c22d06810cf6116833c867308b419c433b845a0cea6f6c22d1bd949ae0ca905e8407190c10141fd8c8607f2829c64320a507fe32181fe8403190c100524d8bba49328f0c41323c144ce1149132a18b0b0c862505b8c86416a934c041014d499e0668134840b190c102526588e2171a931c1e70be21452930c46f0ace12e2820c1890ba218e40d691a72081497e2608508a4bb00ec053525b8ada12ca2ccc57f0ef2166292cc64108de171a92bc7510f3549560df816923a145963219164a4a712742e35251882606741c4524f897a0334284514d8eb64532926c63f0c5e15ac32d51f18c720e6c8f8524b83860772924c62b230d44ee3ad913aa48f243444ac8cb112945362be862b22994916456890ca29b45343da4887910e12228aac63922a9490e08681110055209e4888827209144ee315913a8c9718e432552418386412291fd185034d48f6260862f0ac2140a91dc20b22ad48e631f820b1b5d48de31e818503d148d63129186a36b089c8da52338f4a1e8c33f50718bfe184c3e8488991fa22222c5c57d230e41c42c55231884248be8fc81aca45b174c0d6481d920e20748c34815902a23f44388424a457487c21048199032122c43c888c904b21e44125229872e472a42bc8f910ad))) (q (ReplayFast.packedGroup 6 0x52b6320872ea9571b0c86c54a9806a08caa53c1b3280952960188d68a94701a4031852ca9431bbc1649130a93f00d46b4549d8106526e44287f8a933178410991aaa92f1c9c2a28516a92b1d2419e5449807604dca244beb8aa22faaa49c53b0a822fb25f5c5450aae2faaa48c6e90e3551de02d81b328ed523e2ec86350ede4632a46c11720e94c0631b9300a91712a434d804108cd16262e585888a7f173c29f8648a913057c060802aa88b173ca2254878b9e0c82a42c19d0822083410154838c3e45843254f7b8db21e6a78dc74521d5364e020869b095211926bdc6ef0d460b3438f4d6d9af63d0c78d82751ad935ee6c9826f04f635ea6c9cd9304e23deaa40c8eb118d51fe31a863721bd51f600a802301e551ee00980f4a8f3356c75682711d3151de01e80aca8eb3e7c7e882e91edd51867a682b51c4538060b083409bd351d4a308e01056e37a2a30c2b928c151d67138f51056a3edaa39c2b9203151c609d81510a5951be008802102ed51b6007801b02ed51ae0f980c1023551a60db80a6936f1a8c12649a7934e15044db50798b9241e2a33c80f1199519610481fea8c7035c09a49f381ba03544f9546185763c8aa2fd06d03bd517637a82aaa8b74ee48c34fa184aa3a92706c28f0491209e30f81c32496209c40d4dfd9bfa3e8415b82b51c193e8679b82b91bc937f67d08f1f057637f2a2cc02102f9515e05f92f8a8ab010c0be534d8c5203740f041e38d864d320ecc1d90bda078aa29c5170bd21922a28c61b0c91513e30d85510c91513608c81170055512e0239449817203d2a23c6650e59511630e8648a8871754316943da87a4632a20d183249150fe8c68161287b012c0ba543b8bfa17fc1eb5439a0b650dc10288f50c2211dc29654378b86066c2969435899200aaa19c5310a5e170c3088204a487508c921531f87ae4c7c1e85243a48650c6a1182030402066c8404095812a022401553f9808a4fe2a17c0b9023d50b62e8864aa85721ac41e54298c1e140aa13c1d104014e862d985c3096d49c69d09270a84b11dc089852ca84707340cb81fea8431d6c46c541fa7161132a0ec197235d23fe0c288fea79f034c9e7541b8a4215daa0cc18911fd505e01d80f4a82b14e4a09c4bf0a2d50460818130a5871d3419e52b983364ae2949c54d097e4a4c96150618b9a070c830540f8e4e301aa06c7030f421edaa05c6750e3d502626686148b1318842258588916f22dc48651438c46450a830c18d20c249c2255c46d095545268a4858c8fff42b43ff49098b9a188c3ad9315115224248b754078e121edaa02c15d0341500e02494018d4e09429ffc40b080a2bba98dc04b21bd12ae03c931a893312ac24c85c6a7fb1aec35c85c6914f15344534d039a063bba9fdc5350a554fe635182e304a14fde08a81fca7eb06240d553f3889648829f8d18b0c914fbe3a58deca7db1d246f6508b87aa422c1e853eb80220ab29dbc623276d340e76583491d2133466818c8d06923342168c2d1035d4fa6151867e9de3112c77853e7839218ac0ef53e58aba19329f1c401031a23f647e8424a7c302940ca907aa7bf4ec4258539b831a4e6a9eed1a523d546168c281a8a7b7208c433514b80ee069a0bfd0d3229505e60bf801302f1238e2a980d711c54f669998518a76f06243ad93b6a7af454441453d586660c943c053d3802202a29e8c7d916954f3e06b80cf089a4f36442800ca797011407953c9818600aa9e3c5571699234e469806f00194bce20883dd25e54f1623f88b0a787209c46050e98dde43a29e0c625277f070c9ded0fb22a94eee86981dca77341b48aa53b7872a450a9dac39503554ece05e82aca2ef06148bb53b18082437a9d7c4470c294eb608481e6a75701ec09953a983020e229d3c4490a094e96466880f02654e8e30c8648a74345a4825539f820604ca9cec4c10a154e6e2059176a733101c0e588c1024649c29cbc6f901920ab29cac5b30b6210348ac5393881207aa900c1d12401484e192920106c2057c9095391808a094236dc6d50db619fa45cc8b911061132994c1052652145a9c7c10503cd48de0e58409246d4e363818a8aa08301dc820538b910a20f29c4c6a108c94e1e0159385839e045c0fe5383838607a29c0c0d70e06389a9bfc47b0b8d16262c492c109c54df602c811ea65f4cbc0f3537b820607aa9bcc3b110d321a44875377898a142a9bad24b26e741b43255371896e165c3cd536fa316192a9b6c05100194dae05c80f2a6d306540df536788de14aa9b2d16512214d8e46192b3a1a6454495953618bde137a9afc90d26bb462c326535b897e22d29acc7870e9d4d5e0238462a6ab184428453538d4a119a95fc46d2515152e30c85c90a96112c95f5351822600aa9a7c4670d4214229a6c06304d541be236906ea6974c4c3e853498f4e0f8c3e846e38dc622d29a3c191268b027c0df534386661d3a9a0c6630cca1caa99fc6d90cfd4cf6887879aa677130429951b388da46ca99cc6a921bd4cde7808eab04e63a5a99ac5c5037d4cce44f88c6a66306440df532f8b4e1452996c53925154cae20381cb24e14ca62f881e6a64f11bc2bb53258d921d0a991c0d725f54c8630787d0914f112c31088a724414c7e3a68deca63b49143d8531b830a04140d492e7a34a4b9a98cc7ed121d4c5e05c80f68923) (q (ReplayFast.packedGroup 6 0x1ecc2f587b899d71c1439f4ce18c7e190c10b4cc58c9a45a40f54cc18bd617cc4184cb588ce140a234c0470d4211a262ac677055931364fc840713ed309e42386410c0e18146138c4d07ee0f5ca808cc12a0a32d43978c54996b190432194d302420c1c6628cb521b244cc331824d182933063218cc127fe10245c34cb58c82190c634c00f00220492626ccb5184e53043208643189a04840a28c68996b309c6708cb5295a53d2670d4c1184f541c6134cc18c864ffc5754c9f86aa0f52613cc67193e542c423830b29ce054c0a681391696327c11586070c0a0f54196835506ae309c37782ad004a330414b86970da619fa660c30b0b7a16b4654c28b0f35329615482ab0022052264fc64318ce10cc20d94e129ca319c21994e10c8610744238139169608ac862836129ce053461386ef055a0094185869f04be19fc3b4871c984f342461a41398272309c6334c7d845a08ac1ec42d1817a0b42613cc27029a31f209cd50d0271325637d867e990319b41564139883e190c20d813898fb107ca734c438b7a16b48b54c3f8f861e6a60fcc1f187e32541378ca8987f09dc13e8c7c983f327c6708273191126de02289b68293199412641398272107ca854139984e0d0ca658c8103460d641ae8171296633746478c43187e32940938c69029204e460f8c4d006233aa652c6810d2a1a4c3478d171a4a011c2344c81a996107c31f86430432320264bc0bd05513206a668c6898971a74623c045049930fe647827b187e307a621c41f29d930fe20f8ca49863310c61882b7187d310e15a82bb198130b66168c810572325a61bc7cb0fb5309ea678c370c82190c62194ef184d310ea6786410c8653bc6258d0b186e107c6868847188e310a625d4cf186e107c6254c43a9d2310a685c41f2a22342ca878c689a17190432194ef296a544461b841f1a163132a5ac41f29ce544461b863f028a3134a7494b529c2530aa88cc37083e5444a8d8c4b9896539aa8dc8472a1a546aa88c8472a36107ca888c6698970514625551b8c862b8c1fe8b48a9df05140904c4785760ad46258c5329de311aa8cc6bd04c953be37783b7055533ae6758236a9d3181c302835906aa53341ec90c529c952ce20f94cc99b71a7466d4c37986e533a8b5d4e90f35336e149803f0499328e1468cda986f30dc20f86070c0a53bc651916b299a0f64a7290c506c21f0ca59516b8c86533460cc3250839305660a8c191911342664682bb19f5328e3218d08986f328c61b9519186933ae0288ceb1075328e20f8ca329cd33ae3fb807e9947107c31f916b19d6546c3ed85bd0b7e0f8c1ac8353191e0e24651551b82a6049c20f83430b7a18fc2df8643006a1f6c1f1821903460d4c1c48ca319ba307c13d805100fe5454a544c19983209fc6705519883e18fca6583e30fb5545e04195158fee20ea675c41f19d5544e336871ea2d7107c6868ceba2d633aa686c41f0b7a16fc1ac835329b60e241f187cb1946343415d8c8eaa230f8ca6d550f9a16319aa7dc2950625533e63394cf29f654361f194eea9f7532c63454ef883e536aa67c41f1a17190ca6d8d0987c6106a620c1051881328e3218ca299b71af402e8268994b533c63448479a1209b42de85bf0c86211c1f383e10836540466e82d3194a323c66d838c99474ffca658b94908f541c65194ef296908e618e88470471328e65195071a1209b42de85bf184a54341c6950119ba323c66dc27d04f6342ca6e8c1e99473424a86826d19b63234137827d04f653ec6514ca584da3374647826f04fa09ec652550daa0e0b5ca59550b99d6540632194cb29b25402a84c6c304c9541e21f8c66aa0b16f42df838caa07018c1315501a9962eca8b5c64322d62be4a6583ff184a2baa8b5c641080604245f04ca5a9f63292612c6070c0a45aa60acc15050209ec64a4c15984a09f460a54ff807a02aaa7ec05d04cd53ee13282630d7a017461254dd80ba52c635e82669a133424a5894dd0c8210dc3978c7929ef19043938b30a9bb0c0468454b19a120c04a6e86050c0e52c41ea832529ee33aaa7cc12900a201faa7bc64329e72b842058b1ca9633424662864329623134570810929e552c63208643060a0482662d4b108122c8262acc55188e0bec6624c5585e20bbc62a54f585e6343aa79c641166153c623e8572a9c3190c1e2841a9a135374a7894b51a120c0ca738c669a13181c30294dd07ae5384a768d0918d153c616494dd296553be16494b2a9db539c63454eb8d261d143ae4d098c820c0c0ab814529c21cbc6878d09189a1444598431f9066215418f54e98c7e1f0c3ed54e78c7e190c10d54e58c0e18142de85bf0c860f541c5841ca9c7099c00f867e84c309841c554e196422ca432183fd15c1537e20d8388a9bb0fac1f394db8c7e1f6aa6cc40915f1535e144805d29ab1b0c13354d38c82190c0a08120a9a30ebc1b2831ea99f18fc321815304355336321841aa997190c20183fb15dd532602a825aa967181431f85f729661f6aa63c1270241531609380f4a9870d843b887daa98310d4a5ac643296a1072a5fc25d23c552d6a5a841aa97b1c4433f52038dea480aa5dc0c30e6152e60e1861f03b552d63038605296952de2ae8320a74717249d154b5864a0f62a59c7710fa152c63218ae096571344595484590d62112a57c0590239) (ReplayFast.packedGroup 6 0x20c630e8830ac7f109c90f81deac7b107476b563b81ae112c4765639806208dab1bc15506214d3e9a78504ac6b487c2135633880258c60c6919eac5f15bc3914149808a02f416581490559574eae981eaac5b19a4015562b8982158c2845629aac61d0ab13c2a107b14af639392bcac4b03540ef56238e0a1ecab10c063023520be41781e8aa9b1c0c31580d70aaa077c95fc821104a224c487954c8a6f14dc95f561f88060424a94561d90de109ab0dc5410e8158662da8614ac2f03bc283561588a6175c883808b0965584e3d095570f69584631785612a624a8ab07c5610cb558362b88722ac17178432d560988ba5412b03c61d0c954af63a092bd0a315816201919eac0721dc45756018806109a93dc62724f557fe475890aabfb070c8c847eb8fd621d2afdc1c3080607a2987c0d7261e476aafcc16107b54a8629c92a0abef203c45755f58f1e4992af9cc0d02e22e02abec2cb2af94bd615992f4aadf12f4ab755f188de159c9a254078c4e501aaf7c46d110d57b637c84ccabd70c9495855e9a7ae4caaaf3c8e70e851386ae784e0abcb21c421555e38bba11bc2b284b2a16306148585107888a441aaf0d1510f65577e74086591c954f7e2b2846f0bba4f7caa955dd8d421a5c25855db824648daaecc6c9052d575e2f981e6abab155406c870709bd574e84e8130aba315a4a1255cf88921d44a8255cd8ad21c8aae5c7a11765241643785f312090226044802a98330f6460c83d6ab931de438a87d0ab8f159c833528b8a760424a094089a11a0974044811308ee01aa2d1c4bf113222d42d1928aab8b2f0c1fe8be6ab870114abc5379a6f245baae0cc2104d1565e3319596ab7f19c413355018ce2111433b84472a0156f605c95b4ab77102c5d455b9832a0e32adbc2c90e4156d602c811aab670e341c2878d067d4ce60269338ab63481c09955af8092093aad6c7070e8556ae024957e9c0338041b055a982c20cfaad3c66b0cf21c7aad2c26304ca019c61055a384ce019c1c455a181920ac2a05c6672815138e11683312195137626e85e909c5567e2d885b30715567621a8ed6aa4b5494485529589424a52acdc6a921c9146e28d8614ab331a84376871aab2f19b438d55958b6216cc1c45593820a1452ac8c059014d563e35382d5188d56368018f4504fe3652ac5c2d70e415626352837b808e437a1bcc37b06f2171aac3c7a11785561616e87208b5b16b430a55838cce19d438d55818a725142abfc6a304a155f605e80f6a6a3043c9a8557b85420f5aabcc6a7049d55de2048bc2aaeb11dc29955738b5e01aaab8d06b22dd14362d8850ca64f12dc99384b4aadf03fc299556d8d424c6aab5c46f252555a6144805d0155559e949908caacb14bc299846f0af50ece14d83b2aac723ac439556188020ff45c3552faa5e2bbaaafc1cb2321557621191e70f65556e3939413257a1cfaaacc5550e4e504c95e8d16a8271c9ca095557a3ce109aaaac00f0022046aaa9c5dd0aca454aaa8cee30cb2401a858c103080642c40f65541aa823b52aa7c1cb07fa467aaa6d3610f6d550eaa18edcaa97551477553618bd64d82aa4c78f08ea424aaa3c7030f65551632c9018aa87196480055418cb23fb2a9fd00b1f6e0ebc7ea553d888a16042e3553b832601aaa9cc22d04520e2aa9bc5b70b060cfc1c54975832a25d40df552f87fa54ba9a2c4b90966284e34d90de928715542a8853b142525064a08943005524de49c89370055257ea0992bd0e81254e0ca934492a325444a9802a92bb25744af802aaa6b159c96f55338bba159432d55318b5e196a9f9c5690cb616bc2d9852d0c2207f2310c62127e554be1fc8aeaa9c708a4a7151438eb6450aa06c62728194a3e2e6928ea76b06249da48a78b96229a443c5cb110d46462019190a96b1bbca5a54938a8a524aa34c03d28d13c6e1a38f1aa0f3186483c524b8c3e492a686c6a51a1951960c89464a94f016ca53548d89925232706c03f1c1954b606182a8a403104c90053158b9a4c5211ac21f046922f601b88bcaa470644a91552b86be500a2ccc5d70b3154a641781eaa86b14c429784772869549e3238557118e54964758742a63b0c9412182412639548e10491aea20715fc881488f897e223a841c4bf0c4e420a8a6d13b0be64532a90c1d10c861e9c31b8614aa3f07440fe551d80f204caa8dc207032206fc8b291d0a6eb18642e493749fd73fc470884d71fd554467f8902506963d424d8cff1068e40924bac5b1071525ce4b989750e0e26c2a87c09f0dbd45263ad9148a7e34fc448649738e061c144b955058baa18b48c65205888e19dc22286710ad254127b4cf69240a09e413f8f1caa1b15b4a70550b8366171aa82c72b0a5554063958532a9eb005c33494ed851e09327b4cdb91f3209c47b454e9888611142f284b6a7434e8483d5461a8c23ecaa72c22f1bd10f261e486148b13153c2c454e18886111405085e50965534e30c945f2745533e148920aa99b0a4462554cb8bce1604222878b032a171aa61d26f298341b48c354b585921c7aa59cfd71fe60d147a9533f932a112c4cd531d870a097412f90f7210a0f52958c3e104760d82949c10f099214b28b5c46d0c52174c2259221110e229444c92929a4b188c98e858c9a2f15549584d0d8b2e119a685c6d3267d1ee62e692168f67)))) (q (q (ReplayFast.packedGroup 6 0x3ae2bc6c71d0cda1b7a1bdc69b06f55e2e372829e8d8b1af4362826900ce171a95ad2b508395e2600c801101555e1e00c8011014d5e163a28224aecf00ccbb38082af071a2411b578184de08daa24d44b289212cabbfc399238d4fd61cc93f4a39b174c8e6577d80b250babbdc191037e546c0a192baaef319bc19f53f38ad24fcabbbc193040e04440fe52d98142179431984530ada05bc2598169220e039c96c510b856e442abb8d771264e15eabbac471096d5dce1ab8decaee3178c2ef857aaedf131c299576d8036008408f576b82be075a55fc6190c36187c55f52c783864b1c3265769838649c2bb3d51504695d9686988c30c9954eead2953a998b070c6625763841e4252bb0d35b2ebf519c098575da1ae2154a64865f0449526ea4d844caeb741b492457598bce5d5e0df8059007a5222b16c2272c5a093abaac03f0d3a093aba9c5850afe05f2ba8c35f2b5d5d3e028802f0252020aba6c0c305615d2e2a3970aae93016405497478022047a98ec5a10b4e123a64fc359193d06962e985a7034a123a7fac40d26393f6637b82ae9eab3f647aa83451fe95d1614d8f9e98df31b46378614ae87188c47d5741873e450ab9fd0d324915cf640d9248ae771bbc37583d6ae7314ac297847702354dfe610937eae6f1bdc15551758abe45d2970d06901fe4b829adc61b0aa619328fac63b0c364d6a29ec4bf0a7a041c28b921b23e95cd60af8174ae6715fc2c18780ae63082c0c892b52e5554762ad951cae5f1b740529552ae5b1564a8e53f3822a4fcc10785fb0bfe14b42e181fcae5706441058202ae5300bc34184d72e4f12142265725859a55fab91c43b1da95c8609396b70ab62f32b8fc401031a5c760e1882eae37498418551e9a3d20734a8d5719a3e64f92b8bc21112a55c560df805d0512099ab89c61f0c955c4607c8ddeab470e14337878d2b455c3e0ca878b2a715c361c88420a8a707b40f585a128a54ca644c812326514f0e41693c3113e167428c570b8c3a1932b80d29f11825c02b84c8c322a25582a02c0612809558630e96a8a1871dcc2ec90c2a82714eca09552faac254ba9f9c20f27e54d0e3c69342ab3313a4acc46218b961882ad0c6f92b4146e62e991b8a63b089c98e54578afe515aa1bc197286d41be2a1906ea2d714ec8b55651aca2141237dc4c30df555c630e95712c0d5c1e3b79194ae0b1b7425b502f8c3a5aaa816d02f205a1cd481552e18262033497057038d86308ab80c1050a8e5bd419085ed0bd216740f593032b255bfe0619620adfb100c08182feadf70a2c188521da43a123ab7cd39b168d5bde1ce842aadeb151c326929f11815bce2058b94ade31b44b77c47109614a969528d90a7c70e449f156ed8a8a1932954c75125515bae3538780add31b34a9356e78eb6588ab72d39b22d21932b71c04904a1469e8d381a8adc31bbc38e56df8d3e1e02b6ec7512c455b6e1988388adb317c4a4b56d78f521eac68590850f121e6ab6ac4470886142a271c33309c55b4e2c2858306795b462da852cad9f1a7414391bcad7f0424b5f56cda6661452b65c4750a595b2683e872aaaeb1304aba4b6da0d22db2b63c10916495a662ab9698835b01dc0d650418aba4102b62d4b914c906b61cd81acad87007c0128445023614b294fc899024604140f681eb0b4e4a7ab60c123272555ae2b3956aaafb0114abe56bf880607b2965d2cb272558160c29604ad7b131406556bbace61da433f877b2ce54ebe2c093aead7311d491956b78aae15744fd56b58a16141c2608578ad67106c1c656b1832a537ab57c4c10a5d5ab638c87d0a643141c284859726415aae83587b6ac331304b0c8532ad531e84b53c7050f6d5a9653491d98c824762997c899024617cc2f7932ead474e6c5c356a181fe1c94235933aad3f1704035569d90fa2352994c10526514b86260855f2972142439292e0ad37040c3939329a652169c28c539383964e4aa5cc4c10abe4d9a8dfc67f210a46faa29c5ed0c914f0e4168123113e2304a29539382064e4a7c8d3c30c913d866d88f6104e23e429b9c61f26e652e2b4cc5451791237646e91d2a37716e40c991baad2f11d42e35695809612cab49d06d2495595eb2b88c0a66b16c499a56918a82144ab47c40917095a362049210ad1700540138174a4270f8c9095689898250925e3c5570aa22f1ab43c6a121bd5a1615b8eb8ad0700c43478236ad0318dc9a44d0d80963432b3fc25d00d5521e43a918b290d59f647c8426acf7155c190567986a6537ab3bc5af0a594cb6236948711822264996536fa6de21d2b3ac63701de1c64b155673865241643e8567188022a92b37c18d080207b2889c6350afe1e9c3e383bf22264632b36c86f21a647f2b35d4810e8159a61fe8bb8accf0fac77147678ece4d0ab32c22d04560f428eec77d23b9598e2018428abf70614afd56618ad24a4ab2fc88b118d5976a1290f6a68b4d148e9565b8d421a7c8c65659808605dab2bc899251559568c1920eaca31a8438e5361aca24d349869360aca318acb285653ab4a3e82b28c709269a593e8eb87b6a4eb158c93a564d880e20c2b25c66d0e392ed62ab854517692fc62ab854517e14d162e19344ac9319e438e5647a1aa142ab22c45f0a0945263119148ac8715b42298504a27b019489e5641a316191a3b5c76b0651) (q (ReplayFast.packedGroup 6 0x623c74a589d9d1e0adc75b589b856654aac4cc8850ff20212c4bc707089961f6c3e8dd4b12b3b1c15b8f0eb127316c15b8c72b11f3bf415b8ebcb1133b0415b8f06ad0b5a14775435b85660d6c422988f056a6222c48c5870ebd0d6e1ad82b3312261f4c4983591c19624e6ae82b91aa562461ad82b30d4653b4c418d56a9db00fca76588f908a3a2c15982b9311d622e020938886b70acc1ad884531160ae415a988fb1063a6ac46c02f09a65c9ac45c35b108a0acc74598898576620c761588789a604bc50248459d720ad4748435b85660d6c99c988730fa3b9435180492a5656ac1268eef06aa09b414182910d223b2c76a8ea7108a3ba2c43c35b26723abac41c7cb0e413abe15990e506b21a043518eae908b1ac41b38485299221143674eaf856646d40178049049209b4141988105723c1c77e98831d5e1ac402a86cf11aa235c43e87f7089a036404158819d863b0475e8ea12e521214358800a86b70accc40988730fa0d6c3e39884b10f1f0cc3d588588760fd2c40c2b3310261f439087d5061d620e78384851df9620615985d9310618d4159843b3101620eacd918cb1030d641fa587f90ee45eac3eceeb05723ae2c3dc2b30e4161e615980f8b0ef11f4054536586b650025fecac5136a26cc5fe8c0330ee2e7c1ff987916ee6094533839926c961e61ff839126c961de5fe8c030c3e455c5dd9875a2fa20744374bfd8fa630145fe9157177661ce9249871a43e45f25fec9b513662e7cc388a67304a2ddc1c88bfcb0e30e645fec3ff26ca300c9f98bfd0e5e1c9c76f586f813e417a9b2c9b513665fec8b18a6717fe236e0c89364853f0a7c34788db221561b628a8bfca70f06440b69801037e15d40468167270d61ae0e1967d8c3e59f2c34c20f22ad619e8eb9248b0cb3c0c78087351e09517e30f81c901aa517c326538b8d2a113c9c5823491a7018c08f407580ea234ac31c43b1dc5618610e821b03224bba830c40107324182c2fc62507fa23eac2ed2b90b8d616e0e5882eb0b311b42a18518b0af47dc2c645a986da0dbc2d4585590a6228aa43d4870851614e3d18328b03f187c06a981eb0a311bc2b3984f8bc612ca923d2470f6d138641088251126243c3db87b30bde1382a03d34d0be6501ac26c1d10c294bc61e692f0b09718942c652ab915217cc9555849873e61240ec90d310de10aac24c12f308f10acc22d1f9034d610e224848a9033174c3bb918d08922062c20c5d9231960fe01d80a9003203d2c1ec5610a0960ee31281dab0731b74c0a5837a4120762976d46d25d960d694b86591aad206640c81a6b06718b42bf96092f46476484886c1210960c631a8614b05f107c3ed582d82464e0ac15c1d10322081c0ff5829882e5caac13c191040e547ab0cc6372c3160962f391e8a6af11f4225854f1bb64d5c77c582387a20f5c0e99494b0434ff436f581faebe193284ed37b213a5042c0ec29b1d714dee201937ab037177c32d5819839620c2c0bc5e324b1590e06c8ddeac2b605c30885ff0ada590c96c815f2e6a039cb0a91e2b02f18442ff856d08ae03b4282534b8c6e1c649a558158bc612e2a25c4f32895604e290872eb0232c842048ae0ae570644b9557518d4e5d42c07c5c7093a06fac06c22d04520e12b93c6872e4d602e7da8f8505d639c2c04cfc305d63e52c03d8071e3209e47b05807845e09fc7b04d33806634cac02c6970e35600e31984530a056006052907aafff1c9c17f57fda1664632bfdd16122a95fe609481a8afef15dc8ca8578afeb0d147f257f3803a008c08f57f1898a047abf7c22d04560f6abf6c583067d5fae26c8735091153fe0ca838d037e0174a7f52bd820e4af2bf4c75b26f15f9e062811ea67f4cfc4c9487f90fe038abf2c1932245592e331964aafc7126c02f847aac731a4cb1c57e1832a064420a51bb831e46ea28dc1fb0a355f7e2e993f4a2b7104c8ad57dd8bc2084c4a957db8d724ff425297d98bb2119a3efc6df0f161f7abebc4f100964e22bead7d5209b413480b873520315f5680d90210e76408abe9c14d027607f2be8c11529095f3e6d990acaf9b06440df951b02824aeabe5c1cf03f95f2607c8637017d5f1e13d82751e295f16be2834706963cb2be2cf3d06923f2a8dac29123695f0e0b08ded081a0cfab4ec08f013655ee01590f72af553be1c890b6a15b18940ee48578c6e1c649a446e78cfe42143b2832d26b108e60fc94ee80175a7436740038dce212414f8003001608e2373d0ad10ae1b9a890c031299244846b457c185a63832bdfc68f0576527a7afd7bf1ec61a347af57bf8d2a1a3c81a57bd8322082ca8f57bb8f160e22bdcc19507115ede8c5942cac1f18bcb0757b58c565a9abd9c5510c995ec6935803d02f95ebe33186bd0f021e6abd6c28b2961514643197aaa0d741aca285759aeb2080a1d9c1c907655eae3d083b2a0bb1e8482e536fa6de109ab8ec4032e395ea6967867eaf471584b57572b84161784bd1972aa2b31e2c8ac57a790ee45f2bd2c06904cd5e8ebab81feaf4318742e8936f2efd5e7e466887723954de63d0831726f15e760c9808f20f558c61c89630af3703a4078802a9173110445c4c958b02160c304860b19295e6634d8466af2f1344241844c88c31284230579585661c7abc9ce3d1d260bbc745579182a203e2bc7cee3075e) (ReplayFast.packedGroup 6 0x3b6c02293651e1643941ac866705be09b41418ead1ab23b3c1a3836712ea05e48cd81750b0e133c0ad84512eba21ea4bacead1db63b3c1b38f0b068e01b422493a112ea2d8c2418f0102a203e407984f7004223cc0be4d5982c237b4ad48175076a4cd4adc4d51874a353e159869d21c9349e15994cc8ebb03dc1d2849d05720acc3ae8d3d1a4e53346ad4d3d86b25f023aec3231a9e0c8c07b8e99056612741d282b91b9a0a540a598a481ef0e94224849d05720c8c15980f708fa12142408d3d1b9a353c3ae804301e64dacbc48e3d05d6354269ec3592a560124be08d271ab21d74651c0f901e613dc0108b2b82fa05d4479c5db23191d760a581511ab103de07b83a5093a1d7415c82b311e60d6416f48f391e6375c216830a91e70ba417882ef1b9e3784a558dbc8ebb03dc36483a50892127415c8323056637343ae88f32f2610b4184814b02a262746a78e97096a0a0459548f3899e127419182b3074a03dc15c8dcd0eba38f447981270296353c01980512e4e22143fc808305023a3a479c2b3074a03dcc52475d8276629207bc49d05720c8c15980f7005a00cc6a8875d1b9a353c0a5936b05d638f23aecd5105720a3c1758d3c81ef03dc358865f074a127415c832305663a2c6a8875d05063a946e7804526ca3acc6518343068e4e44751866702c237b40be81750bb64da23aec323093a0ae41d280f70eba1ac46a88051016e197c136868d04460acc6e688f3089a5e5c625c4cf2f223a5a479c44110f622143ee87f902b602140d1804302ea0d0c1ae8ca31d3d1d7635786b10eba373471e8e891d3a04ec031942f0a421cec74b475d8d620acc1418dcf189638fa07bc75d11e609b4346849d05720acc75082831b9e38fc3678045017204ec46a80f710fa3ada750c3230eba0e9424e82b90566373471e813b1d411d76136868d093a0ae419182b305d61d7446a88d710fa1fdc22684cf1aa2014404181271d5e0a0c07c8dcc9d5f03e46e7475d84da1d72750c43b061d35467458d510506353a745c289051e3a22479c26d074a127415c832305660bac17488f31a7a0a3c6e68e93029610b41874d3d8566353c6938d3d189701141f748f38eba235443e87072e4d1d7634686ce874b1a3424e83230dfa0acc748987d008a0e94136828f05220a0c6ab8ee91d4e00cc24286b105d6390c05c813b01ee133c0059726874b1bf41918e9130fa1274ac78eef056601146258ee904920d0c1aa8ed51d961d7423e8485074a355a3aec7450d1a0acc6518d5702961c14189875d086a23cc771885529a1328e3468033312e220447b87050eb912761918e8b056612746514d5386b212be0248248893b3ae41368eaf1d7a1a3424e847d06463a2c37e82b306b246d4be082831d82354c75086b131021b3c6e888d5008a12ba757c3231d160acc757449d86463a2c159849d1d7a3abe35490e51d7112761918e8b1d6a0a4476082831d421ac424e868304da3ae46a9848508920acc1ac80491d5e1b3c6e888d5095f21f42574ec78092093275ac3231d160acc651c04904920d6475c4c5d80aa1ac413c825a895f00cc242844f2e4e161c267817d095b0084470449d86463a2c159803f0dfa383414783a506b261f21d2c14b29390c8e15b82bb1ba20c8c6a9814b00761bf415983a50072623c07c80f309e63afc24e873b3111127614a84a92f110e961d28343045e627415b82bb1ba20c8c6a9814b0076317434786fd31265a14159835301f203cc26280bb1d6a3b0414a97892f0e12a425784ad093a3b1c0d985c70a06220c2fe863710765e047508ca307060f6ca75c43b07e53ad637e9685074a0adc1ae989506a63ad41a1822f313a1a3c13e8237107223dc38294eaad070064079549daf1203ca763c2b70646354c347822f0dfa11f425484ad313e3afc268844c9d6f133c22643a5856e0aec6e883231aa6052c01d8c5d0dfa624cb4282b301f203cc9b58021017605f40ba86330bb606cc05f81fd074a13cc8c687c131090e9615b82bb1ba20c8c6a9803b0566052c37e968501e6624c62e80f90c6602fc9b58e41098a600cbc482891d420bd475d83bb085a106a191c2b70576374434786fd045e0acc03680311d6e627cc4e827b0646010c1d28ebf2f2e120c441949d107603e40798237004213141a5817d0a06165476343a58086054407c80f3099e13dc010817d02ea161c2ed8451037e463444181951076525411b83451d690c8e117989d04f61bf475b989f00620adc15d8dd10d1e5a1415983432d0620cc41c883b10c223dc44197971d7e0544c5197271d82010c1ae8353312a3ad419198a505163a841b383a5314f107c18758a588760c4a8dec28b2379628e15984cf01f15276093813b02a2390475f8051293a5e5ac50c151061d3ade15986fd2d0a0adc15d8dd1314a6284023803100da1a3c1178eb7046e20cc41c88f7313a0c8c763835d314d0c8e42a81a331520d4c75a87453146161c0bb802102b6057c0ae80f32f0a0c8cbe9836306ca0eb475d842d082962a60d1817902ea161c0b08eb531471d143af58a1856e0aec6e88047006201b434786fd0566628c75b823710761fdcc50807e9d6f0d0cc53989506963adac53c0470b2e34340be8179031e41eac52c27b1d6d628e093804701f24dac2798e41025a3afac50c0511c820fbe05c83eeb13f))) (q (ReplayFast.packedGroup 6 0x253c4ac83ad0cee19ec0e489572aae50343d688f692af188cbf4494f8886541449981710ea207243159379129d232646489671192255ca9e89c29283187c4a049c383960ff4322841f075a110c33d8029139e523c4e194cb0f1604e419f96b0aa7b1e8430e896707fa072c47c94e1084a16840c69607131a230446194cb10c6454409c83b122de0d1c4bf54e187fa616a4abc8311261232641889bb119224c432185e7032254f4a7088cd10ee255c1fc8426a9c3187429f864d2e9614d448f94e1135d5e8630f861912814b76b7689ba919320c4498864329962634c4283f91192412a418c831137545262bc92dc9387272c4e09271131920c64e1894d30be6214c2f81a3229220c24e1c94d12ce270cbd0988588862704a4789ce9293110c4a457a18b9a48d440f90d3234a230c9fa91551379270e0d189c32f4224ccb9f8959118661948aa895aaf43190cbc997a1033a5f044e057a1931a5e844e5579383464526c3289c0938725343d091490c4617342be867b075a19dc3d787ad0c76072491a881b103e434c45a91a5118612fc9fa915511ee26f64e589570bbe5e4c4c649578f16263247bc94f12ae256c09c862f11ed25264e1948f1379250622180170052009400f8941291e2522418c1cb07fa20c48bf882921a649244a35881874610aac32c443002e00a4a8298538eee05d2baac78b2ea9600e3d393aea29317348a457c18bb21e2ca9e53af8c8607449d757558c7e177ca9e429385265d52b42d6851d215e7e3c597938c860674a9e57918b9644eabc4c60b0c0a171abc3c5f70bf24ff2bc2d0d907195dce6f38dff056e386abafd75f0c915d761fd8bc2ae5b519cb9657478e4e2f82a61c61f29855c9e31a918cae370374a695715a19e463aafbc2c3061d574e1a59638a10711b42259082a6c74d8c8aa55b183f256d2a2fc55d28bd4f9e0be800f2e8d136e44984daa42b434c9f3520ba42a482a6ecd08b055a19d419e49779622376421a836312ee08344ba8fa10736292a9e3d3fd0f3537665888dd90bce25dc4bc91e89bb3064410691d30bce548c1b191890fb22d744bb897916924f1c5a1977b1bb1566e31b91d8ab1f0644c3755638732472aa67c189299d5376ab1873e9d5f155475754cf80f2174c1cc9230a93b03fc82b47698ed2614a9e6c7d316bd147628e872ea7636124aa0522da2aa48961cc979e86e7062418b8372a39348b49ad51998c3e4f92852c0d726b641b40ec4ef9881a0654bd883312f75376e025929496b30c9494283890f1e5c525abc3912e31185e0c2882e86131f645a6861706122d5c5aa8ae286132d3430b8b5715c60644c00830896af2d2c85289ed014249ac546971f168d2d560c891d2916f22dca064b518322105c0ff4b45884e0fdcb954617969a185c52549eb8a7603fcaad46178fb2185c84a830e8c2f1f64926862d0c2e010c8cc81768c2f18c45468b4b16ae493432889eb16a218b430b85f90bba2d1429d971b16a92d165ac85cd16a21c847818ddb09ae488477c88af2636012c3f686630cca1b5c0bb93f530ca05745a287290f1649624f5cb5101f227ac2aa922496af2a3492686310e422d5c07c8b530e0647244f64b57a49a2d4c328924d0c621c843818f030a765c6c5ab537f873e483a8dbc5d3236d4b9e082854308da061497391cca6db1a949d850dda1ba4dfa9b5c0790c4257dca314eaf8386040c757536583861ee26d9c1c3249636cc0f453078f16171a916d06d23b50f4e1e983daa4370a34a6e4ea18c463a82894c7492ee53ab6756827d1d11414698e93829f9f460c0d44f9190ba4142785d4cf06c13b3e337878f067e0e22760c03d260d3ade30f81c31f213ad68c191ea9d6700ccb934eaf81ae574a751c01f00520684a9e451980f211b408385430266486c28c4ea18b96163274ad7c71ae93a2e0f388c11bbb16843244dd9862e0e4c7e74dcf80fa48b26acc40b189535462e893b4994717440d6c1890359312e31588fa96c743f4995497584ca540c1318671001e50c247bc0250052075c9d74881838644ea3e0c62511f51d760e1818523c9127603c95b123990c8e1a3978485bf13cc94a4223808e44a2040c323093a0ae41118dcd01023a5474882b301ee3a5c16f813b1c7a10ec1758e89074a1cec74c43a585160c2a16fc323093a0ae41118dcd01023a540238e9118b2315c15983ef01f203cc27e80bf05be1efca7542df87765e4a111c081093a0ae4159822305be37641d28ef902a201149b2835919450e9615982b91bb2533439d8efa85bf088c159959a8447020437e82b330fa3b9485982911dd203dc39d8ee681ef054427980f8810303dc19182df1d32127415c8dcd0eba0e9415987c106a60d7474f834305660ae46e6804307de38f402882231d1a1d1404098a505160bac7444081808600cc346812702a23a5c24197971102221447b87f90102068cc4881768f83010c1f78e3d00a2088c62c80330d1a11244ba81a302fa161c2ed8b63110a1fe46258635231a1f04a2b812702a202042418e9698970fd4216979296c700cc346979718961142111c0330d1a1104111802102b603cc09d81511c7a3a5c05b8051279a5e5a4bac043006611041118179233605d42c384cf0042056c22880f3110a04ec71e80b726d90b7e3ae803300da03dc1d2868d093a0ae41598d511bba) (q (ReplayFast.packedGroup 6 0xb8c4db53af819257b2861c63321854eb631b96baa6f318dcb3950cbb01a432a9a1c441279d4c8631a93208c771524b4d45a38c76168a999c53b2ab54cb6083955892bf14ec4af53298b7254da987d6c302394b762e7967a8ecf1e343b3445180721142963c5532ec1224e31488930be217bcb2791da912718a406b84df261e224c2f9890b0f6d49be0e19624a3eb05bc921515f8f524d0a8a4c695283e08d27a1cf430ffe5efa7a1c03509aa04ac0704f139e8609e478950338456004401280c328613a2ea968e8a9eab1a3ca524e8b8402073c1544e6b900a1fea732c19d2b65396623e847a996b58bc317924d1969331677a8ef70e6e3bca5cec61f19892e662078115284d2ba643a918b27c927d630f94c10c3e19340e4855d0a8a15442ab89f517422e745cc84c120d2465c07f83fb2a522ba271fc5c1302934862f382092661076e31280d303b5314e30f93628957150c25549bd81aa04c24d7c35f231923de31a9802824b6184a13411d823a259c47b89af0c7e0494a6589bb802e00a4399d86502ed0496092898c8a8f070c0f5412593760424012811d003e0494200841f0cee19c4399841d0e4e39e208ec5471396047410588f70a8e26f24b8c971085526f6c3289bd138224c4620c5cd12a70e649fa91a52bc9047647b89530a8e04744c889bd18a624c41cc8189085625c4bc948f791ee26be2a389ca92a7151c4a988f71395254e2a38953139626d4464c5df119125c69ee887092a7133c2a3811d137619dc3388669003e272c4c889bd06c61ca43e9826b0a76273c38d87270e060ffc81d955b1f3640cc32882eb275e0f2c7e4454792a6151c69089b51c7e31044dd86770ce21ca429c872712e2081c9968931135e39042f1979f131925c6338801f22ae26341358e411262563c4b8839704aa3dfa720c5d12ac6457ca274e3f988207444dd84bf134a0834a91840f040224c407f85d1292e4ccca274d2192a626d44dd85390c36259cb2b864c9a3f028425b4cbb838623424a8c5cf12a1151e4a989bb123e191433b86710aee1ca400b802501ea151c4da894d01ae1c9c71a4c538322009400f8cba9327178c25b49539326254a5aad1692e15254e4a9891e932726ec6298b55129a1c9c4c94b5592ce2d546204cbb823e547a5aad52316a9314e00b802918a205da4a9c953188304744c84c1f87ee4e0a4a9c94d18a632ec0ca85e70f1619c44a9840d04224da4b8b94fd0719254e629878b0c8a14fc6208cbb0bce532c2fb81952a1a110c2238c1f12a6055c0a68504983f070c00b86710cd2007c133838d07160fdc19288f9049e307c213896a983f19c433486df183d32ee4dd86450a7e31044a696ed1182048c4d3893098a7253462086450a7e26ec2a2898d031a04249634c419882259a628c443002e00a42ec863330a64632620c9bb1882455c4c68c51129a2694a91893123e20c1c4b84c51929a455c4c6922d12622494a868daf07ee15144b889af072e521a620c20d16ab19142238581138754843ed49a7830a070c9d649938c3e070c2a3810527864ca474549858c3e07724bcc75112b9255e31a8443002e00a44ab4973840e2d524aed8672521256e9dc923492af24cc8c64951a89e4ccc29b49418a8a4e8c46288891186224430c85cf08da12fc22597eb265924ce3be8174916f1e8431d84bf116d2456107962e906301e441885e3132520c6221844500da01e4b828992886f041c09941438eee465208ec11d126626ec21b8931139625342a2926f1186434c92487d5139d04760a1891f086e20c410483ad005219ec08e83630682050c4dd8677004a19c400f82b104d6047c3998107122a39041768e3e922b399473583671cb120c64b3811d106224cc0a1853f1376247cb7a89ca908f5f147aa4831880e259a21bc831134904760a185e7126620c44dd8025003e10dc48b898329965e7c4aa811d0436310221bc1430bce24cc1d689bb0cee0094338801f086e211c48a94cb2f3e0474158873312a215e44a08545134d254605286dd29d1250668f8c5105e632ea48ac3f71376005c33b8029004a19c400f8985122a151cb808951041206443949801023e1c9c8a4484792660eb40a1898d0bce26ec2218017088e19dc33d8029004a19c4334801f032a532c3c5979f071217dc08e833f0faa211c39980f30e3a142c2bb89731a42314c2888d1a886f050c1d68437131a19dc33d86710cd206543c594e3071910de21b89bb0cee0094338801f12822454394811f0e4e253e0838e4a928319ec0148671003e0654a65878b04ce0e2c19f8353184d166e36f879a8a7f14fc4a3862b0c4a25220a1c9bb028623044a7854512824e8c2cd494f9266272a4a0c14311824b722cdc61d1281050e49989cb028614fe30e97a08287048c4dd8831134a08442f384430b3654344d7853f118645443ea89cf129e5aa43db89790dfa03bc28396d50bee17fca658143131a4cac4b3459b937620c44d287d50a8a26d44e7894f129a07248fa940d0b3641aa499c83111ef1f644d24143804a007c0c8933103fa050c08f48c9841e46aa418c8c9106226ec0e5961e9193232449988f6929f1e844e7493387f226f247bc8c911ee272a492c2072b1d23de3e989cf129a58d492448319192256c3e988c910622494499801f004a005c014895d12b618fca65895107f2) (ReplayFast.packedGroup 6 0x1a743cd47cf8d4e1e6a349c2d3195d197e0209686864711f40574001800232b2112c5f90b56054c0aa865a800332bc62d800105b2053421c830e8003089400085b70b56197a002c04b02ed00061918c1704f630bc1128005000232742bf86bd051644cc622869329f2068ca3682668d271fc441a963906ba331a32fc35d0f3510be32c857a874f16dc2d5879a844b00142bf8585005a30bc01a817d02f200f402581a3182e32dc13d8695046e20ec3fb94f9188a089465b8695000a30bc01a827b046e20ec4418001193a32fcb949133197908962bf81790b7216ac2c2817d007a06fc21e82db224d00161a1834b068a32bc6638cab0f2a32f413e802d185e1614880842f196e001460b402d80865d4a002c005197e1e5465e8485057656ca002c7cf2d8500061298001000a0d0c1a28225265232bc1da8caa800b0004137857f000a20ec3fb802d0d2a1a3c3498689196e32fc6638cbd08d2522c6178c17006a01541d380830cbb11f4686407f886a4ad2016c001005a0d9c655858306c616141a083b5195d00b603f8c2f000a00b465b803910761fdc41990d7000209bc657865d0cbe305c02a842d05b20c3c09381510106120c65c465f885a0b640a594fa8cbb32f435892732992015c60b8c45026e10b416c830e80ff0c8c03f442f8afe161401e835702f90c8e62d857f0b0a00f4876407f800a00b465b803910761fdc4198855000209bc129857f0b6e16e460b8055074e01fc0d18c5b195e10bc0bc835d06a6331c1c58cab1e360eb420b40858c1215fc2fc8322805b20ec3fb802d185e012c2bf80850cba305ca4584a325aa32f423384f10cc6199465f87350e56330a32ec035000209bc2bf858500aa0e9c03f81a302ed0e9e0948c450472316a042c02d185e00d4137804b197230bc41e886b10761fdc304857f0bf2021465e86b10d9e11f4191d34f08c502162bf948b2f32305c23e80552ab500b641e886b10761fdc137857f008e0c8c65c802d197a522cbcc8c1708fa00c402a8085034640d2191c0470afe0b7c2798cbd08c61ac4884402d8afe11a439d8cbe800b00b40024001800200b63498689198e1e5465e40018002210441a85b70b72094c1c68225000b5e040168031182e44fc62d40018b6e16e4129838d044a32cc1b4826f0afe001442a8833000249cc12d8cbd0cba5e0401c8031196e522c60b400184de15fc00080552f025e0c60b8695197a522c65b422586860d14b698caa800b00141918c5a800b32bc659836904de197432f930f1956089487580052f0220e41fd8861074d4c3e2db85b904a60e342c1858506a60cf2191ccaf087232cc1b485b70b72094c1c6826f0b06161412d94c90012305c0a9832319560d0419e91cf87c20c3a191ccb306d216dc2dc8253071a0c8c18e8cc707f60d745b0513f8afe1614876c1b702ed40d62bf85852cb116b62d585ac84730514219823907df0acc187423987de07e4219841d028a085418881950472086caa4857f083643b432985e12cf619040db88a12b6244fc3cd96f50ee64212689c34b2fe90fbe0fc8433028a43b410a821b0bc20fbcad8879a87df07e4219814504361f4c0fc8145047243b4219821504361964b8086530c820fdc1f7955526a61d4407f830f06224c3c06091cf099e277c55d8ad115ae155422587031a2640d434f90d0a39f18a4ada964f15fe2c2c2139603239d56d657c8eaf14050fbe0fc81452aaa08e48768433042a086c32c97010ca603fc1f7830f06224c3c05c80c5269e0fdc5ec964f16012a2e136831087df08e40fc81452aaa10cc10d86530cb243b410a970107de10cc0a295b506210fbe1f78a8b09824d3aadac14503f243b498781f9028a08e48768433042a086c32c97010ca6555405c80c5269e2b12987d30f2aaa56d4b108297047605f2b80d65722715bd62e3861500ca51aa89fc6410c1244fab76c4d71a255b0e34f9732ad771c0c5804d1589aa3452b4dc5250a5559ee00f80250235473e2e591ceace745a49c956578bca02948a94bed97da15542a88a0897db28142ae8becac9f070ca9455edabfa2b92af2c483310d149632085b50a4a1852ae9c6090a554706061811a9c2f385caf28e1aa1db44cc87695d3076a4702af2c4d11c294c3e00d802102354706219814503f2085420e81952b620e2a851c72b1846428a876d5d3086605140fc831105220c3caaa8239238202e406180c1018a0b9c34b90ed261e182c60c9752a38310cc0a281f9042a06c4ae9821b22665794af685b723821072af6c1f9028a046c0328433042a086c2f082390c8256c42e35515aa2a0212af2c11b00ca006caaa817d2b62424aae9c43303f2106a987c21b0c82574c38885610c5e4c3c295973908ea008c8df841aaba7086c32086530c2a43443d3841aa2431ad489050ed8dd243b2adec47d271156ce26b9148ab631e2c20e43c987960f22ac7c02f2ab704bc04155598fb61e543e8553d82c205da227c485089d234e05c813d0a42234a8a4c039229153e601794f8aa6f030cad844ab8ba612aa9c5c039271554362e69220aa031a34bcb510b8d1e442a994c5852651114634a8450a1d30b3487454e984f6574aa66c2db310534ce0368d32a90f04f4a25544f826e56f29eec5cd30954c3e223930e8ecf1ea43b353cfaa020472902d20502394ee616a94cc936f))))) (q (q (q (ReplayFast.packedGroup 6 0x493458b4e3d85ea0f9c6d7c4351dc50bf614c82fc9ad33084a7e4adb85da3aea503c7270a792796182830113d12786010947a917b1654be191290cce56bc8d648838b2a220c89291ac910762242caced51d960d141a38eef2ea23a4217ac43505e9149e33790f285eb0c0417a8b1287570f4496183d685eb620c21d830105ea508c8ab83ab05860f44a4a8d688757620c17a915708760c040e88daf28460c148d69495263e47541ea82c9058e29143078dd522022a2428583ab072a5c8a1d5c9e501ae2c6217ad88308760c045038d6905ea16543e287d916722cdca108b3285eb0c0421d9883140e35a41d5909920fe3b8c3a883050566568c16482c705420f3c1e68dd505ea58845978e430a4e278406b8a708a4f040c4eb80d713d10bd64418c5718b23a2430a93af05ea0bdc71e85271d39220e7728eeb046a135c41d8a8515b6452444181c3244e22f2ad1c30108763b8c75c82f11dda0ba475394ab05de390a84cc30108765d446b4d1ad02c20b0c86a804928762caa1d5d88308760c041d591ad05aa0b5c16190d51ad250ec98983d69db31e9c228c6372d590eae21d83010faa5d44771845107562a22228c4510602281c3ea8165292a0c1406682dd01e218440e085ff16722a2431581df10422034880973502fa140c0ca85db037e27a457085351d9b01b49cf4d698c2217fc16a964688a30c04ba8843b310635a41eb82c705923b8c2678a07060a0c04a798a890662114459c87d7166e3a443a882b311b24404c2990991dc911467488dd51dd65efc01a868f107644044418ee5089a114474bc5cb229935a621d8ee30ea20c043ce87bb15122ce41d5862b0f6a033442fc90d104607621d5c43b06022ce47488ed529e60d8c3a882b3083e1f643ca8b370c3e4d8c6ea8ee9075600d4344885f106a35a2503d88308760c048ea83d11dc60b2416182c71a06281ca7995a31d2e0f5430787bb0a161a9468684530f013a5e30881d32202142a503c43b31060c0418283d105860a8474b83d50c22340c771966529e60e14b1093cf070a41fc5034e978876340c83f8ee32cca183ca7983852c424f3c503c7d92f761e543cb819f211a099c01e86c32eea5dc4ab28a071d2e3b641a28eccb1130124ad498878cce093ac41c30130c660447329870a01b15749f84fd19fd23d247e8834b224a40327e8cfe91e920d147e84e65a84606741018e651d9e4362c38cb21080a2c72c30c32d0e9d61063199840b0b715b438c8506b0a71c6431b96b4b09705fc924575984120644bac926cb05b60b4570535f8c3a50342a8935ea38b0fe48e28cc32e1960b658e8b2115122cdcc0fc407031a36ca9f3d76d27cd60562aa8703248d5fd68fe87b6a537028c931479f8c3e5894213981f03824a6a371c79f0dc61edabf6c5d923014a6e07f929a9bbb04cc21380ff07ee23d23f1c807101a048c4638ddd03cd01ce0ec81dd034e00bc0e381c500ee01cc3f1568f8c56155406b8703248e476a7ded0dd0715347e2e085b11a3d3d0e0bc953d06c10aae15693970556075430a4f2585763d0a716c15f2ed60f8c0be4e03aa5e2bb6701840508162bb2701d68f15cd37ae7168e031e4a0ae46f54e0385760adc7014e2d9c5a3d6415a8fbcafd75dcc15c82bb1e415fa605f88e0af8b1c4c28557a18b6e41f48d152b38c564acabccd2772a095e5ec389234af271a3401b844caf1f030c08f578180820212bb0c40315fd5d2e2908574ae731a8c16b94ed09e25ce2609cc13028a171c0a0804b037e305ab9cc2d7214e42cc14884b8ae5b1a2413f8d68aa271c9c5164c6b856a322a609c145028e171c6098c6c9853198ca894c138b8e30a409d81470c1217e42828141096605146098c6b0906134c5f74c298276051461447618ec21d3ab94c6370a115c1609d942e865f0cbc3a74ddf8102377c76182b51d355c0631991d8adeb17642e356ed8c66497ab61c69d05221b7a872c6370a093d8e7e08e33056a3d8a170c6a305c24392b39c61f2eca0762923c5f10be6491c26f5651839255326ccd43d02f1361e6cc8d81075e361a4d8c9b11fa9593e1748ea6ac9b56a442356398baa50f2b01d78f1d9556d640d85a130594c160079304ab6703bc2845591839236dc9c9506b8aa241aca065451ad5251444814d75ace6193265fccbf1ae944ee2e4913aaab7596c38d52eb80224baa1c7cc21071d555e11386a9214e57d433f552b8c56476c38180d7257d5496b558648a9f75f6c36f54c9839659329edc69b0d3246329d8c5cf0aae3ada5b1c40716c647129c5c1c90c52168c40d9186a6a703bc96853298c3e516a987d72d227d4ad6108819523a544fe30f88caa24f187c574cae9084d4426aab87b6a1db49249ed905c997f32fc7c250eb8322082c0ff509988fa4e2a78dc7731ef53466b28872086e74ed42cf83729a2b0e7c9d84cc7a30e434c46193e49987218c4364b6396c6219a65fc27f1e2932f62c297ec99731c0ca92940c996f43741c64c7f98fe5bb468c4cb38b6e16e41c44caf875a4262230c69b08c132b625192d4995718242bf85f92672429c2508508993b08ac2c185810dde1a8c33f4c7f89a6345262dc47d0dbd31162db879a982f15fc2c281768d2704fcac84001800231fc349800118fe54ac0008c7f0b6e16ac60b8c2f85221e6a60bc00118fe01242db85ab049a) (q (ReplayFast.packedGroup 6 0x51425e5c62b2f6a475cb124b8f88da4af24ccc4cf13322dbe3ec8c0c968318743d0952493330a6c568495987f20c5c5a08422870f1574b72429b92b22ffc5c783872982266414d4b4199860ec24fac115023926664cc92809337190cb8794cb304926665f289f51332081c1d6819122ca0aa432185e72e1e532cc1289252a360fb44cd81610b2927d65f88999942e62cc893429ba9820e1c5c7895917fe2f6c4cc829a93370eb41f6981d168126664fa83f90c3e59f4492830a853727d40c883ad1332266c5a5945f142e081c5e59129053660945b7429b85360eb41a1831707da5d147d98339028e4aea5edc959070e53045c78be513ea3e441fc861f075a59f432287db040e105cb338b7e9797155c2a28bcb23862f6aa60c959070e5302b3ecae9142d53065f28b0b267b0ff40e4967c97e31e2cb8785e701de065431b87192cea5b545f8856d30b65ca43048603098657d4252933c97e3187c5f8906da98219321c3cbff12b20e1c5c74b638cf200aa1c3c7d5070e285c30f8c0f0aba5d9492443878faa0e1c6908087007a08440c891650bce62fa1c3c61f070e4ad46078bf5249241b43234387b16e2c2c6078ba726562d8c0918b7f1182059c1c358bfb17e084401e817d004e00a4be658bf82ce27044df802a9aeb187c2ae8d74aa1f0284a8758bd848a4232c5dd155119a21dc8be8be4b17301dc41c58b78f42303ac59c3fb17c92e3ec57895893eb27d45c758afa65229aa4acc95915a14896103915692b325645e04aaf919a21dc4b6c3ff084d25664ac8bff155e48944b69281161618dc3c5970f032a600c0e891570826081c1c698ab8f4e0c3c18883e51db2097c1eb82a3221d51663a88add87ca3b624b6d28112da0f8ca2c98ab15ba0c3ac55c3e328b20c2a4b6c96d25015dee3a892b292db25b4bbd8be492db2f944b68add061525b61f28ed90f2a25b4bbdca17174e0ffc893496d8c6e1c642f380ef2cea5b543978b7f12da2b764928b0a92db25b41ce8fef1fe21cd47f9496d95ba25b4103977b2fa948965579224a6bb4d7443a47cf8d3a1f3a944d28907c6309ca6554598ee23b629b1d45904cd48965678be4955f2564557840d032a4564bdd83312f624894a918b0aa44b084450b8be38aba070c30f90fb0c992abe5578ba6870f26fc4e092dd2e162fd429a855d0a8a285c60384c12ad650941c34aafaa46209c585495995a22f049128a6b155e19144ac936322ae478410e80ff022a2f8c8aa88cd10ee5b62c54d155119a61ae43b989eadb362742154be3a2aa230c86988c111322f8c5ed95afadb223429b1ca6b244a2f948aa88c1024657ec58549598c8a2ffc8f7863702f20c943b483e30ee2591c9a48ed924260d8438983f72b5e48444ac9058a44b48945e0530f91865c4a912c7d514d62abc9129157041a285c8f08c0f01fe187c9b18751261e20e45fa8077226e2cca912ca6b0faa32ee8aa88c321a6303c65d8b0a959f100cc354aafb15605e453598af174e62a45679225155d488e0739222b15f2f045d38ad114d662bc60798b3060e285c8aa88c322a2434c30f830116b662d6b1285f32f6962ce8aa88c5234a62c203ac6ff00e962c61ee840f2cca2ccc1cd8ca304aa285c10689751d4962be53591551182048c9208b0ab15b08345cc58ab8faa2b445358ba73153455446688772ac62f92c52d1a30b8d628e06a81d8b13f0e7c2155483885621c48d28079034d471e21d8eea9f230e441fc9483238e16842cf8f9110d948962e892252c0d4a263c585e7032a1e9c19283e30ee20e2c1b0879b0d7a05b434e92890dce093438782a30fa217fc60c56dbadb65ec2c4ec399073e2e9c8ad8b7eb12f407c7a782bb1c4935ce1398d72b12b0e041c190dc9ccb455c73258938e4e302a9d7d3af0c2945ae5528b9b17462e7c8b58ba6afe318bc8ec452580ca16d430a85252fcd584631796112fe21852c26c643067a0ce4b69874d30995fae7d282eb1cd1365615c8d94aee7135470b4faba84a1304c414f45afd63eacbb982b51e8912b62569454b11f17fc1ec58898afe5fa2c41c00f003203eac18c7a707b160462fd85ff01955f0e22284470a560472bdfca7b02122b22878c32b21e15ab63d39736ac9f4fac1265647802a009c0bb4eb58386061475a983aaaef55dc58655af8f1e482c120825f02ee568e0cc838aaa5b15fcc1843358cfa1e3401583350e9d542e2028ba8837706ecba9950aa8f7006ca2cc00f02f94e96c0697d125870474921511f8bb6447a913cf072ed513762a6844b09b93b0e0408ec2a2530aa4a9680c703f9447e94694032e4d43cea01918ca13305940eb50458026059488f4f0780225162777c0bd11c1320e1a38c829d5b06dc01e81749d331a9c9c84e3d9e0e3bf42408f02962f1af4a7e926a93cb27947568ea493cb279476d826f1d31279613982771d1d0dfe76a8d5705023ba217ac2f507ce0c0421a8e3d06fe3ae44f294f330e2509ca81964e93cb0bd41f3837f1d7238f421a830122e260440ce820305e20ba477694ab1d4d20e62ae93a520890dfe1158e3d13ca10d417a83e706023b541bf94f330e23bbca138ea706d20bdc58b8eed30263b9a1bfc2b305ea0d0c16383e71baa0b0c74894a91072218476a841f06fd3bbe4ba94f296b34e540ca8b58963318bcb054b178aaa15742ad8b191636) (ReplayFast.packedGroup 6 0x2c3c2c593f3041e302c8d58bfd089614ec5fc872f31261e1290bc6b3305e177c312857d2552296c0e4921731e228f2954c6250b9a4aa4c2f87a1246a162c4128449121e5aa4a0687b70dfa4d9410791ab17f94d965718b010ade585a954d8bf15de4fcc107872f177e46ac3938bfd1dda1c0ca668f0ca42f4fcc1078a69235622dc5fe48a394da172452d8a6d07f64dba429c41f17562c3c60293f32e6224941ff8c0b312603fc59c941304aa228c42982fe8ea721b4437885d20ee615a359d82f0bbe1d4c3599217032a526410997dd037e229e8e9806d180a2ce44538bf8a42f1accc17875330d2470a907c19f211a43dcb1351c394de62fc587516b838617349bf46b3b05e1d4cc3485df0b0e1acc0ca949904265f740df91d300da34941fb916aa25f44bc310516b8c4a63144f54d25832a1e2c8ac96da93d72c0457088a715fd1ace3a9982f240a189435988b18386100cc6146b3b0d2189451e896512c222c457083a3085621bc43890d322a246948fe87b70d6601ce3818072916361a42e6914d15ca0c9431288b116021c0c4f58ae325621d4469285f3242d27ae381940701ba21bc0ec92bf084e153429d976124c22c12458d8690bbe18bc2b788b106062b8a458c5cd229a2b9419289630f161c1445891fd1042434c41288eb10de243c21392a907ee1c9439391df25462c12458c5cd0f1618943db8d25121a1d4441188ad22be1e6c0ec950d1a16033422484c30a091d4e371982f083e2eac6208a6f0ea65c7c587475384262eac9f99731124a1cbcc4995031672095475846e3b05e107c37181e5083a1d4ca4c82132e3e2e7c20188b08ea75c7c3308a568dc7177c20f875329321b8c5758b9f27e65cc438189eb17451b8e2ef87530426526420f86e3083a2c041ff88b18e065e9a371c6252932084c37147538b0e633c9f9820f0e5e46ac3a98a5717462e7c8b5872723851e162b88f048ea71894371d8d317f91ace5b797b48cc3070c31e86250afa17349b29061030a07743a887530eae262c4c3881b103e208441291a5115223ac487920f0352543437183a300da112458e9263173611fc241848511621d0435987850cc1633e5758a3d319e1c0c3828b0115c615bc07798d0b1ef5c7c5d455b5880656d2c1bc0d7306e415a8a4c255229163d63ad92b2b1e70ffc57448a78d9a229a85bc397216d58ee2e5963aa97b1c5ca5e54d38aa6035ca6958f18c4a631a9bfd37f230642b29ddc86f03824eeac77d0d322a2145ac76d0770c4163ae31798e98ac2497a961c1152585639e2a2933689ef139c27b8614ab6b070c85695b5242d635633798d4b1cb0fdc57457cf83865f3c9bd4fcb9f963dd41b88fe8b1c7308486c55d9820e152417f81330e82094c03695d8aed3100cbb44969840e24942f391e9266219ac3398229044e543c4f2918712d122e630681fc8e0317fc0fe434d87ca0c2a12cc75b07fe0e44211955d10da21bc38187010dfe217442d9077069a0d3c2c68ea10b1e0c6c01c91f704b222e2c70c1550a0d4aa63d992a90e7925661c88958a3af475c3d958df889246a2c6ec40131b7063441755ff8eb657fcb7b58d987221d6cc6bc42b2bff4acc4374bbdabfe1cfa0d2d1b70ab606925dbc107292d2ed65da8bb7176a15045de5245a48a3a82c6ac6750e59634e1ff896d2cda442293ac11524e963462e6862527ea633c40986fd20ee141c224950cb19f173431293f510265fd686991512fe96336366874099870fec8be8cc320b947e69da91f92e19632e2e498c9955e192a52ad71f14a9631e1fe98c58386630eb1a81dcb183154439f4815873220549fa51098e064422c5fc4030f814c6698c87b6b1674e1408c802ab163041cc54c0790a8604cac2dc3fb17816076393810730b15e9e77194cd1de95376a6e8422aecb0fdc07f8124ae3b04440354d519aa25032a0ac6591ffd487e215921f26992de690091e101fe0454a07915511822264a0a98a916f159f6215921f2d1d145e31598b482631c9c2a481070e7e145c098924f8dfa493a93cc73f11ca239c44c915124f2145aaf8c5250b8d53060c2971ca6074a2c98189a6a3cf5034bd3890e9733454484f925e96df479c215499993322b425aad41102061f8a4ccc7d513312c262f280a12be126665b78b992cfa548c4cc8bff16aa285c06b855326b6230c46690d3101e5044b478b089df30654206915896ab59f45cc952316162d545b78827174d2d564cc8bff173259f45b78b5504223be25aac21116b2548c60794c10aa22d52a95c555038654aaba2c193037d5b963838b5eadab532cbac567d8faa2f044cc8bff181e4d7c5b756678e5e2fd4603940f238715c48a5c53b1e092e663ec8b989aa3240c39385a297332e645684cbb8742452a5d0d5650aed2e663ea8a6b2cfa599c8e18cbb13322ffc60691551182231444c91a51732429450b4b99881e0834a138b9901fe2e846a8941316f12e86a098ba091271c0c2aa8892acfb29ac60791c313322ffc60691551186501c46291a52cce32ec5ad8ba7060262c2b33c999238632ec6069157041a285c8f080ff17fe549606b92c6997732ec53554c1961649045d354518c1e18441ea4cbb99763032a03d15121a6501a8e1cbc114d630343ea8999181e17448358bfea24f0bec39f4b59881a2d625f8c1d9241204d25edc1c90c56))) (q (ReplayFast.packedGroup 6 0x461c4c849eb8326021c0df497195ca5bdc570495b8f4e1e1c1968760923317243128a5b147a0ff49b748af961a617c5e148a78c6e464a44bcba912b62e1a42fca6d147a5da452b480990122ea49e08aea901341841cc8b0d28322baa3f6c6fd2d0103163b8921280df01bc06297971789162e0ce81fe8a7b156c8dc428d851a2c5a0d2c8b92fc9060ebe5802a818b01bcc17858b083e031429e841b030606943c5819507120c5466186b3abfa2bba0d2d873034914f631f8625083e14f40c8820b0d665c3ca65926b2e5601b41fb842710de21cc869880d2d1e07748c381c1177607f431780ff303614d409946b38416064420b973121d603fc2ff81c1303614d482f806d026648240ee453d883e14f4188862530ea1e2c2ef858714b608dc3a891370f362ee436480790ab64dac5c78bf117762efc066862f09821584282804b269d14f6bcb86b284a752f429e41a5970e5c7c57741838c4a060c0d28253230e434c437842707fa28f43c28ae0834b177c31287ed0f16461c4ae881f21a61d4444491a510de44dc3cd842b084e1b241fe8a3d034a2bfa3f6c62514b62bbc11b81c32e8606140ee8751103e44dc8d291b72cd11ace52d8c41170d14f6283850908aa4bda129ca5b0f0a2c82062c06f0b165e5c4fc406f818a01bcc17858b143a177c2c382530a7a5f3c587453daf7a082c07f9837180a583c9f34253943a177c29e8b0f03861acc3c58195064a45641c583f704a63abc9bd8c05105a2144b7e872531265e8c11c960e8d672c3c0e186250b0e107c5d5904f080220a441690d3101a2144475962516be42dc59c823b083a040c7578c050c5e1accb97856109822fe42ad909d1cee0334aaa934e8d67302cc4995d88a7b059c4e789cd0bbe5ef40c8820b01fe4cc40b6806d3166302c39798930a9214f40998f05180a201c2b5889930b22fe2330c5610982528c13384750d864a8a184d2ff256109662b092a2818b01bcc17858b0c4a03140ca923b04b20c24af686b32bfa1982359d23b032a1e2c2c398f5229a21bc2e584272ec20fdc9f080a5226a0e2432c91a90d4a4f52330cae52bfe2b82184c41f22b20fdc213886f31de0c2433083108a2f171c61097a4861357f45714259b05e01bc062923b0b16278c12c89ef0eb656d212cd82f00de48ec2c589e303860654312915907ee630a062c06f305e177c2c580c504b20c2428b81c32e3e2d9c44098f52f221684414886f17364e3cb7b8ba32e5e2c7228bcaeb31b22b92184d2392f7a082c1fb80ff084e21b4437889921a663d4b478b77249a583c5ba8b7b0e4e616212cc58b305e01bc0628625083e0964afe8311083e107457583ff12da21b443788731132434cc77880d11d65a3c5718b0107c218bc77186592aa204c42ad8b052e5e2bfa12cc5df24725ef40c8820b07ee03fc0df842700da21bc43998ef101a04cc2ad83090a2e44e2062c625123227dc062825913dd03164fb8625018a5c7c4f140c582ce247c48d85df083e5ef40c8820b01fe06fc0b68059005662cc05c80c50186285439386b31416029418846b38b0e420c2a08a1124f21bf438289ed07c21a42037c58b305e01bc35985872386456c0bc46b38f16177c2c386b313aa1fb4526914d31ea172c437889b1012239c53284272dee291489b86dd080628f48f0915724a203fc329865927aa60dc3528a6722ea04c453447eda2b657f451e46b38b0e17348a686b30f0a629c11b87510fda05e242cc5610e5d1fb68ad8325256262fc57042378c4a08da359c9ef22b662fc4f1406f80de1aca3f2d1a30f351ace5378c4117551a4631782e70a1614242b590a686af035442f97b480df60bc2c586250d66060c037842710de21cc869907722a22034b47835714ae2e7ca86862f23fa076422487b7019a1bf42858507098215ac5d198b117350d5e359842710de63d4869968f31de45440e88625083e31045258a67149a0f8418883570cc3109c437851784760f848a890d3256647f40ec87510f6e033495886fd078a0b9a1abd55119d2156c2a48a6514d21b74bf890090f3a1cec3db42378f724aac9ee41838306295c3308aea83075c7c6208a3c80df18941ff8a57130e01bc215897110de21c40c3818321a641dc95991a503b254343ab81a700f24d0a037c3ff14ae17348a68b67130e262c1d686250b0e0e8c58e8237104a01bc0ee81d9107621640e280d529520c745a383e104763cb41ab8f4300961f9211bc3ff14ae0e8c58e85cd229a2d9c3128587115e243c44b950d27ba112434887510fca2d1c38280d531de5ed428b88090bde2084aea884d057e0b041778039046e5474a0f47e594ae0f8411d8f43007a498c5cd80790ab660d23c2c3a300ee611a037c7ed104a07740ec81c7038a034c3f2818700de06a2359c9d5188227da2c5c58b305e526410986b30f0a0654bee88a724d51e163c28625161e42a45d54853882e490a3c2c1e52932214a371c2130c7e4fcc4cd46b38d66162cc1787850426526431286e3032a5f7493591d300da27ac0e181dd103e22a4c638bbb0c422ee23c2c5870c7e084c9f9899b29324814312857d083e2cc43c2499b8322179c3c5899b2f6225cc2c281611f792cc60e4892517fa503445b890f17462cc443b92288f0b24944c7982507e2220c5b4458bb05e177c3598625242e2f14537985f0b9a) (q (ReplayFast.packedGroup 6 0x47fc8fb52a9ae1e532c4885289938230344df8b7f178262bc7c8858d174d49e640e918714b5495e8aa88cd10ee627c9168b66909f2ddc533884f173d48ae4619216a4272eec9948a66a3df14b408e51938e0663021d9c8c907652ed67768ea705f2390a4dec41f082e26f477149b992f2465240ec61f22aa48b4461881d170d17a630f834f283229942e798c88767133c03783b30bce2494103982f0f5e44e4c42857f02e2523cb8390c302de05a486a85e912de5c3ca8d496f8c86107c20b89bd2b4a490c754898904aa25ba2f4c191040e459432181d1244a1d4ca9097772b4a13940158673138e26e44b786df31cd0ece037982f24560ecc53691ef14b50ece92b857f0ede5c1c2ec83b30c3e45542e888c111862314466889921a6469443b9187176a464a1d9c64317865d745fb917d0ba621b4437881510c622648698ba9230e47f43c5819d0bd20ecc2e38b5d08d659d49095257899e44e291ac3f9102948ae31b84cf0c8607443d39803227215fc3b7948f2e0e1764861952123b2438c2619349287a5a2c00d815d2346171c9e3847aa42f187c8aa864b0b9e2992909cbf718121c9cb485209a1a6461c9598bc4a3df187cc3a51c38ada5bc28c9d18727ea2e1a8bacbc312ba30428b5d1950dbd4526867871ca2730a6c606512f8c4a44ba82bc44920ad42de2d981fc8e031c0432d509d8a9e4daa82bc4bd0a053ef697f83609db30c948b883852b2a32cc1518c2129c5098615182a10cfe00ac3c78260955f0f8420d4a15876e0ef41c449f58a2e0e324dec3ff07f62e1a4cdc0dd141d25a615d8dd4834b064432193853166069401549198bf2182428548af87fe27da44bcba904aa2cda42dc54f00f6518a427c39f2831202692b88d8869f0e641cb8a4480df01bc3e9834e8f3f57c48f04753822a609a1a7c8090f3e0d3c2f386250ea6172482588cd10ee213c3c5819510b65bdc46c937526de2b843a883f7226e3dec3cd91bd0719216e31285c915ca100c9b7484f90ae4dba3a9cb0d0386100cb1a90ac869f1e7c404806f069e18942c388af0b92412c9b788c3119a0fec1ff90d320ee21dc4c8898f170e28542c688d903b248844fc8751019a035406b8449226e2d24c298bba8b1b064432185e7040e546c4cd81cd27ed0d3e404879f00de0d3c2c6878b23c20644209838d0bce23643a891330f35163682588cd101e1724312858d0ea627dc57488d9137a516484e4753955e412a2c6d82b07ee4dba1a7cb810b1a0d3c5d4458d9396271c0e88191083e1e2c20991e1244a0e3407f8a1b306e62ac601434f8c4a0e441ff896d10da21bc42790d310b641dc0ec88971436035c06a8c0316ba0f9476c87510b1a163c3a9834f0b96452244bc925304e2cdc07f811504aa5ffc604479f912e1e7c48c904b119a21dc8be960115dd24663cf8897101201bc20f90612096233443b842710af100c1ff8aea8f3f225c82588cd10ee45f442b88090322230c86985c900de179c312896913f215743cf8b4926de0fac82588cd10ee45f44fc855d131e264446388eb101e1dc420f83ff12321e2c3b4879b0d923ef43a08bbb05f6415a42bc80900de1e9c1f181d118fa27d490088972096233440785c90ee21894c53885726de427620f83f707fe04944fb949d173d26f620f83f707fe04945a389f701fe15744de49f593ea609a804c78b2f7127d64fa9824912f01bc4048625112e4022830d70f251140265869009318e2f0a804cb0d138e107c94498f6912f202444b806e9f7b1dc422887a51a160c42661c95b0ee218dc9a4871320b21c348d186d30f35225e44b88afaf2e2f0a44bc9c71396609450d877124022ea444b896d10de228e86981d8912f035406b8b5d10ae300a404c897101229b482588c321a6217e9258a3c9013202444b885f20964f04466986b15c9217e5c0916b1619202644b806f10121dc420f858711461e9c1f18cc310bd202644b88af00de225c4044cc38f160c941b0804902ee074c0cc8c19218a0e2a471c517071520262c388e320962024466987f0189238ec5f8b0c912f238c44b88a31986412c466979710ee10ac1cf8b6899872f0c5c0975d246a0e7c91548e3912e189420f88e314da1724825936f1182230c1ff889921a6295c85691e122ae17c407f821d292e045453448e3883e3104471904b119a21dc8f7989f16cd238e20f91ef1751225e661806f1f7a228c804841f043a228c2e687710c4a225cbcb819d13f22f0c9f2855d118623348698877101e1e7c5a483eb20c2070430988e308a22eea830c19d03fe07f41fb80ff085254741d18bb9226e2c82451c625114540262e687710c4a225cbcb8bc32096230446188cd1132434c43b8bb5978606749b781dd31020fdc0e085f11642081489b80ff022a2ed45dc92d7177d330e0378fbd24020f8c3b8841f1752295c66189f7214a0c3c76c8b9e9987189482588c320ee5434224904b119a21dc90081d107c61e9c3b8842731020fdc58e83d725362e6c2a58b9f0c6e330c9a485b929424bba7dec6251882632c5364cc390ae4e5ca904b318d8242224c6d18715dd24661f5877102722e1c4c6898903922464a698451173d24661f587710c161e943d18e01048e48cc8d193c6915f22bc82588c321a6246491a93c115dd22be4578a6c9013202442f4a1596425bdc5b4496992d2) (ReplayFast.packedGroup 6 0x10ac437887121a663bc8d281d908b22d4a266c777232a0e64215895310de21c42e990d331de46940ec8b4d08b3069c1f0812f2a81095e4ea879f13de287448d862d30ca15fc0e885df0c861fac508884f0e06095c4fb819d12da282c22c95f5210a13324b6c39f0a9a550a12bc7eb04ae284247bc5f326311fae4f789d5123618b4c32857f03a2177c32190c3138a1f8450587eb13ee232e0ce88af8826205640e8cb68fc3177c2b58453232a1d8c3ca96ef16c51e7e4ea915b13ee2874315879f31a628423cfc9f70eee465450585d3115e20523b4cc0f14d662743b48b7f14d6285cc24862b0bbe1b8c3c2842b17fe520cc238b3310da21bc439862f17ea01b436e889921a6203447592e10ad612e446881d9180e11ac2f892da8ed329ac50b915b174e627431589bf138207442ef86430dc610ac5ff948310da21bc439862f17ea2264c77880d11d649342b58b5b07c20ffc0988c0720d252e40fc81f726825e846749258899b0744321879e824b0344321806f024a60bc4b684cd03221f843b4861f291e112446588f7198e523c224876f0bb215fc5c38bbb0f165c1c2e3879b177211ac36485cf0ab244fcb2f848891971da430f948f0ede17642bf89f913ee461c3c590d30b8e1e6c461849525ba282a3b4c1710c3e523c2248b5711ee1da48c38f9121a62ddc461970711962dd25abc9f91f2227ba3f0c96d099a2f0c50d95f3138e05a40c8948f0096110c3b786350bb215fc32187e117521e2c2e3879b08d61b249fe869b092a48cc93b8bf70ab64af46048477210247623f0c3f9238a59b4b8644cd96ae390420f821d291e012c22484430ede18d42ec857f0c861f843c5819d099a171ca1e968b2e6a23dc0fe92130a4a5db486196b88fc3187c93c87e121a65c1c9154e418c3e27e4a2d89d496af2f0c5368a1b083e0874a47804b08861dbc31a85d90afe190c5ab8ba90f16067426685c7287a5cd45c081fd073e5db4237984700f22fda5abc1c9246a5dfc2e9886f17ee434cb8391db180525b650b9139181a2f040e491c891ef035c9ad91c9118617c444890468ed32d5c5b445e9a65229ba092c0d100de1da4c1786430afe1e9c0e886350c2a12f4a4784490bb217a40c8896d0c3e39048fc91f50afe17643d388f70c6a47e40e88643024a2ba41fb97ef0a4a171c3c487870f162d8c5cf51f983a2190c3cf89f6a3eb035c823930d03b139064b6861f31e60d8c06d89ef072222bc212936f10ea173c8c58a0b0c9a5c1c2a88a1092db17a40c8876f0c6a1e9c2ec857f03a2190c50d8bfd03b2434c437896d17521e7e3c5879e97fb035c06a8c0315ba2d722f4d48f0096190c2bf87a703a218d430a80db11ee176420f821d2d164bac0ba91572572006ca8f811f0a4a131c2e387890f26468c13585990d5227949848297166e17a458e4b7998422d8a092c41f31ca04925b1c57f218618cc4e4d0852f5127163c491a3210a4b3a4b7c5f1250d20768ec87ab210a468cb4b4769942e44e406b8629181a285c20f8ae92eca4b1a371c0d7302a55322d1c77724fe4f6c8c0459f83820772266d48f0ede18d42ec857f0c861e2c0ce876923024ff4a9c869b094a48cc33f86df24fe4de4261835326020e2c0e794be87671e2c2ec857f226e32da06dc8f707c61ddc0e8857f0c861e9c2cf8635291e438c83140d1883e0ecc06887d327e6083c06d84cd0b460fc440e872f1dda61cc371481d841e4fcc39798931dd91b8e3938bbe8b470ecc06880db099a083c316960d27e604742ef841f0eee49fc33593db02e6490c8c08416899b083c5fe862d2c1a4fcc3e985df0c860744c3484cd109e1b8c40e895b0b4629ba4adc20f0e46051cbde45a38e5e168c534484f8afe596c868481d84ae2fe45c187eb87fe174c8fc44cdb0d2083c5fe86290c5a58349f987d30bbe1ddc0b8927f2cb61b8c26698d314dd1b8e3978bab1746168e38187271e191336397839904ae624c76f42578c52634a06dc06f076603449f987d317fe303c60387030a76036c53589250dc62ccc5d3922910e623aca07873e81b7034403783b317fe4fcc603853b0fa6303c31480db17820724c5b940d1206503c2d140dba7e6301c1079667281e5b643f5853681a30ecc037982f0f5e621406882570afe176431a948f0096036c0c88925040e05a48b284cd12de5c3c48844cd8322081c8b2864303a21e9c3a997770c2a2d8c26640db81b61f86a47804b0ede17642bf86430fc21e2c0ce879b27fa129434d930b0dbd1f8630f881d24f2299c86988c32f65036e3b786350bb2167ca1f80db109e1f8492b8a568fc3187c9168a4d07220ffc212887523165eca2cfc7a703a20f8c63e895a84af187c3d79885227226fc12b89250b1a60945998ba725121d4c60392290a724d7212bc41f14d6095cc5d8bc084af29ac89c825716f22e9a12bca6b1c8244e2068c7af310a049c60689c71806523c314804b01a2064449282072be605a459b916523ea0e7401583f72eee4eec21240d1980618a4068987517850346536876f0c6a176460189c7139227144ad8b81287a50fc1cf815b01a22ea406dc78b24a103460c483ff084a2054436886f10e2167c2e9885d21a646941ba81d9034e095412b80d101b61f824adc6430c6a07442bf948f00961dbc2ec895b26924e24867965b234619fc368879aa3ff)))) (q (q (ReplayFast.packedGroup 6 0x1454244854118111e7e2ec86350ede1e2c3cd93db2e1e523c221876707ca2b7483192770da241523aad68b291e110c02592eb211a5cd43b786350bb250fc586878b0f3e1d5420f94de8eab1dbc31a87548f3f2e040e18a6d16ba06141cf8907243e174c601970717ed1d561f29063059260c2092cc0d159e2c2a068c075305e01bc06280d10eaa1e7c09247eba6a2571a3cfc61f0f3e2d9c92590d310de230cb7b91990c9a4b7458e89f70a8a2e6c9308ba28f3f187c8544125824a2b945758f9115dd049630f876f15ca2bac1c8878515c62b74580855110ae04923c2c42b10de21d4869918b03b24b7406e8aff2e0e2c023aac75516190346062878501a104969ae970c818b1dc4092879f018a176431a948f02e246044ab93db02e620543f588a1267a296c4468b209143187c51e945b15dd1fae3b883e3064a1fac905481582e617643b8918102e2523c89b930b102a070c30f90fb242d20562ec89570c3e485c4b188c31986434c4c640c5824a1e7c20f80c51616418414d861f0aa21934466887717820ff421340c5824a1e7c5858a6b24220fdc1fe80c517811e7e09288150f3d22361d188fe902b05c440a84032422187c8548a56902b05c4575922d14791e7e09287859616187c14d85510c9a2304091904f174d04963d7841f12920494606817104321e143cf8b0c8fd71dc4192934915ba0d843879389044e1b44373479f838605c420f8a6d166e06141d1919f1daa0f8cae24785961a1dc42ec9181291e05cc98581c302e2107c4e38a6d19860614ae2882e824b3034586817102491da60818e428eb3285c8e4829a8eab2ea4a778b808dff047432097c08d5b06141cf919e8a371e5445045158afe18cc2b184c130824764a12844321ed133631588b0893b100cb0e449b8e4e586a248c5d90c661086a1e83f9a87e0574bdd4373aeb64b72092d4c114a9034e9258db321a6168498740d1960e2e94a778b7c80eb04943e9812501a201bc20f807506e6082c069817107e226f40d2c20b032205bc39181710afe177c321878b2eaa5c3c935909302d2069424d90dd2fc65de41c540d3981e285c03a80d3099a041c603437380de03440928075093a14541b98a1d0f160674849841f178a29bc1fd83f907e22e0c1cf84211fd23b54437887103f2434c8d28e6903b204a40d343f98bbe1ddca82918108921b2424a842717f221c403c85d30ab612421b9ca1d178a29bc5d581c9073206241fc842110da21bc438885d21a646941b991db239a2e0c602814317f11456092849d00de034403a851b0a2a146cc39841f0c56619452d86e317761ab41f88d1516d11ab64c7878b033a424c23585df0eee54148c0919502e611243648bb900f2174c2ad8489257a22345df8877101e11dc6ee4515b0e6145452d451bb0e627e228ac62b170e14541cc8751085648244374515970e0e64b3e8bbb290646545dc449d80de303c03780d1024a01d424e44cd8c562f040e498b72ca245f4c2d963f17fe21bc066862f0ac22e6224ed873178111663648b8e869f3bb48ce8eea80cb5fcc08e87230c5a15fc2ef857521862714032909284af5db482d41c788ea424203ac0752f7a03fc06981c70416064420f825730020c4212bd7bd2472082c391862d302606442bf923b0c8615d428d81190a3e0f2c1dd90931d723bb43c482ed04d63a9a0e3d7bd2472082c391862d302606442bf81d10bbe190c861924d2c1e0474bf989c50b8e019686e80650a4a5e3c1dd8ea71d7204061768eec81a7177c50b8c0f0c5626fc4e0820b168a1b8c4368bff11324934b078bf5180e503cc2c40758ed2095c1a7807514de18ac526892d0c5a61942bf81d10bbe190c3718a6721861f84069864303a224b44e2842b084e0e441fb8a57033a2052069d865125a18ac3718a670fc229942ad857f0c5a430c4e28a4d125624bc2ef886d10de22648699151256625bc0ec91fd03ba1edc3a8868b0eaa034c06781c50dfe58e400d815d0b8e2074235847b14d214543568101253101d63b4834f04ae61940e8864300ea27345c1839f0856611c437807921a62fe40ec87e101ae301203ac1d10c8601d40e3849d073e116431587850dc610ac5978b9f10de5dec89b44598c561b8cc23807917dd071e32181d100ea18b4c3285df038e15fc8618459218615fc0e886430f0a10acc23886f00f24acc5cd89ab165a1d440ce8413103a0eca22cc1d10c860e7c5b3897d0f16232a03ac075093a1164c2483990c5610ac3c289530dc6611c436886f0b3a2cbc036889921a625bc36e81d92aa604a4c36449d8c561b8c5bb44598c56254c37185d317dd01d6c328075038f5a2c3f04075873201d43a898d680eb430c31698650afe177cb1c968b0036056c0ae89c50b8e207423d86ad073218ac215895310de21c42e990d322a24acc8d28b75135226b446891fd0f6e1d643aa81a7038e01d21a7c77722b6095c31698650afe07442ef864308b229bc4968a570c561b8c53390c3232a2714532855b099a12741a744cd885621bcc778a4b07c2550222cc7770c5a15fc2ef84591756262431587850dc62c745cf90c3138a12763cd96d70da661845b144598eee541422483990312116424e8c0501ae155497d886f239512764e687770c5a177c8ca8bf900f2156c24e881901fe11b4c198c0a88b30e64266862b0dc6) (q (ReplayFast.packedGroup 6 0x1f6c032c0650fb201bc5fa8af907e2105c03790eb0bfe18440e6984d082e2dcc5ca8bb3080a45b2032c7d900de2be40378bf500ca2fa45b985e1041646ac9f997bd01fe01bc4ad8be117b22f94a0998f5113501960378b732472082c0c897bd03a2178431f806f17d2280c31586e317b24934b078bd10e5e019474b8be497eb01bc5314309864a0c225e0c11d022a4f3a4cdc0d513352e9e07c863328ad2e964b28f80973306dc4f24b7d80222df25bfc70523ae25225bec4c5269d0cfe919833e96c74fa41eb4b5b80f201ec5224b57887e618a5a2c54925792ccebe19434834b48ec0d24b2f8c6e5f12227c687089d2c2e0598f24960f051ca0d4acf859e3bba535c0312e59295626b97928f531ea4c3047618f0e1d8250bc13f2a6d2706312950c937f00cca8042df808e0b7a40cc633103126f69a39386935b5994b4e44e18c4e13824d5c58726ad26a62f2980e931b19bcbd749898cc65f6a4bac627257d25c62b78cb492df16fc8dd496d87ba3fd24b2c22912e92586036980692af1904b0c49498c5649ba497cf6f1cc60be47eb492b8c7e4934b0790dc920f080c6c1811e91ff441c25c48cb817e40f2458c35d2329228603681a6911b1c243c2476b8f521daa3c7c02b022e23d21c7c62d0baa18fc2bf943f2c72457cb0481d303320e3a244cf751fe60be4734438f89121e3c1c7486983aa13148df45438a86062490391cc8a8701e42a181348f0b18ac06e84e12699185ebf8847721ed167e2b7862d0afe1304bf895d103a6488cb2290f68a3f19043c796968997147c2e3433f87d641548ee42258e4605549354125ab9e551a062c6cd197101d6434905c80e71004b18406f818a01d4037812509960cfc3b780730b3e57f450e82132fba0894ba88b390f2a27922cfc78500e5145631f859e867f04943c5806f018a132c0ca909302e218b42bf85df0c7e01d420f95050f3605bc0b493db092a4ff423286df29321454b58833f0e9a106c29390c907665e8cb07946b2fe1132e265806f018a01d409280730fa6070c53784030c2d205689680a8899701d4062806f024a01cc26587858ea24acc24e44cb8c5601bc062986500ea049403981c30c5a177c31f95050096077440d90d3024621bc2658785111a126cb1c943f02ba45ecbdd449ba2be1e2c2bf918127b6205445086df210a19fc252819f09364232450d3fd0d7a060460f9284902b4c2c3698814911b57ec52d48158f160c948af86b311191e16afd892c8d67067c12e838a899718acc6340738f0a01cc26587510ec64acc4ae886f02e22bbc21383f712e206543c5838d0c5618fca65970f2fba278c3718b012192097c2cfcb6302de43da265c78b00e60654849863f29965c3c316857f0bbe54143cd86c927b6129426597988a2b532cb8781950f16457c5b190f7219209741e3838a899752644f18aff30e6156c35984cb08ee2282039c0730f09122684283d30cfd01ce4b1848900e61d44959886f147a627c5724073891261943c5862d0afe177c31f841f2a0a58e4a1f804b02ba057cbdd841b147a01cc89b8f7b2dae145423291d9312914563169639287e568a039cae5073e25844b2862b15c225c4437887121a645448d291fd0f6e5a9c039448992c6177c3bb91810d9205cca82841f09120854391853509424a542b084cb93c62bfc5c78b048913177c316877723024f6c0b9950530ca1e2c2bf863f147a61cc577915f0912168c25286d1033e4234842867f093743dc2654489b0e62bbc315845315fe126c2448ae089371b2436996d716c614542cf8b05104223ac24d44cd830206a2092c0c500de01d409284cd2e3e2054afe89f69143177cb0790c30c5a15fc31f816f036243dc40e488da1ee2d8a40ad71f0386144cb0f8ba2899b2bac26687858fa62c3a289c2132b9913360b884cd0ea22b941c898d6899b18ac3169505089213344f186e316022b94229839115fe10ac436886f10e222648699151111207648fe896f019a1edc37e848d31d22c12246c55b08da4b5c28981290e6a1232266c16f2a0a18b4a4c821324325e6458090bd2712199c3818ded1da23a6c787834915c90ec6b0a87e0824b031409287d32e3e13345d54125818a1f4c03a83b100de2bac5728a3d161e0e44315842b12a621bc2e990d322a24acc57f91fd0ea246540924767814646a21d8c075076201ba244c3a300fa611a1d8c77715d628f458783990c56254c21585d310de2bfc8699151232a47f4092d6bb0f6d01be06287d300de04946074225832a1e2c2ef863f04265f7493582250a2d04960378075099a2c2a068cff91e7e0d247e640c5b05e01d403780c501a204941d88acf09111d5625294fa89131224572876f0bb21e2c3cd861f0eaa2bbc8c390d310de230c4b892dd0dba2bfa3aac5d90ede1e2c3cd86c92e1e523c02584430c6a1d9c3cf8ae30f0a0e74570930b0dba1b4c685905915fe130c2ab92dd2ce6231c06680d511d614244f1849b0ac62c12244cacf291e012cb9a876f0c6a1764a1f8ae511421e9c51e839f0f0a5fec57183f707ca0f521d8c125018a2c3420f8755091257140e18bc30f16107cb588315084e21b4437886321a647f41d844898f3e1e9c2ec876f0f161e6c364970f0386523c025844916ba100c213882f10de21c42d085a721a622249a681d918062ff4b838a1b17ee) (ReplayFast.packedGroup 6 0x3754382899a968b0acc86196e316fe3a4250cc43f0f09266e06e8c0091a301940d181790f0a01940dd89b10356068c15992eb25f210fc6ea80d51336286486187052dc63bacb7088448f0b01940dd89b103561f6a3aec2b300de280410e80d5168a37520d5c7d903560e3e0378b7283571f643c287d90566068c03781ab0e121c848cd8e2701ba2f620d5c75d0356068cc3281a300de268c5f48af90c561c140e18c4b11a20fdc412890f2d521ecc5d98751071d1d763ec875d0f0b01bc5f2848d17d11d763ec806f172a2fa40d5839515f21d740e185d30e0a23445e88785104a2f6448796dd232926c621d89b0996b596c8a44b45a5d64be24d8c1bb180e0acc3e983f4934f08348ab495da51a500c47948dd8ac61304b2e91d8915b37346f18ddf06920ef46e948819ea20d147ea471f82c25152384c7050e0e2f5a2c7c06f01aa03744fe44e19ea638a415a8fb883c3433c38f4065837601bc03281e114da2f9c3ea806f17ce179c5c081c30376304431584e10e1226643ad888114365b9c4868823115a4d342c78ea1180611245fb80a10ada2372440c1c3110263d42d0882926211c26608806f17ce06ec159895d134e1c845a281bb18061c2406e85e717020acc7138cb527223a6433387cf13621e2c6f64cb598061c240378be71ea22dfe1188307166d2d16037843b17cd269e4e382b325b2430c0b78251134d27ee0738911031e064c91149a798221c145fb8b81056610ec1838b3704621b347a8978d1e9d25762708c1100de2f9c5c081bb143603544a48821109a1c145bf82c106965c8a270cc1100de2f9c5c081bb0422286c4a48825121e54ac60184e12dce2662270cc11037601bc5f3821114362524410880d01aa2dfc3a8919517ee156ca0841e18fb201bc53187d3134e01bc5b981c305662fa41fa862b09c22f940f08825121e5b9a270c06f17d218ac4d381c312ba1c8c38289fb140652645ec84e103c127ee315806f0dc63bac6ea84f917b1269e03780d501ba280ca4c8bd892bb18fc0e182b300de084c50180d512922084412884d121e1c14b118bcb05820d2c3ce8ba71c2123de5c0806f0fb22dca3c6d757040506ee0dd806f16961f645ae43f99b6e4b320ddc3f903761f645c041bb87f21f643ea8c110f1a06ec1fc87d918960794abb843f12b90fe647b81bb0f1a01bc5f388cb00de2dcc0e188d11036048c96681a3091a2f94412890f0c5a312c1fb85df134e040c5f08a0313f61ecc3a883f92c7127ee37e870317b203bcc7448f783761e340378be7172a3564465c7d317d106ee0dd8b5d0f1a06ec46589fb168a18ac5e1959111ed2d163ea8c1093f7232c0dd89fb14da1f541ef840d032a5eec198878b071a179c1808b450afe26349b14b458602541c28b49fb83762e0446581bb17520f7c4fd8301166d27ee1c9843f1da9232e60381bb8fa606ea443c57f119506ee3c687d90375167e3648b44837701bc5b981bb13f51456861856f0c5a15fc2ef863f0b3e130430990850a0a207423a845f2acd08961dc83bf071106ee0378a6300de2fa40dd8a030a2a2eccb60973c837701bc3c581950c7e526410997dd17b249ac8e98b29012606ec5e8846b0a9a1b34443822517c91456315806f134a268c0e186e317b232d45f2851507ee040c6db8546996b070c037888131ea5e442d08cb485b718bc16d82d931d127ee0378be9172a063420589fa996b20a45e881e7271e03fc8348be093f718ac0e18db7270525be4b781be8f1b1e343ea806f0f1a1f4c5f349e79646279c03e89fa964701e403b8b22983f280c03b8b28914707cc832478d8f1a1f644518b8096c742145b148a38f1a1f6460880650f1a1f644518b0c92bb0f7c4ae4b798c6650fa4aec2f507423b52451cb5d114623de1828a1a914718ac3718c03091a26644518bc322ea49244dc8751103e2fdcc208889234a174c03c855b089222be97191b6914712344cc8633218617642bf89cb138e190c1ef840f03a227144518ba9033a0e34199857f16f1228e4e589c7072a4edc4cc857f0bb2430c31988a3232a114c3a887632566272440986d111425dd2451c12703462fdc03c8ec11b1920463818a108f1b01943ed806f15f201bc5b981ab80de2fa40d58be5091b17348a641ab80de2fa40d585df00de123450193f3041e46acc348be117b22eccae5853b0e4e4e2a246c78b033a424c235862b00de26944d186e317b21e345e885d300f2156c2468bb3230e257440f87511112610ca82448da1861e2c0ce862d0afe177c31f81d1115d06ae0378be9172a01bc0c483950c5a18ac2ef848d1406083c8d5976317b22f4438185d3035623dc8f2448d80de06241ca862d0c561b8c5ec878d17a2174c8db91e51022204c40b85f10be622648a892b31146222c3db8751019a1bf4a8298e9089212345f0478d80de26944d1863f13722ecc0e887e086671e34199925080cb01943ea80650fa6301a291c5230b8d256e03793d080cb01944ad8a6d180e30345864c0f8716486c3cd4c0d8822603432196d4980f01bc5f3495b92b61f640378af9041606542f0863f0f16069493597b10b0a05841c5828911c52ff60378af88a2b1e2c0ca90930afe178431f8389071a0ccc61080690a29256e3ec8bf480cb01944ad8c1117862e045d48317080a43b24adc95b00ca29b4a918b0c92b7))) (q (ReplayFast.packedGroup 6 0x6fc56885c3032605b41ae875d00561e6c55d86c90a9a57bcb308acca00b01bc5628c41830a189c20191090be620ba5dec7af00de36549f98ac5146a1c0c24e8aa507322ef41f08721168a1cbc8024bbd80de107c5548a99281a243c50cc877084512769f9806f159a14ec381986915522d145de940c81f3177c905806f093a03e493b8a7d158a277c51a86270e06155450c8aa52ce26374482842694331e2c0ca835d06a60e248c083f70d9258a421340f9893a482c3d7806f083e068c620821514fa2b144ef870314322aa41f08a8d0e4203e4b214c41893a482c0378ac524f62a9492e91fb18822b4293dc06f22b6479c5545279833a1e2c2ef863f0afe168c3bb8353226a238a937c78b0bbe18fc2bf862d0b461ddc391849923011276905849d24de49de0378d95146949be905806f245649dc928890f10ee49ba93bd20b245601bc8fd886f24df627c54b525d90de558a24ec06f093a48ac928890f10ee580453e525180de551c54b875b15a11276037922b14fa12748fdc06f024a15544ef41258e0645440929228a28701bc20f81a3042a48ac92b8185245a0e7c8fd914315a147ee916839f246a10ac4368899030a01bc31687230a6a4944a998acd23f612fc2ce9592a4af01bc53e525180de0614916839f23f6174c55d523580de277a916c06f152d48ae0378ac4a45322448a8927aa43f21945cf52178f2a0a5a1e1c3c3275d484e2a4929ea4171f4c84fc06f15ad20963838e3283c318ac0e181dd103e2094454890f213e07826cac20b1b29482640f8825115207826bfd5db2e7934b66bf8d2c9b2b17849984d7f9b2a35fa6b8c2f305f235c2903d00f1b9604bc74051f9890e545c535500f825a04a471a4dc1a01e38140968dc0a01f04a40978e5c9b6713e46d95007a00e406c1788fb29b37366c80750af8dd242ba881c1a122053d3e82a8f4ea3eb3d4c72782f31e4547be37782cd0d46593a6c0ce5b056a393a4cecd811a5d113e019844e928b26744a24137826e5df28f2c1630671403e80b8d9d090a403a5f5d2330e9e41525ebcbeb17ad36066c082b51acd2676037899ca3af065c95d4447888a111c8f74faf8dde3ebc45f51d380324f4a7dac06f17b9021625480410dbe0214a3b89889f5f1e9c1554c6b800231ac6194f4fa8fa416407c4f499e9e389415a8fb49c3f3d247d782b51c3d472e4228dd4850f0a1c34e87df8fbe5462891d1231aad1f7e35e94b100d21f7a8e2c4f3202546ee0079682a3530acc156519d8b8a5a7a165c0bd05964f2a8bfc0791aad45f616a9390a2f73ecca398e22a2eb11f42bd516d828a3baa8a6c1571dd544fe0a68eeaa24737540948e42a21b016c8915105856603ca875c05f1d41390602a8e40a1cf37d470882751a5d43866ab8dd5025e3b9a80ed3970e5e308c974901ca1bb092c124866527d542a62ec85e3214d423e2fe90e0a10317f498950618bfe4d5282dc4eb22191f7e03387dea0af1a7486d504f9b02368415c8d2ea08f4974057805b00be178c36b84a90a06182430184c331491bc6378872a8de71adc397872b26821bcc96f90daa03b1b042964f7585d63eda79ec34b20392fb62ad8bec9d2b3cf474a8f749e7b411c13897c71e79411e6b3826f1b193fe626094a2886710ccb424d59801e35627fac0632e09366e7fa9011090e366a7fac4810906367a7f4d7eb1ee93e467c8901e9e4b3c9480c4fd79fae3d3c6b382811e793f5e7eb827b04fa367a7ebcfef04fe36327c0c26504c6198c007824c997f3e0465f4fcd9ce6370c15d8e4e9903098c132801919013e467a782b71f693e067c0827304f2359a7c2c0b1285d3e067a78d9f04e23e127b7c57f2de93cfe80c8f4d0576388a792cfb3056e3d320dec1bd036a171a777c019002202b2760d0bd2dda429a750c64330b93a5e95c8204879f0f3c3a683409cd742341c54e63808a01342854e41805e020a50bd00b142e3baa6f1c47d08c93776093811a9ba71ba416488bf05561e9c9a0871c9b9b1bd46db47ff9b9a1ffca4f4dcd806a44126dbc2c7276536ce0a882dd01f128162ae8a049ab3198c133487f8d460b5ca76444d806e21fc2264a058aa22812541c1550af528162ab8a0493af275c510807915053456059812901bd340e1b4927299a32e4412a8b26998f1484847431385660c4a553c10715592a6654c8aa7080a2a6a661cab118030fec5544a9987f60ffc54c4bf38dee5d325ebd49317e615345fd4b819cd6042a5bfc54d141d29763938c089483542c5e149d393a6297403d8a40969f0614a704b458e4e2b3250cd40d27ae45fa4cdc99b279a1c1c561499b8e0a4e324b4d5a121cd23de47b96e5180123de3828703169d22be33386750e391f9e03786290c562f5a3aec213014215c49a2436b889201b41cd836b16521f9c8d4847f17a117d603c85d31112469445741e18afa270482b85f4837706240d681a9236e2ca4036926317a1019647b81bb00ca26c40d581e10eb923460408eea83c3068c0bc86350afe4bac159948f0ede1764946804b287e5cd466888d112d21ef435081e092d30acc83187d11fb237a2468c14d1a051d7603281ab1362068c0dd87d30faa1d723c2ceeb12d23a420f0d0e303c106ae4d88065037606ac5c080650f0a068c0bc47858f0a23440dd8065136206ac0d182b314322d14390919b1dd6) (q (ReplayFast.packedGroup 6 0x1943e9807324ee06fc1ac818105b20c0c5f4807315da10643e985df23561f9c11b95cb15f2070c25e815901fe07bc41491510f6e1c0c5ec44bd8ad2051c39797471b5a3d6c73c827b2d8d1166acb9178861f070c2a381e707ee4ea20ddc8b30fb201cc50187d90c8a01948e787d900e62ecc3ec830f0fa60fcc0dd89050c8a01940398be90c56572c3718bd90c5e116432c82e517ca1ddca8288b108921362172c1c90f720b943a885a51792307c03c913717a111665f4862b0dc62f6431785df30364934b0789790a6a2f4422c8be085cb15f4312862703ba0b9440d881f116a22a425e93a7138124166ca807314c506ee03988950c8a01943e9807303761ddc5d9881990325414224864500ca22c45f484d997a249242ad84d890331f9c4828be889b317d440f41bb80e62ecc5f281c90c4a17343dc81dd0ea2207c8d288a9138211240dd8b94861f01cc3ec8ab1103201cc3ec8ab109b21f640398a030fb201cc1878af897971cbc6af44ab91262f64b078be0861f0c3c3ec81a3042a01cc2ef889317b24934b078bd109562f825e4c5cd16473f3c924430f89b21f640398a030fb22c8c10a86530cb201cc0b8862b0dc60c3c1f08af917ca2f645d9857d03be2e543c581952cf12c8e26c87d900e6298c2ef862b037e060457c8a030386224c0ee8bd910364934b07812311322f448378be0955f01840d0492bae2a4b4c8a448cb8afe32d2459c07308450ec631f83b0846f01cc3ec8ab1046e206632289b08ebb01ec6ad459f903e492211bc073046e150e3ec88ca89b31f4c3ec807317d108de3ec823683bf070c31e862b0f424cac41490d322a222cc0ef924f0f6d08de6c884d900e608dca4c8a63119215bc31781e18c562be40e181e117ca22c45e881dd0ba659520f0c1850c7a07848f5918323f908de2ef8d9109b218bc03982370a86606cb0785350b3e2254501875d07c22d2c57c8be103862524082881b265e2f2a3aec41915f22ecc5ca84071dad167e9358a6288b311648c0454380e619642a188951406167c1f08b4b15f22e544a4818d1036048cb7993828b3f106457c8bb3172a101c9958ff71b1e20a409792148a871e2c44a8215032a03e4557830e846f136403981a3046e08549268d55140601e45e842378bbe364426c87af00e608dc926960f0b3e2d2c1f98a0322b603545ca8bd10a862f822cfc62f303614d403983e10b3e280c2ef960f249a2ecc5e88be10eba01e4236881917c91d7631581c91d6a48fc0c480791711167e501819d0f16177cb07924d0c7e35546308079164624ac2e38bc904760a5c235859e846f0c3c32c8d9109b201cc11b8a0307c219640398bb3172a062475a8be50eba22c45e84eb5a88247aa11bc3e10c561e2c5d98a0303921d745e888b117ca08dc91f8751226a307a6c8c07315611d762ad80791b21189e90481dc89b3136403987d917b2189c55881c30bbe298c4498a0302e22f940b6875d225e2f42313cbd90c4e1c0c55881c321560f845a580dd111a3ad45f250ab8386572c592c7b7116f243441181dc912b365453144d980e61f648558ab115f21ebc9f984d907c21cbc5a587210e0a2f843938bd901ba14ec81d81511c7513663d783f317b2572c10793f30c561c0c45b87b70eee0d6439195052c1a24340b9853508924e2494a889509b2563425f8303164947360ce926f22bf2f6445bcbb327e618ac0e48be117ca15f445b50ab8fb201cc35684229883280c482c6e317b11ab65ec862b0dc6280a211c7d9156103e61a9838880e7482c3d7806f083e18fc07c8073240a5264464894b146a29f40c2842307e20fd454b839f2e822b4428a8aa52ce21ab421281c110e21f848d297df157514560379499146a2a5c1cf80ef119229f40c2894b0a2a2b34b3190ab2d7d108e0379499146a232453e818508461d6e1f08a8d0806144e38284270a2620ba211c06f29c22aa2039c0f924161ebc037841f08460fc44a5894d152e277c4828a7d18822a94b388073084e07042f685f310da21bc091921322a259bc56687b501fe1d443ad983315a131062ef80f900de108c54b8905177a29f44ef841f24161ebc1fa83f10c5e18fc3c5819524d6089432c81950f1601bc54b894d1296100c8c884270bda17cc436886f2426454456687b70f6a130437e87510eb61424281915f0f362b44078975308ba4ff44e44bbd80de29f44ef841f146a08541cf924d2c1e2aec9738acc920b107c90587af08460fc407c806f152e277c4398aa5072207442ef842b10e246944828a3504164cc2482c39100de25344a5863f276e062456891cd0fc22aea439c1d100de25344a5862f0bbe18fc91d819d23c228d407f839f085621bc4399077101a4c54568857f21861f8440e8abb31522b32211c0f90846482a289c5ed1209108e21183e1314d108e03789df1552108caaf8a7c884701bc20f87af07e6277c0378d95146a18bc037841f1986109c43688731132203447582db159a04c4083856b31522aea07cd20b0f5e01bc20f80f9177a0fc48848a9714fa2b146208a3524ee59c45528391084504968a8812524a1108e381806f08465574436875b11322b449458513159949de109926aa21301bc9f9820f22ae2a5c5628acd168a2a94381853b07220ffca6e4bbda40a177c0378bbd129629f45629005146a084c99a816702e2) (ReplayFast.packedGroup 6 0x2b121b5c35d10dd0d5e3e981e100de0414062807305ca0d5c1b5925722b62b5cc32806f12962a940f4925d23f62b121b5c7d9018a0b940f0806f020a01cc036925706d62a640378aa5084e0e64c22436b8c5a177c31f836b24f222c48e9435785ca0784082807300da0d5c92b915b00de2b4455285cd07320624917842a86af07840378ad70fb2031408281e10bbe495c172806f00e601b44a6894b1552277c56887a10c4617341ab927b0f162b143178cc3084e584c43788710ea2454444491a523021edc364948b0dfa14f455d856b226a411c283435780de2a6455284270732062491742e5818a04940f0c1e10a850a3629d862b0f4207246a841e18fb2078455841e98c5a177c01e857f03a218fc86187e1138a474c87580a883c319144d881050fb207a41f081e116961c143d78af9041e4fcc46487210a8d07863ec81e9020a07848ad8af883c307a40f087d90c5631043ec810507c22d2c57c81d100e601b431f8a0313462e5406a8189134a0d5c5f885f30ab60a345e887e117c907a60f481050fb201cc1728af922be083c0aa872285cb1f644648af883d307840f487d90d5a1f645d9862f0fb21ebc3c585df2b960fcc06280730c7e280c1d8865905ca2f942bf803d137220521d8ca03249a583c5f097492e8e1cbc4a7436b8f160674a9c979f0afe44b48f141e983c21ebc3ec807300da280c5d98b950392062414681e917c90b6e2e681a883d31ddc40c41e1818a1f645314105820a482c0f0836b030a041416d81e900de1f64039806d0f5e0fd454b928f15a240140378a97073e252c0c292050a2a0ec4b388abb084a174c91742db83d20414062812505b6482a1b5c1e90fb21f4c1f842db818a041403781e52286177c5de8a9683d307840f4920b020907a60c2810500de1d6c082806f169e2aa20f0c10500de031451a412580de28d2082c7d30fb207a43ec8ab1024a1f641f08b4b018a01cc03685df020a280c0f08be90386298c5ec8185111a0a345f241e18fb207845f4428d8b9a3f3c85641e18fb2177c2b7862f240a070c1f081e500e601b431f862b14c6268c0f0818506d62f941d88bd10ba64612082cb4b03ca049c06a8215020a1c843849710820b0794093821516960354926960f23a652bc85f8dbd020a12ac5ef41258fb22ac43ec83f1018a01cc0368be914c62ecc315818509b250345e48bd917ca22c45e885d3164503163e980c5051a01cc16d809f014201bc56b949900de2b145448abb0e06153436681252bcd0b6e06287d907e20a3416d806f0776427c4ef806f152e29f4562820b2472455c1ae83f7154a21bcb8643bb80de277c0378ad72c0221bc0378ac506bb155409242db851a01bc1dd820b14fa0a3403789df00e61f6406283f5051a01b416d835d00de2b321aec54906b90eee3ec80c507e20a3403983bb0846495a1ddc5e12c1e01cc31f81d124725ef439783bb00b2047cb0880112ea5108e037806d13be1784317865b0a6a583c0378acd06bb041409988070806484a146c0c50fb207a655881df8c8a0192062c1df00de03143e98ad683bf150c062c7af0bc21f6403981df013e0284a4c821302e24b5406283e10e420a340f4806f15a22aec4cd8ac515122a9422583971ff907a65a58be516522f645e8870508961534366922911ce56b2062c213293207a40378aa915762b14544854d018907a63d78be516522f645e8844b0e061b3477d84591df9077e3ec91cf0bc201cc0ef819506a60d7421141df82e21f642f081df03d201bc4a6894b305107a63ec89a3134a60a20efc7d900e601b40f486590ca6126c5588b9515f2280c5d98be5112615f40ef8bd883d307a424dc06f2a5e2aa453e8aa50396636a0f4caed15622e5457c8a0317662f940c681c3112615f45ec81e90c5e583c0ef882d17c214d4406810502650a363c58195064a0d741c5828d2301108e3c58c0e86b32bd40378a78863f1e2c0ca80f8846f44d436e907f274106ee2f0936880e701cc21187d303760c7c10786530cae196425e87d9046e01cc322806506b20f845a5849b17d201cc57c80730e12070c5ec80dd111a4d345f289750b9a44bc476853b17a21124af18be089372fa457c862b0c8a01941f092050c7e070c4d1836b17ca1ddc0b9950511f6077440d812309365bca1b5c9a3030a070c31e857d0b9a1f040ee83f7103e434c8d288a903522704224836b172a1e2c1929159196606640cf92230a0a141c308892a86b31f640dd831f041e12f4039835889b3070c45b435997d22be46bf8bb2863f12f43ec81bb046e01cc32287d30bbe01948d584d9075a0f845a587210e120d641a9835d063e4fcc2a3c72f2e8e3c3218fc5df23562d2c38487210c8a01941a1854706c63b4474d8d5d1e1e1d1418f94e88a8f1c2457c87e711f63b441b28b9489b31f4c3ec807317d206ec3ec84d90bbe46ac322806500e647342ef91ab240a1914032915f0c5a1ddcb06817324fe19ac42944d98fa601cc57c8be903861f4c2ef91ab0fce01ccae58bd90e062c9225ec7d900e622540dd87d900e612f41098a62897b1f6403984bd14c64cd42ef864500ca0d743cd86c9037646ac0df85c300e61f643e98af90c8a01941f08b4b0e12070c26c88e70e861cf429a8725303617ec295974689b3434c9a68bd8897b06ec3e987d900e60fcc53185df0c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc602906917f10c7e18f813501f20f8c3b29155116623148d2874b116213340c483eb236e0c045a69135087e46c2266cb47099a01dc1808b1c899b103c8aa88c5234a174441c80ff099922c64f6830113ee103c41289e904aa0e6c21f8ea4899b1334977474ba2aa23148d288b30c3e03e445888b5031241043718b49164208ec1b08e010e9646dc89a8bb8916b174439e8b869163174439e89f88ecb04d418f83e30eca2754525830123322334407855d14ae103c522882504aa22c4392872714d222d407f843f284d22d6a92813314ce2d6cb6248b1881e10fca138eab30263ac2412d50304c6066c97743eb881e10fc1f5476594b6295c202843516ad0f8e8ad83e30eca0c048ad86e322aa233440788c5234a22244fc8b210aba01dc2d2883928c610dc5dc80ff177641a45df4765900e2d221f1ca4b087e10440ce878b071a190c07c916704060c0417a860d31c60dfe89985e3015e0dfa18fc135063e0c141838977168d0c7e10680f908224e94a4297d1033a0c143c58307001e051c397838d04ce52c4b2597d4826b0c7c41283e3081e22c453785d122aa23344078a1d01aa15743b2813501fe01e497785c5116644d45fc48b38ea21ddc46c8998916322c48aa88c321a645448fe97b491630fcc4ea4825904a22c450e945f178922c61dd83f313f120964ea945f07e629623b2c61f01aa1574baf43e3863e0e96159830c863f0c1c18f820d01f20e941f1840f07d725941f4ced516ae0da475343e381f20f8c07c8a5b1daa10d41cd987116ad0f8e2028bdb14de2ce41cd8ed4874b2f0410682b301f20d4c5c391af283a62b48d8840f03a216cc0cd9665284e490c0a383a52e0a1c845cf80dd0aa220921d2c0f92cca488c0b9899914ae455446c88c30ea241dc3cd89c10892141cb9d918e86a7295c1dd8baa863f083415980f922ae10449d294852fa20674745800f2e0a1e2c1c690d90537592cc3e40f9853601cc07c8ad4853701cc18f83e901f2301a09cc5c90ba228ba07cc0f902e20a6c09c806f1166109a09cc29b063e01bc1f18c0081f30c7c1f483eb053604e403783e31802109c45983530eca150c07c841b074a0e123b2c06f146a2a94359c5d112a503e618f83530bb2523c2bf83eb07c60fa4039819d0f161bfc2a188b101f21efc252821d174e0e2c47186b322526254a46876491630c7c31a857f0f16523c2ec88b10a8612942d148b390ea462c8258ad091630c7c31b878b2a7215fc2ec88b106a605ac07c87cb07162254c4a429b863e0fa414d8ab09157020477a429b85360c7c1f483e317650a6e18f83e907d62d2c0e488ab02e20a6c5ec8be50aa25c6a14dc8ab02e2133c14d851982fe1462455c31f07d2072430f93bd14c5225626085632c56509491141838322059c0c1478d83221e34936488d928e01bc4cf4873972201bc551485f97fa29f227ec4fd0445214e0378aa8863f01cc18f881f88762f9c40cc073102b01bc56a449b95ee01bc53d43e78bfe45721eed09f17d10c7e31e849b102a0f741f3831f15ae2f14587981f1755126e40a83e7139a273c24d481587ce0f7456b8a6f26522f123dcd1651782474218fc073063e10c43ed47658f1610f6a9c86ff23c50f9e03983e70eca1f6a1fcc43d0f710f9e1fc881502e218f44cc85f1181a0f9c54684bd15c520561fc863d07ce201cab0890d2316208c40a96070ba2217c51a48158f16067420880f8900f2a343718a4a87f30fe431e876587ba1d943dcc61d15522bbc9df84bd14b51d961f383dd0879126e2189758887b18744c7899115522d2438283f313f2609452d91552fea230a1fcc63d087a0f9c24d81711332172429e83f90be22a321fcc1c90be20fe4571449b893629f455294c91469126e3d086e3147a292c24d8a56887b0f9c21e8171133217243b28a8d1296253424e982513bd1d960b8875bb096266239ed75b2c0d10f61f3861d087a2a3451a95610ba22434835849d09b2462c56289df159a191c2609197157510f61f38431087a1b8c525892d12620fcc2f889d5133205cc92146e383921ab630e93bc8c7b01cc3ed453d954a14f45a3462784aa2b9a312cf771e2e09ec6bb45f38c321c14b55904a8be3451cab045a580fa155c36691b88afb15fc2ec85168a8f1c1406e855126c111660e584588a871ddcbf643298eca0ca229ed7092e2514660e489848a2b1c1439e44db8bb249f4c2044d98c3a55842a293f0897b05c4255d24b02fe26621f9c62b07e5127630e900d2ac1126eaf497b488b31024bd54423822a49d42e1820287f3101c93843f3a332230c869915131690eeeb8491548763070c1fc436b915617c426d435786ae275c03d8a2886bb0d74511839114490d761cc839f151d0d5e0d1807713ad0b963c58195071507a6565806f17bd07863938518820b017c84840c580b6017c84940738fa607a40f081050fb2427c03983f124ae232488440738fb2078403780c500e60b949f988c906ae0f844cd87210e5e2b345628b450a76055481d4357919201bc51a8ac515521274a068a99154a243c1cc8a1885cb041492b81e083d30d5c3e981e100de01cc03682e503d22a541cf984683d301cc3ec80c5020a07841f882e503d201bc92b89df152e0e7c439842b06d62b120f4c06f15ae01bc92b894d1296277c54b8aa5276e4974568835d03d2) (q (ReplayFast.packedGroup 6 0x230c3b78810903b19c433b872b2f8520462ed972708924bea3a9cbb30ea6280a3f6c5e7178247a23dbcd8326fa080a3cec5510a8a265c96c8bd2891b230c8cc417f891a0724199861f00de10b43ce817f2e0e1edc0ee47b98afe1dbca4784a50f351ede86988c314064d6c5ec417f839205fa3dac22d044e0d823acc79324a505fe30f81dd02fe1d623cec61f00de5adc836458d8c8e155c366966a891b0ccc03789a3085a04d41d6833300de12342c6474b840e2d422c6c57d0bce081c99880930b1a105c3c6458d8052110ca47817c8afb064410391650c8622cca65858c891b2694c12442d86664a021d5c2090322080c0b692c2866710d409a833328ca070430f90fb23310dc6321950311725692199c7d5026a0ccc48d891f06a7179c10484350f190cce09a83330c3e0dc4246817106a626621b8c333026a548c1a191891a4200f42f382090322190cc37916513d60dc41d5820303fa07343dc962d0ce608ac33c872b085a24bc8fa83451fd10eae1d58134891b34841048191075607f40e6897d0f710eae0a08d20871f1e2493243538b9208240c8817102ce348401e95230c8a25cc3dc87d5045a19ac33982270cf219f423388b514f21cac83b88c3274614d40a081fd0bfe18442978bd70a0a4d4c2814333981a04d212bd8a3169504d61d58333071e17441a9806f04ae455499488c3118a434c8d293b513e22e142ae98a3169604d42468b930f4e0f943b7948f08a211249918b8a891b17448aa88c5234a4ed40378c5311261d445c59841232a11242be8b88826b04d40bc43ab8c8a0d4c12b821d22ae1fb41c7c06f04ae298a199c135071e095e3ea83ab22aa23148d288c321a604d412b83331706628c65d8b5f06022ce2199c25706a6287212bc74b0756455446291a51186434c2e88353026a1ed43ce93b518a61234c5190a50ea226642078257136a2e7c4d9833316a51e7609a87b50e960fcc5a1813512fa25fc1d59155118a46943ce899906662d9c651830116251e762ae9155119a203c46291a5118641dc2e888d913821d44224879d16ce062465181a9236e2c4c036926316e91e768f0878b01fe54740998b7500ee44d4589457d8ab217d2199c3df0bb215fc20781d10c8606743c5838d066615f4610879c8f6b1d2c20783ab22aa230c8a890d306a604d430f89ef18a612348fe87b70ea2266412b88108f3b3c6c5b1474b8756455446291a50ba21d2c9da93290f6a04d45c38bc508220674629848d11261d444cc879d17751d2e1d581350ba21d2a3dac3ab06a64ca44fc479daf7617645bc45ef8afe5c021d5c7d514de0eac52794210bde266212bc5d90c66095c013943c8bdf4664461915111822264449857f147e103c0e88353026a187c4968a670c66095c3a887b50bde1e745db96a484af17642bf81d10c66430c628943d032e207412b4a8f8afa0e3251fca5b0faa28fc0e48a4f2392299c53789b914f70dcc5324a4f86a6275251fc9990a32296a1d5c13514990d4e1d585d106a604d48aa88c5234a28fc0378b73276a2e5251fca3f23c205148ab4a3f87560d4c3f6c06f14f50eae0378a6306a71f54106813506a617448aa88c5234a0eac0e8840f134e62b4100872f01fe1fb49da8b7b0e4e15140a38f048fdb455446190d3118222645d595af17450eae1a981350fda04d41d59155118a46942e893b50e972da439e8b828757455446190d30c3e461c5c34371ab4a09942bf874a86a70c1410681350fda0d4c0e8840f283a0804086843b07550d4e52789990bb215fc09a87ed041a53ac1a983070c8656947538371117a095451f4371a8463b8c19c83711d95293e09a8a478b0e05e21d5cdd907550d4e5238353149d1fb61068411060e39923aac69b0ea91f960378bb283b31dc43d187a514f2342c12187e4826b2a3c0ec80db22b62a5409a8bf522aa231c47588c5234a230c83b85d10ee201bc5ca8be5031227040d4844900da498c5e885570a9612143a187ed17b12a5609a806f16522a548aa88c5234a2a3c0ec80db026a01bc5518189073647ac5f24aa380de04d454781d924022e5254ac13517e92a3e09a806f17ea29ee9948bb283b304d494041c5a086519c2a99462830f23148d288c320ee434c85689c1035207640e28187268529e607c8e0094d301ccaa54a5980e65512522c0732a81111e22394369447111ca1c4a1981f24a5a1aec06f06b927a60938bec936303e44d849d7805e34524e2c19f2cfd26ae2f191c293373eac8dd435993320d624c6c171223d261607c91dc92f303e48b8497781f230921b0c0f906c10fd607c83f487db03e41f643f181f20fc23b0c7a30ec100b607c802c92eb03e46134261845609821f0c3e11db12076320881c92a716dc4e2494f8886555a434c02310d1185e22286168fc318fc3f048bd868622f24a3c021208924c607c8f0a9257081cbe6490581f24eb2476c0f926f122de07c8c18916b03e47de469180e61a42459c19525511636b87858c8f5717b492343d38f560f4a458cb172a31220e2de97a08ecb133c4d5474b8f12263233dc0732aa1168e2ec85a28a4b156c5c743358cf60cd2266c5bb0a4910deb9c933887d70d0c44143e384e2448218fc7a91a161e6a09ac7d5026a0c7c5af830514de2874180855d22aa233440788c5234a222459c8077086e20e4a318c0b0b4a) (ReplayFast.packedGroup 6 0x4ca40e4935f14224ad41b98bee83934d7c53340758392062c09a807523922c0203ac18b07d616941dd813516022baca06831727fe01d21ddd329077604d41fc85cf20d62c021fcc13504af095c4f143eb830e05c437183bb826a4d7c51d418b87762f8c0c543bb826a2bbc09a8b0f03165cfc246418b830e04d430f90c303160fac0b883f9080e263c4fc92d917720eec2e785571d6e2e1a203c61f026a061c0c583eb07f205c48618407143a273496c8bf90776191c9cc8baa880f061c0b890c31372101c1dd83731415101e4dc80d30e7a101c2e78b9a8777061c1dd83f701a50fe63198aef161e278c4b180ef04224b6457f85cf0c8e155c5a088c3118a1bf48a888892c5645bc582875108da610426d8449255a4cd21f5c18b07d60fe418289f887f30fe4b468a6e87f3061c4dc86e314f50fae09a8aef161e1b8c51e43bb8bb21e2c0ca9717201205848928ecf0b35078e2ec842083b7114c8ca89ab0ada1d8c129418b830e430c31994eb0316070c0ed8bc5131e26444fc8b490e0a0fe43568a5b12ba08444fd8eeb2dc2472a0edc187031653ac2ec81e313da2d7c0ed88071686084443283eb2e2e2d1a0f1c187031653ac0ed81e3077628745c18211060e0faa1ddd5611206218c22c41e3830e078c4dc85e883c7078c5fc8a6f0aae530a0f1c61f2ac21b8c486964114c9076e30f81710eee4efc8ca8a7b14dd062e09a861f15de2c3c4f1896315c655841dd890d147a462c96c864715fd061e3ea8052819f59ac325400d93325084006405393324dd44cc800d28421362006c9990b92187c006864b00a623042a98187097a103421f8d2480a71694006c9990b9214640068053026a187c587864b1182048c9cd8baa80a7061c77c84bc801b078c0c384bd0c3e26642e485190c963be4460812309be4e6c2ae81c30b92187c32588c321a6076c46388eb119a203c83b88c11132048c4c58987020650449cf863b2592549406780531746062c5cf800d2972221439292211d661d0226fc5191332172430f864b1182048c9cd85190aba26642e4861f0c96230409188c321a62524b7c88cd101e04d45cd8103173a4eac18094f283c7061c25e861f026a26642e485190c96230c77c88c711d6224407c875715fe2bac3ad846f09be2c04a5c906903c610fc21a83e889bf157430f80d70e06464ca9284df0e4a55ba3adc12702422c143978727020e10fc72547578c3e04d44cc85c90a32192c460889907e660745718b05091e0c04570448f8ab2187c32588cd101e2314444813500f61b3442d93ab0b1a123cb508b008ea71f8c09945a5826a2b9225ec5a5178a1d4c25e45a5897a061c2d2861f1332172428c87530c96230409196a28ea726642e4861f259614622d2c9990a321d6c2d283010be710d40ca878b0bce40241c69125230210fc45845a58b92187c32588c321a625245a444d9826a2c3a0c3c9990b9214640c3904b0b4a17cc526861f1332172428c904b118641dc25588c10b4a070c09184d88be726642e48519030e412c2d288c102464e4c52d45a5918a469446190d31182048c0e18185259a5fe4c1d4187897a05e430f89990b9204d432588c320ee12ac2f98b0f133204d42e48519147a187c32588d90eae03e43228127042e51b418082631d4e088457088c5234a22242e480770b4a061a2f9c9990b92187c28c864b1186434c09a98a315c512f64cc8135097a2bba2a9c123038641245b3451993324dd43ea817f133204d45729421161d13668248a5689570c94206928512f2431445a4455864a22d42068979061225b40128c54885b03e4878430f84222d620bfc61f133217240bf842d08aa412c18788c10246070c82489f688ab04d44f1442d895610b2187c8c320ee17cc460812301f20c942069395250a1e2c1e8830f116a456407f87cf033e4f3c4b682670cda1364b27442d82fe04d428c855308aa10b229ec7710f69115629e843502da04d44b382110bce27ac4b190f701f21ebc30f8307060a2b841318ae304aa1c147c396e92c9622bc390973b15fe45cc33f918f08aa347c3cd45f3845a089c45a4553826a28f42a991f1060e2b822a9c17f0a3214f609a8aea8a3326642e4861f064a192c4619077116a10341928cb312ee1e2c9429395050e202226cc2a1317912f6c258b0e84af4ad457f417f933205fc12b84bd03862da489d87d5178912f612b813515dd10b63ea8b0e84af14644cc417f82fe095c09a84bd15dd095e3ea817f026a095c25e89e284af179c4cc85c9042205b44f5816704ae412c46088c3118a048c869888926560dc4b8b92b524d601b49248b3917f21b342ab840920a10dc65d583050a79095e4cc85c9026a258c5878967005641ac58084c524460dc458293512ad6158c12b96ae86e3172426c830515c5095e9a7830528ba60420bfc7d51332095c5e2899904ae05fc18283f884af05fc09a8257209623040918b0f246e29ba12bc7a10be60c14403417f93f2612c50e413582fe1f9409a833300de10b43b791990aa6230c5ec90d315ba095a0bfc7e5026a0ccc30f806f17ca10b42e4855d0f4e192446190d3314641e45a5875107ca11447c78bd8826b04d42f3819102fe0ccc03787e514061d4cc138207244a24945f08371172a2ca412a85450e5e5d1c0a38f948fcb05fc19987e48aa704d49ad855301ae))) (q (ReplayFast.packedGroup 6 0x78c3198b010a8e03742a887aa85eb0bd40ca85d90f1615fc30e83e10b4a1d44b11890d2316191c55d92b524b20f7a2d2c2f507c21c142ec878b0c3a00343cd86c92a4e2aec95a913506190f860068a8c85eb003417a8751151a1874b11890d2f6e28d217ac3270f5e0bd41f0840d09210f863d783e087bf588c486918b080e5c2a1d9d0c322d502c6058942d13a10c9e2ec878b0afe1ddc3da83df0c8610440ce979f2f760e342e3832700d20eec1d981730f1d0f7e3d7818b00ea05c43b541db81de18cc0ed42f580ea28d41ef85a50c660bd22f9c073103d16962e8848d158a2aa42a88b4087c328d42e89607118e23ac4608123091a2b1453e83e10aa2061481791272bad0f7e1ef899885eb2aa417a85f30b4a1d441fb81e28ed71d6430e8ad68eb328d453e85d10c962304091923715510f7e3ac83de8ed3230c83b8a35262a2a5a182c77730810036182800c87c3187451a8a7d091a0f84a16475b8b0a066419388e28eb32aa451a8909152d1d4e1cd8aa48e7b2aecb748a888dc71fac08e85672f8517ce5548a35303229f22cac9e9140a2dfc50445198206041c53b448f929a061c4e543f98c1618149fe9232801b1f5400643eba1aa0124abc88f285fb214417e43e1998240ba1efc07515ad0e3e4b482b086ff46244234373888a110c2584353a10a43dc01583d5066e2d8a180c08d2e890bd65548a350ba255c20e4c16106c10036180800c838b45048db41338bc60e3a058c55d2e15003621f82f50fb204cc1a9800d0162190c208819d22ce0ccc101860d13621e2c1c6837f0a2d02c609980b100ea26c4abb8dae8163003409981c90162304453783f9161d02c6006835302660724058807706e62c343ad85d11072071424780ff160241a457f4373881a070c1f58185020601940f38373105626648d282da816329b40588a3c8393287450d80b113c504ce3ec83e107be0d4c0e48411033a080c07f89df026662e45694133882206743c5838d0406459c3088d8315aa01dc2e8861d0c9623344078063295603fc86c811f026611d49fd41c993be2b5456b80770c3a07221f0c3df06a6277c56b8ad522ae1744b0388cd101e29f42ae8077273d0f7e0068a3486a71f641a98b3706a600341ef813529e60f849088ae087c304d451b80b114850f7e5448353801a0d4c5d48aa5026a2bac0588baa86a70f7c1a9800d14da0e6c21a8a411dad0f7e1a9800d14da0e6c21a8ed707be20947d043dfab762c321a9c00d06a601d451a839b00ea154cace4353801a0d4c0c3857f0bb20f7c1cd86e287bf04d451e80b114dd0d4e1a9840f104a28d41cd859b1d490d4e39e8ad6801b0bd43ec800c85ff504cc2a97fe839329f455481cb020615743a9400d801a303410b85f3081a0f84692400d801a146460883331756287430f8387161d003628c800d07be01d44d8400d83922ea428c81c900ca05c417f89c713960d4c00642ff9436225cadd8eaf02064e6c601882d101a214417f872514ba52e45fb855b2755072628c818702e201d43ac876903922d9c2ca93ed23591da645e8b668eb30ccc3158759066618ac3b4876b070e2b923b5c3932e451da64f1840b1dc51d6645e8ae5070e27ba28cc51915ad1d5e3ac98208a3310ec3ab873d086a348401e81912846080c6c187b7023224dc28c825517491d5ea91873d93be2a9456a8a7d0c3a0e1a371cc632ca507260b881c88c7734d4a0b45e98b5e170c0df400d961e2c340068a7c8b4b29f454b88651549166e12a8aa48aa72a9428cc4051551137e12a8a7289b7154456244bd8a5a14bc23a8c22891b2b143818ad688b314e45664421ab4a3aa21fcc10331710086012802083935d441fc40218032004401081c8880f15142ae89da87f3435447991d502de621c6f643eb80ea061c0588135060a085c1f0c5db060a05a40ca83df087e4da41dd878b0c0a26b4a7f4217acf64f3a058c645026a0c1410b807501620f7c975930502360f843b489d487c3070c35643bb8f162a3a058c18702e202c218bc40b168d02c6058831707760f3e30f93be8777187c4ea838714ad0726b32957a834317440c291a7285902c61838435030e1ddc2ec80f900ea0c141dd831700ea0c1407c81870eee17641aa83e102e60cac196857f12ea56943da8135087e27943c981c9272e0f3c1e686150342308c058866522622ed2058c1350bb23a8c2bf95a50cfe1b7c15383eb0162478a0d0c66d2f0e0ab400c81a087d703e43688c23176907262ec857f2b4a0f844f28793026a50ec8c693db03920fac36f8aaf13110fae2bf84950162440a1f0c13529e6034a0e4c5d9231a110c2bf81350f260f848ca86df2c962624b4288950302529c5888b4d0b9e581c9b988c5019a22240ac85350392136c2368a4887c3110c2328d93252a1b440ac90852fd1072630f864d118a46942e891f103922e6a1ddd1d52ffa0d821b9c325070a0dcc00f95be86e725e415182a1064a1dac1b9836102e605ac3bf90ca86e725e4150897701f259941228247211a0f821b8c50305a2141218bc075030e062e2068325070a25dc2bf87770a860a1c1b0407580ea2f1403a818b026a2bbc5dd85512d265c2a03ac0750812034a0e4c07d035101d626c80751aea062c03a8317030e0dc40e4817126be487c5bb4371831601d418b85d1242253241b88c4c862f) (q (ReplayFast.packedGroup 6 0x2c459b466985161f7a2f8cf6b057237c22c0cc911926185229fcf331ece0d1c7a0448f9286123c2a28549141d123e4a18a0d0aba2fea222c5b10b8212dc27884b88267005c099910e888700f4b4a43af81023c0a1b9c78b082d0d96013801500460074490970f126d0c368f994b6855b1e2c1c542598412268c10bc06f1295082621d800d062e25f4156822b045a082433c82270cd60c3410b82591e5a0adc38e953e861b005c115822d07a219f433c8227004e005401182290cd60c347e890cb13020d947e54209855a003418b86790456089c3358208855b10d4156822b045a0f444c7430d845608b41149474855b25f400683170456089c116821704b23cb415b953f0f86211a12cc21712fa08ac11683d1044e0ebc7e8421792fa08ac113822d1f3e3c8c1a28fa484131c7421941a995ba0c5a0d3c663288d06862fe9428823b005c11593c881eb4494ad4874d0fa102a63ea80a881e735f47bf827b1e3902a63e98b7100de2a4a014c21b1bbd009621f9684802f207400b8147279d005e01280f5002e24a40378922803f12046d44017804a005c489806f122d005e01280f5002e00a400f80a9127624d41d18077034e46944628733111a14fc2e8855d0c9102a600f802500de25ac03b81a0803f009407a811d0c82005c2c08445003e03cc03680a90bc61b741b985350aca223429f85d10c9223148d281a9030206242e3878b127201bc4c140f3804a03cc037883103430824446853f026a06844aa420981ea26ea079c0f5002e00a43998025127603d408e8443088a223429f85d127ca23148d293f51272082449e85e301e612ca104c017005246dc0c086ff02ed03ce2af85f0804b03d42218677004a19a400682ad103a0824c328c51291e1c6c2bd830d0dba5dc4a7a80f284131f6424740f3801a005c01280f3062e096421c8dde81eb03d43ea89cf01ea003418b82090cee19a438e8705238d03d608e86412996005c0148025003e19c4356806f122624dc1c880f50a7e5c6444640f58ce21ab410b806f002e009400f811d0c82532c01489370722082407a85e7088619dc33480732c1e24fc38d8fea8d5b085c10480f50bce047432094cb0cee19a448b893b13421ab4039960f132a1c6c9c046ad927618ac3564671842e082407a85e7023a1904a658671122e24ec4bd89a10c5605c439e86ad911a04d4356473d9342047422186770cd2583c4ca871b01ae15543818e331c5e159499f467180de253210bc7d3023a1904a65853f042e253403786ac842f1f4c39e4209842e082c104873c84b319dc01282ad05cd03d608e80170cee1114012867101e603d400682170e56096439ec88d026a2532356c917133e25541c3898285cf0b9c6f483168c9f2bbc2018bb28c8f14bc29884c70b8211d48b9831e8bef1e2c89645f18dba4c9a18bc5f116ba2a3409a8ae3151a01bc5a580d5062e034a2f8c95b151916960ce84110405151e24b84a70b8d136626c85150a763ed4564451597aa01bc56044d98a8a1e742a884ab80de2af224ec6350ef24f6c22e86aa892318d4ae4445584564fa2217c0e7098a5ca2206c157085d0fce4b08f61223235aa199c13500c90c9e6188c2c8537097cacf418b86923a3a06ac7d5016201d414d40b18faa03541838327016200340c584ae816302c4193800d16be10ec21f818b16722e0c1188e9083171e2c206800d272a25e494289770316193c3ad8176864f03540ca821130de0354058800d16be0034108830f095e0654206878b24d634941dd838d02aa052c2fb860318562cec68c843b1a1103563ea80d485f7020471e40d581aa0a6e0588ad681ab1f5400680b116be187c26c81c3143a03542ae8b5481630a6c00687af0162014c546429b85f610440ce8327041a1ebc00689a729d65214745830702761e2c1c6829b06650bee3d782fb07c202c4029861d0eb10bee20680b11332172430e800d2096230c83b82fb064a25e49428455218222d21f0c0b10f5e014c1938211256a065430e986f0e0a1cf21efd64b0d2e543a193c0b10f5e014c0068a8d0f5e02c40298999064e17c45544333a1b2080a193c7af064e3034058899900a60034979876920950c9e3d780b100a6003454687af0c3a0c9c05889990b920bec82588c320ee12ac029876a864f02c44cc82fb0b921ebc0298ef913be127455442fb816226643d780532096230c8a896e7152d0bd685989ae84af4a3487941e38c66596a06ec5d10b9e28a2058c0dd0666003454680dd033a303420883330c861c141dd82570ea2078c3d08aa92c46269c058425788221e2c0ce838d0bb232a20f1c57f01ba067432185d908221e2c1c68c212f766034bcf8c0d06660c9c3b9876303c619fc10689a7167a459a0f1c61d0ea21ec4058c90d2316187405840dd801a0bd40f180dd04ae070c3568a4a84af0c9c17a80dd0386078c3d78075081a151c35683df2c461d442488a6681bb078c19382f5001a2b8c06e87512c4624348c591551479078e17a82570c3a0becb4981e285f7070c2ec878b07be588c3a8879b0d92034c925881b1042434c09188eb11865c4c2d081e705f614521efc90d1046492a12bc2f50bb20034571878b0c3a0fcc38283df0ea21e6c364952704ad0f7e1f9861d2c4624348c5864704ad078e00691990c8e27b495a8b4c81bb1c143d78075081a) (ReplayFast.packedGroup 6 0x1a463488316915f22bc18b496fabd60c5a449c893062d25b61599148835f0acc0d744ad856612b24b5c2b3133525a6159988292cf0acc614496585665f224b1c2b32fd125861598e9885570acc155495bacea0c5a4aad853062d251e159894692a70acc745494d8566463a4a5c2b3192d250e8518316927f0acc68c493d8566354a41bc2b3106d24ee15994ec81ef0acc07b42238566088a49cc2b3251924c61598930926f4d2c18b4935856646d2497c2b31fb124b6159973692570acc9cb492985665002491c2b325a1247e159908a92370accabf4917856656aa45fc2b3117d244e159940a92230accad3490d8566336a484c2b319492416159945c92070acc85049018566383247dc2b3233523de159913091c30acc47048f5856642ca43cc879062d23b6159890086a30acc1a8420984120c5a388c711062d1c3e3878316912f0acc81f42e385c60c5a16bc2d7062d08f611e8316848b091418b425185660942169c2d3062d0f961f28316859f0b3c18b42d585aa0c5a16cc2d9062d0b7616e831681e303c418b42cd859a0c5a161c2c3062d0b261648316858f0b1c18b42a385460c5a162c2c5062d0a96152831681d303a418b423b84760c5a125c2b304950936159824c84930acc124430b85660c2a154c2b3055103ee15980fa855f0acc15747178e2e0c5a38ac715062d08fe11f8316848f091c18b471d85661c72426c2b329d50fd615983f487db0acc1f6430386060c5a072c0e5062d03ae075831685430a8418b445188a20c5a38cc719062d20860ce95f481df03bc18b46f5a5f200b47838633017d0bf617e882c8cfb5f2c0154647903a1696441879a88470c941b043b18cfa3c7c79483471e410afe37a81e283bb1e2c40f838c8127024c3ec8ad50386003418b87d918221c14315805314da23ec1d881dd01fe0bbc0848821181221342b184c12d5e0afc15e84bd268243e4066822f1bbe10e4a7244118fb2003418b8c1115aa2f0cac398672f69024e3ec8ad50fb226c46088b0d041a024c183842308221cbc52e8965112e3e22049c00d01260c5a208c00d041a10440ce85a522ce051c09d90610f16592cbc24017802e191a1fcc01707f1115600b845484a7005c12941db802e076a1a9c01706a5237600b979a91b7005ca264183802e060a0ecc01703b10c7e00b831e912b005c44a48d9802e2faa465c0171e9d22f600b88dc9173005c73548b5802e3a82459c0171d2d22c600b89c890d3005c434433f802e0cfa130c01704c122be00b94bc9127005c90747e1802e1f82448c01712a5223600b92229107005c8d14865802e220a04ac0170129218e00b89bc90b7005c9a84851802e4ae241cc01712551b9e00b86e69063005c8f1482b802e2412412c017237d208e00b88ec8113005c04444e3802e138a40fc0172119207600b8d0a9023005c980480f802e52223c6c01721ed1c8600b92428db7005ca18467f802e1b6a219c017122110c600b9232881f005c8b94409802e443a1f0c01720e50eae00b9084861f005c47a4263802e421a108c01720b1082600b905483c7005c33f402b802e00aa049c3f7081e2f6c5e140879b3a1ce46cf4053860e1f540498a8900a6021c0b881aa810f005c0498053041205bc10885db13d6021c3c68b3904c6003418b83e103c5098e006843b0e42098a0f1c09304124b645968b1d27622b82029c7d90126014a043c7d90126014c00b800d0422024c043857f0bb627ac104816f21ee0c3c39081e30c660eaca7b9148861f05bc10482110bb627ac187420982e208221d5c0170c6605bc10885db13d6003487b830f119652b463c430f8862098a043c01701260844006808710121c84a4c830f305a236c029430f8126035459b40878126021c06a87d9166d021e3ec8017001a53ac0498211305a06448948433044e12bc7c0816d23d2098c2d780872e39014e5448053166d098e40782630fb20c1c049800d062e20440c38b350e0a10d41d5900b15be10242058b1f061e2c6a408c0931511203e0b88263802e0c1c108800d095e203c0a587d91022176c46d816926d2098c01590f7017a10cc98f48118422052c0be818f20bd203e108800d062e0c1c257878484c7024cc1680d500ca2a1a049c211001a09b421d80930bce49ac4f5933504c60f7c74a48098cd659221efc7cf1d8d05fe2d585b9037d024e108809302fe21fc136800d0faa20220bfc093001a1f541ef40938fb2003418b843b0296024c10887848127050404980a102aa09b4108800d024e089c85994ed1c1a336c3f2866302e253f43ea816726822ccc5eb817f091a40dc7c98277200105fe006817f11ee3c0a404d64b29fa2792403c017029603b44b747eb8a16054428147e5829663823dbc17502f2012cb9347b180e630da3d5c7cb0e791e862e185b324b51e761a180648ed70d0c42381610ed605d23c7d0a105cd1dfe79e8f4c8ef32bc40378a748867003421983168ed706c48d64769ad322f342a08bdc87271da4540839315351da61ce839114fd1d6e3ac8c8719ca0d2466547598eb2320c64c4759868a0d2c66a473d80e610ec3ed47338bce1e6a37fc6ff1c3a0d2470546ff868a0d2c70740398d2a00e413e8481283e5e0a356cde11ba20bc46eb467d8cfa3eb41a28fa28cfb0d2c1a48f9c8cef5d845e8467185aa0a0c62340b1a9e6)))) (q (q (ReplayFast.packedGroup 6 0xfc6423834b068a139c4d982f1058a3e8a178c827108e1eac689800d068a0d2c03982f11b161e0c0a083f08f07399c3c181551fc22c2c39b826f1fce535c7b94783801a208476943f1868a0d2c188829513721e0c7f3873b30263f82178c0b50f56344c0068345069601cc13d8f55106620f459f87e92f160eb44d88129025e399c7698fe104720fc47ee87af05e226d488549b1816a1eac689827b1eaa20cc59f978b10761fdc4008035068a0d2c03980df01c2133c26b84d51fbe3f8402592950f061cd47f38b071cce53e499489b0884b0eb421249b985120bb47b949b5899e2c1c7f349b3908e0b64273c847068a0d2c27384391da5139e1a58345108e26cc3ac83f507da1e9c4948d13056e3e8c3e683c1159e373430a84e71fce1cdc7f044ad8c6a12b24d9c3450696209c15d89291fc9263e4c7834b068a335a4c7cc9b068e3212413c6ff104d24a63d5884691fb339c1a48c88820b0164082459d82462304416889f2b02167495048f99f82381426b8fbe815b11f405648279bca0d1c6f84821836e087240ac64310411ec600683f08f070d141a58fe282f7179c0bd4405880a2eca3b4c64f07f653621fec3fd0ed201bc56c882716291da6538818d1501136e65e875a83173b840c58ec8895703e41df8165067111668188f5706923f6a213c5510aaa2802112c5510a8a12ac11243fd80e62b7c0c68b2687230e445ee854914010e462ae854513fd08c63b4806f063d08962a8854517a5076e0398769031a01cc11281db0a822bf2112c5570a8a2bea0edc073160606345ee41cb9f52400c15c8e18831b06341d6841f07e20fb440c81cb07fa01bc8c889df084e54a447c81090c362b344ad8ac4831b01cc40a845900de2b5c0c681db0f1601bc201842710ea462c82592dd15a22aec3b7913483b7076c0378a8883b7214c0c6878b03b6065450a822508b201bc20f8395073a2b5c1f287a704620e4443a918b20962b442bf863512fa523c3d88c8904463d1222cc41f0f5e18f20c6c18d080110963d783f083b7076c40c440180de2a920edc1250806076a1c8d6f70729076e1ca85d1030a0e7c47e418d872a0e44200836303ca107c039818d043658f20c6c06f072a0e4440c87831512136c0c6840101f209648a793e322c6109455485cf15a221d41f28abb03b6462c56b9261158a1164b854783872a0e4440c84db031a10041b1806f2a9e5c34554886d10ea0f9442e918b15ae581c2cd91f68c9b05a401544db872a0e4440c818d080201bc20f83f527c6467c21291630b9e17b443a8ad11576462cb8384db0c990dd63c186b106e90e5607c839508762dca411c9390a151fb62ec9370872b03e4916435d86ba289c548839515350abe15781d111651d9e2028bb08e430f4c15545b18d462022106c5070a0a1a8c261871c81b7036c113820d086a012439040db8092036a197c8ef23164e8c568431f863e2b242a08ab6863f155c2a28ab483b31d0ca408320827b04d45f341338a8a2b1a06dc13d01b615b42f1813303b21dc418f928311e90c7e2b681d90ee2089c18f929b0d4609320ecc9390ece0922099c56d0c6e089c321871901de263c217908f0c12130c428813305a6114209ec8c90fb5036e06d82270c6e04f438c80ef063e420416987d1060655e209ec0db0c6e089c0ec831f125204f426280e70a1504f609e863710a20cbc28585070c22051c428815703f90cbe1f681d12fa504f631b813c863f18dc07c8771027b1f4483881a1210204f40a780e7053721440fe41d981b6523c11386a30f621c343e187bd12360934441891510461844262885103b200ac04a81110b6226cc1419573063d0766113891b0d4609343868883122a208c26286110fda0cbc108881d0b4a076414d832b125660c214dc6110d460934113953d053605144d9c4171165208e31b8643104618540e781cd005524562d585830c8d208e3f6946c8deb5d1c0378b448b63208c23c89c483b31a8c126891b0b6645942d882270e4218440fe8111005624ac19782112a7a60c414d841681b7190c853857f122a18cc3ed80db098a039c08681cf2d7a18543de842f136a0b0a06dd0a7122a42a43ed86a9044e190c42889b3137626e449c88f501b61bd41aa81d90ec22614108870d137b11e44d649b9a1521dbc319871901de26e4847898521a926ee3b790a90c661aa411384f1136a26e486a80f9130a265c1fc879a9373006c11d8925287926d62bf84e52a4213c485482270c8624e447a89850dea07624d9c227214e1aa441889390606093a4d7c66d098620424d6c8831edd269e36381e2934b089c015888d009a14124d0c5d9109d267e2dc82aa8eeb1f3c3ba8360933725e4150881e932f1e1c3c4843104121f4237ad0c30eee17642bf819d0a860fe49fe882285670acc37a478f85661e3a4cac2b32d59264615998a090130acc87c44af856620221efc2b307bd124615984ae862f124418b498fab660c5a17ac2b305e9115622a831684a7094c18b41db83b60c5a12bc2b304ad0d4e1a9831691bb237418b402180420c5a006c00d062d13f615984fc931b0acc98b498b8566592a4c3c2b32039260e15990dc91b3236418b498185663eba4bfc2b319012576159895c92fb0acc4c6497b85664be24bbc2b331110c261848316867f0cfc18b479f8f3e0c5a130c261062d) (q (ReplayFast.packedGroup 6 0xd3e10686ef001a24ac3ea893f0af21c7449181af018e0b2c1d285ad23b216dc7bd42efa68223b2165c20d001a61ec3de87c9008a10fc21d800d2396259c49581af2942308c06389cc841b0034022843f08761e120a4c73b0e72408a080cff105723842022c43f008a003421d814911a102ee2428eb300666262022c20d01260a0c1478291060e09b40a48435087e10ec00687d50b62011476a8ee90d5a355c75384cf0176040402a8ebb1d7a0bd427888431d7e1fdc243958e817702ec759887b21ae015417a8ada81773ac476282e91ded01162d886a309f201149fc8975017631b4638873918ed095e4ea84070a922b22121c58502be438a106c093060e052421a843f041a562c3eb87c90f7a0124006835b0d465e5437688ed123625d4356898d25ea27745d08c6c841b024c1838149087e10ec4e8800c812700341d280530faa23d40a48435087e10ec121809304ae0b2c5198a210e0a1874b748a290ada08343f28507277212d2165c43b086a05240498257087e3b5454480d50ea508361d2856d11ea26dc2d8887f0d460834a5c87a102b209342ff81ff18d1024e121800d074a1f540494243829210d421f843b0485095e3ea800d00ea12441e842438faa0034c3d83a5010222ac761987d05de04ec7244149886a10ec0a48307001a014c4848049048609348ea8665235251bc2ec8256829300341d2828f218a10d421f8149070a14349b4824380920d5487a42418e0e300a0a4c1492afa35ec862843f08763bac6ea8435087e10ec006870707d227cc54e4149801a24ac21a8241060e23d40a491ef1212260c28590810bfe327a120c00d059609042bf8633054e25d4121892c854f24ac2ce8822848700341d2829104860a9c481834e854f0a9c3bb89e38bb216921a7c00d035e10fc21d834e923f414c8198850855325d44c04241801a10fc1d2828f0522090499a989b0e650906006824128de0aa2120c179001a0e941138435087609041aa946f28da1e3448f49dd8a6a123c833859493ab101c4ee47ed8b7216d42c287ec80d716bc2d9806a93a70a047f849d1b0f261f24e7cd811b852736ab28ba11397123c63740bbb0f2441428080bb017e27263de896c938f1a8c024824c925b24ac4968d47055127069168a908b3b06bc00897248a73019454844dd8746373a25fc621258213720f6c4bf0a72100c084859d03da514c2d396cc9377186cbd949b5a2ca475c04a49b38ae2177405082130bd212ca4d7c665135d24563da89148fff0ad43ff45a58f6a16924d8c3432c99251e20f8ab086ff0d0c1bf474b80a61d2a202c3ff08090bd613b8d0284af0bd412b449d8e261272248c355092124c62a091b28a4308a429042bf84560afa3dac7b504b124a6116874903c522b6456839491b31c5446c46178b6a185a448c5bd112123ee2c2894690931ed449848038bfa623a3c1c1ab15610d5e093878300de0d5a3fdc34303551fce55c806f179d1fb6035802a8fd301cc423817902c2510a3c1c9e713a51d660008cf9056e322a390c0590239107e20f840310bd19360b7864c8e173e347ac82711b551a2e38c85068b1f0a540a083108a4302e4031802a8a3b1e341ec44fd83a20fb215fc6b7057d12b60ca878b0bce27d221cc78b0e651096256896285670accc3c43f5972204d454d43f184363a7a157c84707da03841a383f1108e01cc1a18439055e455c1e1c33306b90abe4238073043a055c4238073043a0fd41a181790f4e0fc4070834708720744a96863525d610943ac82af0f9617c40a28f2912060edca1983c2855f211c26187cb068e0d0c12c85f10a0e0514794804b076e0aba21cc2191d3d10963ac88470686010c1fa88fb07da05e4b9a87a709fa6102070c3f1108e10941f880e10872054c746443981c20fc44238e8d00e62082070c3f101c2109442340e18a3a0fc421c853f1ac60384423834307ea0fb43d385210c6e24a41598dfd12561422290c84700e661e4413812f0b1e27742a889d88a3b24a41f88e8d029a211c21d80e107ea37f43e680e1108e0fb41fa87a70eb20edc26ac3c10e4110e621c80e107de10ec423443987e2055c746442588723a32070c0e1104e0b6442340e187e2211c3d58f3709aa3cd407087351e7103861f884d51e6a1e0c1d880b5108e1eac79b80730e7614fc07084cf09ae2c1c7988e4d084a21243f9851d081a3a3228ec47d0946358c140974e884b012c5838e4d001a5e2c17582ef075a3c4479794d72682147423290df06e61fb2070c84700e60fc43d587830762135479a8f370e7614fc29080b50dca3cec345800d068610940704521805e00dc6b18f3102aa535c2518f110af214841758e4c81c302d400680e089ab211c3d5878307620fc479b8073068613543f489b31e721c2c05a800d0ff63cc401b80e181c2049c4018e4d025226c2401c5212fee4f9a3fdc69b0942436c18182950af2358c290802f1c9a04a407047e987e2211c3d58f3709aa1e0c1d880b5019a14fc4da870b01c200bc01b8d631e620a54042c69b01091c2e1f888470f563cdc26a8783076202d43728f3b0d160034212c7fb10062cfc3f4978b084a1c2a4dcd07d03c526d6093812f0256358c7468e4d052a0164a3444d5899e135c26a49b385e60bb472691331e2126c674688211ac5135626a8f311bb614fa3c1c2c5108d) (ReplayFast.packedGroup 6 0xaa170c08d005500062bf8001133210fc2bf8093214e000417086090bf2142c5ff849107660a3cb1b43b38092104c2bf8093214e000417086090bf2142c5ff8491044e11340ab84352e960fbc18882c3047e0a0c1d94435844e1404afb84348a030a0c18844138afe024c853800105c218242fc850b17fe1244209857502aa055c024844c8827104c2bf8093214e000417082910c1217e42858bff092215a418844138afe024c853800105c218242fc850b17fe124430085b50b6e16e42d5857b0ae6304c29984130b5616dc049857f214e0b8400086090bf2142c5ff84910af6055c541817f0f361f6c268c77102f1124663f8c39187a134461d43a785220c2a170c2d70b6e16ac4e3989b185d01fe0a683ee8003000443f857f0b0a012403f83a705ae271c141829104da0b8443f857f0126429c81a814d30f2068c2678ced183633d46508055017511362bf8585074f05fc0bb407f8b6e000411382d7138e0a0c2da85ab0b72180443f804900fe0e9c21a8c13082110d6306860908690e9e141829105ae16d42db8c9d120a1b1a03fc5b70b720b5c48b8355138e0a0c1c5829105c2012435180930c1a182c304857f0b6a17e464f83d92942327436388ed269e01141f7815700fd00062bf8585074e000221ac0cb0fd90fa60378aba87bf258416a43a780920d540be40018002338c66983a7072a0b4c1a3989b1a450e9e67c800180020a0cba880932d9e0e9a000c57f0b0a012400080f902f900061ef843f07d20b0c2bf8093214e000430485f90a1610d46508c1b19da0bb4049848519ea33f4209c29120ad0fa61ef85b70b720e2c30485f90afe024c853843f0a1632846678cd931360d9c6198ced1a02306c26b8347172e2d9424283e919e90f7e2db86090bf215fc04990a7087e142c2d5828f07be34f4147844d0afe024c853800d0586000421a844b0b6e16e41c58412889b15fc04990a719d9104e66c8ccf194211341b38412889b2a145558397153910fe16a93b90b6e16acc4d879a887726645d743b38b6a16dc1d9443781f224e416944078d5224ea049c40706be024c2c29100882301141f74407812616dc208857f0b6a16dc2d58437080d104689a88f4880f0b54655879a852701bc56140938526101c123823b001a0d5402480f9012611f411382d505860b5c0008411087610d467c443b8afe16142da85ab0d7a3254a6b83112a3212cc0ab936902ed10d600685b70b720e2c6768cd9199e30cc650868d016a135c1b3844d082701bc5c544118b6a16ac25884b702aa0a4c203823b05c5101e2d5829306be0d5462283e98d3a21221d9c6c719290c1e306860b0b0616141eb83d908260cf2149c5b50b560a4c25b84b3126a0a4400682d318ca055c1884293851e24042da85ab052612c40aa82e3801a0c42049c30705c615b430485b50bf216ac1d9850b012621fc25b43bb8e5e1b1a049c29101250ece1838d2705c60c1c2b685b50b5612dc1adc28f0127024c18943078c1217e416a82d70a150b8e30485b50bf216ac2818505096612c448682e2830f15442ae89d881ab209c37f8de681633cac64280e080eb19b433189e280a7014c867896d2f2a1ef488e40538f921404c3d4045801a10ec21f804500a65a1421d843f008a061c3ea8053001a02c48e5800d13160c1c0a5841100ea035454482651d2902c63ea800d030e61ec4c584af087610fc21a804500a60c1c1e891cb0296054409d80e701da13fc1a7872f016245e44a6984f0dd616ec47d910681633ba41ad8ee680a7061c1838045086a10fc21d800d0456014c8198953235e247c0d791a91206509c2d985c30cca19b40a3813b1e7e0524c4b84430dbd014e3ea818700a60034058987b035e1bbc38e90c328dd02c6022843f087600343c281870fb20c1c0298045086a10fc21d800d0296054405e8dcd129636dc33683bb0f2a02c41d983e901da3d0a1f4c96904ce3a521d9c3b311c10eee006894b00a600340588cbf182a25fc1338067077651b2058c0b119890d6e39c8eec869f13041a742efa0d20bbc833432f8cf21caa106c52d0a5e11d43954187841a0034197800d041a061c05c897a830f10ec21f800d008a08340c398792d0a13046d9834f8a5a5abc36090cc830f1f540c3820d008a10fc21d800d2d0a0034197c0bd12f5061e3ec820d086a10fc21d800d05a25614257898b09f213fc397818704ae3b9a0c3c32f01aa061c03a90c330820eac3bb9822865f297477642cb9cc2397c39c8e5c841b1f64106800d074a011421f843b05960cbc1ad80d5080e0d3c4c5979d014a0fa2203c32f0596083400683a5008a10fc21d86370f86101c8ca800d239651bc0d7435b865e0b2c106800d008a10fc21d835b2396528424890690e5d12468e586372972297467f8c771301101e052907b02fe16fc4c091ca86b70cbc106800d074a011421f898b06b65e7405293e107d309ac36e829686b7083419782cb008a10fc21d834f801a472c37781af124600448ca8f42865f0034022843f0876472c10686ef001a0d3c3e4894d13160b2c31984fb09ea10fc21d94a11256133c37e8045184612f41978a5d06b6095c7748e9d1dbe3bfc3ce803886b710fc21d8ee6865f061c12b8b45065e1cfa1a7c20d29420034377892b05961f544a68923127e15e4320834f0c16374c99d85af24a9))) (q (ReplayFast.packedGroup 6 0x225c04080d1235100a63ea802d01c21efc3e6808118ae3164014402d81c20adc3ea87cb07da062c07082b70f963b0c0a787d507da1efc3e687c7072a00b42208c7b0692317a0c5c3bd1d85053e3ea83ed01c20aec11787cb0f8e22b2080c09f266a1cca070c0e10faa1f2c3df87cd0f8e0e5407c8f0f18ea31cc74d83491da2053c6ef80bf0e3e040447083ed0b22444a0a7c7d5077a0fb2080c0f90e3e23cc88b40e18f961f343e38edd1e1e03e449c8395068e3b4402481611655035602a883f18b90346975897d1e0d02d61388d9681631a6c87f403793be01bc501402988820fb2009c7990f2a124401b80130e7a1f2c3e687bf00520efc1de83e502c602c42df82230362377a058c0f90f6d00a60b180f923ca06543db4013808a01cc3ed803700261b743c987990f2a1244022826901f21f2c3e687bf00520f940589189237a5aca058c3e509aa1b7436980f904b201cc32183330b8e0584ad491890f6e19d42be872b13be02c430a84cd03fa3ab416c80b508ee255c264864d15aa330c55f8ae9156102d64ef839500e608c42bc8b45240e4a92058c0b108f643240fa83008163073c3088477066a010c04c804b2d6a06fc0f9956480531b7401480f902c21edc49283ee80530fb41df83bd072a03e40b080290f6e180c320832704ae076cc37814f0b02337c1f88d1a80530fb41da83bf077a03e4039816104461edc6f5802930de055c2f986770aae040201bc0130dba1b4c3c987990f2a1244022826901f209641ca875b067602d431e87cb0f9a1efc3b0881d006e0fb405884fd07820ee41578f4507b60aca058c0f904b201cc30a88b10df2131c5eb857312c6040201bc0f90c7a0e541f280370666062c54c80b1082e0342058c395067602c40708345082e03520c5c28b071503561c48a991eb900de19d94df083200da05ac7950f32011407c8073016a065c3e687da816b1e54248804500e602d40d88218816b062c1ca40138f321e542488045072a03e41a683190f9a004c2df815d032e36640ca97e1067200de1408e03016203841a28f5c802712443ca834d09aa0c6402287930f3209a41ca80f900e600dc05a833b0026123c3ab86df20f6086c20d87df11c60ff205ac03709221e541a684d506321efc3e680450f5609a407c80d50169095e1ca8073043631ec62c834b18c503561ca841b0ed2323c66e834b1a2102d6ad4866f0dbe19d43c987990eae1ee425284991e0e489c38f84de806f12443ca834d09aa09a402287990f260c643e687bf084a1ebc1f6839501f201cc32183330026123c36f87b912e63c1c4ef9817094a126412b80370e3e1a2c56a8ab1157e5c641ce8a88806f1eac07c825926b2078c3708037059e1bec81e4037872a14fc3d580d5058a0ec417880b51ff600dc80044d5872a03e426d448f872a03e433793fd2b521d6a009c7b702f2004c2c2948f0f7253ea212d0db0d6e0c6407c84250c1a181c0af8d9909aa123cbf087b9135207d4913448f872a402424781b10315123e0af86070c1a0c641f6839501f201cc3dc84a50932605c4d4922728aa1a2c1038333091e2a641c98ff689ab183407c84ab167a0654c0b8728884b03e426a8161084a366226ac0f904b20e543ad9359067626e2212ccbd2b52462433a819509a9065e0cb81911b31088e07c802d0e3e088ca4743f186960adc664434d808a01cc1a687da87b709641ed8f4502be10942268d98855f0e541d8833b0eb603e412c8073055e02c427385f107e211342124503893615443bc44df8a0e613c2dd846f2811135639486410a461852248cd4f05a500de01b868d09ae237a1c8c33315610cee4c7833a8317062c0588e9f068a263c070433b91fa3332140c4191c060342134c49107221a6c34c869d0cce198c07c87990db21b5c26a82692b524022134c3192e4e01141f682d9072a03e4039833b28f609a41fe89550af6165422c82811c050ff61ca80f904b220e43b483fd1ee112460228073092201141c884df0836011436c857d0621137e022841709ab011403984918fb61b641a6444d829a201a1fec3fd00e61134668849101a6189a248c25515351136037818d09bd0e4607c8073008a05e434d948f0fb5095e12b806f072102c61a58347016104067b1844d0576040206cc48501b111366f78e33056e3812225c0c7213511061db83bd09a9104e06b841286d7035c314963b0c42112c1b5406980d2019c98395a4887f00c4a8a94a4886b418c07a41e983d215043f943518bb2430cb2d903d05cd0c6e3ca84b4863321343d843078f4e24ba15cc30719790a763dd87ac85030ccc54c424b80f612ea124c2791d11088647a8506839709dc1408d6082033c9c15c8dee80673d140e5831b006634b469e8e1105723e92019c31b1e8a00cc08082b91eda3e94141893c820337cc1418e1101f2092c6ac824880670c6c080803308821a0c7a282210d62015421a8c5d06c610fc6ff86e505d20a747088e13072a0d4418c8e0a887f0c6c080805504f212140198a55110a1fe40418437824e1042080cf4502020ae47d384371f4904067a28e151bfe10dc0804435908221f43838eb286373d1470d8ff11a7a10d4696431986320c6c94c44359fe210dc7fe8687127a121413682831efa036635886cf090a235446b887d0fee3acc06c8e4088271c0c2c443b380b2) (q (ReplayFast.packedGroup 6 0x61e413684cf04b600dc07b901f20261a24357848500163aca12dc0131ce61c9401790192d5e04b428889ff00de276a10fc01302b70b1c1a540d5805e0fba01bc01305160e52018c0131ce600c401b8045002600bcb7d8394806f00bc01b826d05c500de00980372026407c7a88e27005e03546d0812900a21214208976681ab00bc06a828905c5042e017831081ab004c1ca403780263d4480f8e27006a02cc0178ff104fa00dc6d0812900a22474085808308fa035468690248217004c7a88ff104fa389c01a821f0fde1fc43ee883502b65e0c1a191012a21035600981291fe200d4059802f29d220ec4008eeb008a10341f7912a806f004c0178041094655a41ca403180261c94bea801300623684739921b072900c60098e73203214443928739203e00c40098e731c4e4064095802f2026141caf284d320ce2832018c69b002639cc67c8cfb05f219a47c3402f802600dc1a381572faa004c19d8da1068e035401b901f005e3d441ae8e7300a2049c0ab901900620e9c4c382e681ab004c01b901f005e3d4413f83b4806f004c0178f5101aa368401b827b1fe100de009803706ba0e9c01780d51b421a6c80986811c4e3d4401a8e730762037e24184d329365d3a06ac01306ba39cc90d8f8706924d0401bc013074e00bc1738cf919f619a47c3803721de408a01bc01306ba0be4739402f802633e467d802f0d3a0a1c01b8f86805f004c06a872f04b60e9c713833b1b4200bc1ae8e7300a201241d98227024e407c18580371f0e0a0c86294d52a125d44126824f1f6e006c1b1902506860d547f886851faa1d141db901301be020c23e83451d8213bc44a40df8e8a02cc3f787f10fea201442a87fd1176218408594d101be0ea43af43b7805e014405984852e9e1fbc3f887f5100a21543fe887d10c2042ca6880df089e0ea63e083a88617004c1ae8e73067636841d983a71c4e1aa480984852e9e1fc443e988d0761096e009835d1ce6143c39790230a220ec206ac01320460d7473983950026408c1ae8e73218a0d2a01bc30b00260e9c713833b1b4200bc1ae8e7300a201241d98127049a626c1288291204a0d0c1aa8ff1203e3f5401b86b10d0a0d9c3a2901304b60354420847d11766244853430b86060c2a19dc01306750c2e009804506ba39cc18582c31ee90ece00983b3076b0cec6d043b380260ecc7db90c51f0e09d47f843b380260ecc80f835d1ce609b41da82eb1f0d0ed6009869d19f233ec3ef43b38026274a1d8d14d20310e9e009913e872b0be47c343918d3224a21aec01322d90d360378ab286970bcc7db434985f2408a1a3c0131dd50d16009847d090a1194809433b82a63baa19cd8eb20c24222193c0130b761904679983917ad0c860098c4919fa0be4650431f8276052c03542e3874a0b8a18cc0131dd10bc600988d085df004c3c242d9802661f2169c04506150b3e26187ea806700cc6b682cf1ae63592167c27f1e2502e6428951e807700ec05c83b2858b052c18942b780b25f9a06dc21901b60872159c5bb0d820f82157c66f0cce10c42284281a45a14e2018c03123f109a61d382d684af0ca40f142239d0208e478241db8db21aaa0e5c0d1023d065e45c803d052d0636377871c829f17840df407387de01cc2b897d680e70fbc31685d52cb61c8c0a7814530f62024bd180730315053e391862d0baa596c039863f0f865414025814f028a062c177846509d21c34106418b8e5e1bd4270414f89fe25da09cce03153201bc09a876707e9007e00f8da7204e1214815401f803e36942439028803f120c00f4133865600aa07cd8410eee4452070c7c91301037699c924d214d036632685db0601004e022801281a70eac360978881a3190426540819c2e134cbb98ffc806f1a1c06c40339ada09f40e5402d8bc6605c7c240299c8e392c39a8e48802701cc3ed80f90faa00b41c8802900661f543e38013006e206421c80d0805300b4019819100de00a416c82d307ca1f543e587c700260e541038819198610e420b874b040612ac0a3811508b241841124033903200cc07c8a46806701bc01686430faa1f1c009839501f200cc1ae839f033a1e2c8c08a2f0b5e3dba019c06f00520b643ea87cb0f9a1f1c0098073085600cc43a85d1027203748c59707137628aa019c06f085621c443a91a52316192c190861b0a6a00cc5ff925f026500ce29a855701025bb40198a2a810308948ca831e80675bb455985d71142454a016c081005a00cc040c06f00520f943ea80f90102034c032408180de1f1c009843900520f943ea808081a7298c5d993291561034603787d500520f9454c806f072a2ba42f685eb15522564552408181f201941998e0301a62be2019c7d5156100b60c68a7c805300a43ea87cb0f7e004c07c83ed005a034407080330102051410391e10785038632180f9029a0aca068c7d5005a13f432183ed0f7e1f343e380d100021102068c3b7077a190c1ca80f90eb60f4c47b82050b66065a016c0290faa01cc10d814d04321f2c3df87cd0f8e004c07c802d0afe25742ed83ed01f21ccc21c85bd0f0e11046f680d0805b1f5403980290436053410c83ed0f961efc3e687c7002603e439985e7087210742db85bd0f0e11046f6802d01a30abc01940818faa0fba016c0f90092034471695f902f900a6070802901f2) (ReplayFast.packedGroup 6 0x39c210fc0131c9d06e60098dc28353004c1ec419b80260f420cbc0131f71056e0098fb28237004c72d410b80263ae207cc0131a8503de0098e6881db004c72140e78026384202bc0131b19014e3828006801b0114006402580260094006403587460e5c529400d80761dc40e48013001a039c0298035114e062a029c00d07de00ec3b8804b001a039c033897500ae1ef487184f109d21ed4386863701da509442d80a9117a00ac41581cf00a503b6009800d0316039e01d87710f6a015c27f948f00761dc4389870d1106039c399965881cf003401d805709fe523c3de877112ea18dc3cc965901ce11344bd40e78e261c340738965122a0c4a071c219007101fe00989ce80af004c173800d00fe004c02b40d58bc61b4488d40a989825b2a029c0131c06106470f403b8fa6004c054800d0076014ca3081572395014e009803b05ce1ef4386800d00ce02a412c853500a61304a1288a72b36012c407820c80a7004c00687d5031600ee009803b00a61e9c3d187bb1361014e0098053001a02a40a88f250faa18dcaac80271f21014e3ea84ed09f21c4c054803b04b200340a5814d01aa1904a129471111a16d40af805281ab13e412c80d501c608c405b40e3802613fc27c87bd0f86039c07689ab0bc612cc1088473066a0dfa06ac4ff09f2039c07680b7046226ac2f184b30422441c19b8760816f004c77340a98faa00d201dc7d5001a00ec1f74067802631aa01dc013001a019c09d814d2d0a004c3ea84f900763b9a033c0130faa00348e5814502ae00eca304025804a003202bd685001900ee054922d0aae15145b68b6a8073004c8e5403587de0032018c4790b8e019c36340278e76001a006c0130e320b9c013800d0026096446e80f102fa1dbc02b8450801b1dc4009871905ce03bc006845103521e943d180310f6a29e421c881d062100c6009871908a21e8c3d28031004e0b9c07881770072117401a87b511b900d6321801d033626f419f40318026009c38c82e701e203bc00687d3043600ec46e803108a206a4157860b0c0a183c3d28057016e05dc01c845d067e13cc23c89ad033e50142968034816f064c2f3905f0bee29e202bc7a50c0a05f488a85db093a064c4de84308063004c38c82e7004e00ec00680ef0fa603c4018877102fa0c4400680ef043603a406c404f80260fdc1e88e02806f003401b403b8a7a096201cc0f101f205da01bc0ef0621009e3e98026806b1064701872f1989009e009815f004e16143d784cf0e320b9c07780e900360584c1880350c8626bc0ae800d0ec200dc410821d0372059c1888333138220744d882971842102201bc01302c21d840af80270b0a190c4d7983102ba006c38c82e701e203a4077800d0c6e475ca11942f06e6105c2609817062220740cb825f2ad22044204905f06a23d0a01ac013001a086c08d841b2c06193c75d8e931dea391437280b7053d00c64998176805f1a24139911080030004351818d05520a9a005c16705c1001e0228007005e280c003802f2469002601a929c800f011400980571ce600246d0858f000e407a004c0130016408c02b8e73009e389c09798132031001e00980571ce6002c81198130026015c739805900623e1c01b800b204603540278e2720323bac11c900b01ee3d441738035253a52ec419883b075a435c42a88011fe20da401d82f50072001c0049013063a01047ea811d06560cc45b0855500de038a07bc02f0215015e00980d5009e389c0188f87005e015c0948da101ee042e147831081ef004c713802f1ea20b9c01a803706220a5480f8ff102b620cc86b82f524e6402c1b183671faa0f1420b404f80260d1c00590231b9a3edc0188f8705d2402c11c82eb1ce500e62aa8038806f00bc54540318026002c811802f29ae3684022825b0062140401b8e730252389c77580130016408ca6b8da1005e140401b8e7300a23d44b7d901f0d120c44136804f043a068c21f847d090a47142bd404f8a6a296201bc0130d86234c66382e68063004c022800b2046535c6d086c3005e33e467d9019025e04b47138e731dd63fd403190d9226651ac80f84870062194cb64403180264064017821d2cae1574b90806f156d002e005803104b60b0a018c01300163edc0858283043d002e005826d0215002e005803704b600c201bc0130d6a1abc11940318026002c01880f7203d00c6009800d001600c417380c3046a368401b8f51005e33e467d868914d620cc41e90d710d61b3c23e8485202609f42bd84ef09ca013c14389c3071d0a1e00981f31dd5013e00980c3005e33e467d91c12c42013c7c3927305ee0d8c80583c9082909f614380368063004c11a8da1006e002c7a8825b00620b1c41e8fb710d60bb47c39133203e1a24357827d0d9d0a1e29a8a6884fb004c01784852896404a12dc04501a908d6009800b008a00bc18882891f0e0bb417b8a171f6d042e022810a8467407c8998f86843f0bb47c3403b802601641a1888104b200f40b0811d00760b9a0adc0131ea208d494e82332026407ca8884a91a1903de8998f87002603dc0054037801600dc00991331f0e03de775823905ee402a01bc013209900c60098a6b046a407c16f90128017004c0058e7302b600c2005c013001636840188e73008a0b1414483948017004c0188e731ea200bc022821f0626))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c0c68809087e138439c85b30bd71b741694445a94205140069095101252e42f582d286bf1a8427f8457049a0944148844506be44d233fc12d02520b7a1f2c60b0c0a0f92033c69d00ce438a2c1c5b50b0619fc25c44ff88d21a84476987b2f2a52d499c86ed087e4d9c3e9870888d31a8427f846930f6259c48989110f9210c44658db312ee08d431f8326896f12dc1f44709844a145429d84858e7a01bc56443ed8c6e0f22149c2930e110f9630989c887c30fb41f0848506390f4619d83d1090a0f921ecc56f0fa661ea183c637060e0f221eac7a70dbd0d8e1398319090a0f52085c233090a0f62076c0ed05e6042a11ac14d029609cc2fb8363000e054405b873b06324ee411a4363936e08d61b1827b0469201e0c8867c89034ee42734385816e0f542408318809f0d541c2804e8cfb475c33e480587d217dc36682311e01200e0a5814102aa054c18180e3016e24ac25e823090031c8c06e47fda1720fa23fbc09107d11fd616b85068a37146c3da47f385620b9a3f8c58511691fbe8b092ae8fb711bc1f4475ba46a1f6a101c37704051d662ee83e8884f109c3ad855d0eb1138e15182a109c51fb613687eb824e0b8a38fc75900f21c7a3a5c74b00de29da3f3c12f03711f7e515806f0e3d135e566806f0ead020604084d68fbb052c173463b8bba11bca24863a8ed3082cb054045808a1da2071c04501c504e60228138809f011402740db808a036a281c0450a050a06022828084d30114134418b808a062a039c04500e507a602281e88fb701145014357808a0d5a202c04508091f660228aa68faf01144e043dd808a0f723c1c0450f05126e022849a884f01142134225808a08923eac04513210dce0228372872701141c947d1808a53623e6c04512891456022851489b3011426c47cb808a539a3e3c045128d1efe02288728f73011442f47b1808a5d1a3d6c0450fcd1eae0228cc28e13011438447a3808a380a3d0c04529bd1e7602295b08f1f0114b984785808a22da3bfc04518851de602294da8437011410d4219808a086210ac04504291dae02289268ecf01145ca4761808a2f623afc04517151d6e0228bd48eb301144fe4757808a2f823a9c04514c11d2e0228af28e8b01145c6473d808a2f72394c04517c91c7e0228a5e8dff011452846f9808a298a37ac04517591b860228ab08dbf01143ed46d7808a268a20dc04508351ad60228a38883b011420e46b1808a2dca357c04517cd09fe0228bb2849351e413f824882d305a4319864d11ba42ea356c15f2cb11a7649c809312ea438a343c5970f011a162f197d8812715fc04990a6846f027c99a8236827b011409e8ab08d03011495b467781420fa2327c40f2301192e2df8649896a0fa22d3c0a507d1168692683e883cf070c30f93c303ce16842d393d90c9118f62608629a6ce0fa2313c62f3035188e92292908c03133c3819491000d16ae39383be8997100c8bb44178e06001a1f4c3e90b550f2e022841684c3180419283cb0652132c130460193364562184c5cd0c460c222d8c5b50c1231b42d88d068b5701145e8421d808a087205ec0bf017a024c2d545f7808a2a240378b288be701142a48aac867b06540c7833c8be305442f6c14d016d00e60ab80388bd710fc27082310e721b742d9434d808a2f1c2a88557069908c60228230882b011420a44d79ff6400426b8e168b6308e429645279bda1262108d78121c5071e11385b10e5e149c0e38210855f207444187328027004c15745bf8026366a0c5c01303150ae600982b88913004c24445b98026413a270c01309c116de009917a886b004c21a45b380263d222d5c0130eb116760098fcc8293004c0a4458f802626722c4c0131f2116060098f248afb004c401451d802614722bdc013132d15d600990e68ae7004c6c3453f802624da228c01308a114f6009878e8a73004c7eb40f5802603d2291c0131e7d1446009876a810f004c043450180263f4227ec0130efd13e6009917e862f004c18b44ed802626c2273c0131d290d4e00983528043004c01044df8026401a26dc01321c11356009912289a7004c83844cb8026224a264c01328a112ae00998968953004c7a144a58026250a24ec0132c05126600988468923004c422448f8026602a23dc0132fa91176009906288b3004c990444f80265992226c01318f9110600994b2887f004ca304425802650ea20cc01323a9098e0098262881b004c6fa43fd80263c521fac01319190fc60098c3487df004c71243ed802633da1f2c01319e90f860098cee87b7004c71043d9802639b21ebc0131f610f560098ee487a7004c80843d1802633b21e4c0130fa10f0e0098e6e8783004c80a43bf8026406a1dec0131b450ee60099020876f004c71443b5802639d21d9c0131fe50ec60098eec8753004c64543a780263d4a1cac0131e450dfe0098f4a85cf004c173436380263a421aec0131acd0d460098cb08697004c7e94349802633ca1a3c01319e10d160098ee2867f004c632433b8026306a19bc01319d10cd60098c66863b004c60e431380260f5a188c01307a90c2e009901685eb004c6cf42e980263fba170c0131f050b7e0098e22858b004c69742a980263752153c0131e990a7e0098d9c850f004c729427d80263a9a139c0131aad096e0098fec846b004c76a42338026) (q (ReplayFast.packedGroup 6 0x14520c3c75b084e155403781870a2909063e4810b0c6218dc2fd84110a6a1c2411793672a6a55ac09d853c845f0fa41a6854d0a29042e11780cd04821f240858241000205541ad42418f9208bc066852300020a3c1694235829a0eba119c14b000108be20885f10552055c16f422580d646743cd421f883a0c9420d41e983f207dc8f641c58322059c82f803d11b506e62b283e8832f191436f417b84261d6a0b5c5d3038a488208dc659053d03b60b080ed0f3646049f740ed8bb205ea070c5e507d1037e2278352817b14bc59984c7081e072204cc6bb0d6e14c2041c06f143d01fe1e183bf05f20b8200fc01f0c9101ce1d5878480ab264c1f4400b8132002a012c61925890006012800100e64ee402a4073800201fc6e6807301060bc40a6841081071a5c043407f882201fc00082d10106001c0a681510e6e02da041c083000101fe000807f0822020e0a683b080ff1044000813b029a03b2039c025000201563ea864a8003000405e807f043e037c1ca805505d60ff202ac001004a01fc03980550c961a5c1d483f50cd101ce03f800101be020c03980bd043e04a408d875a81bf020c03980bd000201fc10f81290eb60ea41fa80550dfa0a6415e884b11ce05ac29a83d90e861b2406f80e130f505ae02a86ef000201fc1d483f5004a192c070894c80ff0b4c208807f00aa00940b5864b02ae1dfc1ec80df30f61f2419f898082d701fc02a8411035e24ac45f86ef017a00944a6883705161f244ca88a721ca480c0ab8321066a483206fc02509ea15b41f483e107a2260436f407f846a020c03980bd000201fc094875b056a00941eb86951a66037c21f811b82ae124205ec0552942020c0008411028a1242041c4370105021e476800d1011020e3ad80bd00e600941ed864b05be120c2f583e880ab01cc01280011a66001c043811b0c96148c4df8483110a1fe40b5805500ce167402882350105015689982d308221034136812700aa020a0b5c007137e22143fc8483057604bc0b5859d22660b4c1fe826d1c8105ae346823501bd046e000810b82d6104205ec1570551021e1ed82bb06fd000605e802500021044043864b0aea0a442fb40878a6a08bc04386fd00020b0442588e7017a10340a381b905f21cfa000c073017a021c0008269004a192c08d8411028e042a08dc6a307d210440a3856d050e52d4476811b05da0ed2000c073010e1a8c05e802502521d6c00082250c96055c0f483e90ada23b413e82f905d6065a0f4c75b004a07a4325422584d2021a000c0870d4643a4a5a87c90001021e03980bd004a021c003864b044a07a42084225844a0f4c20883e90ace1cd439783c0844b0fa42088127028e159c1128a55110a1fe41208233050e09e4720424194aa22143fc974f046b09b4169422587de1cd439783b683d3055c1b140fb82ae0bc205ec28305a501ce20880bd0b1e16e4012807304d2192a05ec0bd0dde07a407d894c83d302f4012864b08220f6436f80fb863a0cec07040bd88220b140038025017a01cc32540bd85760d74043c29105a501ce0ab827280cf04b43f34047853e19fc1e140258822019c039804702a2053401287231002021c34d8a1309d625c2012c073029a05440338025277211ec6e682f0804b009436f4087800e11ec6e685810e761622012c073046a04ec0a88067000e009404387c5017a10bc00689030f2a11ea05ec04700ce03ec95383270179009630787a5132a08340128581044a0902043c04707da0f2407d863528fe284c23186630cca11ecab5872c80e7019c12881e905260aac003807307da0f2412085fb0c6a0bbc2558735010e14f4008934128fd0bbe50984612342004429184950a7a14ac11242ab91ea0134354829128fe0f243d286850b490a4e3e981e98dbe019c00387050e0e0a4c31f862f31d615bc28490610c1224ac17385b711ea0a4440081e908f6195c88d908884a3019cc4d82e7000e0944043816b130d094639a879509550936397847a82d7055c1774087876e0aec1d34073932a0b9a033c04b08221a84126979500ce15fc04387c908d20d240b582ab219e23b4488896712264e242eb87c302be1b8c03982510f6e136401cc039087d09462eb857f02e2038c0e781d1220e22d43c58a7880e71a84218807282d7021c350824d12225e543e4841100ce15fc49c88f5009a0a0c14890bd12ea1df42eb816b219e09441f88147018223fa1f8d1350b8a46743c5867d0f1a1e8c3ce834484a3055c71f9134849b021c1a480670d42117c006870d049a0944148877d0b221692121c22702b2200442d8230810f10441a4806708d21a84c3d898b2b3212bc404871d09e2114c22f86eb07d2021cb6182ab087e090c1f8807304610fc642d852e810f021c36f83f1077e121c1dc43f1ac5e0514bd1835f968a01bc3d840878b1e0ef41268291010d0d2603386a1296a114c27484f1031a1f24a50857f130218fc4c084bd04620d22033c6a100ce012c23343518cfe156c1e1406780ce13c4ab642ab87e20d4415a83f480cf13fc15582d300ce11a435084fb07ca1a74222906909d216b40c583e504561bbc0c691a9117e160c3e1920d0b7a44d2033c4fb0d420f9427485ad08d21d6c1d284db0f96019c871822b0dde160a155c35f0c0e183435084ff09f60f94270870d05560032270c4690d42) (ReplayFast.packedGroup 6 0x3fc97284d6844307c4104875b03ce0f2c2028221045e0fa4118c55b0cf508be3d786450ff6050c140422180de061cb288760830f01bc13f41378f5e07c4322813700de08443c181710e5104de0f8806f026e0fa40c3924d04161be20c3c1f104121d6c3228187042104de03781370df207c432282090eb6061e105878f0f5e01bc36b87830ec207149968756826f08243ad855b0f5e07c432285df0b0e01bc108819104161e3cb07976d0f621e0c3ab905f303a05b409b82b711321c844728ceb030e1cfa108c06f0df108260f88209041e15c446493f300de1ec439784d700de452c3b0420983e223249f9864500de0fa43d887d30bbe0f743d684d708da15043c187610e06420c4478729089218b486341f183e204f6037813c8407000418141f18f72079c0f884cf0816070c03786af0dae187c93883872762484489c875b07d24b6437c41f180de1abc3b0924122d226ea0f3c06f0ecd071e2b583e8830f1bf434841498a8a1c9c08481e681f703ec698812b1a8903ee096812f1b89036673b8e2b0252369a017d42b005d032601c843104120f22057d3390ede02bc02680c926164352064c04d0d5251fc05790bd044e00e41aa80c9079215ec36888d8819342f405786a9044e03ea057c2270d524ce4026947f217a175c01c876f0af61e6a052d33902e20134354947f07d64c2c83f804d0d5251fc11380390af61cca048c041012202bc3549339217a51fc0b880a507d502be83f8091015e05c432f80c90bf2182c1e440c9812206cc0488041015e05c423180a5094e023c4ba8d930a8e17dc4ba878b2b822e62057c0911b2600e4057870f0e2a197c2ed81ae815f024406480a1015d03260a480c904b202446c992d50c6a176c0db865b0366193406c843300ba17dc2ca9336829301042518cad08ca18d4333845d09da042e91686b0819302446c9810b0fba028404f80c301924b540a98723097a2012085c0911b26010401c810b08ca4b54ab486630cca0c5c31a85db036e1e9c32d843503661654156872b02720f2c816410b812202be05282e2812302bc0bc810b038e02443ee8635015e1dbc1e4845d0c0a0842048c091015e4c1493440918c6a071c048876f08b902460e38041021607c431a82030946052404884a7015e061c173888713c21eeca1e41878c6a05242bf825904220884015838f039a011410a841b030e3bca110c635029215fc3dd844a842318d42bf84d325d60e3a101c1c70216010423292a7307e474c332845d0fe507c601c8302815f071c0858041007225d40f88465254e4b5418b84d30afe18d43d380af060660fc8e9838f05cd02be02084650cca3bbc05782b10fb907c6085804103e2437c3bd953d06c107c625381c71b2616644c287a5035d061e10a865b030d071ec45865f1b26175c01c8715038d042e6c980390d524ce485e85d70216071e38781af8ede16920a4c63f0c061814303864119c2272a085d0bd00821aa4a3f93391b261dbc2eb83c90f4a1692080c7bd211d038e0f880e281f71b4421840bf86360fa2035c4f12d0d00e62088039017e01ac07d82350b6d03ee01c80bf01f50226342879a807302fc01c80890019038e0f981f5061d00e601c808990fe000201cc0bf011201ac3e980e3007236cc2f6403980d6022405f87d30072038ec3c8577087d031e0638f1904ea3d02063c27b04e23de205fc06b082217c40858995017e000449581af018e16b437794a105a61044115815502a60a3c051809f0cb6200c321899f136902fe169841100d600040aa828f0a450226208808902aa0002044c411011202fc0a08000817f24ac25e4089811210440a8814d00d602da044c41105a601ac04482910071022620882d3017e158c0a3815502ae15a40a482e712ce24443e1810101c65234044804b291e071a044d1d710a2022434041c7801e05e414b836104d60df41014149882202fc0ab81470ac60b64113891312ce1a8c47681e32ede16bc2e08c3e817f0b4c035843f051e0002035c25107d201ac2ad875a810f14bc29581452a6101ae03582510fa608ba035c53500d610bc04380bf1206071c11981490955071e29a806b085e02fc18382510216071c28382cf1b6d02fe043853500d609441f4800d017e0a3c108814d05f609440e382aa842300341f4810b0b7e423c0e383c8817f003447a87e50c95021e29a806b085e021c006829127720882043c795060d01ae3e9806b0e26094429a810b042208c43208241017e02a4b57860d2d86374c0434241a94209a4006406b8e26042c1f2806a8423042c38983e480d71f0c03541c7a14e1df449c40bfab361304b68406b80d600041288535029602fc3e98230817f190410888a680d7042c306860700d621fc4c0800c80d702fc03581af001901ae05f86110e26094429a810b00d60534338815f134a25ac18f91ab046101ae38680bf0c22181c30687130482094429a810b21ca24e402688f50506057c4d282432d120514118806b233a071c1aa874f0062078a05fc6110c0e183408582510a6a030405f80c720ea2df40ac800d12fa1f4c10c425188220b4c05180008483089c115800c821717ec31b8631021614d41208709045e54d4237814130720b4a120c6350c6e090499c810b0a6a18c43ad825104fa0fa2143c5c10e6509f61d2828f052212d2128c5590a9e))) (q (ReplayFast.packedGroup 6 0x574a043c569064a0e0c3ba838104525c0c04384752ba6147a043c5690292021a07fc065064a012406b81c30ad218fc391981b2c8e17e42fd85fd0bfe57442ef878b062206a43ba80ff07025c0c61086e70dde5eb423d40ff8bf612f407f878b071606042e1852b0e4a17e41fb8379083607bc17e857c81af15a431f81950bc2084cbee81bb2c1617e46b491ed043e0b92068c1df01a2034e02487b881a300b43ad83dd0092019403781c3020603442f08187064a059c36b80d307ee3abc0f587611052158486989490f160b940b687751ff21984130878d04be098a069c32512f2477c94284c92dfe5c0c29940d1805a012410a875b0206070c03780d101a6476c40d8123259a1be2068c62f0ac2606a016c02d09ad0126016806f00921d5a05ec19d0e464a5414b830306ee0974483404980ca02f409e8049066603440ce95490ac213042f786f10a5e1e2c08b81190879034631681350b4502f6032813d0666012406893f30eb60674321806f0bbe1e2c3e9915b07ba04d41f4855b02e602f42fc862f0b8e04dc23585cb02861d448c086530d9207f407f80d70e3e487206bc0d70ec905ce09e93f30eb60194199813507d2156c3e983dd22b606743c595390bbe01242b081370cb24e140fe858b0232072c1fb858511b6050c3a8803d000209141b0831506d601bc87686f4828701bc20986230de902f609e93f30eb60194199813507d2156c0ce878b2a72177c02480d10c86050c10280bd07ee1f3c2d8851f02925b2429741498c1e131c12b4143827a0194199981b22b6012408b81432b422fcc398969a817b0fa42ad819d0f1654e4321820507ee16c428f96c90a5e02f430784c70652193c207881d007a0d5c50c4143827a4fcc3ad8065026a0fa42ad878b0bbe067432181f909be14a41a385c6826b06743c595390bbe11bc2b292590b0a1824832844311b503460ce820b02ce07f40b6970f11b5012609e83330c86019430680490bc2082c9b4816d0f165c3c0e2910d0305012609e813507d207340e8860d27e601940ce81430d5a05dc976804b029201243ad855b0bbe1e2c3e980d107ba04dc0b980d70e0612fa0b9c75b00de1c7c08d84d4809307340a1817700921ab40e881cf0c221834032819d02e619b423a851f056214b429582e703f642bc2864173839a050c0bb80490d5a04f409a83e927e61d6c2ad86110bfe05cc0f9981a82e714bc25e872b094a1ba42db41498c2217fcc1e4143827a04d42ff833300ca06742ea954902e6168c2b0960f03ea07cc511832f2f4504de0378bff2ca210ea09ac6110bfe228ca99402d805a04d40a487b882431b741f4402d80de00b435740f38f5e1b7a06ac3e90ae21d6a016c06501aa00b429d81210ae20fa4393853711322394c6685f72fba191403787d307ba1e0c14680f28243143c397802d0a7616aa079c06500de1be413f930322b61ee206ac75b140e00b6287806f0f621cbc01680d5024e152408381212bbd03563e980d30a1e01bc3d8872f0eb615bca4c862f0c8a0194c0d81370356050cb2381ad01de03cc0a982d701aa423c1948252835b054c00040f3860617dc1d983a702a609ec1de40b581e602d46b782751e8d02d613780b480d301a4133413781a61d6c2b7850f00de1ec439783e90a820efa098c541207100b6069802d11921d6a016c06f00ca034c01683e90a820674287872f0f62041cc0e852511361b242ef878b22a21f4c8c083dd0ea24a44098865922ae09fa098c63f1a3a088c65b402d833a143c39787b10c5e18fc2b597630bba49343ad8549020e34747408411044620540f997f30f1600b42e3838904a61d3426640d380de1d8204fc09f0eb5019606981f103ce107409b806507d204c4118875a826306b4098809f040504c60d681f10426079c069841d026e01bc098960b0ad21ec43978ef68263079c06981f1026e10742ef85f704aa06b4109863f0bf21082032c1ad03ce034c0f88137083a177c032863f02621d6c90c89b30426526405082370bf203742fb95a504aa1892098c1e703e2034c0d687b9026e01bc75792410ec220b4317856b113e203447581310eae5cbc3f541ad81a61ee40f380d3026e0194037821102d71f04394406581a607c40f3806f00ca1ee437c81370fa6312c1ee406583e219140b88064826f102c3dc40d383e2034c08ec7d307b9034e104875b03e2079c31581370312088406983e90ab6078403c806f0e52135c84e82db02d61d8440b84490c5e1584260880d24ce1412069c22104121d6c09b862b03e2079c03785dd01a61ca43b082350e064cb42aa84d70aca11bc0d695dd11d24c949ef40d3844208243ad813703e2079c2b580d30c5601bc394827f035a167a069c7af0c8a1fec2ee856b04664934317862b00de074436b8729035a227440588e90262135c83484c1297207dc0fc8119268221940698313085a0dc422b811c835b17340c491a5115206b416d92210bee01b4c6f4221826e08240f881e704420744117824108a60c1412c87e08483175431687af0c7e213c11ac75b00de1d84381932d0aaa035c26b82e30aca1b748a9863b1c6508be3d786450ff61d6c0c4806f07d2156c11782330eee541422491b710264c8c3b0423380de1ac2117c75b07d201bc35881e10ba6156c03c8189060a11248db85f5102e202c445951d0916) (q (ReplayFast.packedGroup 6 0x90c3a48637041200e412c8e630a161854abc8187039616f414182c3295a1bec4d343298c6e082430480930a150ae61ef82ca855b190c10d833484bb03c407482590c1a181c0b2949511ba1e2c1564243859618dc1048259048618440b290b5292a07541e683c70076398cabc878d04ba0772121c2cb05721e9c3d2824285730ae432e82ca85730b2c3e98637041200e43b683290c125b4c65e850b01de03c412b82b904360cfa194c2cb0f2a1f4cacd82030072055c130872f06be17dc3668f08859718dc10484348137026c16541b58b8606d40f74327858e0b5400640c5818a049a191c1b90aaa02da190c4c124be1c5c282804103ed0c7e3ac87db05310c763ac81e68637083c32d85fb022a14b42e1870085db029c0f742cb811e00aa162c65b016e156c3ac42478ee200e4009821714f21e9412383f90b4904be2fd860f079104b62ad80b681f7156c3f580fb02420b2a07dc0fb086e0b1c16287eb025a04bc176831b0e6e1ce41798fc4863736ec39d8db885db0a2c6b88d8505d635f2165c0fb05961cdc39c82c51d050b2e07d8e850e760b14743412f81f604bc18387eb086e0a2416282c705961cec7cc82eb1f8d0b2e7cd82eb1f9104be07d87370e7204bc162c43705b904be3f5843705120a541638f9705d63f1207dc12f01f60b1409582cb0e6e1ce417683071c6d0bb63f5843705120b2414a8df905d6381a165c12b0fd610dc14482951bf638e439d82eb1c760b2470442c58a6a00b409780fb0aaa0b146e587eb086e0a3c13682951ca23a1439d86891d0e1ffc16482ca858b04bc07d87370e720b141838e82858b1ce429a812f01f61fac21b828905920a5416582ed1cad04be29a812f025a481c3f584370e6e1ce46e48dc705920a2c6e082ed1b7d03ee16287370e720c6c0958d391a6e1fac21b82c9051603ec1758d2886371ce439b8d4b1a921fac21b82c9051603ec1768d3e858b34ec0958d4c81f30b1409580f881f734ac0958d4081b303ec06c43178ab6048218ac13703dd0b36351818d05990c462788de2861f1adc62d4307852a1faa182cc5b0d761adc9514303827a44340f742fd805a1ffa056d10d01590bee01687c685e31274177c19b01410b96016855283cf1f6c0d581e685c71e2c89e89c485bf0e7c52242db8d4208ba048c1eb012207ba156c81f05590b6603e92dd0aae1b344628889234a4c7426e42d189820a4a167c0d50e4502fe2ea862d00da01e40e381c3017e4632160c1370b8d06760e1948e815744342e380ab03390af63ed81ab0a610aee0bd827116310ade01c80ef04450ad6086802a855f1a940fb42ad827a171a12ac3a307fe558c12a91ff05390aae09a82a98fb607ba14ec399031201dc918429983de284c0f342938fb614b2093c12730ed02ae09380aa851b049c8ba4203824e080a053c127014d0a060938576823f049c08f427f824e0c8a10dc12704350876093821c842b049c10a427d824e0e920acc1590eb506b60d6875a835706ac3ad4097812e1d6a051c0a30eb5022e045875a84eb19dc3ad40ef81de1d6a138c56f0eb509be2b1875a84c715a43ad415782ae1d6a0a6c14d0eb5051e0a3875a82a305443ad413b82761d6a0a2c1450eb5054e0a9875a82ab05543ad414b82961d6a107c20f0eb50986181875a822304443ad411382261d6a08ac1150eb50436086875a81cb03943ad40eb81d61d6a103c2070eb5043e087875a827f04fc3ad414182821d6a12bc3c509c5013e1fb804e84a716ec59841af8bb206ba124c06d049109463da82ae848b0d0c3f440258b920092121c74705390906115891e846f19e44d7423584121162009c0390025063601c818c846700e43454231807214fa117c0391011088e1049728844300e4c3d421780721142109c0391315084601c870e841300e438c40ab88fa02aa101c47d0af107de23e846683e311f423141ef89720fa20f5c4b107d1079e25983e883c3116c1f441df8abe0fa20e5c4a107d1071625183e88387114c1f441bb88ae0fa20d6c56d07d106ae2b383e8812f025c1f4419d892e0fa20cbc49507d1061e24983e88147028c1f4409d813a0fa20c1c6d507d105ce36883e882d7127c1f4408b81160fa2047c08f07d1026e04d83e88287175c1f4413d88e60fa209bc47107d104d62f183e8824b09640f1406f8ebe01bc54e41038dfe01bc512408381061ad207fc75300de28b206bc74500de2a7a069d22b0ec1034609286f8814b10043b340a190a609fa04ac76b00de2482043c2170dad0196049894e8093001c173873505220bd2016c0d3010e01bc35781970c3e02540e1808700920194016875b0436040c2ae926b0fc63b32016c039012a00b4024806500de256c05081710f3e523c35880450836029428040a180de1d8404a802d0e52152c1f480a11612012cc284095810e01bc35783cf0421021e3e98095010e01bc1ee80d31afe1be204ac11d00ca021c1d680490836402418a806f0fa218fc82e833710ce12b487e97dd0f724e4c3ad40878fa601243dc80d103be00b40c38065064a15a404384c9250a477c4bc97030a55021e07f8065064a012406b856900de0fdc32b80870f160e2c2e1819f25261b5c37c883102d5021e07f80650ad20e0409a838304520c9431f87750ca6021c131860d03a607544718095040504d623a851f0d86) (ReplayFast.packedGroup 6 0x9d404781b702ce06cc04588dd0156131405c850880cb1aa4026805d04760194058806d038e07bc2e097510e6502c64ba804d012605c406e81b113121e4c05841018ab6092a032c23b2ea2040c309806d00b6089c03285c50326063c46e86df0202072c399406583861b7c354804d00ba25d40498227002608dc0328246820708ecba882170dbd01b6354804d00d9026e31b862f0dbd022e0b3808a80b708ec3f5805a81171aa4026805d044e00ac0c981bf013601b60b881f680bf08ec3f5405b811601b411d8975009a1aa404985f700b613c40d684ef09ca09bc138815503ee18544c281d107ba05c410c827300fa060c0dd861d0b19016e077806d047625d402686a9044e0b5c161805b20c206a402f8159064a040c317863303ee04f406d804d0d52024c0884103a0c206a4192832d044e013402f89750d52024c45884790206044602e953a820741840ac80db041e1e1205cc7111105022e0a380ef01160b5c830408b80da0134113808b05860c4c28e832b056a087a045c11105861e1202fc51d2d7a04ca02dc155011625d402686a9044e02e43c6805b00be040a05cc04d00da02e2081c0ef044e418438889ac811701b402686a9044e07dc045878d017303bc113815302820b0c3c296bd017101b611d8975009a1aa404982270bfa184c1d58257038604dc12e80ef035a423c16683d50b421d6415d85f7112205cc2e381ef06060604036813f2d7a00ac40f832b03360fdc0b082ad07460e5c08142ad81a248c42e6816284bb097435482270756095c09b86130bfa08ec4ba804d01260f542d08759112205cc18185c7036a0bb2142c55d0a92121212ec2570f4e071c36f42578d5201340fb825d04761e9c3bb86df0bee095c03d855b1432097e32c827284af03bc138825684bb08ec354804d03ee09740b8827e84bb0554077825785ae423a128c28d0241093e011811e805b00b42f94243805a5efa11ec02d0fb108d60168392846700b41b24223805a14620f5c02d0b35078e016848c83bf00b44eb41dd805a1eaa0ddc02d2a2506860168aa0833b00b45634183805a28c20b1c02d15a1058601686e082bb00b456a404387aa0e3a01bc66f0cc600340ae87810bb21e2401b86d32e660964096826102c6010c0748183116a06740b081c303d505862ad8160833b19b43318641015226b4030c0611bb9060e360847a82c700dc006812d04c219bc331815d0f0218cc369973304b2418428385092dda117c0e184c50ab60584159847a82c300b42ec878904b222d4a6385190785057601681630a0e003409680f10fae060c01b866322fa057401681610fad060e337803704b219b440e4163806e19bc3368259103a19b43318163215216920bac7f1005505963ac85d503ed058e0168037001a04b43eb815d0096058624c825902c205d40be8169011a0a5a0aec66f04be149a01bc0370a0e19bc331800d0d0e00dc283804b0cc61a140ae866d0b49057601687d7006e141c86a866302e6012c32e868503ee5d4c31985090c0614449fe4037801a00dc096c05307b903d601c8326807f3a0473e87351cfd00ee2ad8031843a02da006c02d00761f5c00687d30c6e082401c8259007e03bc0188013042e10d43d280f502f20874096819c81eb094411f8498806300e401f83df006100fe006820904b208d411982231e0e05e4a3d804b0c12180c261812f0bce00ac20487910cba063c160403b805a1f5c00686370412096401d82350466497c783947b21aa012c015816102b900ee00682090076570c86a81a1042d00ee01c8031858e00ea006c039001a0b0c01681630fae00fc006803100721f4c0ae81df058e03d20b1c02d0fae00c4137815d86be1cbc22040f58c6e0824101865d2739029e0ae802a80bb03842ed81f6807f00b400680310fae126401c82c2801b18dc1048039001a00fc07a80a7025e398c02e823f03ee0b54118405d8c6e082400680a7025e0172053c03f001a18dc10480a72b86435428585f709821b343ca835f0e5e0ee2053c00d0d4e03d401f8039047a07dc053863704121f4c10184c107be142a07ac5d9001a1dbc10b97270f4a1aa486a82910b49029e01c8260807f04d400682090072096401f8013042e04bc3d280a7047e191a053c6370412003402ece630072093c86a82d5165d00fe3dd81df0412096401f84090e5e1bea01fc795001a04dc02e804d007e12da02ec1370f2a1e440ef800d2af20a0c1dd4031848604d416587bb048606b43e98039006200ec05380f504ba0ab427b96d3197a03c43a4887904b20cc446e813d078a077412b805d0d3212da07ac0a700720b2c3a48031007621e412181ad0c6e082428584c302ca058c07a949506fa1fac04e829703060e420b2c2090c6e029c28584c30c061824165824304b2059409b840882cb1e442e340f584b2058c40f9494814f00c401d82cb0f76090c0ef803903761a9427281870f22029cb6982571979029e01680390e9200ec43c863704b222d405380f5078a52b43e3835f1a1d03d631b820901e9029e30a92f1213100c612182cb0c6e082412c82b9065200c4731850b065e55e40c381c50c0e059485a949505c61e32018c2b906520b2c353824303be06b43a482590c06139426181e3026e1e443ca872f0b8e12dc3638031067a00fc14280a6865f0ca416586a70f76)))) (q (q (ReplayFast.packedGroup 6 0x17e430485048137031c07e408b804e0b9a03ac2a1014101ae23b81130a5901a68868126804b209420d40139caa04a46fb4005802600140dc872f002600140e580250cb2017e18c809b000d00960028659000a1f4c3508025002600140e3863f2b321c6c375805f0ca2185202fc013000a071cac182c905ba03543f581b9038a009c02f81e109aa531c00d81fb03a20bc405e834080bf004c00282dd01aa06e40e2806b001e004408f84d4804b001400981b90cb20d7c3978c76800b004c0e58027089200140ae802502c6010e02581710b2e042c0768498800b05840458043043a0d14021821d00be0cd4002405f8116004c0e281cb00be009c02180690a6a01d4056c0d10732029203ac21d00ae3b6c7478edd085201d43418a6b10da060c3df883d10ba062443583750d9d001600981c50396017c2fb8027052e061c0b583810706171c2c2857f0009022e013804300d2058410e841f07ee022c09c9427290e0b9c02582408117455c0ee40758fde0342030c85100c101a600984f12ada072c36f86a1042206ba00dc0c1003607346ee405f8fda010e0218013038a072c0ab802704c203142fb404384c217dc00981cb038a05ac013804300be15fc60a91812b49017e021826102ae004c0d681c502d6009c025931b0952198c9b482648087004c0d6907e8027004c0ab801300be009c03a804b03ee19ac0f8869b055e4d0410180ad09e60b9c27284ef0436190c10e806901c602e406188db0b0a010c04540b9850e4cea03ac05f051a004c02f821d02e201d2058c1b7043901d600686de80d30a3410181192ae9004e05c80b1004e012c056806909e60b9c15082a50046197402f80750fd61b7c0068013103a29e421c97ed28dd01d605c80b1004e006413081550bee01d4bd684e680eb012c00c865d017e198c03a81f6818b092413940bf8bee099c01940698096017c01381f11bc64a542bf85910cc60a34a78864100d102e602584ef0b2607c2034c26102aa17dc366806928f102c632e804b015a02c422e805f0dbd02c6013804b015a017c058828d09e60b9c11582b10e62199437b81f70afe080c8ec815f2ed600ac46d95748163054402580ad0cba009c173826102aa08ac15885f70cca19b433a81f718b603242bf85910ef201a401940ad8d420c4202fc7d300bd024e061805980b2047a044d2292bcd017e1ee804900be001c38180d280bf1a840258de280931584397835f0cb20ec2013c6a9009a009c86a805d0112024c02f8de309e213cc13882c3051e0124055c07901a1012602488590779017e04985350112009c02f810b00ba071c1ee816105ae001c38182df0fbd024e354804d0112059401390d5012602ac147812124aa07ba055c08900ba009c05680932886006c055804d0d52378c093855b097602fc0684093815a02ac044805d009a1e543c880930ab6034403c80c50975024e05680891002017405582150ca61aa402681650c7e009c02f90d50126089c0e1830301c64344058828f03dd02c63ed825308f502b602e802702f102ae013826121a9026e39a83b0811f086405b408b8436190c071861480bb0174044408381f6011a02ec0830d52013402e802700be4354049863f0c5e022c0e185a70b42071c09082ab03de06d42e0817d00da057cb7582530e8e438c23d408b85ae020c0478b190d5201340fb808b036e18bc3b482bb004e4354113816905aa0a4414198eb298e0892045c0830c5e1aa4026808f03ee009c3b182d705aa00dc0458508811f1aa402681f7004e43542cb8659051e4cd414887328117130c0924083804e4354026930b0112009c86a86a9009a378c2d3805d20fe1ccc04185c10cb207ba044c02700be1b7a041c5a702424cd483f873280bf00340574027804e4ce40b8805e80cb051405b405f804e02bc36f802701a608ec2fb805b148a14ec26b8027267208ec31685f700be089c354804d1bc602bc1ee805b02c21c0c167820f01aa050c4ba809300ca02943dc9633038226840f595a51ef901963ed89750f16150c7b78173103e0524087852c80bf009c11d85f7009e291402dc08302c100d601a8756809f15540694027809e1aa4032823b12ea024c02d805f0bee0584013808387460342013c083148a0b5c013408381de071c2d0862f05d205cc16b81450cd20ce4244405f80ca013c02d85a1009a058411d85f701a201dc1d18a4500ae0b5434980e7025603da02dc04f0d5201340b2806500b608ec4ba80930112316c35c93fd015a06042fb835500be040403d825e80bf028402f816129c20b0c041841b00fa15ca044c6a9009a07dc3bb8065047617dc366808904fe01ec17a4089809e1aa402681650c5e03bc13882d70a12130c2d2405f84e2083c400404f80ca036c02f80ef00ca016c11d82d7058602240278975009a1aa4049868506aa0bc41b988e30829013e02682270302022c0cf881f0332131402780cb028e14243198176809f17dc02686a9038241840d6815503ee150c13997ad00fa013c37c882f0105022e20a82e506890226161805f01de0134113808910a2073c08696bc811308ec02f805b01de0b5c045975112ea022402680930ea9022602686a90111022e2e2808b028e41841b981fe8117089c02683730db501b63cd81970b8d019611d8975009a1aa4049822700ba026c032806d038a) (q (ReplayFast.packedGroup 6 0x8a47fa80630a42018491e8ddd0b0a073482d80a101971bc423d40a18c7e198c0b28c20805b000c00885a70ff900a610a82c4800700b4001801100520124317876900cf044402f867a8093003436f402980ce004400780a1019600a42fb80cd09ce44cc02440cb8022003c2ad854900ce02842fb84d705a218f4a5584810ae9028618b800e805b019c008800f014217dc06586f900ee015c1d0839b02161e543b38a190aba156c01686af0b420b4431e8215295607a2065c0a100ce003c2fb80d1074601dc02b40a180ce0484007855b002202ac14f4067860e003a024c04700ce03e2014c011001e4ee4148827d018d000e00780030ab604843f54003806e028416a8049021625d416382dd0022056c12d82a7068e001c372868f00520d841a5869900060d9c33482e08053028411682d50092042c01488dd00220d1c153825b058e056c4ba87950f321e4c886913d14320f0c13d82eb0bee0a2c170404980220122050c011018e0284024c79500910286050810b0f261e543da81030e22003c40e87ea814300440078507004e0b9c3f580c90d36423c83080dd02421b4c073810b0cba012627e825a801b00440068637041203d406585088023012436f80f5002101ce03980a0808b0eb4022412b86120282094c423014104964b780a0802f005c050411988aa028206fc0df0141008601080a082230eb40ee410d90d20282083c6170141040e3d480a082030eb43d040f7875a5d32077c3ad14f103b68ad80a081cf1b9c05040e3889e028206ec44d0141035e3c680a081ab109405040c58832028205fc3ad167902f61d580a08177074c05040b5875a075a051c1d50141027e0e880a081170c4c050407f865a0282038c3c50141017e1d6841a80530cac0504011806e017c38b800f0fd6004411f82e6802300dc02f80050e2e00a400787eb01860b0c0ed803700be003c00287170052027c3bc89190f2e1e4489e811f0ac20042014c0290cb201fa014c05f006e0014045871700e21aac014809f8ef60032014c0290dbd01c600786d90fd500a600780290fd60c1c03882728053158401b805f0e2e003c04f81a7047a00a204fc037000a017c38b862f26ee15840e3808b05ce24641f3800f0c7e069c1c7802904465ef4100915701a20fdca67810701ad022e02f8037047e1fac0074085824212da02fc05f00ff00dc002801180221b7a03dc01d049d017e32c807b00be01c60e3800f00e201e41368561006e0014267835f0e5e01fc05d8efe80ff149426b405f80be15841af8bca80f7003c0e3805f0ac201fc32c85f700f6021418783bd09f206ea042c5f70d9a1d7203fc00f0c5e071c02f85e10bee1b3403d863f006e001432c926b266a015c11a814f02fe042c0c9818f02da356c3ca86c50f6a00ac9bb82d709cd017e00787eb052a158402f8209006e1c4432a83dd0dfa14d42d2835f0ea21cfcaf088e680bf003c3f582950cb2216402f407da7fa316a026c6cb05f900de21b800f801e013401c8036809b003c13886de806f0014077801184621dc4006400f817a003c0088037009a09a434b807d0aae1504242807f031a062a03ec03704120f74026869704d21b2437e8011001e02f43a188e511de22648c5944500fa098404582c918b61af403f84850e4e6024498407f809a00dc34b800f04c2316c35e85f7017a004404582690c5e606c1af8153016901f60c6843e809b00dc008800f009a1ec43ab80850a8209841099097077d013601b820907ba0044007804d0aae150424282bb014603fc3a585d30806061428982610bee0e8c03e9230809b00dc008800f009a09841098001212e0504144807e809b17dc366830a806f003c0088037009a02142fb86cd0616155c2a084850576028c07f874b0ba60e8c03e8403030a48c2042c5f70d9a1ec43ab872f026101361308039025900de01b8261052a000201bc0bd0a0e1a6c0078c5b006e25d4042800f18b61af405e82d3018e139c2fb4011801e02f4008804d052a0c1434b869b0a0d0136008800f017a013428396ed0d36012c0fb404d8022003c34b80dd06090046008864b0022003c0a983848023130400780bd00220504020852d0b5e170402696ed055e1e6a026c00f0022013413085f70d9a0504b5794d70592123a026c04d02825abc020800f017a0b4c04f80bf05b65bb205fc2af0951013620380268023004402686a1017e130403580d5045e09842fb94d50189035605e81590c824a8c2d785c30b6a035406ec00104c103562fb98e30189013605e801102b2043c00796ed01aa07dc026847b017a130403580e281ab02f40ac86630cca1aa417388f704c217dc86c80c48023051400886a900025abc260806b01a9004605e80dd2dda0514b5784c100d6003c0fb8011009a038e29e80d481bb0514b5784c100d61a84117802701ab09842fb94d5006502fe00080268147083c313400f801e054c2d080d4801f02fc31e835f01aa0aec05f80bd0146031c130800e818f009c3fa400f8eb217dc06e80c702e61e5405a8267001e12a206ec1ef062a3da406dc13d04cd035636f82b7001a0824065c771025d032615180a0818f18cc0a181c3228902fe05f872e8117069cc6a86b7057e425c0458506817f028c13085f705a252ac09a81e7004e139a051c0a305a502f6077814b0001028e05180008173) (ReplayFast.packedGroup 6 0xc000821d04360644321803900520174016864b00ba000410e821b0322017c085817102ce05b401c823b0c8600a4016815d25ba231c47588cd10ee173c00181a30aba1b240ec87410dfa3d7c03d80550e4a1b4c96e88c51182190c2ae828b010a329c7c58d7903f21e4c28d80130b8e2ccc03c80191cb10216392810b0476173c2ae8639010a07e4045823316660d7a045c5cf0aba18e41b7836d06ce362417c8e7b189e4f12042cda71a0a409c7ab847f0b520f8a02ac3f70f260a2c1c682e106d2015203dc42905160bdc7bc405f8002087410d81910c8600a402e815d0b9e000c2ae805f061a0a2c148921709f9017e000821d0006017410d81910c8600a401c802d0c950176058800080ab017c2a581a08007000410e821b0322190c0458028800305742ae80b701160004070807b0fb600e400287eb0b4e0212000c7eb007205742ae80b7000a022c00186df0002523c04e828f09a212a2021c39d021500e601c802107b90006045800100a900b6025805d005a010c03740298bce04842d3800100aa07bc32485c10b6a00a4036405580f600143ed80548007000c128409380060dea048c0032ab5022e001828c8107000ca78407b80060a0203cc003298901d600180d280df000c0f8406b80060242034c0030531018e00180ae80c3000c18f405f800601ba02cc0031425014e0018502809f000c4d0404d8006078a024c003109d011e00190d0808b000c43140418006601201fc0032b6d00f600195968077000cac440378006562a018c0032b0500be0019490805b000c9854029800641fa012c0030e350086001822100a50076001804e8037000c9b640118c161834045400d888e00340fe800f8c2201aa006c4470cf90026ade8003801e1fac136800d0006002436f801100424a8c23a863d2d5e1304320801b006e18bcc7587690a0a1c5c3888029004e008c06080c3021a0094022804c8013000c0048011001e0074a6380490c5e1da200ec00f004203ec0164003801209b4010801b000600440078041006218fc31786270cae00bc31e81ef0b6a04f400e82e7211e112c08f80fb007e0d7c8078db4803b00240108031003a0044313826d008200bc31e803d0006195c0f785b50b82170c32483150c5e18fc00d800f09d2185401d81f906be03ec9038db4807b008400d8011001e07cc041403b806e004400e86270cae000c0078613040a01ec45787470f3500be008802100620074313801b006e003c2ad802f31d65abc95187170e2207cc0fc85b508ea5fc401d829f01ee01e402683fb0df100ee07180bc805f003c2ad802100220d7c0558db48013008401d8031007600843178009020a011a004c03b00820024008801d003600dc00787910f161e243c382450f6a22bc01e810b05ce41840e4836101de024c03a88cf1165002631f803b00820a24136801b000600442ef879b00121fdc886865d01710026010800f06be0164004854909ad002600d80370006004481c8f651c6a3e54017800880b3006c01b80030022003c267855b024e40e47b28e3525fa1b2c17e82c91f85011e00d80370022003c260863d0642141422f81268083006c01b8011018d00ee0248011036e2c62010c021009100b600d8011008e003a010c72f0c5e006c01b8011098263ac2828717007601040b2865b005a08e4010402d8022006c1a798ea80430084317801100361304282803731d61c5c01d804102ca04140138711001e14a465787eb04da1cac08886730d7e013402f802d291a0072010c62f003663ac01d80110982141402080370e2e059402c85290cb652b411c862f0022006c2608505006e63ac38b804102ca196c0828711001e038c441805f00ea0084a46860b037a007202fc1751bb90166008834e80770044317803b0152606c11c8037003663ac00180110c5e1304282802700761b0c02f800f0ab60184164981b07e60bbc02c80fd05f601e410580d080c318bc008803b303600dc00d84c10a0a009c007805f0ab6000c36183f3015263ac65782390222016202fc00300221d641544059806e004400d862f098214140138003001e036402685290eb207ba026c01b0006004400784cf0ab640ac7158fbb009a3d5a01dc037003663ac388872a80630044007803b006218f4142401b8036018a014c00f2f4611dc6ee401b80220124317801b16321da401b80f100521cbc11c84c1212202a410686f100be19e408340298e5e0124008801b0c5e1da401b82d501d2000c00784c100521fac6ee944f29460a5a014c0370092004407480f1212202a423b80292682037a014c049002242442da80a90c5e006c3b4803701d21bc48ec815f0169006e024863f006e03c4008800f00360074313802921225e8c16880a90b5e17042da855b00d20164511829f00f2025202cc1f50de25fc2014c03700220b74001824c803b18bc0088029001d006e01b801b00c20b540748003001e1fac02c829680370124317803705ba03a40788011001e48f400d86630ce611d40b280a12546196c2c286bf116a085200dc03701e2305c01b82dd009248f431f80e900060044007801b014200746ee862703e6032c82d40a18c5e00dc0788011001e236c014401b8092003c01b82dd247a18fc00d905b0de2018e01b801105ba000c23d4061809218fc01b82dd01d203c40018011001e))) (q (ReplayFast.packedGroup 6 0xd6400d874b02ae0002010c02f0f720384103802c802f06ac0004007804200440038183004e03fa003c039005e001c13085f6800f001c0f28017004e135a00bc02f048612140118727002e09dc13c86cd04ea015a010c02f002200040d5800702ba004c2e7802080570b640b04029b13e0582001c00307b9009e03a81ed02c1008e17f807480434dbc0b0401f8d66058200ec95100e9006e4a080748033188403a401792be01d200ac54b00e9004e30d8074801f153403a400d8aa201d2003c40302c100060b08001000d002600183dd007218d40b8810b291e1dbc01384990096002421a4007800e04540a280110036014c05b40078072098400b8075001a05340a9803904c217dc00d850f0a9a1b3400386f31c6236c473e805103be02cc5c04007800601d401c82610bee1b342a6800d029a054c1ee8641000e14c42d785c30b82145c009800f2071004e2978531000e190400a80210d3204ba007c0750d9a153473e83f305ae0b0c01382f311f1003603a8011003a01d400781590036126c3e6800d0032025a007c00307ba006c00f800f0fa6126a007c03901d6039400991d70f9a00ac007829a8043170c2d7869700f9006e03a802f03ca00e413085f7003615343668021000605841ee87d3011e107c815841d08723ffc3b880428043000c00d802f007209841ee8021002a199434b8699025e0832010c075003600bc2a680648037000c017803904c20f7432087db026a01ac0b980170282043c089813b03ce006c00387950f261ed4036804b014d006e00183dd00c600e4252401780060f743ed813500d61bcc15e40158132316a008c0030239001e2da95d2800701d4010870300060b74003400380ea00bc00180f300621c0c00887590f72008c26b831d02a6050400a401180ea1534010802f04c2000c07980310e061ebc2fb87b90046135c1318011002e020402d817b1e05005e01e8036802301d401780f30042153413080110e0600c43dc802309ae098c18540118d9a17da001c1610002000c00b8021004e03cc130817b029a054c2fb80110f2a14e200bc02902c100460b080750042009c02584a90afe03cc122810b06c211242fb80170eb218fc01887030252215cad2801b0a76004417380710e1500460b080f30c5a112401080170eb2001431f80310f5e0044024874b01fe00d40e096048037008400280270135005e03a87030a9a1b34044400382c200040798021000a1c8c00180f30042001439180270eb200cc00b8159012e09d400d84a8802f009c075803b0126005c2544033807e008413080f30bee1d640028723004e00c40a08c6900b201a4019831501b500fe03a8021000a1c0c3d78011000d00de34b8c5a802f09d42f48016806301d4381800702c21ebc0798001041e004c01e909706be0ec2017c00102c100b613a9330804b26ec03a402380ea0424999401f80ea00762a880b68033153405b401783de001425b40158372196c2fd829280270454009861104c659dc18d401384c6045485b831a8017020c05b4003809601ba000c001023a000c00b816d00061fac00b87af007208ec00a800100ea155400c801f003a019c33686650cea046403980a3001605c40e081630f724cb49bd84d7105263b4009401f8bc2082c0b6830102ce201c022802b022e00b200ec7af00721fac00b823b002a006400180750aaa00042f0801d00460b7401f869f02da072400f802b004a082ca468045005b0d7c7824025803e1fac01c8003002e0074011869f000205c411d83610d421ebc0208663002a01d42f0841f043e193c13582970b4e06dc7788162803f005c01c87eb0476000c00e80230d3e0d8435087af008200042f0808d0602365420f821f0cb2007a011c41700e9007603a87af004a105a00ac66b00460054115867900f20094173401980ea1ebc9a08600802f01d438187af0aaa1fac00080030bc218fc01c80070062005c3a896df0ee6551c2bf862d0122011c485890f11d621dc68b87910afe042c12c85e10c7e0d7c00c80a5032a06940b785c708ee035c05f810080330ffcb864017821600c42f082dd006e12646f691810f16048414a828b2b7249ac08d82390cb20d42009c1b900c1000e00180d080231a84acc802f0c51000e00186c9003a00e400c83dd0022004c0148017014a03b401687b9114a048c265401780020f740148039047601d402680870bbe0e64aa1803d05ba129485883ff265a1ee4a6784d7064606e47fb81f9002d00b62a1812b02c500a68f38074802701d400c83dd0bee0e8c0098b6f2819004e2fb801100521ddc0b185cd005a004c076841e805b01dc1d1829d246202940c280ed0f7100a600085f700061b242ef918100270954052401180320f74000810b073e10ac437907722a24c541ee863f009a058c03a80070f6618b4a06804f0ea202eca21400380320074001804d0e85000e06888f110ee000cc4f810a8007239c83b800300320f74068801d002600e43f5812502561ddc0b1400380020064068801d002600e4014804d0e8623c443b80ad08520fdc0718011018a035403f80c90fd6207400140118002006400e804d0e8623c443b80ad0852004c3f583f72a8600fc17d8011013e18fcaa180470db2000a014c2df021500663e980008027000403a8cb90239000ea0a8eda80031fac000821d0bce) (q (ReplayFast.packedGroup 2 0x40ae8025119a21dc014810b06be00040018771004a230c83b85d10026003406786c90a86460409a801d00320672000c0d1000e0044010800902ba00e4001800b00020054002948f02c5002e007802f040e002a004c021001e002400580390006008424d8001000a0054a4783588013008424d802f0012) (ReplayFast.packedGroup 1 0x110002000c0ae801f0149000e000802f02ba000c00b802b0bee00e401782608007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40502 : (runProg 6 (evenMask 217) (s40502,get4 s40502 0) p40502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h63 h64 h74 h78 h87 h88 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R Z7755 u92 92),(R u1 Z3 1)⟩,⟨Z774,Z4863,Z774,Z774⟩,⟨Z1578,Z5830,Z1578,Z1578⟩,⟨(R u109 Z2318 109),(R Z6962 u30 30),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z163,Z3637,Z163,Z163⟩,⟨Z1009,(R Z5078 u78 78),Z1009,Z1009⟩,⟨Z1849,Z6300,Z1849,Z1849⟩,⟨Z2522,Z7160,Z2522,Z2522⟩⟩,⟨⟨Z307,Z3868,Z307,Z307⟩,⟨(R u88 Z1238 88),(R (R Z5291 u63 63) u127 127),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1989,(R Z6594 u30 30),Z1989,Z1989⟩,⟨(R u56 Z2745 56),(R Z7383 u16 16),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨Z1403,(R (R Z5646 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6809 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2997,(R Z7531 u30 30),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3455,(R Z7788 u30 30),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z6006,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u45 Z2334 45),(R Z7002 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z185,Z3686,Z185,Z185⟩,⟨Z1076,(R Z5132 u78 78),Z1076,Z1076⟩,⟨Z1875,(R Z6366 u30 30),Z1875,Z1875⟩,⟨(R u113 Z2554 113),(R Z7307 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4050 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1278,(R (R Z5372 u63 63) u127 127),Z1278,Z1278⟩,⟨Z2032,Z6692,Z2032,Z2032⟩,⟨(R Z2784 u120 120),(R Z7413 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z559,Z4584,Z559,Z559⟩,⟨Z1427,Z5687,Z1427,Z1427⟩,⟨(R u43 Z2214 43),(R Z6852 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3115 45),Z7584,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z923,Z4942,Z923,Z923⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6108 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7055 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3758,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5167 u78 78),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u109 Z1918 109),Z6436,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),(R Z7327 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4166 u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1306,Z5437,Z1306,Z1306⟩,⟨(R u56 Z2055 56),Z6735,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7447 u92 92),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4692 u63 63) u127 127),Z618,Z618⟩,⟨Z1500,(R (R Z5742 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u107 Z2238 107),Z6888,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3191,Z7619,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z982,Z5014,Z982,Z982⟩,⟨Z1778,(R (R Z6254 u16 16) u92 92),Z1778,Z1778⟩,⟨(R u49 Z2505 49),Z7104,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3817,Z270,Z270⟩,⟨Z1139,(R (R Z5207 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1968,(R Z6552 u92 92),Z1968,Z1968⟩,⟨Z2681,(R (R Z7360 u16 16) u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4249 u63 63) u127 127),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R Z1355 u92 92),Z5588,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2077,Z6779,Z2077,Z2077⟩,⟨(R u124 Z2973 124),Z7474,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z696 u10 10) u30 30),Z4768,(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,⟨Z1550,(R (R Z5773 u63 63) u127 127),Z1550,Z1550⟩,⟨(R u107 Z2275 107),(R Z6929 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3319,Z7721,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3393,(R Z7771 u30 30),(R u1 Z9 1)⟩,⟨Z809,Z4871,Z809,Z809⟩,⟨(R u23 Z1586 23),(R (R Z5846 u63 63) u127 127),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2322 109),Z6968,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z173,Z3654,Z173,Z173⟩,⟨(R u88 Z1021 88),(R (R (R Z5087 u63 63) u78 78) u127 127),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1858,(R Z6312 u92 92),Z1858,Z1858⟩,⟨(R u49 Z2526 49),(R Z7293 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u23 Z320 23),Z3876,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u88 (R Z1248 u87 87) 88),Z5301,(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z1993,Z6608,Z1993,Z1993⟩,⟨Z2754,(R Z7389 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4510 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1409 u92 92),Z5663,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2176,Z6833,Z2176,Z2176⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7536 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,Z7798,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4912 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6038 u16 16),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2338 45),(R Z7006 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z189,Z3710,Z189,Z189⟩,⟨(R Z1089 u87 87),(R (R (R Z5147 u63 63) u78 78) u127 127),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1879,Z6384,Z1879,Z1879⟩,⟨(R u113 Z2558 113),(R Z7312 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z4084,Z354,Z354⟩,⟨Z1284,(R (R Z5381 u63 63) u127 127),Z1284,Z1284⟩,⟨Z2041,Z6717,Z2041,Z2041⟩,⟨(R (R Z2834 u120 120) u127 127),Z7421,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R Z4617 u63 63) u127 127),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R Z1437 u60 60),(R (R Z5701 u63 63) u127 127),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2225 43),Z6858,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3150 109),(R Z7592 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3521,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z930,Z4959,Z930,Z930⟩,⟨Z1731,(R Z6134 u30 30),Z1731,Z1731⟩,⟨(R Z2457 u16 16),(R Z7064 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z239 65),Z3762,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1125 88),(R Z5173 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1931 109),Z6444,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,(R (R Z7343 u16 16) u92 92),Z2628,Z2628⟩⟩,⟨⟨Z390,(R Z4184 u78 78),Z390,Z390⟩,⟨Z1316,(R (R Z5463 u63 63) u127 127),Z1316,Z1316⟩,⟨(R u56 Z2059 56),Z6743,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2928 113),(R Z7453 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4707 u63 63) u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1506,Z5754,Z1506,Z1506⟩,⟨(R u43 Z2243 43),Z6897,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z3198 128),Z7627,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z986,(R (R Z5041 u63 63) u127 127),Z986,Z986⟩,⟨Z1782,(R Z6264 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2509 113),(R (R Z7128 u30 30) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3828,Z283,Z283⟩,⟨(R u23 Z1159 23),Z5252,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1975,(R Z6570 u30 30),Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u74 Z489 74),Z4270,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1365,(R (R Z5607 u63 63) u127 127),Z1365,Z1365⟩,⟨Z2084,Z6786,Z2084,Z2084⟩,⟨Z2979,Z7480,Z2979,Z2979⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4798 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1558,(R (R Z5788 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u45 Z2299 45),(R Z6937 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,(R (R Z7733 u30 30) u92 92),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R Z7777 u30 30),(R u65 Z20 65)⟩,⟨Z820,(R (R Z4882 u63 63) u127 127),Z820,Z820⟩,⟨Z1604,(R (R Z5868 u63 63) u127 127),Z1604,Z1604⟩,⟨(R u109 Z2326 109),(R (R Z6992 u30 30) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z177,Z3672,Z177,Z177⟩,⟨(R u88 Z1028 88),(R Z5117 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1863,Z6326,Z1863,Z1863⟩,⟨(R u49 Z2530 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,⟨(R (R u88 (R Z1252 u87 87) 88) u120 120),(R (R Z5326 u63 63) u127 127),(R (R u88 (R Z1252 u87 87) 88) u120 120),(R (R u88 (R Z1252 u87 87) 88) u120 120)⟩,⟨Z2006,Z6624,Z2006,Z2006⟩,⟨Z2770,Z7400,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4552 u63 63) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1414,Z5667,Z1414,Z1414⟩,⟨(R u74 Z2196 74),(R Z6842 u92 92),(R u74 Z2196 74),(R u74 Z2196 74)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7552,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,Z7806,(R u1 Z38 1)⟩,⟨Z894,(R Z4916 u78 78),Z894,Z894⟩,⟨(R u128 Z1655 128),Z6052,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u109 Z2358 109),Z7022,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z193,Z3716,Z193,Z193⟩,⟨(R Z1094 u87 87),(R (R (R Z5156 u63 63) u78 78) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1884,(R Z6416 u30 30),Z1884,Z1884⟩,⟨(R u49 Z2579 49),(R Z7317 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4120 u63 63) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1292,(R (R Z5402 u63 63) u127 127),Z1292,Z1292⟩,⟨Z2047,Z6723,Z2047,Z2047⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z7437,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z592 74),Z4644,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1489 u30 30),Z5712,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2229 107),Z6869,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3179 u64 64),(R Z7598 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,Z4992,Z934,Z934⟩,⟨Z1756,Z6148,Z1756,Z1756⟩,⟨(R u128 Z2475 128),Z7079,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z256,Z3773,Z256,Z256⟩,⟨Z1131,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1131,Z1131⟩,⟨Z1955,(R Z6500 u30 30),Z1955,Z1955⟩,⟨(R u124 Z2662 124),(R Z7349 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u88 Z395 88),Z4206,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1338,Z5486,Z1338,Z1338⟩,⟨(R u56 Z2063 56),(R Z6765 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2946,(R Z7457 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z660 109),(R Z4733 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1513,(R (R Z5760 u63 63) u127 127),Z1513,Z1513⟩,⟨(R u43 Z2249 43),(R Z6919 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3209,(R Z7697 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z148,Z3616,Z148,Z148⟩,⟨Z992,(R Z5057 u78 78),Z992,Z992⟩,⟨(R u107 Z1818 107),(R Z6274 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2513 113),(R Z7140 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z3832,Z292,Z292⟩,⟨(R u23 Z1163 23),Z5269,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1981,(R Z6578 u30 30),Z1981,Z1981⟩,⟨(R u113 Z2718 113),(R Z7370 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4312 u63 63) u127 127),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1371,Z5612,Z1371,Z1371⟩,⟨Z2093,Z6793,Z2093,Z2093⟩,⟨(R u124 Z2985 124),Z7514,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z751,Z4839,Z751,Z751⟩,⟨(R Z1568 u78 78),Z5796,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2310 45),Z6944,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3352,(R (R Z7737 u30 30) u92 92),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,(R Z7783 u30 30),(R u65 Z24 65)⟩,⟨(R Z826 u78 78),Z4896,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1621 u127 127),(R Z5992 u92 92),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2330 45),(R Z6996 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z181,Z3680,Z181,Z181⟩,⟨Z1042,(R Z5127 u78 78),Z1042,Z1042⟩,⟨Z1869,Z6342,Z1869,Z1869⟩,⟨(R u113 Z2550 113),(R Z7302 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z344,(R (R Z4045 u63 63) u127 127),Z344,Z344⟩,⟨Z1257,Z5355,Z1257,Z1257⟩,⟨Z2021,Z6658,Z2021,Z2021⟩,⟨Z2780,Z7405,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z554 107),Z4566,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1419,Z5674,Z1419,Z1419⟩,⟨Z2202,(R Z6848 u30 30),Z2202,Z2202⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7558,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,Z7834,(R u1 Z45 1)⟩,⟨Z908,Z4927,Z908,Z908⟩,⟨(R u88 Z1665 88),Z6074,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7028,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1105,(R Z5163 u78 78),Z1105,Z1105⟩,⟨Z1888,Z6426,Z1888,Z1888⟩,⟨(R u113 Z2603 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z381,(R Z4144 u78 78),Z381,Z381⟩,⟨Z1301,(R (R Z5417 u63 63) u127 127),Z1301,Z1301⟩,⟨Z2051,Z6727,Z2051,Z2051⟩,⟨(R u56 Z2846 56),Z7441,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u74 Z604 74),(R (R Z4670 u63 63) u127 127),(R u74 Z604 74),(R u74 Z604 74)⟩,⟨Z1495,(R (R Z5724 u63 63) u127 127),Z1495,Z1495⟩,⟨(R u107 Z2234 107),Z6875,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7602 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3560,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z954 23),Z5010,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1771,(R Z6236 u16 16),Z1771,Z1771⟩,⟨(R u128 Z2481 128),Z7092,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z263,Z3800,Z263,Z263⟩,⟨(R u88 Z1135 88),Z5198,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1964,(R (R Z6534 u30 30) u92 92),Z1964,Z1964⟩,⟨(R u124 Z2669 124),(R (R Z7356 u16 16) u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z401,Z4232,Z401,Z401⟩,⟨(R u74 Z1350 74),Z5497,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2067,(R Z6773 u16 16),Z2067,Z2067⟩,⟨Z2964,Z7464,Z2964,Z2964⟩⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R Z4760 u78 78),(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,⟨Z1517,(R (R Z5767 u63 63) u127 127),Z1517,Z1517⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6925 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7703 u30 30),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨Z159,Z3620,Z159,Z159⟩,⟨Z999,(R Z5067 u78 78),Z999,Z999⟩,⟨(R u107 Z1830 107),(R Z6284 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2517 113),Z7149,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3854,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1167 23),(R (R Z5276 u63 63) u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1985,(R Z6586 u30 30),Z1985,Z1985⟩,⟨(R u113 Z2726 113),(R Z7377 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R (R Z4368 u63 63) u127 127),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨Z1398,Z5632,Z1398,Z1398⟩,⟨(R Z2100 u120 120),Z6800,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2989,(R Z7525 u92 92),Z2989,Z2989⟩⟩,⟨⟨Z758,(R (R Z4858 u63 63) u127 127),Z758,Z758⟩,⟨Z1573,(R (R Z5816 u63 63) u127 127),Z1573,Z1573⟩,⟨(R u109 Z2314 109),Z6954,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,(R Z7746 u92 92),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R Z7759 u92 92),(R u1 Z4 1)⟩,⟨Z775,(R (R Z4867 u63 63) u127 127),Z775,Z775⟩,⟨(R u23 Z1580 23),(R (R Z5831 u63 63) u127 127),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2319 109),Z6963,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z164,Z3639,Z164,Z164⟩,⟨(R u88 Z1016 88),(R Z5079 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1850,Z6306,Z1850,Z1850⟩,⟨(R u49 Z2523 49),Z7163,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u23 Z308 23),Z3873,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u88 Z1239 88),Z5293,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1990,(R Z6596 u30 30),Z1990,Z1990⟩,⟨(R u56 Z2748 56),(R Z7384 u16 16),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u43 Z516 43),Z4476,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1404,(R (R Z5652 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6812,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3019 43),(R Z7533 u30 30),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,(R Z7791 u30 30),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z6008,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2335 45),(R Z7003 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z186,Z3688,Z186,Z186⟩,⟨Z1077,(R Z5133 u78 78),Z1077,Z1077⟩,⟨Z1876,(R Z6368 u30 30),Z1876,Z1876⟩,⟨(R u113 Z2555 113),(R Z7309 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4052 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1279,Z5373,Z1279,Z1279⟩,⟨Z2034,Z6694,Z2034,Z2034⟩,⟨(R Z2786 u120 120),(R Z7414 u30 30),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z565,(R (R Z4586 u63 63) u127 127),Z565,Z565⟩,⟨Z1430,(R (R Z5692 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u43 Z2216 43),(R Z6853 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3137 109),Z7586,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3505,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z924,Z4950,Z924,Z924⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6112,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7059 u16 16) u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1122 88),(R Z5170 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1924 109),Z6438,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),(R Z7328 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,(R Z4168 u78 78),Z386,Z386⟩,⟨Z1307,(R (R Z5442 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2056,(R Z6739 u30 30),Z2056,Z2056⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7448 u92 92),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4704,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1501,(R (R Z5746 u63 63) u127 127),Z1501,Z1501⟩,⟨(R u107 Z2239 107),(R Z6892 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3195 128),Z7620,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z983 u87 87),(R (R Z5020 u63 63) u127 127),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1779,(R (R Z6256 u16 16) u92 92),Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R Z7119 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z272,Z3823,Z272,Z272⟩,⟨Z1140,(R (R Z5221 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1969,(R Z6554 u92 92),Z1969,Z1969⟩,⟨(R u49 Z2687 49),(R (R Z7362 u16 16) u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4250 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,Z5589,Z1360,Z1360⟩,⟨Z2079,Z6782,Z2079,Z2079⟩,⟨(R u124 Z2975 124),Z7475,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R (R Z4783 u63 63) u127 127),(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,⟨Z1552,Z5777,Z1552,Z1552⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6930 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3321,Z7725,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3394,(R Z7772 u30 30),(R u1 Z12 1)⟩,⟨Z810,(R (R Z4875 u63 63) u127 127),Z810,Z810⟩,⟨(R u23 Z1589 23),(R (R Z5852 u63 63) u127 127),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2323 109),(R Z6982 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z174,Z3656,Z174,Z174⟩,⟨(R u88 Z1022 88),(R Z5094 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1859,(R Z6314 u30 30),Z1859,Z1859⟩,⟨(R u49 Z2527 49),(R Z7294 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z322,Z3877,Z322,Z322⟩,⟨(R (R u88 (R Z1249 u87 87) 88) u120 120),(R (R Z5302 u63 63) u127 127),(R (R u88 (R Z1249 u87 87) 88) u120 120),(R (R u88 (R Z1249 u87 87) 88) u120 120)⟩,⟨Z1994,Z6612,Z1994,Z1994⟩,⟨Z2759,(R Z7390 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4511 u63 63) u127 127),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1410 u92 92),Z5664,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2177 u10 10),Z6837,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7540,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,Z7803,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z6040 u16 16),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2339 45),Z7010,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z190,Z3712,Z190,Z190⟩,⟨(R Z1090 u87 87),(R Z5149 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1880,Z6406,Z1880,Z1880⟩,⟨Z2574,(R Z7314 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z357,(R (R Z4117 u63 63) u127 127),Z357,Z357⟩,⟨Z1286,Z5382,Z1286,Z1286⟩,⟨Z2043,Z6718,Z2043,Z2043⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7434 u92 92),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z4618 u63 63) u127 127),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R Z1438 u60 60),(R (R Z5707 u63 63) u127 127),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u107 Z2226 107),Z6859,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3151 109),(R Z7593 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3528,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z931,(R (R Z4965 u63 63) u127 127),Z931,Z931⟩,⟨Z1742,(R Z6136 u30 30),Z1742,Z1742⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7065 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨Z1127,(R Z5176 u78 78),Z1127,Z1127⟩,⟨(R u109 Z1936 109),(R Z6494 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u56 Z2640 56),(R (R Z7344 u16 16) u30 30),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4186 u63 63) u78 78) u127 127),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1322,(R (R Z5472 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2060,Z6744,Z2060,Z2060⟩,⟨(R u113 Z2934 113),(R Z7454 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4708 u63 63) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1507,Z5755,Z1507,Z1507⟩,⟨(R u43 Z2244 43),Z6898,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 Z3199 128),(R (R Z7688 u30 30) u92 92),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z139,Z139⟩,⟨(R Z988 u87 87),(R (R Z5046 u63 63) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1784,(R Z6266 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2510 113),(R Z7134 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z3829,Z285,Z285⟩,⟨(R u23 Z1160 23),(R (R Z5257 u63 63) u127 127),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1976,(R Z6572 u30 30),Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u74 Z495 74),Z4276,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1367,Z5608,Z1367,Z1367⟩,⟨Z2086,Z6787,Z2086,Z2086⟩,⟨Z2982,Z7484,Z2982,Z2982⟩⟩,⟨⟨(R Z748 u16 16),Z4811,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1563,Z5789,Z1563,Z1563⟩,⟨(R u45 Z2300 45),Z6938,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3337,(R (R Z7734 u30 30) u92 92),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R Z7778 u30 30),(R u65 Z21 65)⟩,⟨Z821,Z4884,Z821,Z821⟩,⟨Z1610,(R Z5966 u16 16),Z1610,Z1610⟩,⟨(R u109 Z2327 109),(R Z6993 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z178,Z3675,Z178,Z178⟩,⟨Z1031,(R Z5122 u78 78),Z1031,Z1031⟩,⟨Z1864,Z6328,Z1864,Z1864⟩,⟨(R u49 Z2531 49),(R Z7299 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z333,(R Z3980 u78 78),Z333,Z333⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R Z5351 u63 63) u127 127),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z2017,Z6630,Z2017,Z2017⟩,⟨Z2777,(R Z7401 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u107 Z547 107),Z4556,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1415,Z5670,Z1415,Z1415⟩,⟨(R u74 Z2199 74),(R Z6843 u92 92),(R u74 Z2199 74),(R u74 Z2199 74)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7553,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z7812,(R u1 Z39 1)⟩,⟨Z904,(R Z4919 u78 78),Z904,Z904⟩,⟨(R u88 Z1659 88),(R Z6066 u30 30),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u109 Z2360 109),Z7023,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3718,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,(R Z5157 u78 78),Z1095,Z1095⟩,⟨Z1885,Z6418,Z1885,Z1885⟩,⟨(R u49 Z2586 49),(R Z7318 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4124 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1293,(R (R Z5407 u63 63) u127 127),Z1293,Z1293⟩,⟨Z2048,Z6724,Z2048,Z2048⟩,⟨(R (R Z2839 u87 87) u127 127),Z7438,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4646 u63 63) u127 127),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1490 u30 30),(R (R Z5716 u63 63) u127 127),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2230 107),Z6870,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7599 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3543,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,Z4995,Z936,Z936⟩,⟨Z1768,Z6156,Z1768,Z1768⟩,⟨(R u128 Z2477 128),(R Z7086 u30 30),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z258,Z3774,Z258,Z258⟩,⟨(R u88 Z1132 88),(R Z5185 u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1956,Z6518,Z1956,Z1956⟩,⟨(R u124 Z2663 124),(R Z7351 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u88 Z396 88),Z4208,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u74 Z1339 74),(R (R Z5487 u63 63) u127 127),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2064,(R Z6766 u16 16),Z2064,Z2064⟩,⟨Z2952,(R Z7458 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u109 Z663 109),Z4741,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1514,Z5761,Z1514,Z1514⟩,⟨(R u43 Z2251 43),(R Z6921 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7699 u30 30),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨Z149,Z3617,Z149,Z149⟩,⟨Z993,(R Z5061 u78 78),Z993,Z993⟩,⟨(R u107 Z1819 107),(R Z6278 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2514 113),(R Z7141 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3842,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1164 23),Z5270,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1982,(R Z6580 u30 30),Z1982,Z1982⟩,⟨(R u113 Z2719 113),(R Z7371 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u74 Z505 74),Z4340,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1383,(R (R Z5616 u63 63) u127 127),Z1383,Z1383⟩,⟨(R Z2096 u120 120),(R Z6796 u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z2986 124),Z7520,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z752,Z4841,Z752,Z752⟩,⟨(R Z1569 u78 78),Z5797,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2311 45),(R Z6949 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3353,(R (R Z7738 u30 30) u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,(R Z7784 u30 30),(R u65 Z25 65)⟩,⟨(R Z827 u78 78),(R (R Z4897 u63 63) u127 127),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5994 u30 30),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2331 45),(R Z6997 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z182,Z3682,Z182,Z182⟩,⟨(R u23 Z1044 23),(R Z5128 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1870,Z6344,Z1870,Z1870⟩,⟨(R u113 Z2551 113),(R Z7303 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4046 u63 63) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1258,Z5358,Z1258,Z1258⟩,⟨Z2026,Z6660,Z2026,Z2026⟩,⟨(R Z2781 u120 120),Z7406,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4568,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1421,(R (R Z5679 u63 63) u127 127),Z1421,Z1421⟩,⟨(R u43 Z2210 43),(R Z6849 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7561,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z7837,(R u65 Z62 65)⟩,⟨Z920,Z4929,Z920,Z920⟩,⟨(R u128 (R u88 Z1666 88) 128),Z6078,(R u128 (R u88 Z1666 88) 128),(R u128 (R u88 Z1666 88) 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7031,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3739,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1114,Z1114⟩,⟨Z1889,Z6428,Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R Z7324 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4152 u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1302,Z5432,Z1302,Z1302⟩,⟨(R u56 Z2052 56),Z6728,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2852 56),Z7442,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u74 Z606 74),(R (R Z4672 u63 63) u127 127),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1496,(R (R Z5731 u63 63) u127 127),Z1496,Z1496⟩,⟨(R u107 Z2235 107),Z6878,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z3185 128),Z7606,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,(R (R Z5011 u63 63) u127 127),Z960,Z960⟩,⟨Z1772,(R Z6242 u16 16),Z1772,Z1772⟩,⟨Z2483,(R Z7098 u30 30),Z2483,Z2483⟩⟩,⟨⟨Z265,Z3810,Z265,Z265⟩,⟨(R u88 Z1136 88),Z5200,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1965,(R (R Z6536 u30 30) u92 92),Z1965,Z1965⟩,⟨Z2670,(R (R Z7357 u16 16) u92 92),Z2670,Z2670⟩⟩,⟨⟨Z406,Z4236,Z406,Z406⟩,⟨Z1351,(R (R Z5498 u63 63) u127 127),Z1351,Z1351⟩,⟨(R u56 Z2068 56),(R Z6774 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2965,Z7465,Z2965,Z2965⟩⟩,⟨⟨(R (R Z693 u10 10) u16 16),(R Z4761 u78 78),(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨Z1518,Z5768,Z1518,Z1518⟩,⟨(R u107 Z2272 107),(R Z6926 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),Z7706,(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩⟩,⟨⟨⟨Z160,Z3632,Z160,Z160⟩,⟨Z1003,(R Z5068 u78 78),Z1003,Z1003⟩,⟨Z1833,(R Z6288 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2518 113),Z7152,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3855,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1168 23),Z5278,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1986,(R Z6588 u30 30),Z1986,Z1986⟩,⟨Z2731,(R Z7378 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u74 Z509 74),Z4432,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1399,(R (R Z5637 u63 63) u127 127),Z1399,Z1399⟩,⟨(R Z2101 u120 120),Z6801,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2990,(R Z7526 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z764,Z4859,Z764,Z764⟩,⟨(R u23 Z1574 23),Z5818,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2315 109),Z6956,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3372,(R Z7748 u92 92),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R Z7763 u92 92),(R u1 Z5 1)⟩,⟨Z776,Z4868,Z776,Z776⟩,⟨(R u23 Z1583 23),(R (R Z5837 u63 63) u127 127),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2320 109),Z6965,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z165,Z3641,Z165,Z165⟩,⟨Z1018,(R Z5080 u78 78),Z1018,Z1018⟩,⟨Z1853,Z6308,Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z7164,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z309,Z3874,Z309,Z309⟩,⟨(R u88 Z1241 88),(R (R Z5297 u63 63) u127 127),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1991,Z6605,Z1991,Z1991⟩,⟨(R u56 Z2749 56),(R Z7385 u16 16),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4496,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1407 u92 92),Z5653,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6815,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7534 u30 30),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,(R Z7792 u30 30),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4909 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6012,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2336 45),(R Z7004 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z187,Z3707,Z187,Z187⟩,⟨Z1078,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1078,Z1078⟩,⟨Z1877,Z6372,Z1877,Z1877⟩,⟨(R u113 Z2556 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4056,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1281,Z5375,Z1281,Z1281⟩,⟨Z2035,Z6696,Z2035,Z2035⟩,⟨Z2787,Z7415,Z2787,Z2787⟩⟩,⟨⟨Z573,(R (R Z4588 u63 63) u127 127),Z573,Z573⟩,⟨Z1434,Z5693,Z1434,Z1434⟩,⟨(R u43 Z2221 43),Z6856,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 Z3139 109),(R (R Z7588 u30 30) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R (R Z4951 u63 63) u127 127),Z926,Z926⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6118,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2435,(R Z7060 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1123 88),(R (R (R Z5171 u63 63) u78 78) u127 127),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 Z1925 109),Z6440,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2617 113),(R Z7329 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z387 88),(R Z4170 u78 78),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1309,Z5452,Z1309,Z1309⟩,⟨(R u56 Z2057 56),Z6740,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u49 Z2902 49),(R Z7449 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4705 u63 63) u127 127),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1503,(R (R Z5752 u63 63) u127 127),Z1503,Z1503⟩,⟨(R u107 Z2240 107),Z6893,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3196 128),Z7623,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z984 u87 87),(R (R Z5028 u63 63) u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1780,(R (R Z6258 u16 16) u30 30),Z1780,Z1780⟩,⟨(R u113 Z2507 113),Z7125,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3826,Z276,Z276⟩,⟨Z1141,(R (R Z5246 u63 63) u127 127),Z1141,Z1141⟩,⟨Z1970,(R Z6562 u92 92),Z1970,Z1970⟩,⟨(R u49 Z2688 49),(R (R Z7363 u16 16) u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4251 u63 63) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1361,Z5590,Z1361,Z1361⟩,⟨Z2080,(R Z6783 u92 92),Z2080,Z2080⟩,⟨(R u124 Z2976 124),Z7476,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z724,Z4787,Z724,Z724⟩,⟨Z1554,(R (R Z5778 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u107 Z2277 107),Z6935,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3325,Z7728,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R Z7774 u30 30),(R u1 Z18 1)⟩,⟨Z811,Z4876,Z811,Z811⟩,⟨Z1599,(R (R Z5856 u63 63) u127 127),Z1599,Z1599⟩,⟨(R u109 Z2324 109),Z6988,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z175,Z3660,Z175,Z175⟩,⟨Z1025,(R (R (R Z5101 u63 63) u78 78) u127 127),Z1025,Z1025⟩,⟨Z1860,(R Z6316 u30 30),Z1860,Z1860⟩,⟨(R u49 Z2528 49),(R Z7296 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z328,Z3878,Z328,Z328⟩,⟨(R (R u88 (R Z1250 u87 87) 88) u120 120),(R (R Z5306 u63 63) u127 127),(R (R u88 (R Z1250 u87 87) 88) u120 120),(R (R u88 (R Z1250 u87 87) 88) u120 120)⟩,⟨Z1995,Z6616,Z1995,Z1995⟩,⟨Z2768,(R Z7392 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4512 u63 63) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1411 u92 92),Z5665,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2178 u10 10),(R (R Z6839 u30 30) u92 92),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R u107 Z3041 107),Z7542,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z35,Z3464,Z7804,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4914 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1653 88),Z6044,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u109 Z2356 109),Z7012,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z191,Z3713,Z191,Z191⟩,⟨(R Z1091 u87 87),(R Z5150 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1882,(R Z6410 u92 92),Z1882,Z1882⟩,⟨Z2575,(R Z7315 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z360,(R (R Z4118 u63 63) u127 127),Z360,Z360⟩,⟨Z1287,(R (R Z5389 u63 63) u127 127),Z1287,Z1287⟩,⟨Z2044,(R Z6721 u92 92),Z2044,Z2044⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7435 u30 30),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4619 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1466,Z5709,Z1466,Z1466⟩,⟨(R u107 Z2227 107),Z6860,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3153 u127 127),(R Z7595 u92 92),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,(R (R Z4990 u63 63) u127 127),Z932,Z932⟩,⟨Z1754,Z6140,Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),Z7071,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,⟨Z1128,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1128,Z1128⟩,⟨Z1939,(R Z6496 u92 92),Z1939,Z1939⟩,⟨(R u56 Z2647 56),(R Z7347 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1330 u10 10) u30 30),(R (R Z5480 u63 63) u127 127),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u56 Z2061 56),Z6745,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2937 113),(R Z7455 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4730 u63 63) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1509,Z5756,Z1509,Z1509⟩,⟨(R u43 Z2246 43),(R Z6917 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 Z3200 128),(R Z7689 u92 92),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨Z989,(R (R Z5050 u63 63) u127 127),Z989,Z989⟩,⟨(R u43 Z1789 43),(R Z6270 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),(R Z7138 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z286,Z3830,Z286,Z286⟩,⟨(R u23 Z1161 23),Z5258,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1979,(R Z6574 u30 30),Z1979,Z1979⟩,⟨(R u113 Z2713 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u74 Z499 74),Z4290,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1368,Z5610,Z1368,Z1368⟩,⟨Z2088,Z6788,Z2088,Z2088⟩,⟨(R u124 Z2983 124),(R Z7491 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4812 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1566 u78 78),Z5791,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 Z2301 45),Z6939,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3339,(R (R Z7735 u30 30) u92 92),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R Z7779 u30 30),(R u65 Z22 65)⟩,⟨(R Z824 u78 78),(R (R Z4888 u63 63) u127 127),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1619 u87 87),Z5972,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2328 109),(R Z6994 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z179,Z3677,Z179,Z179⟩,⟨(R u88 Z1034 88),(R Z5125 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1866,Z6332,Z1866,Z1866⟩,⟨(R u49 Z2532 49),(R Z7300 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z335,Z4004,Z335,Z335⟩,⟨Z1254,Z5353,Z1254,Z1254⟩,⟨Z2018,Z6638,Z2018,Z2018⟩,⟨Z2778,(R Z7402 u30 30),Z2778,Z2778⟩⟩,⟨⟨(R u107 Z548 107),Z4560,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1416,(R (R Z5671 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u74 Z2200 74),(R Z6844 u92 92),(R u74 Z2200 74),(R u74 Z2200 74)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7554,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,Z7819,(R u1 Z41 1)⟩,⟨Z906,(R (R (R Z4920 u63 63) u78 78) u127 127),Z906,Z906⟩,⟨(R u128 (R u88 Z1660 88) 128),(R Z6068 u30 30),(R u128 (R u88 Z1660 88) 128),(R u128 (R u88 Z1660 88) 128)⟩,⟨(R u109 Z2361 109),Z7024,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1101,(R Z5158 u78 78),Z1101,Z1101⟩,⟨Z1886,Z6420,Z1886,Z1886⟩,⟨(R u49 Z2588 49),(R Z7321 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4128 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1296,Z5410,Z1296,Z1296⟩,⟨Z2049,Z6725,Z2049,Z2049⟩,⟨(R u56 Z2841 56),Z7439,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z596,(R (R Z4648 u63 63) u127 127),Z596,Z596⟩,⟨Z1493,Z5718,Z1493,Z1493⟩,⟨(R u107 Z2232 107),Z6871,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7600 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z941 23),Z4997,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1769,Z6160,Z1769,Z1769⟩,⟨(R u128 Z2478 128),Z7089,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z261,Z3794,Z261,Z261⟩,⟨(R u88 Z1133 88),(R (R (R Z5186 u63 63) u78 78) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1959,Z6526,Z1959,Z1959⟩,⟨Z2664,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u88 Z398 88),Z4216,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u74 Z1341 74),Z5492,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u56 Z2065 56),(R (R Z6769 u16 16) u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2953,(R Z7459 u30 30),Z2953,Z2953⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4750 u63 63) u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1515,Z5763,Z1515,Z1515⟩,⟨(R u107 Z2269 107),(R (R Z6923 u16 16) u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7701 u30 30),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨Z152,Z3618,Z152,Z152⟩,⟨Z997,(R Z5065 u78 78),Z997,Z997⟩,⟨(R u107 Z1827 107),(R Z6280 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2515 113),(R Z7142 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3843,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1165 23),Z5271,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1983,(R Z6582 u30 30),Z1983,Z1983⟩,⟨(R u113 Z2720 113),(R Z7373 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),Z4364,(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨Z1385,(R (R Z5624 u63 63) u127 127),Z1385,Z1385⟩,⟨(R Z2098 u120 120),(R Z6797 u30 30),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z2987 124),(R (R Z7522 u30 30) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z753,Z4843,Z753,Z753⟩,⟨(R Z1571 u78 78),(R (R Z5806 u63 63) u127 127),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2312 45),(R Z6950 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3355,(R (R Z7739 u30 30) u92 92),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,(R Z7785 u30 30),(R u65 Z26 65)⟩,⟨(R Z829 u78 78),(R (R Z4903 u63 63) u127 127),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5996 u30 30),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2332 45),(R Z6999 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z183,Z3683,Z183,Z183⟩,⟨(R u23 Z1045 23),(R Z5130 u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1873,Z6350,Z1873,Z1873⟩,⟨(R u113 Z2552 113),(R Z7304 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z348,(R (R Z4047 u63 63) u127 127),Z348,Z348⟩,⟨Z1275,(R (R Z5362 u63 63) u127 127),Z1275,Z1275⟩,⟨Z2028,Z6662,Z2028,Z2028⟩,⟨(R Z2782 u120 120),Z7408,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4570,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1424,Z5681,Z1424,Z1424⟩,⟨(R u43 Z2212 43),(R Z6850 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3105,(R Z7578 u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3496,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z921,(R (R Z4936 u63 63) u127 127),Z921,Z921⟩,⟨(R u128 Z1667 128),Z6086,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7053 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3741,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z5165 u78 78),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1890,Z6430,Z1890,Z1890⟩,⟨(R u113 Z2605 113),(R Z7325 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z383,(R Z4156 u78 78),Z383,Z383⟩,⟨Z1304,Z5433,Z1304,Z1304⟩,⟨Z2053,(R Z6732 u16 16),Z2053,Z2053⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7444 u30 30) u92 92),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z609,Z4676,Z609,Z609⟩,⟨Z1497,Z5733,Z1497,Z1497⟩,⟨(R u107 Z2236 107),(R Z6885 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3186 128),Z7608,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z970,Z5012,Z970,Z970⟩,⟨Z1774,(R Z6244 u16 16),Z1774,Z1774⟩,⟨(R u49 Z2490 49),Z7101,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,Z3813,Z267,Z267⟩,⟨(R u88 Z1137 88),Z5202,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1966,(R Z6540 u92 92),Z1966,Z1966⟩,⟨(R u124 Z2674 124),(R (R Z7358 u16 16) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4246,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1352 74),(R (R Z5502 u63 63) u127 127),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u56 Z2069 56),(R Z6775 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R Z2968 u60 60),Z7466,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R Z4763 u78 78),(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨Z1546,Z5769,Z1546,Z1546⟩,⟨(R u107 Z2273 107),(R Z6927 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3317,Z7710,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z161,Z3633,Z161,Z161⟩,⟨Z1004,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1004,Z1004⟩,⟨Z1837,Z6296,Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z7158,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3861,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u23 Z1172 23) u24 24),Z5280,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z1987,(R Z6590 u30 30),Z1987,Z1987⟩,⟨Z2734,(R Z7379 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R (R Z4466 u63 63) u127 127),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1400,Z5638,Z1400,Z1400⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6803,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2991,(R Z7527 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z772,Z4860,Z772,Z772⟩,⟨Z1575,(R (R Z5822 u63 63) u127 127),Z1575,Z1575⟩,⟨(R u109 Z2316 109),Z6960,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3373,(R Z7750 u92 92),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3392,(R Z7770 u30 30),(R u1 Z8 1)⟩,⟨Z808,Z4869,Z808,Z808⟩,⟨Z1584,(R (R Z5842 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z6966,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z172,Z3653,Z172,Z172⟩,⟨Z1019,(R Z5083 u78 78),Z1019,Z1019⟩,⟨Z1856,(R Z6310 u92 92),Z1856,Z1856⟩,⟨(R u49 Z2525 49),Z7167,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u23 Z310 23),Z3875,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u88 Z1244 88),Z5298,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1992,Z6606,Z1992,Z1992⟩,⟨(R u56 Z2750 56),(R Z7388 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4509 u63 63) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1408 u92 92),(R (R Z5662 u63 63) u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2155,(R Z6830 u30 30),Z2155,Z2155⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7535 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,Z7797,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z6032,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2337 45),(R Z7005 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z188,Z3708,Z188,Z188⟩,⟨Z1088,(R Z5138 u78 78),Z1088,Z1088⟩,⟨Z1878,Z6378,Z1878,Z1878⟩,⟨(R u113 Z2557 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z4082,Z353,Z353⟩,⟨Z1283,Z5377,Z1283,Z1283⟩,⟨Z2038,(R Z6715 u16 16),Z2038,Z2038⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7417,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4604,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R Z1435 u60 60),(R (R Z5697 u63 63) u127 127),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2223 43),Z6857,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3141 109),(R Z7590 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,Z4954,Z927,Z927⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6120,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2456 u64 64),(R Z7063 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1124 88),(R Z5172 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1930 109),Z6442,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2626,(R Z7330 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u88 Z389 88),(R Z4172 u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1311,(R (R Z5453 u63 63) u127 127),Z1311,Z1311⟩,⟨Z2058,Z6742,Z2058,Z2058⟩,⟨(R u113 Z2924 113),(R Z7450 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4706 u63 63) u127 127),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1504,Z5753,Z1504,Z1504⟩,⟨(R u107 Z2241 107),Z6896,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3197 128),Z7624,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z985 u87 87),(R (R Z5035 u63 63) u127 127),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1781,(R (R Z6260 u16 16) u30 30),Z1781,Z1781⟩,⟨(R u113 Z2508 113),Z7126,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,Z3827,Z277,Z277⟩,⟨Z1146,Z5248,Z1146,Z1146⟩,⟨Z1973,(R Z6564 u92 92),Z1973,Z1973⟩,⟨(R u49 Z2694 49),(R (R Z7364 u16 16) u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4252 u63 63) u127 127),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1362,(R (R Z5597 u63 63) u127 127),Z1362,Z1362⟩,⟨Z2082,(R Z6784 u30 30),Z2082,Z2082⟩,⟨Z2978,Z7477,Z2978,Z2978⟩⟩,⟨⟨(R Z746 u16 16),Z4789,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1556,(R (R Z5782 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6936 u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3327,Z7730,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R Z7776 u30 30),(R u65 Z19 65)⟩,⟨Z812,Z4878,Z812,Z812⟩,⟨Z1601,(R (R Z5862 u63 63) u127 127),Z1601,Z1601⟩,⟨(R u109 Z2325 109),Z6990,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z176,Z3671,Z176,Z176⟩,⟨(R u88 Z1027 88),(R Z5115 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1862,Z6320,Z1862,Z1862⟩,⟨(R u49 Z2529 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z330,Z3879,Z330,Z330⟩,⟨(R (R u88 (R Z1251 u87 87) 88) u120 120),(R (R Z5312 u63 63) u127 127),(R (R u88 (R Z1251 u87 87) 88) u120 120),(R (R u88 (R Z1251 u87 87) 88) u120 120)⟩,⟨Z1996,Z6620,Z1996,Z1996⟩,⟨Z2769,(R Z7393 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4550 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1412,Z5666,Z1412,Z1412⟩,⟨(R Z2180 u10 10),(R Z6840 u92 92),(R Z2180 u10 10),(R Z2180 u10 10)⟩,⟨(R u107 Z3045 107),Z7544,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,Z7805,(R u1 Z36 1)⟩,⟨Z883,(R Z4915 u78 78),Z883,Z883⟩,⟨Z1654,Z6050,Z1654,Z1654⟩,⟨(R u109 Z2357 109),Z7018,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z192,Z3715,Z192,Z192⟩,⟨Z1093,(R Z5151 u78 78),Z1093,Z1093⟩,⟨Z1883,(R Z6414 u30 30),Z1883,Z1883⟩,⟨(R u49 Z2576 49),(R Z7316 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z366,(R (R Z4119 u63 63) u127 127),Z366,Z366⟩,⟨Z1290,(R (R Z5396 u63 63) u127 127),Z1290,Z1290⟩,⟨Z2046,(R Z6722 u30 30),Z2046,Z2046⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z7436,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z4620 u63 63) u127 127),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1477,Z5711,Z1477,Z1477⟩,⟨(R u107 Z2228 107),Z6863,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3158,(R Z7597 u30 30),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z88,Z88⟩,⟨Z933,Z4991,Z933,Z933⟩,⟨Z1755,Z6145,Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7073 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z249,Z3771,Z249,Z249⟩,⟨Z1129,(R Z5181 u78 78),Z1129,Z1129⟩,⟨Z1943,(R Z6498 u30 30),Z1943,Z1943⟩,⟨(R Z2652 u60 60),(R Z7348 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z394,Z4204,Z394,Z394⟩,⟨(R (R Z1333 u10 10) u30 30),Z5483,(R (R Z1333 u10 10) u30 30),(R (R Z1333 u10 10) u30 30)⟩,⟨Z2062,(R Z6764 u16 16),Z2062,Z2062⟩,⟨Z2942,(R Z7456 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4732 u63 63) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1510,Z5759,Z1510,Z1510⟩,⟨(R u43 Z2247 43),(R Z6918 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3202,(R Z7691 u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z146,Z3615,Z146,Z146⟩,⟨Z991,(R (R Z5056 u63 63) u127 127),Z991,Z991⟩,⟨(R u107 Z1815 107),(R Z6272 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2512 113),(R Z7139 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z3831,Z289,Z289⟩,⟨(R u23 Z1162 23),(R (R Z5267 u63 63) u127 127),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1980,(R Z6576 u30 30),Z1980,Z1980⟩,⟨(R u113 Z2714 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4310 u63 63) u127 127),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1369,Z5611,Z1369,Z1369⟩,⟨Z2090,Z6790,Z2090,Z2090⟩,⟨(R u124 Z2984 124),(R Z7513 u30 30),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z750,(R (R Z4837 u63 63) u127 127),Z750,Z750⟩,⟨Z1567,(R (R Z5795 u63 63) u127 127),Z1567,Z1567⟩,⟨(R u45 Z2309 45),Z6940,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3351,(R (R Z7736 u30 30) u92 92),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3436,(R Z7782 u30 30),(R u65 Z23 65)⟩,⟨(R Z825 u78 78),(R (R Z4893 u63 63) u127 127),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5978,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2329,(R Z6995 u92 92),Z2329,Z2329⟩⟩,⟨⟨Z180,Z3679,Z180,Z180⟩,⟨(R Z1039 u92 92),(R (R (R Z5126 u63 63) u78 78) u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1867,Z6336,Z1867,Z1867⟩,⟨(R u113 Z2549 113),(R Z7301 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z341,Z4012,Z341,Z341⟩,⟨Z1255,Z5354,Z1255,Z1255⟩,⟨Z2020,Z6648,Z2020,Z2020⟩,⟨Z2779,Z7403,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z551 107),Z4562,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1418,Z5672,Z1418,Z1418⟩,⟨(R u74 Z2201 74),(R Z6845 u92 92),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7557,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,Z7833,(R u1 Z42 1)⟩,⟨Z907,Z4921,Z907,Z907⟩,⟨(R u128 Z1661 128),Z6072,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2363 109),Z7027,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1102,(R Z5160 u78 78),Z1102,Z1102⟩,⟨Z1887,Z6422,Z1887,Z1887⟩,⟨(R u113 Z2602 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z380,(R Z4142 u78 78),Z380,Z380⟩,⟨Z1299,(R (R Z5411 u63 63) u127 127),Z1299,Z1299⟩,⟨Z2050,Z6726,Z2050,Z2050⟩,⟨(R u56 Z2843 56),Z7440,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u74 Z602 74),Z4656,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1494,Z5720,Z1494,Z1494⟩,⟨(R u107 Z2233 107),Z6872,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7601 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3557,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z953 23),(R (R Z5001 u63 63) u127 127),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1770,(R Z6234 u16 16),Z1770,Z1770⟩,⟨(R u128 Z2480 128),Z7090,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z262,Z3799,Z262,Z262⟩,⟨(R u88 Z1134 88),(R (R (R Z5192 u63 63) u78 78) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1962,Z6528,Z1962,Z1962⟩,⟨(R u124 Z2668 124),(R (R Z7354 u16 16) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u88 Z399 88),Z4224,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u74 Z1343 74),(R (R Z5493 u63 63) u127 127),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u56 Z2066 56),(R (R Z6770 u16 16) u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2963,Z7462,Z2963,Z2963⟩⟩,⟨⟨(R Z665 u78 78),(R Z4752 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1516,Z5766,Z1516,Z1516⟩,⟨(R u107 Z2270 107),(R Z6924 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3306 128),(R Z7702 u30 30),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨Z158,Z3619,Z158,Z158⟩,⟨Z998,(R Z5066 u78 78),Z998,Z998⟩,⟨(R u107 Z1828 107),(R Z6282 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2516 113),Z7146,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z296,Z3847,Z296,Z296⟩,⟨(R u23 Z1166 23),Z5272,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1984,(R Z6584 u30 30),Z1984,Z1984⟩,⟨(R u113 Z2725 113),(R Z7374 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R (R Z4366 u63 63) u127 127),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨Z1397,(R (R Z5631 u63 63) u127 127),Z1397,Z1397⟩,⟨(R Z2099 u120 120),Z6798,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 Z2988 124),(R Z7523 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z755,(R (R Z4848 u63 63) u127 127),Z755,Z755⟩,⟨Z1572,(R (R Z5810 u63 63) u127 127),Z1572,Z1572⟩,⟨(R u109 Z2313 109),Z6953,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3357,(R Z7742 u92 92),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,(R Z7787 u30 30),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,Z6000,Z1625,Z1625⟩,⟨(R u45 Z2333 45),(R Z7001 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z184,Z3684,Z184,Z184⟩,⟨Z1067,(R Z5131 u78 78),Z1067,Z1067⟩,⟨Z1874,(R Z6364 u92 92),Z1874,Z1874⟩,⟨(R u113 Z2553 113),(R Z7305 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4048 u63 63) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1276,Z5368,Z1276,Z1276⟩,⟨Z2029,Z6664,Z2029,Z2029⟩,⟨(R Z2783 u120 120),Z7412,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4572,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1425,(R (R Z5686 u63 63) u127 127),Z1425,Z1425⟩,⟨(R u43 Z2213 43),(R Z6851 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3113 45),(R Z7579 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,Z4939,Z922,Z922⟩,⟨(R u128 (R u88 Z1671 88) 128),Z6088,(R u128 (R u88 Z1671 88) 128),(R u128 (R u88 Z1671 88) 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7054 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1119 u24 24) u30 30),(R Z5166 u78 78),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u45 Z1892 45),Z6434,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2612 113),(R Z7326 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z384,(R Z4160 u78 78),Z384,Z384⟩,⟨Z1305,Z5435,Z1305,Z1305⟩,⟨Z2054,Z6734,Z2054,Z2054⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7445 u92 92),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4690 u63 63) u127 127),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1498,(R (R Z5737 u63 63) u127 127),Z1498,Z1498⟩,⟨(R u107 Z2237 107),Z6887,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z3188 128),Z7612,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z971,Z5013,Z971,Z971⟩,⟨Z1775,(R Z6252 u16 16),Z1775,Z1775⟩,⟨(R u49 Z2496 49),Z7102,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z268,Z3816,Z268,Z268⟩,⟨Z1138,Z5203,Z1138,Z1138⟩,⟨Z1967,(R Z6548 u92 92),Z1967,Z1967⟩,⟨(R Z2677 u120 120),(R (R Z7359 u16 16) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4248,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1353 74),(R (R Z5508 u63 63) u127 127),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2076,(R Z6776 u16 16),Z2076,Z2076⟩,⟨(R Z2970 u60 60),Z7468,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z4767 u63 63) u78 78) u127 127),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1547,Z5772,Z1547,Z1547⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6928 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3318,Z7716,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z162,Z3635,Z162,Z162⟩,⟨Z1005,(R Z5076 u78 78),Z1005,Z1005⟩,⟨Z1841,Z6298,Z1841,Z1841⟩,⟨(R u113 Z2521 113),Z7159,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z5284 u63 63) u127 127),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z1988,(R Z6592 u30 30),Z1988,Z1988⟩,⟨(R u56 Z2736 56),(R Z7380 u16 16),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R (R Z4468 u63 63) u127 127),(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨Z1401,(R (R Z5642 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6808 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2992,(R Z7528 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z773,Z4861,Z773,Z773⟩,⟨(R u23 Z1577 23),(R (R Z5827 u63 63) u127 127),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2317 109),(R Z6961 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,(R Z7754 u92 92),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40502 ok40502)
