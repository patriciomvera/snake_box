import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s25347 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 16912449571) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062944631225090188) (lf 6936777493816350752788) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53331750412305) (lf 1126035163149394098)) (node (node (lf 9597722763) (lf 98967321215016) (lf 9597722763) (lf 9597722763)) (node (lf 1396180759832100914) (lf 101166478721066) (lf 1396180759832100914) (lf 1396180759832100914)) (lf 16711885013) (lf 8389615723)) (node (node (lf 10182981059645083369476) (lf 139654889193596) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 139101174472885) (lf 134153036005436) (lf 139101174472885) (lf 139101174472885)) (lf 16443613413) (lf 3490073)) (node (node (lf 6641602578041397330052) (lf 9002839845076273135624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 57729259970569) (lf 68727060930605) (lf 3309933))) (node (node (node (lf 872488965) (lf 1135014320561684532) (lf 872488965) (lf 872488965)) (node (lf 1089970077883973778) (lf 97867541135396) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 15101206729) (lf 134706483601589)) (node (node (lf 95117487743109) (lf 131952938975276) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639541) (lf 129754720993336) (lf 8120639541) (lf 8120639541)) (lf 2056347) (lf 14020088513050675216444)) (node (node (lf 153937533927432) (lf 8265096202707324796972) (lf 153937533927432) (lf 153937533927432)) (lf 140200686117023) (lf 16040911015) (lf 3424567)) (node (node (lf 22542605918217) (lf 103363488743436) (lf 22542605918217) (lf 22542605918217)) (lf 8560262142083443753096) (lf 15906676909) (lf 3219847))) (node (node (node (lf 13221798021) (lf 116557896908816) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864357) (lf 7010591500505180471332) (lf 64325255864357) (lf 64325255864357)) (lf 134704738771093) (lf 2023543)) (node (node (lf 113810124955783) (lf 123158187999296) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819341467) (lf 1605700) (lf 12819341467) (lf 12819341467)) (lf 193520556769360) (lf 1720444884832141422)) (node (node (lf 10671546511) (lf 9372026958916594040896) (lf 10671546511) (lf 10671546511)) (lf 581699) (lf 128108608430249) (lf 3211591)) (node (node (lf 1044936279962468516) (lf 91268994875406) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 15906513037) (lf 9372026984762366017742) (lf 1080971122617221136))) (node (node (node (lf 4899086345) (lf 9371810759746200797200) (lf 4899086345) (lf 4899086345)) (node (lf 103916265447589) (lf 130853024677926) (lf 103916265447589) (lf 103916265447589)) (lf 1630359) (lf 13872496543863466164312)) (node (node (lf 9731956873) (lf 138552290541646) (lf 9731956873) (lf 9731956873)) (node (lf 1126004373065121946) (lf 9002857882564526833714) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 1925283) (lf 3547567)) (node (node (lf 352291) (lf 90169080578056) (lf 352291) (lf 352291)) (lf 1630279) (lf 7449976939) (lf 3424599)) (node (node (lf 33538124849165) (lf 90169885884436) (lf 33538124849165) (lf 33538124849165)) (lf 12322920480632667160590) (lf 132507192107241) (lf 13422362659)))) (node (node (node (node (lf 1335429) (lf 17046683683) (lf 1335429) (lf 1335429)) (node (lf 4228210727) (lf 101165002326036) (lf 4228210727) (lf 4228210727)) (lf 62127843385361) (lf 68727597867109)) (node (node (lf 10403045515) (lf 116559507521576) (lf 10403045515) (lf 10403045515)) (node (lf 4362543157) (lf 127554758180906) (lf 4362543157) (lf 4362543157)) (lf 1117015867454554312) (lf 2072827)) (node (node (lf 116558232961156) (lf 7600869293167915466782) (lf 116558232961156) (lf 116558232961156)) (node (lf 532543) (lf 130855037943876) (lf 532543) (lf 532543)) (lf 16443547813) (lf 3473695)) (node (node (lf 8412526040113556504708) (lf 114358336749576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 99135754527527676485877768) (lf 132507057873069) (lf 3457393))) (node (node (node (lf 2483200005) (lf 1117009268907638868) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579221) (lf 107763145932836) (lf 31339638579221) (lf 31339638579221)) (lf 15101206673) (lf 136905641205973)) (node (node (lf 774698310208405636) (lf 105565196386356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8120639529) (lf 107764756545596) (lf 8120639529) (lf 8120639529)) (lf 8389402717) (lf 139105067245757)) (node (node (lf 10671579283) (lf 9150449850652492824628) (lf 10671579283) (lf 10671579283)) (lf 1441187619047702584) (lf 66528037642313) (lf 3350935)) (node (node (lf 31338833158153) (lf 127552744914956) (lf 31338833158153) (lf 31338833158153)) (lf 1663115) (lf 7584211051) (lf 3441021))) (node (node (node (lf 9597689991) (lf 138548129792016) (lf 9597689991) (lf 9597689991)) (node (lf 64325524299797) (lf 103365099356196) (lf 64325524299797) (lf 64325524299797)) (lf 990910679573102740) (lf 991351)) (node (node (lf 927828394321764490) (lf 139650862661696) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16845873331) (lf 1704016) (lf 16845873331) (lf 16845873331)) (lf 106994141370981130044981282) (lf 14093884496544902529086)) (node (node (lf 12953313425) (lf 9298276015816687157320) (lf 12953313425) (lf 12953313425)) (lf 1613893) (lf 136904835899561) (lf 3539273)) (node (node (lf 1400875) (lf 107761669537806) (lf 1400875) (lf 1400875)) (lf 15906611341) (lf 1144046262788341966) (lf 11274616867))) (node (node (node (lf 92918464454791) (lf 94568603549726) (lf 92918464454791) (lf 92918464454791)) (node (lf 134702591025317) (lf 97867943788586) (lf 134702591025317) (lf 134702591025317)) (lf 6510288981) (lf 13872496543862660726840)) (node (node (lf 14026940557) (lf 136353669906516) (lf 14026940557) (lf 14026940557)) (node (lf 35738221977645) (lf 134152364916786) (lf 35738221977645) (lf 35738221977645)) (lf 8929278100447367282850) (lf 3244301)) (node (node (lf 1400995) (lf 93467615510536) (lf 1400995) (lf 1400995)) (lf 15503794375) (lf 16846266603) (lf 3408225)) (node (node (lf 103915460059301) (lf 9002749779680795328532) (lf 103915460059301) (lf 103915460059301)) (lf 113813078204559) (lf 1085498367919587536) (lf 13825761358)))) (node (node (node (node (lf 1335431) (lf 900827139132686376) (lf 1335431) (lf 1335431)) (node (lf 7449403407) (lf 114359142055956) (lf 7449403407) (lf 7449403407)) (lf 16174948559) (lf 68727329300533)) (node (node (lf 7453250302387237781643) (lf 138549740404776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362543145) (lf 104465550524466) (lf 4362543145) (lf 4362543145)) (lf 1007691) (lf 2056435)) (node (node (lf 10671546515) (lf 7379562412976084877352) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 130855843250256) (lf 8523358271) (lf 8523358271)) (lf 7047274535) (lf 3326245)) (node (node (lf 843815) (lf 134149546344456) (lf 843815) (lf 843815)) (lf 128107668906181) (lf 139104396091621) (lf 3252619))) (node (node (node (lf 10000343173) (lf 1144052856904466556) (lf 10000343173) (lf 10000343173)) (node (lf 64325524299827) (lf 130852890460196) (lf 64325524299827) (lf 64325524299827)) (lf 132505178546321) (lf 139104664461493)) (node (node (lf 5301739535) (lf 123157382692916) (lf 5301739535) (lf 5301739535)) (node (lf 136902151184553) (lf 130854501072956) (lf 136902151184553) (lf 136902151184553)) (lf 16980386013) (lf 139104127525053)) (node (node (lf 1269899) (lf 9298086853637220974644) (lf 1269899) (lf 1269899)) (lf 175926223028280) (lf 108807456308923179341512744) (lf 3473729)) (node (node (lf 92919941079177) (lf 1146892) (lf 92919941079177) (lf 92919941079177)) (lf 14027415693) (lf 8523735119) (lf 3408255))) (node (node (node (lf 10134610055) (lf 7379472327789397770256) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740181) (lf 134151425392676) (lf 101716973740181) (lf 101716973740181)) (lf 729159) (lf 17114800375)) (node (node (lf 9346855575561) (lf 131954818023496) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819259547) (lf 130857722298476) (lf 12819259547) (lf 12819259547)) (lf 1876163) (lf 140204243271870)) (node (node (lf 12886196368) (lf 9298276037806919712880) (lf 12886196368) (lf 12886196368)) (lf 14295834821) (lf 132506789159081) (lf 3490127)) (node (node (lf 1053936882281627786) (lf 130851414065166) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1062970472298791052) (lf 62129856946257) (lf 11544059948))) (node (node (node (lf 110510650499205) (lf 113260301500446) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702322458773) (lf 107763548586026) (lf 134702322458773) (lf 134702322458773)) (lf 6510288969) (lf 1121531563521933528)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (node (lf 1423172670715232300) (lf 107764488110136) (lf 1423172670715232300) (lf 1423172670715232300)) (lf 7315693637) (lf 3457297)) (node (node (lf 88255274414891845003001860) (lf 104462731952136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 8486430125394151096454) (lf 16040943819) (lf 3514795)) (node (node (lf 130304812884139) (lf 101165002326036) (lf 130304812884139) (lf 130304812884139)) (lf 1071971074416656526) (lf 132507124957392) (lf 14227767363)))) (node (node (node (node (lf 1597579) (lf 1080958479508570156) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 9002758795676143108132) (lf 12148170899) (lf 12148170899)) (lf 114912858284177) (lf 136905641320661)) (node (node (lf 9887652990688889487364) (lf 109962706092076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8120639529) (lf 103366441533496) (lf 8120639529) (lf 8120639529)) (lf 2056413) (lf 68727329366077)) (node (node (lf 153935386148872) (lf 9297969755648862617644) (lf 153935386148872) (lf 153935386148872)) (node (lf 8523341855) (lf 134156257230956) (lf 8523341855) (lf 8523341855)) (lf 15638257863) (lf 3195187)) (node (node (lf 1035920284480454790) (lf 90169349013516) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 7969930299079227113608) (lf 139104396091565) (lf 3449251))) (node (node (node (lf 11074117765) (lf 98965710602256) (lf 11074117765) (lf 11074117765)) (node (lf 33538930286629) (lf 6936777502612443775012) (lf 33538930286629) (lf 33538930286629)) (lf 12544308438262711230532) (lf 9298276040563618382004)) (node (node (lf 87420906365063) (lf 139650057355316) (lf 87420906365063) (lf 87420906365063)) (node (lf 136352328261800) (lf 1556542) (lf 136352328261800) (lf 136352328261800)) (lf 1843297) (lf 1139548160517701820)) (node (node (lf 157234323775502) (lf 9298276004821570879540) (lf 157234323775502) (lf 157234323775502)) (lf 12953575609) (lf 132506789404873) (lf 3195205)) (node (node (lf 128105521160357) (lf 129751768203276) (lf 128105521160357) (lf 128105521160357)) (lf 14832771269) (lf 132507192058063) (lf 3539327))) (node (node (node (lf 13356032135) (lf 9150395787665754980368) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460787) (lf 104464745218086) (lf 134702859460787) (lf 134702859460787)) (lf 1777863) (lf 1144050661371822310)) (node (node (lf 1225023080250851340) (lf 116562057658446) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12013887643) (lf 1998964) (lf 12013887643) (lf 12013887643)) (lf 1892547) (lf 3285391)) (node (node (lf 123158188507280) (lf 8781289765007005958152) (lf 123158188507280) (lf 123158188507280)) (lf 15369674949) (lf 8855486620552901755048) (lf 3424597)) (node (node (lf 59926403964965) (lf 8781505941087655018510) (lf 59926403964965) (lf 59926403964965)) (lf 12322920481182758551622) (lf 1657386792662171752) (lf 12080144436))) (node (node (node (lf 900812293645844612) (lf 136350046027806) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424645268) (lf 130853293113386) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 729161) (lf 1121531562716496056)) (node (node (lf 801725406134829203) (lf 138554572243056) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12685058221) (lf 134152767569976) (lf 12685058221) (lf 12685058221)) (lf 15906709733) (lf 3375385)) (node (node (lf 99517145063557) (lf 129751499767816) (lf 99517145063557) (lf 99517145063557)) (lf 44535120453641) (lf 9224444023324234301610) (lf 3211625)) (node (node (lf 130303739076749) (lf 129752305074196) (lf 130303739076749) (lf 130303739076749)) (lf 53331750412361) (lf 16846332147) (lf 16107462768))))) (node (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674252) (lf 97866467393556) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 62127843434513) (lf 2007157)) (node (node (lf 10403029131) (lf 105564391079976) (lf 10403029131) (lf 10403029131)) (node (lf 1396180759429398566) (lf 103365502009386) (lf 1396180759429398566) (lf 1396180759429398566)) (lf 15101272265) (lf 17114833147)) (node (node (lf 117110136283283) (lf 8264898036627138740254) (lf 117110136283283) (lf 117110136283283)) (node (lf 139101174472877) (lf 130854635290686) (lf 139101174472877) (lf 139101174472877)) (lf 15906676933) (lf 3522841)) (node (node (lf 8412526040113757855906) (lf 101164197019656) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 57729796874249) (lf 13429788191944845590572) (lf 3375473))) (node (node (node (lf 1409359877) (lf 1144021520621748288) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 101166076067876) (lf 1482805) (lf 1482805)) (lf 16174948553) (lf 139104933028069)) (node (node (lf 9731940485) (lf 136350985551916) (lf 9731940485) (lf 9731940485)) (node (lf 4362543145) (lf 134152767569976) (lf 4362543145) (lf 4362543145)) (lf 137453719077018) (lf 14020088513050138345532)) (node (node (lf 1269787) (lf 9150666019036560490540) (lf 1269787) (lf 1269787)) (lf 17114325151) (lf 16577781927) (lf 3506487)) (node (node (lf 57727112241189) (lf 104463000387596) (lf 57727112241189) (lf 57727112241189)) (lf 1663051) (lf 16980484269) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 123154966773776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64325255864341) (lf 9002839860469435924516) (lf 64325255864341) (lf 64325255864341)) (lf 134705007206549) (lf 8121147507)) (node (node (lf 711647915559436422) (lf 131954281152576) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16845889725) (lf 127557308317776) (lf 16845889725) (lf 16845889725)) (lf 15101272273) (lf 1720444884832141374)) (node (node (lf 12819095703) (lf 9298276011418640646208) (lf 12819095703) (lf 12819095703)) (lf 1614019) (lf 136905372803301) (lf 3375433)) (node (node (lf 1044928033423917192) (lf 93468018163726) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 15906611397) (lf 1144046262788374758) (lf 1135014318145765392))) (node (node (node (lf 40134926016521) (lf 9150539902853831098384) (lf 40134926016521) (lf 40134926016521)) (node (lf 103916265447573) (lf 134151559610406) (lf 103916265447573) (lf 103916265447573)) (lf 2023575) (lf 13872496543863466164280)) (node (node (lf 114908697059465) (lf 139651802185806) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126003272882405530) (lf 103366038880306) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 1990851) (lf 3211529)) (node (node (lf 417827) (lf 91268592222216) (lf 417827) (lf 417827)) (lf 5302198343) (lf 7315742763) (lf 3490135)) (node (node (lf 59927477723173) (lf 6567779561946705330196) (lf 59927477723173) (lf 59927477723173)) (lf 131405666967755) (lf 132507192107217) (lf 13423108168)))) (node (node (node (node (lf 1597573) (lf 17046986878) (lf 1597573) (lf 1597573)) (node (lf 2886000655) (lf 7010609506107596963860) (lf 2886000655) (lf 2886000655)) (lf 62128917192721) (lf 68727597867093)) (node (node (lf 11476787339) (lf 123156577386536) (lf 11476787339) (lf 11476787339)) (node (lf 3825639465) (lf 129753781469226) (lf 3825639465) (lf 3825639465)) (lf 761931) (lf 17114816755)) (node (node (lf 116560313360530) (lf 8855247890182446678046) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362592287) (lf 127557308317776) (lf 4362592287) (lf 4362592287)) (lf 15369543845) (lf 3490079)) (node (node (lf 1368103) (lf 127552476479496) (lf 1368103) (lf 1368103)) (lf 99135754527527676485861384) (lf 16980484331) (lf 3482023))) (node (node (node (lf 4630683653) (lf 1135023667417153620) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864371) (lf 114360215797796) (lf 64325255864371) (lf 64325255864371)) (lf 16174948497) (lf 136905641205941)) (node (node (lf 1171471) (lf 109963242962996) (lf 1171471) (lf 1171471)) (node (lf 106115288703145) (lf 114361826410556) (lf 106115288703145) (lf 106115288703145)) (lf 8389369941) (lf 139105067180221)) (node (node (lf 10671579275) (lf 9298023803242437673012) (lf 10671579275) (lf 10671579275)) (lf 1441187619047702584) (lf 66528037642281) (lf 3375425)) (node (node (lf 57728185999397) (lf 129751768203276) (lf 57728185999397) (lf 57728185999397)) (lf 13893197963) (lf 69826572574799) (lf 3506557))) (node (node (node (lf 10134560903) (lf 139647641436176) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 114360215797796) (lf 64324987297813) (lf 64324987297813)) (lf 1098999269854716052) (lf 8523800679)) (node (node (lf 927828394321764486) (lf 113263120072776) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12684976283) (lf 129757942218856) (lf 12684976283) (lf 12684976283)) (lf 1892581) (lf 140204511772910)) (node (node (lf 15100797073) (lf 9150593983432754987092) (lf 15100797073) (lf 15100797073)) (lf 11953940559313576148996) (lf 128108474212521) (lf 3359055)) (node (node (lf 10994736873683535806474) (lf 114358739402766) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1062970472298791108) (lf 1144045712696983758) (lf 11275624488))) (node (node (node (lf 110510650499207) (lf 98966650126366) (lf 110510650499207) (lf 110510650499207)) (node (lf 134702591025301) (lf 101166478721066) (lf 134702591025301) (lf 134702591025301)) (lf 5973385289) (lf 13872496542763149099064)) (node (node (lf 14026940553) (lf 138552693194836) (lf 14026940553) (lf 14026940553)) (node (lf 68723839311925) (lf 9002857885863061717048) (lf 68723839311925) (lf 68723839311925)) (lf 7852597349) (lf 3293453)) (node (node (lf 1466531) (lf 93467615510536) (lf 1466531) (lf 1466531)) (lf 13490512007) (lf 15906726091) (lf 3440993)) (node (node (lf 95119232770189) (lf 90169885884436) (lf 95119232770189) (lf 95119232770189)) (lf 131405532717199) (lf 132507124990184) (lf 13826023502)))) (node (node (node (node (lf 1597575) (lf 900814494413422636) (lf 1597575) (lf 1597575)) (node (lf 1360147564766478350) (lf 134150351650836) (lf 1360147564766478350) (lf 1360147564766478350)) (lf 14027448465) (lf 68727329169461)) (node (node (lf 1155085) (lf 139649252048936) (lf 1155085) (lf 1155085)) (node (lf 532537) (lf 129754318340146) (lf 532537) (lf 532537)) (lf 614427) (lf 2056427)) (node (node (lf 10671546503) (lf 9150449844055423057960) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 134154378182736) (lf 69823350956063) (lf 69823350956063)) (lf 6912794663) (lf 3162411)) (node (node (lf 127004935774343) (lf 78074720927756) (lf 127004935774343) (lf 127004935774343)) (lf 128106595131529) (lf 16175177957) (lf 3375481))) (node (node (node (lf 11074084997) (lf 86871082516496) (lf 11074084997) (lf 11074084997)) (node (lf 29140480991253) (lf 134151425392676) (lf 29140480991253) (lf 29140480991253)) (lf 132506252353681) (lf 139104664330421)) (node (node (lf 5301854223) (lf 131953475846196) (lf 5301854223) (lf 5301854223)) (node (lf 105565532881064) (lf 134153036005436) (lf 105565532881064) (lf 105565532881064)) (lf 1810645) (lf 1139548161054703836)) (node (node (lf 1302559) (lf 8855392017465150701620) (lf 1302559) (lf 1302559)) (lf 175926223011896) (lf 108807751488355205487591464) (lf 3506497)) (node (node (lf 128104447402149) (lf 97865930522636) (lf 128104447402149) (lf 128104447402149)) (lf 15906463941) (lf 140203907735787) (lf 3441023))) (node (node (node (lf 11208351879) (lf 9150359758868735950864) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025331) (lf 93469628776486) (lf 134702591025331) (lf 134702591025331)) (lf 974937) (lf 16712130791)) (node (node (lf 44531361898509) (lf 136352864600136) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845889715) (lf 134156257230956) (lf 16845889715) (lf 16845889715)) (lf 1876131) (lf 1148555360443678910)) (node (node (lf 15033680016) (lf 76974940848136) (lf 15033680016) (lf 15033680016)) (lf 15369576645) (lf 136904835670185) (lf 3539279)) (node (node (lf 1417261) (lf 134149948997646) (lf 1417261) (lf 1417261)) (lf 1062970471896088716) (lf 62129856913489) (lf 13087637548))) (node (node (node (lf 110512261177481) (lf 116558836432926) (lf 110512261177481) (lf 110512261177481)) (node (lf 6936804533563976614036) (lf 114360618450986) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8120967257) (lf 1121531563521933496)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (node (lf 12953559221) (lf 9002947957855609290808) (lf 12953559221) (lf 12953559221)) (lf 7852564549) (lf 3522833)) (node (node (lf 99517413531813) (lf 107761266884616) (lf 99517413531813) (lf 99517413531813)) (lf 1646665) (lf 16040943787) (lf 3539297)) (node (node (lf 130303739125901) (lf 103364025614356) (lf 130303739125901) (lf 130303739125901)) (lf 1071971074416623758) (lf 132506990739664) (lf 14228676692)))) (node (node (node (node (lf 1335443) (lf 1144008874291871788) (lf 1335443) (lf 1335443)) (node (lf 16308936883) (lf 91270471270436) (lf 16308936883) (lf 16308936883)) (lf 132506252353743) (lf 136905641320629)) (node (node (lf 1206988890263601156) (lf 113261241024556) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 991289) (lf 104465953177656) (lf 991289) (lf 991289)) (lf 1810587) (lf 68726792364093)) (node (node (lf 153937533632520) (lf 9150485875051465343020) (lf 153937533632520) (lf 153937533632520)) (node (lf 8523341855) (lf 134156391448686) (lf 8523341855) (lf 8523341855)) (lf 15638257831) (lf 3277107)) (node (node (lf 126455045701766) (lf 91268860657676) (lf 126455045701766) (lf 126455045701766)) (lf 8560226109437932765320) (lf 16175177901) (lf 3506553))) (node (node (node (lf 13221601413) (lf 105562780467216) (lf 13221601413) (lf 13221601413)) (node (lf 33538930286613) (lf 9002812838871671652388) (lf 33538930286613) (lf 33538930286613)) (lf 12544308438262711230484) (lf 9150688575524852891828)) (node (node (lf 113809185431687) (lf 109964048269376) (lf 113809185431687) (lf 113809185431687)) (node (lf 1116998273120764072) (lf 114362363281476) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1585320401323098192) (lf 9335178535360133824700)) (node (node (lf 1288063580369010702) (lf 9371846814931498893376) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 12953559225) (lf 132506789404841) (lf 3227973)) (node (node (lf 128104447385737) (lf 134149814779916) (lf 128104447385737) (lf 128104447385737)) (lf 15906513093) (lf 140203907735759) (lf 13087408144))) (node (node (node (lf 7305658333200028598407) (lf 9297969740255699828752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 114360350015526) (lf 99517816152213) (lf 99517816152213)) (lf 2023641) (lf 2039929)) (node (node (lf 1225023080250851336) (lf 123159127523406) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 855787295240175770) (lf 6936804531906789441586) (lf 855787295240175770) (lf 855787295240175770)) (lf 1892515) (lf 3293443)) (node (node (lf 15033958544) (lf 81372987424776) (lf 15033958544) (lf 15033958544)) (lf 14295801989) (lf 9150634525732254580904) (lf 3490133)) (node (node (lf 33538124898317) (lf 104463134605326) (lf 33538124898317) (lf 33538124898317)) (lf 12322785372643846045710) (lf 1657386792662171728) (lf 13087703092))) (node (node (node (lf 900812294115631238) (lf 138549069316126) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3825623079) (lf 134151828045866) (lf 3825623079) (lf 3825623079)) (lf 991321) (lf 1121530463204868280)) (node (node (lf 1220629) (lf 139654083887216) (lf 1220629) (lf 1220629)) (node (lf 16980091061) (lf 104466221613116) (lf 16980091061) (lf 16980091061)) (lf 16443580645) (lf 3408153)) (node (node (lf 125906229469349) (lf 130851011411976) (lf 125906229469349) (lf 125906229469349)) (lf 57729259986953) (lf 1941613) (lf 3309929)) (node (node (lf 130304812884109) (lf 134150351650836) (lf 130304812884109) (lf 130304812884109)) (lf 62127843434569) (lf 16443662515) (lf 16107724912))))) (node (node (node (node (node (lf 1138821) (lf 16912449603) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 6936804515414115024916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 62128917192777) (lf 68727597867123)) (node (node (lf 11476770955) (lf 109962437656616) (lf 11476770955) (lf 11476770955)) (node (lf 1396180759832100902) (lf 107763548586026) (lf 1396180759832100902) (lf 1396180759832100902)) (lf 16711950553) (lf 16980599027)) (node (node (lf 117110136283269) (lf 9371702681051725103134) (lf 117110136283269) (lf 117110136283269)) (node (lf 1135012671898681516) (lf 134153170223166) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15906676901) (lf 3359007)) (node (node (lf 8412490009117514285188) (lf 103363220307976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 99135754527527676485877828) (lf 139104396091627) (lf 3408241))) (node (node (node (lf 4630585349) (lf 954873085252239432) (lf 4630585349) (lf 4630585349)) (node (lf 33538930286643) (lf 103365099356196) (lf 33538930286643) (lf 33538930286643)) (lf 14027399313) (lf 139104933028053)) (node (node (lf 11611021453) (lf 138550008840236) (lf 11611021453) (lf 11611021453)) (node (lf 66524816023593) (lf 1507384) (lf 66524816023593) (lf 66524816023593)) (lf 1810525) (lf 14020088509751603462204)) (node (node (lf 2080595987) (lf 9372026947921477763116) (lf 2080595987) (lf 2080595987)) (lf 139650863194270) (lf 15503777959) (lf 3522871)) (node (node (lf 57728185999399) (lf 107761535320076) (lf 57728185999399) (lf 57728185999399)) (lf 1695947) (lf 9298240007368016167084) (lf 3391869))) (node (node (node (lf 1006706695) (lf 131951059927056) (lf 1006706695) (lf 1006706695)) (node (lf 33538661720085) (lf 101166076067876) (lf 33538661720085) (lf 33538661720085)) (lf 134704470204565) (lf 8523817079)) (node (node (lf 7600770206283894702214) (lf 136352327729216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685041835) (lf 129756331606096) (lf 12685041835) (lf 12685041835)) (lf 123709823844560) (lf 1720444884832075838)) (node (node (lf 12819095695) (lf 9372062987713613070400) (lf 12819095695) (lf 12819095695)) (lf 1630403) (lf 132506789388489) (lf 3424585)) (node (node (lf 1044936279962468488) (lf 101164599672846) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14832672909) (lf 1080995317913796814) (lf 10940039198))) (node (node (node (lf 4899282953) (lf 9298275985030361579536) (lf 4899282953) (lf 4899282953)) (node (lf 134702859493557) (lf 1359910) (lf 134702859493557) (lf 134702859493557)) (lf 135254427353238) (lf 13872496543863466033208)) (node (node (lf 14026940559) (lf 123159530176596) (lf 14026940559) (lf 14026940559)) (node (lf 1126004372394033306) (lf 114361155321906) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1990819) (lf 3293449)) (node (node (lf 1351843) (lf 6789149491433807593480) (lf 1351843) (lf 1351843)) (lf 98531217785703672605851654) (lf 109412288176133265261412394) (lf 3318163)) (node (node (lf 59926403915789) (lf 6789140490831622602772) (lf 59926403915789) (lf 59926403915789)) (lf 131405666967751) (lf 132507192074449) (lf 13422362691)))) (node (node (node (node (lf 1138823) (lf 17047249022) (lf 1138823) (lf 1138823)) (node (lf 7449436199) (lf 9002857866071852417044) (lf 7449436199) (lf 7449436199)) (lf 14027448521) (lf 68727597867061)) (node (node (lf 13624270987) (lf 131952670539816) (lf 13624270987) (lf 13624270987)) (node (lf 466997) (lf 101167015591986) (lf 466997) (lf 466997)) (lf 1007709) (lf 17114816747)) (node (node (lf 954862087049461892) (lf 9150395795362336374814) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523358271) (lf 8781713142954398154832) (lf 8523358271) (lf 8523358271)) (lf 9003074085041038983332) (lf 3522847)) (node (node (lf 335911) (lf 129751499767816) (lf 335911) (lf 335911)) (lf 128106595147973) (lf 139104127639725) (lf 3506545))) (node (node (node (lf 4630814725) (lf 1144030866671910996) (lf 4630814725) (lf 4630814725)) (node (lf 33538661834789) (lf 127554355527716) (lf 33538661834789) (lf 33538661834789)) (lf 132506252353737) (lf 136905641074869)) (node (node (lf 2080514063) (lf 113261777895476) (lf 2080514063) (lf 2080514063)) (node (lf 136902151184565) (lf 127555966140476) (lf 136902151184565) (lf 136902151184565)) (lf 15101305045) (lf 139104664527037)) (node (node (lf 1302683) (lf 9150485879449511854132) (lf 1302683) (lf 1302683)) (lf 1441187619047702584) (lf 62129453998121) (lf 3408193)) (node (node (lf 57727112224777) (lf 130851279847436) (lf 57727112224777) (lf 57727112224777)) (lf 14027415749) (lf 8523751535) (lf 3359103))) (node (node (node (lf 11208302727) (lf 6641539514444890226704) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447603) (lf 129753378816036) (lf 103916265447603) (lf 103916265447603)) (lf 1098997070629994644) (lf 1040503)) (node (node (lf 927828394254614662) (lf 116561655005256) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16845873323) (lf 130857453863016) (lf 16845873323) (lf 16845873323)) (lf 1925349) (lf 140204511772862)) (node (node (lf 15101075615) (lf 9150666041026793046100) (lf 15101075615) (lf 15101075615)) (lf 97926681115941660810297348) (lf 136905372803273) (lf 3440975)) (node (node (lf 11611234443) (lf 127552879132686) (lf 11611234443) (lf 11611234443)) (lf 990906280788394124) (lf 1974385) (lf 11274838056))) (node (node (node (lf 110512261111943) (lf 105563719991326) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915996881045) (lf 103365502009386) (lf 103915996881045) (lf 103915996881045)) (lf 8120901717) (lf 136905641238713)) (node (node (lf 936828446616682632) (lf 139652204838996) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 68723839311917) (lf 103366441533496) (lf 68723839311917) (lf 68723839311917)) (lf 7047258181) (lf 3375377)) (node (node (lf 29140078370853) (lf 101164197019656) (lf 29140078370853) (lf 29140078370853)) (lf 15503843527) (lf 15906726059) (lf 3473761)) (node (node (lf 130303739125925) (lf 93468420816916) (lf 130303739125925) (lf 130303739125925)) (lf 1071971074416656582) (lf 1085498367919587536) (lf 14227767331)))) (node (node (node (node (lf 1204363) (lf 900827139401121836) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 91270471270436) (lf 1466419) (lf 1466419)) (lf 123709085573321) (lf 112434676543674628493180980)) (node (node (lf 9887652990688889487364) (lf 98967589650476) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8120705081) (lf 134152364916786) (lf 8120705081) (lf 8120705081)) (lf 1007643) (lf 2072701)) (node (node (lf 86871553228934) (lf 7379508371979579588652) (lf 86871553228934) (lf 86871553228934)) (node (lf 516127) (lf 129757942218856) (lf 516127) (lf 516127)) (lf 16040927463) (lf 3457327)) (node (node (lf 92370185240710) (lf 81373255860236) (lf 92370185240710) (lf 92370185240710)) (lf 128107132035209) (lf 132507057823917) (lf 3408249))) (node (node (node (lf 13221568645) (lf 92368640737296) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 1343524) (lf 64324987412517) (lf 64324987412517)) (lf 1744981) (lf 9298276040563618513108)) (node (node (lf 87420906365067) (lf 136351522422836) (lf 87420906365067) (lf 87420906365067)) (node (lf 136352328261812) (lf 1540156) (lf 136352328261812) (lf 136352328261812)) (lf 16980353237) (lf 1139548161054703804)) (node (node (lf 157232243359758) (lf 9150666023434607001652) (lf 157232243359758) (lf 157232243359758)) (lf 106115691421881) (lf 108807751488355205353373736) (lf 3522881)) (node (node (lf 128104447402121) (lf 9002839847275296391180) (lf 128104447402121) (lf 128104447402121)) (lf 13624713357) (lf 132507192090831) (lf 3473791))) (node (node (node (lf 13355835527) (lf 9371720687753653223440) (lf 13355835527) (lf 13355835527)) (node (lf 103915996995749) (lf 101166210285606) (lf 103915996995749) (lf 103915996995749)) (lf 974919) (lf 17114783987)) (node (node (lf 44531361898505) (lf 138551887888456) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819194011) (lf 1933420) (lf 12819194011) (lf 12819194011)) (lf 1925351) (lf 3162371)) (node (node (lf 15033958558) (lf 76974940848136) (lf 15033958558) (lf 15033958558)) (lf 13490495621) (lf 9150666052579048063176) (lf 3375445)) (node (node (lf 33538124898341) (lf 1163278) (lf 33538124898341) (lf 33538124898341)) (lf 1062970472298741900) (lf 62129722695761) (lf 12080021539))) (node (node (node (lf 756683911430455428) (lf 123155906297886) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 9002857885867424759972) (lf 127554758180906) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 794713) (lf 1121531563521802424)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 127555697705016) (lf 12953559213) (lf 12953559213)) (lf 7852564517) (lf 3178773)) (node (node (lf 95119098552453) (lf 114358336749576) (lf 95119098552453) (lf 95119098552453)) (lf 57729259987013) (lf 16846250155) (lf 3260771)) (node (node (lf 103915460010125) (lf 104463537258516) (lf 103915460010125) (lf 103915460010125)) (lf 1071970524325265550) (lf 7852679219) (lf 15033720928)))) (node (node (node (node (lf 1597587) (lf 954870335466537012) (lf 1597587) (lf 1597587)) (node (lf 133602810945683) (lf 93469494558756) (lf 133602810945683) (lf 133602810945683)) (lf 123709085573265) (lf 139104664576213)) (node (node (lf 95117487743115) (lf 116559775957036) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362543157) (lf 114361557975096) (lf 4362543157) (lf 4362543157)) (lf 2056395) (lf 14020088513050675347548)) (node (node (lf 153937533927444) (lf 9371846803936382615596) (lf 153937533927444) (lf 153937533927444)) (lf 12953575583) (lf 16577847527) (lf 3326259)) (node (node (lf 1384489) (lf 93467883945996) (lf 1384489) (lf 1384489)) (lf 8560262138234951729288) (lf 16980484325) (lf 3539321))) (node (node (node (lf 11074183301) (lf 109960827043856) (lf 11074183301) (lf 11074183301)) (node (lf 64325524332597) (lf 97867541135396) (lf 64325524332597) (lf 64325524332597)) (lf 12544308436063486509076) (lf 9298262528114529304756)) (node (node (lf 113810124972175) (lf 113262583201856) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819341491) (lf 127556503011396) (lf 12819341491) (lf 12819341491)) (lf 1585320401323098192) (lf 1139544861982818492)) (node (node (lf 10671579279) (lf 9150539929242110165056) (lf 10671579279) (lf 10671579279)) (lf 106115624304824) (lf 136904835915977) (lf 3293509)) (node (node (lf 128105521160329) (lf 81373390077966) (lf 128105521160329) (lf 128105521160329)) (lf 14027366541) (lf 140203773485263) (lf 878294295977984016))) (node (node (node (lf 1122313) (lf 7379562399781945344016) (lf 1122313) (lf 1122313)) (node (lf 134702322573477) (lf 127554489745446) (lf 134702322573477) (lf 134702322573477)) (lf 1777815) (lf 66528440295481)) (node (node (lf 79724190736521) (lf 131955220676686) (lf 79724190736521) (lf 79724190736521)) (node (lf 1126004373065187498) (lf 9002839868166017318962) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1990891) (lf 3318163)) (node (node (lf 303139) (lf 7674512142180183867400) (lf 303139) (lf 303139)) (lf 15369543813) (lf 9150666052579047833768) (lf 3539285)) (node (node (lf 59927477723179) (lf 8781587005880947834894) (lf 59927477723179) (lf 59927477723179)) (lf 12322920481182758551566) (lf 1657386792662138960) (lf 12886237248))) (node (node (node (lf 900812294115631236) (lf 139648580960286) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4228276263) (lf 1392682) (lf 4228276263) (lf 4228276263)) (lf 15101272277) (lf 2056315)) (node (node (lf 5704425477) (lf 138555109113976) (lf 5704425477) (lf 5704425477)) (node (lf 16980091053) (lf 114361826410556) (lf 16980091053) (lf 16980091053)) (lf 15638241477) (lf 3424537)) (node (node (lf 99517413499013) (lf 134149546344456) (lf 99517413499013) (lf 99517413499013)) (lf 57729796874309) (lf 68727060930667) (lf 3342697)) (node (node (lf 846771849111306380) (lf 1212436) (lf 846771849111306380) (lf 846771849111306380)) (lf 44535523123217) (lf 16577880243) (lf 16644333688))))) (node (node (node (node (node (lf 1204357) (lf 16913031292) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 9002839851673342902292) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 53331750363153) (lf 68727329415221)) (node (node (lf 13624254603) (lf 113260972589096) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 114360618450986) (lf 1515577) (lf 1515577)) (lf 16711885001) (lf 16980599019)) (node (node (lf 98966046916740) (lf 7379508364282998194206) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564735) (lf 129755526299716) (lf 1564735) (lf 1564735)) (lf 16443547845) (lf 3440927)) (node (node (lf 8412526037914533249156) (lf 107761266884616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 99135164195684672269221896) (lf 16175177963) (lf 3441009))) (node (node (node (lf 4630618117) (lf 1135017070347386952) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579237) (lf 104464611000356) (lf 31339638579237) (lf 31339638579237)) (lf 16175079633) (lf 139104933028021)) (node (node (lf 11610988677) (lf 139649520484396) (lf 11610988677) (lf 11610988677)) (node (lf 8120705081) (lf 104466221613116) (lf 8120705081) (lf 8120705081)) (lf 6510321749) (lf 139105067245805)) (node (node (lf 2080595979) (lf 7822284277342989189172) (lf 2080595979) (lf 2080595979)) (lf 1581121) (lf 1908841) (lf 3244349)) (node (node (lf 57727112241161) (lf 114358605185036) (lf 57727112241161) (lf 57727112241161)) (lf 1925323) (lf 1957999) (lf 3416479))) (node (node (node (lf 2617319431) (lf 136349106503696) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299813) (lf 9002857874867945439268) (lf 64325524299813) (lf 64325524299813)) (lf 1098999269854716100) (lf 8121147495)) (node (node (lf 927820697673220230) (lf 138551351017536) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12685041819) (lf 130855843250256) (lf 12685041819) (lf 12685041819)) (lf 843877) (lf 1720444884563640382)) (node (node (lf 855771350710796430) (lf 9372081002112122585152) (lf 855771350710796430) (lf 855771350710796430)) (lf 1663171) (lf 132506789388457) (lf 3457353)) (node (node (lf 1044936279962452104) (lf 103363622961166) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 15906414733) (lf 1144046262788374734) (lf 13087522846))) (node (node (node (lf 79791760605864921497911300) (lf 92369580261406) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716973625493) (lf 101166210285606) (lf 101716973625493) (lf 101716973625493)) (lf 1777753) (lf 113643491687329514818043960)) (node (node (lf 9731940489) (lf 131955623329876) (lf 9731940489) (lf 9731940489)) (node (lf 1548349) (lf 130853829984306) (lf 1548349) (lf 1548349)) (lf 1597603) (lf 3178765)) (node (node (lf 1368227) (lf 91268592222216) (lf 1368227) (lf 1368227)) (lf 13893181639) (lf 16040960235) (lf 3375457)) (node (node (lf 59927477723149) (lf 6936714443421567451156) (lf 59927477723149) (lf 59927477723149)) (lf 131405666967695) (lf 132507057856721) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 810740302842593320) (lf 1204359) (lf 1204359)) (node (lf 7449436175) (lf 103364025614356) (lf 7449436175) (lf 7449436175)) (lf 15101206735) (lf 66528305913909)) (node (node (lf 13624500363) (lf 136350717116456) (lf 13624500363) (lf 13624500363)) (node (lf 8120639541) (lf 103366038880306) (lf 8120639541) (lf 8120639541)) (lf 761883) (lf 2089211)) (node (node (lf 116560313360516) (lf 9297969747952281223198) (lf 116560313360516) (lf 116560313360516)) (node (lf 4362592287) (lf 129756331606096) (lf 4362592287) (lf 4362592287)) (lf 7449944167) (lf 3178789)) (node (node (lf 319495) (lf 130851011411976) (lf 319495) (lf 319495)) (lf 114912455598217) (lf 15906726061) (lf 3309941))) (node (node (node (lf 9463472261) (lf 1135043458626453624) (lf 9463472261) (lf 9463472261)) (node (lf 33538661834773) (lf 129753378816036) (lf 33538661834773) (lf 33538661834773)) (lf 123709085524113) (lf 139104664461525)) (node (node (lf 43432789811215) (lf 116560312827956) (lf 43432789811215) (lf 43432789811215)) (node (lf 136901614280873) (lf 129754989428796) (lf 136901614280873) (lf 136901614280873)) (lf 1843421) (lf 139104664395965)) (node (node (lf 1269907) (lf 9298059832039456702516) (lf 1269907) (lf 1269907)) (lf 175926223028284) (lf 66527500509225) (lf 3440961)) (node (node (lf 101716168335525) (lf 134149814779916) (lf 101716168335525) (lf 101716168335525)) (lf 15906513099) (lf 7584211023) (lf 3383707))) (node (node (node (lf 13355786375) (lf 7084306408210998558736) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740197) (lf 130852890460196) (lf 101716973740197) (lf 101716973740197)) (lf 1098999269653250196) (lf 16712130803)) (node (node (lf 1187857) (lf 123158724870216) (lf 1187857) (lf 1187857)) (node (lf 12819259563) (lf 1900648) (lf 12819259563) (lf 12819259563)) (lf 1990885) (lf 140204511707326)) (node (node (lf 15101075601) (lf 9298239993616737894484) (lf 15101075601) (lf 15101075601)) (lf 11953940565910645915652) (lf 136905372803241) (lf 3457359)) (node (node (lf 15772000427) (lf 129751902421006) (lf 15772000427) (lf 15772000427)) (lf 1062963874826322060) (lf 62129856946281) (lf 13087604776))) (node (node (node (lf 92918464454789) (lf 109961766567966) (lf 92918464454789) (lf 92918464454789)) (node (lf 134702859460773) (lf 104465013653546) (lf 134702859460773) (lf 134702859460773)) (lf 729173) (lf 136904835801273)) (node (node (lf 3422724115) (lf 131956428636256) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810925) (lf 104465953177656) (lf 68723570810925) (lf 68723570810925)) (lf 7047258149) (lf 3440913)) (node (node (lf 88255274378863047984037892) (lf 103363220307976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13893165191) (lf 16846282987) (lf 3490145)) (node (node (lf 103915460059277) (lf 97866467393556) (lf 103915460059277) (lf 103915460059277)) (lf 936862535504150670) (lf 132507124990160) (lf 14228414548)))) (node (node (node (node (lf 1335435) (lf 927836092177694764) (lf 1335435) (lf 1335435)) (node (lf 11289920812058490978322) (lf 6789149506826970382372) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 132505178595529) (lf 139104933028083)) (node (node (lf 1206973497100812292) (lf 105564659515436) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 466985) (lf 1458226) (lf 466985) (lf 466985)) (lf 1810635) (lf 68727732084797)) (node (node (lf 3825377289) (lf 9150395803058917769260) (lf 3825377289) (lf 3825377289)) (node (lf 1040447) (lf 134155988795496) (lf 1040447) (lf 1040447)) (lf 16577798375) (lf 3162419)) (node (node (lf 126455112851618) (lf 90169349013516) (lf 126455112851618) (lf 126455112851618)) (lf 8560262142083443769540) (lf 16980517101) (lf 3424633))) (node (node (node (lf 10000375941) (lf 94567664025616) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412501) (lf 6789203550022498926628) (lf 64324987412501) (lf 64324987412501)) (lf 64327135043605) (lf 9298276040563618513076)) (node (node (lf 113809185431691) (lf 138550545711156) (lf 113809185431691) (lf 113809185431691)) (node (lf 136351858458792) (lf 134153170223166) (lf 136351858458792) (lf 136351858458792)) (lf 2072797) (lf 1139548161054572732)) (node (node (lf 157234323775514) (lf 9298239976024551850036) (lf 157234323775514) (lf 157234323775514)) (lf 12953575613) (lf 136905372803303) (lf 3547567)) (node (node (lf 101716168319113) (lf 101164465455116) (lf 101716168319113) (lf 101716168319113)) (lf 15906463885) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 11208417415) (lf 7084360451406527102992) (lf 11208417415) (lf 11208417415)) (node (lf 103915996995733) (lf 103365233573926) (lf 103915996995733) (lf 103915996995733)) (lf 188024407916614) (lf 17114783975)) (node (node (lf 44531361882121) (lf 139651399532616) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845889707) (lf 1949806) (lf 16845889707) (lf 16845889707)) (lf 1990887) (lf 3195139)) (node (node (lf 123158188507280) (lf 78074452492296) (lf 123158188507280) (lf 123158188507280)) (lf 125908377215173) (lf 9150666052579048063144) (lf 3391829)) (node (node (lf 24741897609229) (lf 7010591488410552565774) (lf 24741897609229) (lf 24741897609229)) (lf 1695823) (lf 13577312605488510992464) (lf 12080930868))) (node (node (node (lf 900799099506311300) (lf 131951999451166) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9002857885867424759956) (lf 129753781469226) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8120901705) (lf 9187586568371679461560)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (node (lf 16980123837) (lf 129754720993336) (lf 16980123837) (lf 16980123837)) (lf 6778560549) (lf 3293461)) (node (node (lf 125905692598437) (lf 127552476479496) (lf 125905692598437) (lf 125905692598437)) (lf 40136939708425) (lf 15772246187) (lf 3309923)) (node (node (lf 130304812884133) (lf 114359142055956) (lf 130304812884133) (lf 130304812884133)) (lf 1712209) (lf 16577896691) (lf 15033983072)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116999922052169780) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308920467) (lf 93469494558756) (lf 16308920467) (lf 16308920467)) (lf 132505178595473) (lf 139104664576181)) (node (node (lf 9731940491) (lf 123156845821996) (lf 9731940491) (lf 9731940491)) (node (lf 66524816023605) (lf 127555697705016) (lf 66524816023605) (lf 66524816023605)) (lf 1663131) (lf 14020088513050675347516)) (node (node (lf 1261056277933621256) (lf 9150512896649229615148) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 17114341567) (lf 16040911047) (lf 3359031)) (node (node (lf 31338833174565) (lf 101164465455116) (lf 31338833174565) (lf 31338833174565)) (lf 8560262142083443769480) (lf 139104127590573) (lf 3187075))) (node (node (node (lf 13221666949) (lf 113259361976336) (lf 13221666949) (lf 13221666949)) (node (lf 31339638464533) (lf 6936804524210208047140) (lf 31339638464533) (lf 31339638464533)) (lf 134704738771141) (lf 9298276040562678857908)) (node (node (lf 113810124955787) (lf 116561118134336) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819341483) (lf 129755526299716) (lf 12819341483) (lf 12819341483)) (lf 193520556802136) (lf 2089087)) (node (node (lf 12819095707) (lf 9298113881832055013440) (lf 12819095707) (lf 12819095707)) (lf 565315) (lf 136904835915945) (lf 3342661)) (node (node (lf 828755251310133384) (lf 90169483231246) (lf 828755251310133384) (lf 828755251310133384)) (lf 15906611409) (lf 140203773452495) (lf 774708755769425936))) (node (node (node (lf 2751602697) (lf 9298023783451228373008) (lf 2751602697) (lf 2751602697)) (node (lf 134702322573461) (lf 129753513033766) (lf 134702322573461) (lf 134702322573461)) (lf 2023623) (lf 66528306077753)) (node (node (lf 9731956877) (lf 136353267253326) (lf 9731956877) (lf 9731956877)) (node (lf 1126004373065187482) (lf 101167015591986) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 1925315) (lf 3514795)) (node (node (lf 319523) (lf 81372987424776) (lf 319523) (lf 319523)) (lf 8412670170696942895236) (lf 9150666052578913616040) (lf 3359063)) (node (node (lf 59926403964941) (lf 114358739402766) (lf 59926403964941) (lf 59926403964941)) (lf 12322920481182758518798) (lf 1657386792527921232) (lf 13087801408))) (node (node (node (lf 2885787659) (lf 94569274638376) (lf 2885787659) (lf 2885787659)) (node (lf 1396149973103820838) (lf 97867943788586) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 14564368585) (lf 8523849851)) (node (node (lf 5704687637) (lf 139654620758136) (lf 5704687637) (lf 5704687637)) (node (lf 106115557138605) (lf 129754989428796) (lf 106115557138605) (lf 106115557138605)) (lf 15638241445) (lf 3473689)) (node (node (lf 125906229502117) (lf 1114120) (lf 125906229502117) (lf 125906229502117)) (lf 44535120437257) (lf 68727060930661) (lf 3359083)) (node (node (lf 1062952877763674276) (lf 6789203541226405904404) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 62128917192783) (lf 16846315699) (lf 16644595832))))))
set_option maxRecDepth 524288 in
private def p25347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x270652989c1041e2982650c4b70d650d761ab844680870d740214c9f896e128a64ec311066130e63128c3899371c7c3b34c99896e1ae264bc7af192b1cac1984c93831a0a1238ac78b0e29324614181a702411e9e322867f06222f623d2c6650f4e1e92647cbcf0e5931e623d8c78991b31ac3324c8b8c061ada081c1050206007a644c5290711321e25a86ba990b0e942514c838c3a13a2640c665049204725dcc473164a183c5dc4bef895219fc5f74c7f8e0a1eb463ec13718f712543614c79823a2e6433247a78f4e1e5261fcc3f0cc131de599813698eb126424d82de98e704dc638cbb3066131be1f380c898db2ec41974c6b8a661e52634c60f0cc92f263228bc88e3f1ebc38f4c6797da1e4a632c3630ebf1ebc3af845698c7195432b84e898c312545ef4c5f885a317624184c48e6b1cdc39a4c5b8f6a1d3e3c5874e98b3180c6144c578d061b3262ac0610241314e31984b50d6d3146184832c989f12c46144c4d862a04da625c60d0cc92fbe3618bef097d312623b8c478a5219a2622c31b17a9310e121811a897711c420284ba988302f45a143f3883e0fca61fc455071130a617b8c28986b193461a4c3d8b0a1a1c3594c3b88e2101c25e4c39896a112a61bc7af0f5a2f8a5fbcbf70e552fe65fc8bda8e1b1cdc3864c35862e1b0a390c7990e4130ce3b58c318f321bf2617c6530c9e13a25dacbb5026d30b63d387a50d4530ae2588c298d121ada613c72b0e661ebc3b887050ede309609b8c23891e12fa610c2310f5e1c7c1404c1f861a2f5c5f14bb197621eb260ec68d0d1613a260dc68b0c01306634783230da5305e05e83ee982b12cc2254c1386a2111a608c413074a0f32607c4f90b492cd63b8876e80fb2cd408e407b80f6000c03e4c0d89621ada5ddc5431775302e3958c0985260cc2603c0ad0271301621384c49807186c31584e898031b2c5ffc5b30b6e13a25fecbf916492f361758bcc97f7190433c4bf98ece2fde3d78705026d1bee14e86fa978b11bc5e247258e6e1c925facb2517e70cb43abc76f0ee21cca37dc46f01fe047437c86fb0f5e1e9c3828757026e123c21d4bf1890e153433c4bef8ece2fb63d787ac97d719fc59287670f5e1eb45ef4be98d122f9e25b85970d712f9633f8be38c9a0c343614be18ece2c925efc64d06321b0a5eec31b026d2f6e23a84be97b31b0c5ebc7ad0f5e1cac1964bd58b5a1b125e9c367073d2f465a386a0979f1e9c3d2475b8eb61dc43d586a0979b1a845a38b248eb31e643ac4bcb8a6a2c925e4c67f175a1b0c5e3c7a50f4e1ec25e2c43b023a2f0e3ab87a70df52f063478651177f0c7c3664bbd8a2a1b2a5a3cb470f492eee328853709d21a342d986ca8e171dc43854bb98cca2ede3b787710f352ed61968bb38e0a2ec63d7872a975f19443664bad8cfe1a825d5c651175318b45d3c4810ce905be016816e974b12cc1a8844897470a9c23d8120974302145b44b9f8a4a148c2324b9d8ae6170a5cdcb850bf600742744b998f361c063b887008e2f0214054470f8e2e1c3a5cbc507088a18fa5cac4f90aad2e4e27d8556972314842e14b8f8a0e18da102c56704092e36028846496af116422d8b56971714542e14b89895a112a5c3c08b03a10d3e19f834e970b05ac12985fb04411cf63b2873c97070edc1e484a2970303d45bfc037020d2df61e284a286d70dac00f4b7b867e10dc1a6467b89f61562339c67308b619ea5bcc5670b492dde098812f003d2dd625b86b696e713742e146d58daa00025b8c12f05bd1b5e36b80008f1f14142d244f3867e13cc21b834e84db059401e826d03110f0e1e183b309451c5e3cf87168e070484370c6e10e051b7624e83d08c2b185408086dd0f1d1ad635a84990d792dbe02c846496db14542ac47818a2a155a0fac165007207d40c0471b82ca010428581868ad715a42b584a28e33159c2e147138bf618da375c56d03a11b6636c871a8dcf1bac37346f786860104285835e8dbb1b7437b46eb8f3e1c4a1eac7a10e310f3e1ea8497079d160e1d483d08137160c04d87810eca1baa3c8c6e90e771e4439d4b6b82ca0104285818496d315cc0e84b678f5e1c12065c5150aa90326064800d019521962fd825d0c75218e42c88630c2621925b1cb63162d2d9642c806112592d8e58c85cf163525c64b48963041225c25b0c1c5037e13fc2aa4b5f8bf613ec31a4b5d8a42159c2e54b5b86622d663cb87990e5d2d5e26186cb093a0fb25aac78b0e8d157e483890d0a52242a2aec55f099615725a9c47d08c92d462078391874a0fba1c6c391071a11925a7c5730b8915d62ba81d0969b0b8c1d0c6930d2213a2095cb2f028e04ac00f439b874211641cd4b4b8ae215bc25145358ed214ce3d38756898f14d42638532969304ac0484b478f4e1da23a8c6530c9e1a1c27446df8dbe1d4259fc483082a2cfc5a2c49709892d0e1b383a5081a0fba5a0c36707e52cfe1b3841507dd2cf634786ce9677108459cc4af09892cde34486ba8b930e941e545c78b9213542e34b358e0a1ebc37c4b338d862cc638587710f6d0b762bb84a285b70b7425082da965f04440948146965b13ec2aa4b2b8b16167e2ce84e88b1b16342cf84e8965311ec14d8664964f0c2c09b4b2588d2129c25f4b2385260a344944b2188ea12ea58fc083010e128a58ec0f50441) (q (ReplayFast.packedGroup 6 0x37561b383ec9ba71a1c3594ced851e33b22c2c5910b09374632786009b9f127c1e84dcd86be140c1e84dcb8b2e12dc6e4c68905f61aea2e4c4110b91371e1438cec9b8b194433c4bbb8ca22eea6e1c37d070226226e0c6831b7f19443654dbd88be1b4c09f84a29b7719346914db98a9213a261fc7450ec630fa31fc3630c7d36de3248bb896bf09cc5af82789b6b1d3c3b64db38af636ba6d8c493026936be29385de9b5b2fb43a5867f0b561b0422a83de9b5701340e04da98692180c2234da78a9e19ca6d2c2a10cc9368e28a85c4991b323421d4d858c9a36126b1cd630f693686057811b1b3f30c46a84d9d8a9e0abc3394d9b86c602bc6a883898e8a0e22688c0ff1a22365a6ccc38b086e046a6cbc4ab01fe184c21d4d95893a0f4a6c9c03500ed364602e839c9b1f012403b4d8d8a5235726bbc67f0c8a35da6c5c3231b01362603b8d87801e041a6c2c6c11b07115c3d94d818d1e1b326bfc74f0e1135f607f8bc49af71a242514cb78c0632da6bcc67f0d812f365e6839c9aef16ac3604d75806a00bc1e74d73893a0f446b8c3cb00760d7a6b7c4b109892f0e01b80a882332f0c08c4d6d874e13a26b5c74b17da0f646b4c4910d81359e5b38bed18c331845ee4d65895e317a6b1c74f07b934e6322867f08ae1d043d987a90f3634e26b0c67f1abf19143604b33815a0c6c599813898cf2f7c6338b289abb35045cc8cc89ab700c403b4d59802a041a6abc02f0799355626b86349aa7022c5b44d518e0e1d346804d4f9a8235365cc8b2899e311bc3248b290f261e543af853306c233c421c4d4b863234dc5ef4d498c8a1b0a6a3c5b10d8d337e3018cde99930a6c6644d4594a61a1c35b4d43851a04826a0c29b024134fe3228bee987f182c2948c3e9a7b14042d24d3b874e128a69cc6c10cc21a742d385270af617b269bc7b71a6b1c2c09c4d33890a1312698c3071a5f04b40a346ab8d56128a696c5970be533fe03984870aa633fa695c3df18b61b12694c3d90bae1b7e36f878c9a4f0a6c08e4c8986c63222088c111003d34963228d238cfe1b0a690cc6b0871347e1d283ec8c7f16bc1ef46398c7e133c31c4d1d8c16346e2558bc49a331924237860b09562ca43c987950ebe14cc1bb84388a6b129c30584bd0a6a10ea07cc11101f1345e290819a9a2b2d2c2e2400180021d82689c5ad0d8d34465e1811a9a1f0384037812a9a1b12b423e84c4995f11fc5d246f58ec632bc67e83490c06113a36ac6d50de9342e3058b289a13010428581889a0f2edc2604cfd8a5219aa679c767098132be3a287630a520e1422a8668992311ec2604bcd88be19e25cdc5ad062e1b1a3d7c3af09451e9633f8c448dc70d8c0598d008daf1b5c37147a186ce0e5a3cfc29719f91e66018803508911e5e1ac84468f1716bc2ed477f852e32423bec4a90f491dde2548bcc8eeb1934657477182d62e6a3b2c24919e505be27b816e842f13c41a741cb82c6085a0b0c16103950d2e19f834a869b0cfc1a6417182ba05c23a0c7710e811b5e3d086d68e731e8439c46f18f161bc222bc79908ad1d8e3cc87968acb1ebc2b247298e521df239fc7290e7d1b963b286e48dab1e7c36a45658efe1592264c77509911d863bb84c888af1d8422b47418ec6115a1b2c74106c903de12985fb01ee0882609c47f0966304a594c64916510d7625a835c89e700ac2794b8782d22e1a5d0c1691741219628488649a0b14845a7457582d215d20c4c1650311061e0b2818686bf0d0c1af418382ca060a0c2c165030906060b281808337059c0cd419982ce06620cbc167032d06560b3819486e30d141b841d182d20742110c16b04412c760b58b1c975f1a0c5d74c1b8caa306a59dc4831675340e243854d0ced340609a849307b533fe1b38419073d33f623a812118662c82381c4750e062c9267dc3a507a11c0e381877299f315343384cf798ce19924b2c18d12c933d6075807a86bb18bc1ae4bbd8cae2ef22c2c58518c51af62c886310d7933ce121824b147d33c61a4839899df0e8c04983d0977719d433c861b17751bf65ed876b0f321bf467747478f1611543a38388996b14ac65a4cef88f60aa403281208e0b1c143c94c05895e30123b7c4bf0ede1dc43cd8cec8f4b11cc3d24ced8c921992675c121173219a2674c3a5095e103c1e547a58f4a1a82673c76f0ee21e6c65a4ce5862e2fba671c3f9192d33865d8833099bf03ec2254cdd8e560cba343c6870d0a13a266dc41307951d163cc874499b30ca4654812099a716446694cd78dfa1e64397832c99ab0b9c35b485180ca2142669c58509d133461848330999f12c462f4ccd8cd21e4c3d6c7af0f5a1b0a665cbb70cd1305e1b38419182d33263248668998f028c00f4cc599560cca661c4c5198310cc0a84b418b4e2d0265fc56718c532f62958ace992f0d8c1c446ed8e961bb261cc481187131fe3288674854b0c4c32282a50db7325c63f400180021d9436d4cbb85220cc25b4c16916d132e609883a9094532de07d843a996b192414c86688e0b1ebc3828c4c8e6f2d5437f46f38e6e1bca377cc310ddd1d2e3d7874a99671a2417d86270d6d32c601780a88dd705a43754caf862e324a656c71f0e5532ae08e8ca998621cba653c453050932963b98ca38e6a0cca3c4c78b0f11298625b85970d65294e32985370ce1) (ReplayFast.packedGroup 6 0x38ce3328bb7097938c623d8c31023935ce23d8d729c5f00140e84b4589562d12716c1f30dd538ae247848d18ed38a60e784e88e4b1c943dc4e2788162c82712c30b184e0cb26b9c4a90c1a2fae5f584be97cf333c25884270b2e35cc5f34e238b2e17224edc315015a276a3d6c7ad0ecd38863418be6821f12dc2cb83ca8217043c003810a90a3017c4284e1f863a0cf270ecc310ed62c9270dcdb507bd386630586649c2f121c2a68396968b184c5a24e158a36066a65fc68305ee0c7c65f8c289bdf001403b4bc5979e1a825ddc03901512486045801e8f1f13e435a46c98ada1e3a08dc897023624840a7814d106e21a4450889d08de1b243b088a3199e22640308d4113af1be45b38db28ec3121460246c990d220dc45286c91146182c255846f10d20a6c5e280ff112a1d84453867f18cd1d8643488370d1e0c7c36785bb01920c540568db313ae1c1c61887608d932294255846f0d9237bc44a80ff168b0a345e246c9890a1f4c3e882ad1776229c33f83190c9a36cc383870b08ae1edc1b086c90b4e16c444d841b168a0fb2490c11b112e248470888a09c270c0419e4e118d120bdc5f34761850e0aac3b081209c1f180c3b18b289c1b02140e84e0b9ace1d9a704c2811be71c7c37c4daf88220fc26d2c3470945248644b88a5113e22744908d0b11462f046f94d998c1a3692678c3750ccd31665db8b24980f0c6c6034c3b894e12f2311c5bb07d915de5b387671875046e44b811b029e20dc44e846f0aee12c431188a3167622640308529053619246a087010f3631643334bcd96621b1a311c4b1029a21a43e987d1090a188c45384b108de32cc61488950c06381a311c6830ca22ebc3658339066e31fc33c86b90c46185c28a8bcc8aef225c08d889d029a053c2bb4b338cfe19145994577914a12ac2378837112e15dc451860b19fa01740308899090610846784577914a21a441b8bc1114e14d633f82f18c9a2cca08dc89f112e14d417889210236227444c88a3094e14a425f8bb71991046e44e8899094e2c9420287670ed636bc3a28c3100c21cfc2bb811b1a8621fc07d88950602189c33982790a4e06ec6cc89909beb152433945358a6a227a67ec60b1a9d14d617885350912117422d8921112e22744528899164a1dcc3798767080a36bc067815319fa37ce4538ce58c9a339267ec06106421b3425081470156036a29ac2f1124222744528899164a10143b587631be6182c29a8c3f022e33f26f9c8a5113a24841788899112e37d46f988a29bf7145460e4df3964a1da42998d97112a1d9c5f68405094e1f4c3e888971b5e033c39f815310fe37cc4538c358cfe30d26f9c65118fe0c8433c86cd0c5614fc60e4daf978236ba6c6c0611b191a2e36686d118fe19e4346868b0a2a13ec2744db3862a301a2bbc2b10e7e21fa178c921112e0bc422d8e09113e15dc6f988a7113a129c25f876717da2d9c6fd8c611b6621a26f9c31f18ad15de19c8c571be5023e2bb808f03a1382644f82f1090e227445288a31a172c943b587631a150bc6178889e9bfb2ca46338793092a37f2703c0ff051a04745e286f9091e37f65b38bdc96eb1c8c390870b0e071ecc63042f1912e0bc45ba87031242227459287671b5e033c0a98db388162c943b687890ed61d8c3b48533094e229c18e8689025a0bdc16f82151c0e10ec6fe80ff1b66189c44a4e078ece0bdc326876d0f121c7c3018db311460a6c702c3170501380e01c81889c0319143324dff8a82152c2744dfd9652228a6d9c6731b661ad26fdc89d1b5e2f825bac7031242227c5ba889d094e2c943b4876b0a661d8c21d8b2901fe228c44a862718fd32fe35c850118ae32fc3674b758d06180c63f889d1146183c44a830116e91c0e49087031be6227a6fbc5010c7537ce44e8b250ece129c1438daf08161cfc43f82ab112a2c943b58c311b6303fc08e4daf97da2d9c6fb8c61114d1c0e4908703113d36462808bcd8ace13a2381c33918ae195432b864108be1a0c3678baf06760a1c3818603179a22725f5cbb716512f361438b250ed61d8c33288a28e071ad42b387d1113a1f4c27484f90a06364438142f185e222723b0c05f10fd0bc6452892105e2227c6f98b248e7b1d8439e834a92331a3c16f457f815e36c41ee42f185e2227a1cac5530cf10bc6111857f0956225c490891906e62c9420587690ed61db4299876318621e2468588a3072a10e41788349114e2f3432882970cf2154c43f439585e60e525e6c1210e7e01745e6887e872b180c33985531b5e21fc34c805f15fa0e544c247278ed630c43b3871f023a048407d805d04ee071410a818b050515fe44b89211232227c592876b0ec62a946fd8beb112d0bc633f8bcf0a6612ac21c843b0d421a7401582f10afe1c9c39d834a97d737dc14b8beb10fe154c6e288a69bf7342c4514bcd8aa62f326fcc31515dd37de41b8dc7829221a2490c46f08ea248248cc89d1bea227c592876b0ec637dc6e3860b0c1e24626fbc2ab196a21fa6fac89d114a227c4518b25055a37ce3b488950a66365a39fc05f0f3d1c4639f87109be32b0421b89fc9bdf225430988a49bdb0dc42324deb8e821e6a6f4c4b11965379e27d8b2d1bcb135c31b4de38aa210b41cf4de18e1a1e726efcb35097d37762fc86369bb702040544dd98ec619926ebc45f073d))) (q (q (ReplayFast.packedGroup 6 0x353600a810c9a5b2c7c31d80a89a0f14140c14cdf872e06f41cc462f88e612fa2c8c4b50b2218bc3594c4d87ba0e2e24584bc86c31b3c36886571839057e1b08de300fa0ac4155828702be20e41c588b4988f030405f801e87170e2c5eec475080e01842608c331a81057e0af82ab029221aa5d2c03d089d282e01e80410891275e28a8555125b13342e249078336195c29086d28717058c455415f80fa10d41b08de3071611cc3248287120e12a40af84be920f0aac45b890705560d846f1838b1172243632484730632242e71586d59c1612fa0afc7670ed62d9c38f8c3102be04067338121062a008c09b8139024e0494022845702020d0436a490787160d846f1847300fa241c383876b097e123c6264907896a0a1c3b1884d1652116c3018e4e90b3108c696484d8ec630c466f428388e610146838c4682c711fc6098ba50c0603ec6a6415f82be058c1414705895212f21c5c2ab17b90d8615882ab050e05340a7836116762164486892d16ca11e44eb812086c301f468683f7029e0534256847d05560a1c1b080fb08920d24382884d180a242c1c58b3b120d1c1603e84ad08fa0d8407d844906860ce419d82b105561c1409189091416396c45c470580fa12b423e836101f61c14225490982d605a416d47db895a11f42248737877a3432382c6030e0a2ca22afce690e0d0e2e23d852900c2048439b838a86c301f40a7814d06720ac4155828706c2173468683f7029e053414387db109a11ec73386ff16aa2cec20789070abe24240308c96941712b473547db867212b419d8a0b02461f5c3ed8e5b117239ae65f868f1ca60b7a505c28708f6282a734c36308ad0d8623e8e6b1cd222cc45c883906c22cf2735ce5b08fa39a6602890a9ccf11ec08e4d8d88f6363266fc47b19be2ca2732c49107b1337e66f811c9ca711f42568e4b0bf62c747294e638bf6398628086369cbb11f42568e3f888e38fc2254e59825a054a729c6370a0e1122725c44b088e03d471fc03f020d0eae24c849b05c10dbe5cf819a82572cbc1d581470256127c1b783ee8757118408983ef0756007a702c49f028d378e15588b09bb307442b9856d0bdd18ee01b803b089101be0378069003d167e01c8e3e80fb01f431d82ab0b3e22c26dbc081018d167e03e82ab0b3e2f7615888b48b3f167c68582ab17b9322e2548bda8b3f167c03e82ab116d2efe3478bbe8b3f01f431d82ab0b3e22c2640c49d0795318618e812d05bd167e03e82b1055622d4155859f17bb01f4457459f960a180c03e82ab0b3e2f7262cc36f01760fba5eec8b9050e1924592876716ce1c7c5f68c6110d61a2417b812d063a0b7c10a8bdd0501167e18f87db0fae1a0c62b86cf0cae195417b859f0d692f7618b88b8960b3164594407d9bc601f472982871b6d1dbe0398e4a80fb0ce4729876f0c9211ec6f1828700fa2c14476868905ee04b416f82151c0a1c8c38f8b350f2612fc33284a519152c16582876e80fb378c729876f0fde1fcc324847b050e21cc34482f700fa23b465f84a519020c5457d407d86322dd4140821505be048c5ee807d0e0e08dc6ec476f9ca611ec6f1828711d61834254876e990312fc3b5876318623202729c2b11ca623a272ac64d17dd394e6f182b11ca6129c23482871c79378e31d82b11bc623c26fbc711069503e609480f89bc718ec472828701fe183c6a6c47b1a9a0472582c31f05ee2c122cfc5670b3d1dee25b8e548dcb14c403386e50ef5313e09484a2960b0ac415584b71bed2b962cc86b894170c5403e463b9bc60a1c15582b115ca0cec19c8a0b029a3964627863b0d2a183431c8b051a3623b2582c3191609313e439847b0c1e03fc324811f167621ba31dc63b0c06183c627463b88f6192472e84b1185218ec07f8e07023e2cec46b463b896211ec32488ed0d121ae4280863b0bf60b7c0918bdd1bb21c1a72ec9011c0e23aa72ccde3050e0aac1588ae506760ce4505814d1cb218e472e88eb08f6183c07f8649023e397e59d88d49cbb183472e88731a3703fc68d4e5d8c1a0c545824de3850e0aac1588ae506760ce4505814d10d622bc72d88b91cb218e445b8bcd8c162b621b0c5a708f619241b088b906322f346d943618b7622b46d987071862115c090836106c6017445584831bc5396e18c8ab89cb312c46fb4b45825e0882505c8b5029a394c5a284b11bee23a447f887908de193418c811d1c0e282c610cc210df1395e3448e558b461ae26fbcc570d06195435b8df70d712d1672988e9168a23f2729c0ff11d104460898110989f313c4754e4f8d06393a6f5cdeb0cd1394619086cc9c9f1adc19a8c569c9b03fc5a24da18e161c8a572c2ab02151d6e1b18da088771d6c21d4a4b96262b9411a8a4a9c971544218839a9c9339247258a6d03c22672725c1d503ae2682724ca25132e076c50e4e1d83aa07645574cf181e204523aecab3135e076c53d46e1807a199e284818886ef387408e411f86ee1d543ae85330ebe1b843ca811f06f6199a03ec07d026d0dde21e8377023e1be4370875f0f3a33c21bbc37707021d7c3c986669b4301846d04e47891a12fa722c5190a2e11924a5c47512951e3e27d878e9c87075453e4e418c9a1eb63d684bc9c7f14140fc81889c7b047461984be9c77183c42d4e398cfe18346334e378c1a38d633f8cf70d85) (ReplayFast.packedGroup 6 0x140464f46a18c161a827b9c72d092a30b27b8c32505c13dbe32b86d29edb0c6c6924f1796ce2fb478b4de5899637927b5caeb048a290a4ffc9ff147e2b6c1198a049ed313442718636929f24cc307894e8a4314840e24f6789a213642ab465989b2138c32c8e809ecb134426c85549ec739142aa4efb89b20d1426f83471df532362368c8c9ec3020402480c28f1f2ef43c746ef8dde036a7afc2671ebb00f40c34c7d8cca1e4c5b38bed18f93d6e03981c49eb300f47a4406d9b5601b40e345f78bee18dc2658658832b06540cb8057173d3d5e3c98f5597da2e6a7a9c16502d207f27a8c52916152a6654c822f15193d3e0b982069e9b133426e86369e97012403a4f038cfe3c0a796c1c11e5a071a781cf031a493cbe2fd8f2e9e9314140c44f47853631e27a2c1cd05c138de28481868993191471b41cb85020a140e5851309911c0e38387029e870a6c32487630e422ca41408603042a09da7a0c31515713cfe34186b89e7b0cec57c4f3b863e2cf26d5cdab038d33de3018cf69e7305f410345898b1213a279bceab02e636ae6d580769e6b2bf454381dd161d3cce18f833c9e6319fc3d64f2f8a1218da499c60b0c1a24ca796c04d03353cae0af81c49e53149c1cd4f2788f60484334805d0a4e0712792c5090d753c8e175832d176a1cb424a8f21979e0bac30686a09e3f19142d68ed986223b6278dc003000a030a5e9c483082a2f4a638c0ad061e31c409c4cad866232b41404f198c8a0c4c78d8b6717da3c6278ec313176a12545ec4f1b854e1cac19682a708f61e4c37c866504923b8a36dc64506261b6a78cc3131e2f352478ac495026d387623d8ceb854e19a249fc47b19d524ae5178e1d14ed249e495860d0c16249a495c92b0c1e24fa740c34508c914ae295852f1d01348604e80a1003d29ee2368d20935f28cc56981d914f526564d7843713292ace5548ab3086e27ca789caf9141210dc5784c6988da31a236cc7ef0fe6007a264c6d90991198e33184530cd53486690866a9df319541104a938c922a4a68dc6131a3534462378d109a9f11ec6a74d5d88f635723bbc6130eed3b961588ef89d570aac7724e6f85fe39ca5cdc64d1735384e1218eaa929711ec4a54d41855a384a664c47b19910d9623d8d4086830d041b24821860220825cac5151729365e2578e6e98ff121463f416f88de365a0aec15d02dd085e01382169b7311f46dc46e184e21b82788c4b11a650d7623f835c9e1f1a24629c2fb18a53c3610d8c1a9e1716ac73286c49e13195c32a8c1d17fe1b3a783c3f906c60f6264fc27904e617ec31a482b825a1a2464f48218c4e1ad240ec82b103a182c410482b8c1e18344154f0588560f3221dc61308753c0e3d88bcf0d393c0623e84ad088d3bf61a384df068a136420e8efc9dff0d0c1a384af08520f2a77ec5c307d93bee2e183f49df3153c0e24ef7801600640548ef58856043a779c2d509453bc61138eef94d607645504eed8d121ae2775c411021f0d0c1a3810e9997107c6654ee986860d1c25b859707a5332e1a383450c4506866658977145a068452e4e1786860d1470b4ee789021122772c173038d3b8e1538e668f43105c3d04db9895a1122352c53f1b711a2e24286510d151a7e34f848d0d493b862c085da9dbf1c343dc8d4697f3123424a8bf89dbb000c00280cc9c5b02147164edb8c0213a276cc33117621b1a76bcc27066139d601c8e749dab13340c24ed388d21b52768c4ff1d9f00e40c24ca5994a2c92766c5f50395056607081589d9713fc0dd803303093b260da8ebe9d8f14840cb4ec584361802761c51b032d3b0602681949d7f013428d81989d7b03ac2f84905862e0c544824ebb819e054a75ccd05038535ae3228d6a9d6f033c0644eb58b1e13a2757c5731d5d3ace59084c1091611441ed4eb18cf219d429b8c02987711a461d4eaf8a42172a756c5cd0b8d3aae11d823f148d3aa6013834b0f22025a02cc05900a60fba4ffcea913fe091451b4ea9845e08b44f24ea78b621b12752c5fb04413a8e11f8229144139fe0258e7e9d43120425a8625088d3a7e2dc836d07d93a7625983a50822164c1ac83ca9d370e4c27e803506bd3a6627c85010ce13a5e23883f909793a561088a5a8e0b11c43824e9388e213026b5c47106c60fe42d884c11ad61d9a748c053120d36d66da83d897e72fcc25f4a25934228940f28aae9d1f1fec29487e69d13039c07583cc8ee30bdc3b8868319311dc625b87709cfb01f419e47719d1239f426f80190b46074434182f71d1239f462b86b709be134432b833d0ee20b6a746c3730aa93a2e004801701513a260b482f702d60b6a743c5030a0e1ad2295c8d10a562212740c88d0a522212665cccb035a068c4b14e7d8d060bdc7408e7c9d0b3a1455a4ccb99962582742ca3503c226c2741caad135207845164e81896e167435c4e7f806201e273ec2f718ae1a0c3678c630ace15cc1d586b89cf7001400a81089cf3000c00781089cef068c5124b958bc22e52044c13d0112030a73ac505030939ce155833c9ce31bcc3b94a9385322a4a737c40f098939b628481828f1f1e3c2ab4e6b80720602734c07d056d396e0af82b69c9f2a5c552822b0452089c56c89fd0dc228d2705c2351425378e0c68a669997069c50a4a9388e614ac66584be94d329a454981d91441)) (q (ReplayFast.packedGroup 6 0x354c1704113920e3a4408981469477290c51d8ae104722b72521ca43148e089c5754a43844a08b4521507d8e962fb46b44d1b853a346a7bdc47b1ef53f4607d8fd0a0f718f47738636944b41ec4d581e1144941ee0f181e5134141e6517899703ce28926f6cb9f1bd930363418c0ca0ef193414244518f061e343a58b3516421304245845107b141d625a86830d6541ce5098af9047e294282dc0f3020d344e1888d129cb7396c15a4d6987be0f7422a8d689db316c476c4c9d8ee61cd41538c9c826b10042bf876720b604d2626cc4d027141c634786ca86970e041a5506f83da3d224f2ca05140e091c4f2506d896a1894614506b861a31b45f2506985d60c4c8334fb38ada2e1a781c4a908e6191469287ad1e061ecc2ea8fb2a0cb0c4c832506785120ca2832cb67027115fe3a58b670afd31363848c4d0e9e11441ef41359642122c09a500189522c823cbc62909021e5a734ce69056930fe2349000909b0a6c426411f88f2047a235c46b187d393e1118e4e82c70a6c0b14cfd88da33f2703c46f1c0d3efe7df83cca0c70e9c2bc50618c4a304a4bec69912f9417e12e905d8bf618f2826c31b0b5a4132715c3130b563c52713c40b1c4e38ac260505b891e2c8209ac0af026a0f72148c2911dad38ae2298e2aa0b3101c74950578a7a41561b48396a0a7164c2f9505180c22622680c6f91a850e2e3b3838b0e963402827c2891c492f165da832d092a2f14396504d8ece3c565b38bed1e2a1b12825c313184d412633f82eb0512307a810c2ef2041411e5b38c06a08b194c33c50438ece2c82820c53d0cf140fe280863c86b3199c1ac8188a07b0d1c1a183d28d4719fc3514c439886048281ac31b206940ee176832ea0731a3c6d283d1079a140c78e4f0b8d8e1154785503781663f5281ac67f1a6940ce59a8f909a6b34d4753503188ea0a4c7124d358f6e02cc69a502f8cfe1b12811c6f918622d9c3b59022a05b0db41f7502b852e1dd2814c6a5038d406e02f901aa04f102c39f4bf9863616b45fc86c50f6e409659a870b20472f6c2478136921711d418c864d121540862c086a2a03f120460a501d88ea38f23cfc0650f3d406e14b8120a033141c1e55017802600641a280c307dd40560578138a0270ab419e47578eae1302723c4731c8d308e5fc84730c8a3c5c611409187520242808c1db14f93ff67fe87b6a01f102c260500d8a3e1712805c59708460f2a804c413200f0e941f85005815603b2801c5a30d752d1e5a386a2a003129c21c4fff8b5e2b1a625c29f18953ff659a84c09b5f0e946d74ff1874a104474f8ff09ff70d6c22445c9874a104474f85c90b263c72718c15f06791bd62398fdb080a1dac71886f49ff32bf434c8b0e9fef0f041db83ec8ef314c41a587398e721de2206c3a5081a37527fac3a50b7e3c721c5c70916ce1d3c3b3838b07b53fce74f8f1c9fe33a7478e4c4d8e122d9c3a787671899188e1d284110c453fbe20f86229fdb03a42f943f386da0fca7f5c36d08c93fa672285568533192414c8c929fcf002400d81069fcb0a6c4268702968310645a04fe38d061644784cf090d993f8607a803d02192cb65de8f79165a1aca7efcfd306591bee30786fa9fbb1ccc59a8e929fb710142604e478f26391c3cd4ddf9bbe1cca666c64519993f6625b80a50b463e827ebc03d03013f4e2398fd29fab0c2c09c4fd38e561ccc723cbed166a391a78fc2951e3d3f4630189369f9f22c4174889e82fb05f40fe4fcd917203fc4764c8785f62fa242cc55110b12d563198c8694c31a0c530476d96aa1db27e5c59b040d3f261d28e9d1d3e0e847e3c4a318b22dda7e2c31b02753f0e14c888299270c546494fc187f60d8c05986de826b1d4c38681349f7f140c2d24fbd86c614a47ddc47b053619246f54fb98eaa10e21c8c41307213ede26a85a49f633ec43cd4fb58f663ece3b186609f632cd47cc4faf89c216927d6c99f03be29aa7d5c35b079931de1778c76887712ac21d4fa9884a0d441e64b8d80aa2e3271ec4a91c793e9e3c485d89c3311b470c4e479c8e35226e6cdcd07993b5601c808503d63b540e84fa588560f3a1acc359089d3e8e1d18f069f430e9420983d09c6303ec7184f9f88e60a547cec30b1dad3e6e236860b1ef91b7e2d786de995332a41994c778b021a7a20dcb570b76106c24b849907da117c3654c238ece308c63b4f9988e63e421b5c35108fe0dac03583989f2f2fdc1974f9596ee128a7c9c639093a12646ee83590a020f2a7c8c4a9097d36d6248836307f236d2719c4a908e638ca7c7c72f0ec6198a36fc5dd0dbe0f7a639c30f18e53e36307830f0df53e2e1878f228f3b328c3ce4f2385d60a7c791848f17693e267c2894e87cb0f942324b8f88922e3c2254f87886217ca7c2c52908ee1d8c1c2845518913e0e14a8f8186160cc2318c6310c3e13a2790c483082a1312598cb311a912d6e5ad86649e3b0e842514da9862634925c4c5291991253e3978332926f11f45c44933929e24cc49b4c7d854e31c21b5c34506d519ae3228f1c870b1d8c3a2866b1b520e1249fc72f06611e56153847b0c8a0c4c63e47479e421e5237fc93f0e8e1bfa5abc5bb08362d5c2624b9988f6018429481211732198a7bfc5510bd910ee07f843a9efb19247bdc2950cc93de627c85549eef03ec7714f7584f2) (ReplayFast.packedGroup 6 0x42ac08d4813864e41b408d4301864e046c0a78301102620560a78301218a0c9c08d8ea10c4a429419d893c902711f448a8d971026247c1468d9f1235204e23e84b1167636347f28815102632fc48e4915922e363459d89148b0b229444b81510b0a24d47f888a2926b12c421788990b9a196c49a8529114e35747dd8b2d06c60de444d841d161516164508897052622942588cc3198212144518e650b0a24d44534e65856a3992785c06108f20a4c1b5c36b024132561868f0b19293fc62148f10965b1a0c5964e659fe2042c5044d5f86c60fec2d58e651abd42f6624879b0e022b7a180c151060242f2862cd0d21792a7e0cf8a9e926b3c7c18883271142330444e88690df61e5449a8894a1870aa44c14fd188f604747e8866492372cec48d50c18c920a025f0cf1517c141de07f860f023d2dd65ba90768eaf11d426087570ece1dac38f8c31050208bc6db4c0b861a359c6054d69880635a280ac4851b2d3c2e5f6874b0b56100c7854d69862635a480a50bf98da1b126d8c29d1b6142f60a890bb864e046a6cfc0af07fa0d8c6cf8adea173282c3334d9b88f201846cd4b5789622d5c44d8ccf113220dc85bc3fd054e1bba6f6c16702ca07025b7cb6f1bd90b7616e82e49c4712dc711507f8bf641fa85ac6530a6e19e2137c26f1cd93646329864f0be636442f850a5896a3a843128c390ce62e9c1a184fd007e3f9c329864f20b613a434390a49b1300c46c450b3886a3fc2829c54520a53a06009801d022a3a02376c4810cf10f7e030836301620ff406d86ed07bd420e18a8c549bf719448418dfb0d9942a659d84b11e22370434190a90cda17945de86b30b3a1562854cbaf0672121432886710c4e0aca7f8d0a911293a1e23a901a9b4312cc7f84d459d42189425a8e871a89301e8158da1180d42c627d8635215f135c2ad477186721dc2856c14d10d142ae2138d0c998333046864585914a22843e987d10b0910b62168d0c8ddf018456f80b10ddd42a607f889ca14f30cc6db50a58ad61aca851c4f90bc21692394c2c105862e0a298c7290a614286609810a96f700ac5bd4ae589662b921a5c0250695427e03b909d801a02a2766c0ef1d991ce626e863c898f1ce4263443f84da09bc30a863d20f610fc505509b86e601da30ac26f0ccd17d607785f5046e185237fc47b054e14a420480610dfe2b7a84cc3310e5e30c456f4f1586263c526b4c70d0f721c243a780af0b5635a21a6c4f7069a2e96388815c95cb01045d2430386062b9284bc11108c942561b183fd07bd34ae2d88d2aa1270a5480fcfd306613f767ee83309c6b11b430586451c69406625a86251d420f0c359500d8ca236027f4c12d09453ede316901e9edf12bc20783cc9ed739e46ad4f55896a128a7a2c4b70b46421a49fc0ad1f891b6e15386da86d730c449f41039dae127c24d8425195e3ea4079905b013e0dac0814ed7893e126c212835501460f32763c3a516860d9c1e680dd0731374627f8fe895c31424570434b89da0d2a646c12d0d1e0c8c1704c2b87f22c4260fc1971d8e3dba5e4c5ad21263e024a8c4b306a20f2a4a6c4ab0c162f2249ac6031269250e30782a119190c0618086331a1a3c0449ec3bb0d6924d617d8c2a92530a5460f481f82d605a417246df81621b7a40ec81d103d023604680c6924f077c50e486389963eda417c8631ba22102414c927128624f43098928903f20a440f8613105d24ce4998951126a184c4a64e3b88ca2d2c8064dd18c1638ea5fdc527050e2fea2c2c2fb0b0927967e9832e871b145c722838d06be12042ae478f8d061e3a3b2c9e50eca3daa123c247146d2b6e1188a3a947f28fc1158241147128fe51f823515b5358e18f87709803007c5bb8f448aff100c2bf46bd89d2155c1d0861b0436374235cc5b10162358c36045858d0612c460686b90d7a187c2c28c009a7f11d45f74c51896e32ca39ec485055a12c418088210c4e1cf480c4bd58cfe2f523a0cf550ecd182623a82931dad18161918bae8b530b9c628457d88e634fa2b2cddf065d072e23d82a7061619247c18c731e462d6c39587330926125409286090c0a2d9c38f8741039604e414285a90afa082c2b250939e2a1caa848c4570e99314614a8c50a11f116c6c54d3b9a7613a2846c29519a1422e3288d8a86530c241948bb318a9412e328907098f71cac8258bf717da114c63d50898b5a3c5280cc6b70ce619d428b868695070a4c60f4a4995fe29240ec8a828eaf0a7423a875706592f9e213859709621ae435a8be7093a4062843c68905fa1ae266ec3131e2a3372842c59309d11cf631584f90ce50cfe19f873ca10719443685081878e113a27ac4fd06bd058603f856302c105c62cd83ce805313d4125802902e113be27781709b6f0a4c08e4c55816604e2571c4fd0ab510be2178c5c95bf11e462a4a0f809236da08cc0ff023205ba122c245047e08cc56f42459412089c501422d941e08b44f5822f147908b6122822d1405283e5248a0f04662b8a83fc25f163941e60078015018d38ce3068e329ce339c406c4f5d864604b46c08b3d08c6354c0a3466188e614a425d8bb70cc13a460198c8389fe061a355c6b10d552bae56785d31591164625a859119061aca570c2711eb92b762009000948f012403b8a43800a031a512ca2520f1241e096868f1832)))) (q (q (ReplayFast.packedGroup 6 0x1d9c3a58b670dc50e7626180c5073a1fec32d8a4d0fd519661fe875a89871f7c062810f02ae19643fb87eb0c920c2c14a84c30e0e3152261c8070ec630c470c8fd10fe5055e3a6815709863d1444b44c39c22130a3a6c4c303a639920abc4c319c6043c2618ef5064e04cc0ab44c3818a043c3a684c30fee35ec091875f852a31ca261c4c30fbd1d362618659821e03147cf87de8987137c26c8d630b821fec40687eb0b562b5a087c4c3021e1fda261c7eb018a1f1c32c84c284d736e41358f008cb3118c0a18f651b02203432282a71db1130e3e380190026130c1918d2f0296031a261c0c50cb61f1c32c847d0906052c261800b002601dc3e3812d1af6031440684e30cb6134431a87eb0686137c26c85cb0b62263c58d8b1116120dfc41244898e9a1ecc6af410f8f8e043c413425f8c921d7a087c10f018a12e432d87eb0032004c18e814904be12240638d2f0f761f9c2318d6b12b2031467a882c8f77276412fccbf02920c7409680c50cb60d0c00c8013018e34bc22e8b050966111c224860304bd1cfe22382710891043e0a4891d0c06304c48e80c50fd61cfc1fb84010f822104087860b0f851cfe48e800b003a006400986d9018a11cc3dd84c10ed630c41a184a705361cfc69387cf086e01f4578491d818a196c4ec8cbf08fe2c14062847f063a04b4239834317d6097c585844884bf0bcc07d825f05be1a3c48e880c97d711fc2398343088e2c2e2528bea960b0d0c005801d020e3da422649d98fe62c1406248278f8e1f7c4ec880d104e2c2c65fc4b51a892c2e40380c5062215f2413c9d9018a196c3f5800b09be138c00e801909b2134400989590c6a203440386d90c16172c2d88b1a904b209c41249d993b21a3c65f84a5018a11cc25f876b0ec62564005801d0032004c3ef88071f361b624ecc68f096632fa4acc3471055253617b86b490470c444a6439d829e3ba2062c39d018a1f1a408ceff1e0a2c2a062c7ff1da612144ec80c5102235f441148118ffe2f0440680c59da612bc06247bd90221ef2062c7ff1da6121426284290fd61eec05787bb00260e7400c80c50d7e3b4c3ff87eb0016137c26c8761167617043fd87e700ee16ac03089589af70d1c2588d7a93b31fac05983270ffe3b4c26f84d913b2194483887610b89276600984d900320e7406687eb09be172c19289d910190e761ce87f70ffe3a443b087fa9d231ffc7f88e910fd6422c40687bb192b0a4c64a4ff19da63d960a687de9da70e743fb4e91873a052c3fb4e81a0fa410a6bcce931e2a1d9a409c2f320250e763ff839d10261eea6a3c30d1a8d0e763ff839d0fd63b4c23a840109723a0425e87670fce0d8c845875f0c9a20321cec7ff1da6121c7488347105611d43f5840109720d0c1a28e81097a1d9c3b58bed18621fec4038e870f9e154c1ce805d02420a4c3ef8bc1101a16ac3268d789da7204c25c81529d23108c70b4da581663f12409cff109721fac7408f651d22203418c864d1b4a19fc4094da589723a047698da49ecb3d943e34ee789663b9a7f8cf6517823bda7b2c7eb21160d1c41584b91d02201c748880d0c9a19fc18b881296170d0c1a38429095e0f324ecc5b1062e2762526c00b00262cec7b287e71d1e0fec5858429149a1eea782c0a50b4920c61a1834709663c12416c82d0c1620c2413c60b104d1f0620083ff0f812a2e1a1800b003a36e47808633020d293603b8061131526e652689b903ae2a2a7b5c60b132105c621580a502e13d1e6dc86e11e013bde25c81549dd30d0c0058347003212bc6028b3b084e11f46e683cb0b3602a2408c06100be204274bc74b21290e5624382b107293a461fc83ff0fce38543fd49a39346289a123ca3b1d22091c51f4e91947608f451f4e818fee386e2548e1a9ce30a245da4e659dee3ba270dc4a71b4938562188e169ba70a4c0904da58686002c00e801900261b6475088069afb194467a4d5d896235163448cbe9a4711bc175843a99eb362c7404ce3884e043a661c30d1ca932fe0968da497570bfc7a74b7b83763a421bbc46901fe0a341bb4b6188ea3392537c47119c5268e4d181d714dd2d5e73884bc965b0a846be4a4382da288a2c4c5950b1124d6275838116f5249624286709247142482f491f8006290a48ec64d1e8d245e48b83431d41246e7c884531a45245e2408d44922b0c1c72a485588ea3952429c59b0bdd21467ab8cb4903706fc70a81c69033066c5b04817896e321240ace9706c6386a409c4750f591efe39a86b385263342180c54f0be500fe180814b114a0c04099803f215a225a01fc03f106d16163af86f8807f00fc45182950b0a22846678b571132229c18690988b0b00fc45184b11b1a226424184c5082a226c18480b1157205144ea403f9676053444b8f1105261acc01f887f19ea214441b889913063c2c854830d114d00fe75083430c4a225c2428f11096200fc1578bab1b4e365c2c2881b10321efc64a8816807f3a8461c803f20b61d4634490188d67053444b8293106e2264030889d12fe1acc552807b055e42ca359c9fd1ed625fa2c2cea10c4a1e5c2c283bb0a7e374a2c2cea10c4a1e5c1dd86710ea21aca180c8a510d21614193811b08fa053c2588301102a204c42948159fca358c42a4301864e046c23e84b10602245440a89231fca358c4924915864e) (q (ReplayFast.packedGroup 6 0xa345c388e7176a23b45f188730c0a23a43248283119a1d5c20583ff1082310446c47578c920a34184875697c70a3423a8f9c976b0a34326830d024a1d5c174840b07fe22744208fd911b12e1e457828d176a21cc5f18b8711d92f8e09282e717d104961868475065a04945414bb5a062242c1738e2111d92e1e30283231cd22bbe1848aee8c97192c6b18b8711da12dc25c8cb3129638440a4884111ce1d063a0900e970f192c6b188ed096e32cc5da464b9ac623b432582f7063a1a2409682df10560e9c17084b7131e30a47528b87165d2ed6474890d10e5192e48588728c230bd47ae4607863642222b0cba5066204962468dde823b153c70940458b5a3372000c3130cfe41a43038611053a1cac396872f17b22ed45b38f15179e30c4229864b024a049c09c86a3188604742b08045004600025d2cbe3052633822ffc3630cfe0c6c0598d2a87d312bc642408d80aa128c1f4808c869f2e941a74221844217fc7f443f38b720fca551c03919052a360cf81a493e327c4551823715193e6e3448ec918513da65398a2b03aa2aaa372c4cf215d199e7a486670d6914464ef82ab0b3d011e02385110dc93d964b781d512d1345e68b85f0809b07040e3804d1a2e3af27b0c68905c53d2e55a901113612a661a38a989d93126c1714e439d8628be53e8a6504122ae20cfca35145e3b24552819f14c9292651a8a2f92fe06a45524a1d956a390c51a43ed868a0d1c1f680c4925729244958a2f03ba2872495ca4903c624aa7a1c21916e13cf62b985ca9e530ac43394f0986923ca2782ce2f03093bbe2f785150be51a1625a86850c3a1ada54cc3451dde0312547c2f71dd927ce54789f313e12a3e54c89f393e608ec1148a8e93e727cc11289ee9ddf107c1f74a239dde288a781c3a51d3d3a8e0198ecb0cce19ca5c5c4b5089d2a867a48aa0937342e422341d783ae28d24cec5670bc22e2a493c9b9133a0794493499d932e07644ce4245848a288c75189e0802b005400380a883af29f40eb89b09e032b540f289b09a9b00146a64eff8062041a77ec0e7015127ae8398efd0482090c4f54efd9412092c522426d89fe09b277dc5091c053bd601981809de707644fc44f5807613d26aac4cb1aa91e6668684ad08fa1e6421080768aaf2f0418f85570f02195c3684eeb825a0b8276dc53511212dce26b8b729db31a2425b90028e1b1c343dc8b9a9da7088c0af807a9d9b1a3c5de4e91896612042234ced849233b273ac0b11a55399618b857c9caf1a3c7844cdb874a336a720c30d1c8132b65f68b35123531ae1848cac98d330c47a180fb14bd29fe29484090bb926ce4d98a3d03ae29fa519c1d1011e04c4251443d8c1e31a4635843c9443395c5108a95044e28ca510c2410456288272bcaa3144608d45464cf9890e194467c4e3d969630ba709cda71b2219e2705c2b10d4a19ca6f8cca902412466191891881c701241f380e30116031a6ccc2930536244a6c3c6170c0135f60b482cf1db535ee2598c849ae312042324d6b8a0a07dc136494b88de252a1ccc3990ab935660018d8698b7166c05283d095c32b8462d4d3d800a3562693c4811a4d34d61a280c513b228ec2dd83f49a4f254431486708f3f10143cf4b019e7a2c0221dc46f087533d6577833b15f5338e07f88be940f0a8407f860f140d254627e84fb088d1fce3f989511826029469e4ccb8ca2121463f84fb0cf10dc628f837098f7014c1b74c5b8e36142483d45f5804617d262ac40f074a35c467d4beb85d622525eac6ad1a792f2617c889696bf07040e3804d1a2d1b9e0a2815481331b9c04c4adb81c23d2a557c37300f50e6627e839894ef159c2e24a6d94ee29b44ce81dd134129b60f381df14d929de4d58a7703b62aba550cfad154128fe26584cd0b8528ee0098019018528363058b1287d30fa425149e986622ec436247658eca27a470989e704822832123c247147e28ea123cadb048d08162e18b9d040927a63b28e13047208f44f44b4785ae3bca4cac995134929ae26084a9168d267e4cf8a2303ae29aa48cc12d12312c2e1898bc8961340cc3db4b05862631ea483c323120d2a7e33f8f0282bb00b40ae4a5f88f6349a32cc4790cb10d36016834c931f12dc4c7434f89ee0d3a364c1ed0d912496328892494bb08dc7664a518ace428a526c0dd1ec120961a38824946f3bec0624a2d9dfa03124efc1f91ce91e5e259879693b3332c062499b9dd603121c2c477070901b6001806c86b312cc1ac498f85ee395a48ec47b1b3120b60528fca904f12dc8054825a02e0312408c4711fb51fce2598fa8869f00b41a746c18d82316c84a46ed8996135c329853f0dda18f23f5c02f1bb5057627b8df702b91f3e119823714a11f0e2598ffa8f8337c456c41a394b628ac0d18ac2834b1f0c3e08a23034a28b23e1ca1514aa06ac52e47c183462a7a3ddc27d146d1ce626687388eb7382c4f5474d933626b410889928dc7297c5688211139d130e1888bd4873b0c6c69a415782e62d7a087c4df09a22042062c10f02660e740a98157100e0e743fb80c51f321dac618876308e61fac1a1800b003a006400984c307ee0ffc1fc87fb0fce1dbc3e782a91c7a048407d805d195e0e6c36c85270c16198a261c157073a1fdc062810f02661fac00c801309861f9c21280cd0166277a261c8071f32) (ReplayFast.packedGroup 6 0x429633f843a83cb074c51a89b103ca075a7e3c10704893b7e20983a51f8d2bee18d8edf1b492446576833915f5217611b82430501213e488884f00ca2172488c06100be2442714c3a11c512c8e14d8b22a12721343d941e58dd6079456a507582ee4292675c64919d5418e731824484672a5c1198a34a0bf11dc2af4a99818a02f454c8a369a5b12cc6964ec7800a3b1a7c2c4091f093f8e21585970bd9063e0c782849e6f28fc62a4d5f87f614a46af458d85fa421c484858c9e5f180c5adc649052a2d6a763c3a91b993b1620186de97ff192414a8bfe8f3b1e743324e819b2e03126afc5ab0bba1e0c3a58bed1abd38a671482e096b30cb45ac8f7a96eb0c645ba4583813e160a6cdc0df1bb5361e347905e8d231a4476247eb81ba1faa694c25d1e5d22fe08088be9a4f16dc2d985bb018a13a21c6c4cb0719344e1558f3699bf0c44849425f88f6097a21fc509087d32fe20c8ec6928703fc4a14c3d87fa366a098c13107523c725ffc30916b52ade1a88cde95372134548c72f2119289e426872e93eb0a9c3d3481f9a123d1a12ccce11a25095e12b8259126d1f0e4a88554820b04143e1470f88fa3fa22c1c42b0b05099620085b11d01098e096868f0646207c65f8fe284c31dcc39a8c08849b2a6c5538a5904ca09841268263031a2adc5138a9113ea297438780288b2318942c845438ca2150c30c8bff2095294e1d082dd09d116462408a53096a30f42cb86890b21316e75083431872189425a84810ca22ebc6e0868320ea349c33886b70ace2ef415e8d871fce13a2229c48d08a5150e24086290a8619c20c3ca0b030d30b62158c5a968b0b6c5a282e08f0b12cc8318eb52171175e2eb8d290f0a124461650d7861e3e5a86acc031b392e961868ba4a0f333845cd4b2fa0f22cba869c5bb1b7d3fae3cb84b31a770e8469d4cab990a1a4c1d08c2f1fd52cde17d8b3697b33054133882c966f18b40968689096a3a841e18b3688a72f641968453195543461518332889b0fbc062435786ae11323a8c12d0ea1415e2129056a19f15ac2d24cb7996e09d2866c59b085620b40b885ed0a9a1bda6a3c64d1a8d31b6186864d18da351a3d0c54d0f41084610889c0a19716b456b50c9839e080a52ac19514a9431e1888b9b05122f5a5d8cb9b17623fea608c4b71821049614981249adb3ad41e783d106a635b262ac4af18a932de65b82728cf7103c68f46758cea19ec33c50c582ce05940df50b38b5a0c4433f90bea15f0be44524f878aa23e1a75ac5a11d6932ee1848cbaa15303a410350a58996151c79650a380c20ff44c4493f87f624fa84cc0ab0b4e3062690cd8b1a424222839c4af081e33ea690c657169d30668398c188f031454496878080b7016c690508986462cf2842cd8b20e70c8c2318d2ea0bf0c8c09682e4a0a707fc5518202a0872e845124d35868e34d25e8cbd11f2140ce2669018a023135c80850199b2e171280bcc1d1b7d33161498cc4a0270c24785501189ba1712805c0bd20110e4605e8390a00717142b383ce9ff70c241974ff1890a3fa62148b3899af0a4c66b8db68e3b16542a385f28a6321040c8c47b054e0c243248f0b066231ac5ad872b0e5e1c7c3b18c31050a38746db901b032213ac52e85310e393366149830d19b13f6e1868f0a9fa316bc05890948aff15fc3c94cef825a12c41918c57167a116c32b8d971a290f762d784030162176c1ee80d90af633ba7e5cbed0985122620484890e8a322276bced716ed322623d806119110e2622a83889f530c1c79cc2f50679359e2a781731e59290e1458a429a9f16542a285f29a67093c0ff4c358ece2fb461a46c1893a127c16f468ba03637cc815410182023ea434586c10ec223a434586c1084e2ce422d8bbf1c22053c42088eb166623b2680ceef0bde13d41d28f388d8304047d48fcb0d161b0459d8d63029e210425788e911da2334659847900c2359c68088ae97f701846a746c18d16053c42084af02023f2c7d488e711d623a45e084851676405469988ed119a23641fb867f0b5602bc6cd8d9f17f61b026c2c47906c616ac6c24fcb8d16053c42088e71b1a2cec4664fad97da3db2665c5d315591a2e08088e487330e641cf44f58be60f2c27a83d089b7121434586511996004426d81670012059433c855900ee06fa36fc52906c61b7a7d4c8e5029a21ca7cec499093a0f327bfc5ef1dde3ce61d385ca9e4f10ac2cd81711d3617ca49fc0b30c7d15de2bb893e9db3161c8424ea5814e3ce25dbcbb71ef907660ec8ad49c630bf476c4e139d0a377e7168a1c9b23108c7bf417d814e05f2695cd910ce51d5e21190528c9710ac18041018c961d5c0808d2a8da719443694d2b91d622fc663c4751f221efe3df87728eff027c663410191d611d47c8810110e60c743b58c310ec61d9c38f82f3044633944768bc1123223a410a864919921dfc718888882031dac618876716ce1fb423a8223121623b45e088e90c920a6c0804c838c920a6c7934c43877a081a5f1c2f902e620b23abc64b08ea22bc475828d0eae22fc82482eb1c4a35cc4768873211623a23abc4751ae623a45e08ce511d9192e25b864b0eae11d445f829305f615844768cb311d2192435983090e56309c38f88730502085448c4561861a0a4c23a8560976b19245c3c30905011d5e32588af117e))) (q (q (ReplayFast.packedGroup 6 0xfdc21e8b3b05ce141c35088df05261bba350cb3b1a1a141c1fb847d095e0a9c7c486ef11b9141e23e84af11a60a9c513833289eb10f459d84f5108a1e7442344f5811210f435084f507ee2cec173850719de24ea283c2fb05ce33bc15384790e862184283860f21c21d22350cb3b05ce234c46682a706661cbc61886a105f622aa27acb3908ce116c21e808916760b9c6c582fb127613d4422883d107e357c42544f5821624a427a493b976223fa494c74307fa141c43080ff14212186473848911d91d0e15388dd11c6191485e45079166122445c44f591a6235c15388cd115611ae30790e0887b02242578b3b180a165c213847d087a0e9427a443d8112109c0a88c0508fa12bc59d843d08b620ec45d88bd07fa01842cb9087190e20ac6c5810b11520ea4671846a887b02242138151180a11f422d84af167610f442388d311be0ff403088e90b2e421c643882b1b16042c45a83a901fe11ae235895c887b0b9c044842702a2301423e846708b6165c2578b3b210e321c4158d8b0d120ea4650860308d6042c1538507109620f442088390c8a03fc508843d06fe257a283c2a70216438446b8fcd11c643b41fe895c88d732c48724257870e1d0c05885af1d2d02262838089167622ec41d88c51b1a230a044c08904ae11ac6cb485780c210244c4438988120ccc85e852907121cba12bcb3b05ce095c469884710530a4c65442578112141c59d8257108a1e7641e8fbd107d095e1738b3b105243f415384af16760b9c84290891b16116c3208657098a0f9c6c3879d1252095c729479d854e11ec305879c9053235442480611be1141e0448c0508d7423c0a84089895e2cec23588610cf6103c1d28d971a1a11640a888bf16a203040448507147e315486781fb05f2440c15a88571646364c41448618a0e11ac59d8a2f128221844a28d8d127528be283846b118a2cec45d883b117a1224461450788d6109c6868b3b1176231c41d88c521b22fea235cb3b0a0e11ac33d840f1b2e343422c815116a203040448145147e0fa462a8b91059a28ba235c50716760b9c23583f71aae1d2646b88ff1096238c47d8c89054e328c3a44d579676141c6ab446b9676141c686846b1aae37ba235c53105ce01746ab88d711fe23b447188fb08d60a9c4a74d579b1e14c2494c8e7217a2332298c8f911fa240446a884909122382283c2e7180a11646ab815116a2030404483e90cfa24a421383a50a62343477484af16763dfc40588ff109623b42e48ff30c1643b428389909eff0b9c60284591aae05445a880c101120fa433e8d8f125323f449489009aaf14c42138b3b1aae37be46b884b2146238a6abcb3b084e14c46ab8d8f8cfe0b9c5414d5791aa212485188e08a63301422c84271a1a12bc59d8531074a2d440248d8f186f364c6ab45318a620c142cd8f7f09e914c66f7805d0b9a0b9c17c8cb1221243942bd853111fe33f44764531986e14c2872c3d11aea0f3c1d38e9b06be43942f445318a6223a261bc67f09561a8c61b87a2a21323f40c88848a20f013c5a8510580ee2a86025804f16a5267e550899e9e4722bc791887288d70fec2355103879607ec1e651019172042c5034af3873a22f24dac77f079d010e053804293030a844564829905218e44c08af301ae26d287fca07116d2ece5d981389ee70c2c7b950fd864e0542142c649050943ee7c08bb3206d3dce2c0903b1f2e123c7b94fad88f23312654cca915bd000618980009a3b16ac2018ee0800300042478e7097632ec447b4c4b8f0e177a404c8fb18da23723a3c2a715bd03361f480cc8d4303fc7714681843e0b92323c8c70cfe1a843d18fad10d9190e33f86450e8e312a19fcf8b117103f640482a71a3a03f4255860b08f60ccc6f8879d0e5a1cbc32386430a662f3c3b184390d42198c27683810d020cfa335c2a7120219ac43d499381ae264a5e3cbc70d4312ac3504df188f60a9c6f850f991fe16c446f4e7f80ca234a02cc05903352e462b38b90941f15b40f685051e09037606e8a0e934339fc4d0467189021864338444d868a0d1c2264e7f938e034c555496f8ada25ba6f7c00d1bdd00d61c980350ab239fc1c6496f8d1228ca263c4c712dd4276001909ca1ef074c0e850f3896e2a3a2f2c5e521e543d601c8015020e0d62877c08503d62eea263d0ef15550d2e1c084c706951dee341877aa1e714541f34e2f83a602a20c1c1830302133471746dd89321b726cac4991b29373e24d8dce96fb0ed45be50f18ade170a02cc3a500b128e630d8d2693cf280451c822913cd2806113823f1401368e2b98da2a1df03544e350ed80c2235a875c619174d43a686c88c69da33b440c08185055a18ac339485f8dda19ca42bc85f1c9a215a873c111028d147628e85ca9afb16ec06285b70b66318c6be8e56a1cb132c2e5455b8a2a13fc2ad4dab9b56071a33dc67b08b2365a871c03900820f4a4a4c0611291030e06780c2926b05a41d0473b83d62e82279c73b09e51c460d98ec2805300a438889349d530df42768ea8a1c319143ce5069906a01844424c8f908a01844684bad88de36c2000c001175a323c83443e787ce2d3a86fc4b11e7d436e2d690daa1bb223c71a8890a1b723ec2d788e2a1b3231430588be9de7133c26e85a493c3278477989eca13f00bc84f4dab805e36aa85cc2c51c9d) (ReplayFast.packedGroup 6 0x373a17cc2f905e62d840f288c88d433c0451a4537885617bc2f885371db116a61fc8a6f0eda2c82283c7a3195a1eaa27ac2e70249136e5b088c8849b11a467241e589ea079400088f283cb079427a84db049a0004173908b209621d42dd850711b5093612684db09ea16a400082e711de3dcc43a424d89b60b9c3478323025a0a4c0898309049918ae157862b1be913d626d84f505ce1a84818887a8d43136c17cc4751f221dcc39a82f88acb0c3c2b244f5a116079217cc2e71ff507960f284f505f2228a335c9f9157e10dc569465d82d605a46c346599122212481388f88c8f12a45e845ff852e378a2d4c0010b5113d600084f503ca16a617c889e89eb079427a90ae8aff3e643b987350b5113d67cc87730e6a16a426dc2f303ca2f22244c42b10a50e6617988c683cb12240f2839889130bcc235c00102a90e6617982558002056a0f2c1d3210a3d7406f80b51b0e09540f2435782660552194c47f06ad04865e088a2823f117c22d839881fb343408040af91f239344594089852e01948158df3024100060448fe9090a10a468682e7000202bc47482fb1fd21214233814b029e22d446288791b6230c4397830f20cd02be04484291a1a03f40008fe908ce116c0a5814f095e2cec05788bf115222ec07f860f0542192408f40af8d120b9c153846b1b020c1c1608c85015e122437d832911b1122619488ac815f21bc43580af10e511ae2358489115e3c6447644898912183c36d88b889131e547c688b888d70a9c173886b10e611ac43e40fd85f600060448fe9090a053c2148d0d01fa000447488fd116a346c46240018112053c07e8fe9090a116c0a584291a1a2cec17384890002360418384f51e4622fa000c4db117e21cc45788ed0fda1fc400044db8956182c59688b9104622a2244c639021623ac15a90fe81fb022424480fd1fd2121422d814b029e12bc17384db0d1e36041608c85118a21e4298c8df0a0f0a4c19444db9fd212140a788c51fd212140a582e710f223fc33f8313073a42fc46f85a70cf503f60448fe908b210a425780fd0a0e03f424480891fd2116c0a5814f0852343459d82e71b020c1c27a88bf10e6136c46c44f58c1613d445d8d1919f913d6153864916b103f624480890296053c2148d0d05ce03f445f89f511d903f607e8647119103f64fa80fc891302247f4848511fa02242148d0d1fd223ac22c814b029e12bc173848909ea141e33d83a5083616f45a880df1f420be47df44f58112053c0a5887b05ce231c47084db854e0ca2244c66b0c8e251a1c4c92f09ea24c217fc06108f20a9c1c440af8c9241da044c089090a0bfc19b833b0ec22cec6cb80c509b602bc257848505ee05346cb84c507ee2cec419884b107a20fc2ff8848815f12bc044848505fe0cdc19d87611676365c06284db05ee053426283f705ce1224179857f015e22b44718871051a0c6467a40af85ea141c29386790c8202bc43e8531117102be1b184790b5619640579091212919664358585851a2a922bfc8dd10ee22cc298c28d1b3d141e0308479187a325c43e887b10d21d142d587871dc1122646a88cb11ae21bc33f80af1a950bfe044815121160bfa1c2c5af07bd0bfe2838089090a365c59d82ff119222f445d883b11520d8c23c80610c9a16146a142ff85fe141c044848502a2365c59d82e709121d441c288d71f9a3eb21c2c385107a20e4420847901fe33121c2cfdb070912263b08b3b0911141e0448de905fd122646188d111f6323c23c8cd885ff02243b084851b2e0bfc17384891076212c859884489132cec04484851b2e0bfc17384890a0e232441488d68a0f0b9c33f83851506361445e4489811212146cb876105ce202446143859176325446542ff85ce231c4708c6d1201022659d8089070a103c6cb8d0d08b60bdc28382ff0912040447e88b511a6211c0308d108a0f0cdc6c04489870a02242078d0d0cf6169c17f82f70c72042c080833b05ce281c45b88b90cfe2f1c6b042ff9b2e11645a884af081e053468683a516760bfc78d8d9b1b9910f6602838788b62efa1c2c08916760e14469884711be11e403083fd06c6053443c80af0cb2354407d8745070e0d246dc810101fe0bcc45a438581120bdc1c2847b011210f42448507108a20fc2948363066e0bcc34788390d9a0a843208dea8a0f141c6c688dc8a0f05341fe84f50dbe21da27ac36307fa11ec0578d9f187a354432e8456891302241c2843d08f62cec2988489108a20fc42583630c8a360c6bb4489829a122446e88e30c8a42f417989808913122443b82f31b3e0a8445944898a52122461e887c887b11ec59d88d111aa20f4465843d11ae0534437833705e61a3c45586cd0d9e0a8430686410b4e15fc332443d8c8a35dc3d987b50ec61e2448e8d1d11560bfc44c438581122cec6028427066e116c23e83851b02040417b847b087a212441f884b0956182c1b18d38887b040417b82e7087a238447190a505e622b221ec10105ee0cec1fe82f30c72042c50690fe870b040417b88d50956182c59682f31155022659d8089087a0e1433d840f074a365c686815108b2116c5a88145027a315c3558f36870b10f459d8385117a22ec41d88c51d8a230a1c2c15109ea34341fb847d087a12bc59d82e70a0e2114423883d107e14a41538363070a253a283c4f51a1a)) (q (ReplayFast.packedGroup 6 0x94645c8d7311fd08be117804306060a1c445887511e6094447a422f80860c0c17a828707ce0ab408f822f10fa106443d422f845e242c480422f84a222e40c68315203a2444812822f0e4609fa1f3c04306060f9c449888f121a219a1f3c04307ce094a20cd02b062e1c946dd405b80b6222a1f3c3e710f221f481583170e421ecc69243e78952242c47f8bdb19360a62129c8fd1202243443d42518cfe2f7c32687b30e42324a08fc8931216219a02dc05b11e1044e424868b12010306322868480b721d4479811f11ea1c843d98f6c80870c0c5e08253056e208c18f825317820c0c15b82f51232093c347814900b61b3c4a580430b76166c103809311fa23c442388df095224c2021c31f0d1e2f041818253056e251417a8919049e09440968113210a052402d888f1b02323432b845f08b61b3c69083e70182010c2ab81a08653099c134824f18ea112a129c31f0d1e0c0c60f805b1782223c2c6887880b70bd418f890917821a3c181832900b6246464682b704a6093c36781490b4e19646be85bb0b361d5c103850d0a4e106442188db07be233a286c5f3077a143220cc101094e1064442888720d216a232cc05b025a0c7c6c0868f0d9e0ca484286570c82117c22d814905ea24645e08303056e093c12889450226323408082871a420f9c0608c85094a196402185570342222a2abced30cc22b6a021cbc10d1e0c7c17a8f670aae010c4ae4659964a1dac3b18e190cb119861aa839680b7016c0a94419820211b46738b24823f0a6443a405b86522f04347831f06060bd4330805b0f321b3c6c088d9197a15742ab84ff0f022e5420c820701ce047a46cc8ef0202342c47c47998202222c68588908cc30ca45e08e6886532f04181832910460ada194cbc106060adc02d8329130221dc3308cbd12051986433887b09522a4a194cbc1063e0ca42ae458d862a063452c430385ea01f4155815f060611f4256814f067219843448a8b029a1632330c303067201f40a782ab05620bd472982db039e1e640a686610deb23fc43c88fd0a6a211a330c4ad08fa30143308f4110f919864268fe50f660fae5cd887686073d1418182b107d6198447f88fd16c223c2330c30307d6057c143866111ea23cc23d8a008d0b3ec448e4661850e057c18183eb0c9211cc18e8d7312020c5c7238cf519da1a121f5c07d09661a3c18e812d00fa0aac15884a302923944367908507d62362181c2b10cc2358c4fc866100fa12d434483031ac60a1c32486f511ea23bc23d8c2919ee2e6a37acd630dea21f403e84b50d120c0c43b8473050e38c43018f571c011bd603e84b50d120c0c6b18287121623ec37a816311ad19860af82b10cc227e414389f510ea21ec43e847514030c5c26449f991fe21e448588f093eb27d44858d73120127d647a8e3911e5198618f89f50562260443c898110ea01f40af828710ee21ec324860d095238cc33083f707fe21bc438847f06ce2ada4c0c31f1e811e6623e84ad05ea053434789f513021b3c6f290188d0b297c6108c788b1b260434290870b1a2d140f6879905be08b40978d591dfe33c41b78e4503851e6623e8b8501ee003c5cf8e450f32070a4fac2f5121234d472b89f5084e1c724facd351cae1c742ca81772152054a4c0ce4b16e238fa0bfca3b146d016e179831f0d1e34d460f8d811e7624244a2846308be195c32a8d2702a616240bf820701be039c02d495d92123002194c47f055a0aac179855709962544194825118e90ca62ab8b930651253e12d8c14927728dc072893a8c4318847864831879638b41e646ab88560bcc0528f53105a166c0b888310d5605cc2f98eef06a22b8a4a3c35118261eac21286191ad9191e23a8646928b0bcc7a1494197e2153469540438b4235d4021493b89b2137c2e183ec84cb02c413245998b323262498c40101622d5a497c2f31d49036e05880da92530cec55a48eb8b9e2b1a308c3211ca21b3c2dd8b2f1df2184246ccb2f0caa118c22d84b311b238fc6ac8d3d020e2e5c73080c70c7638141e948d988b619545c748619906062c142419b9b4e153c796850903123a8c001819b1dc918466c3861112312026240880890bf180c25a8cd48e872764179859b014a05c421585f31dde3d4c4298ae306a60c8c72b46ab890218b435584890f2e12cc3a18e3d16963ac2429c2f31e9d20a63418c5290470bcc48c8f33177e094c128845b1829202685a879d1fd506b60d68a348fe7356c40d47278ed61d8c14d8cc90a4e1c9a3f8c0391da11fb629f885e82571134095428585360a1211cc23914011eae243905682fb0bcc0be47a385e639ca338c64f0ce11e7632790ea8f0b0bcc5aa476d80022f9a13bc2f304ed09e6179827884eb0bcc13a427385e609ca182c2f306091d260008c0c83eb0bcc0fa44d589aa1e12393c2f30e4d1d160e98e4e8263005c098474385e62f62034c0691a1d1bee1798c6882af0bcc0ab46ef85e63dc20d3c2f3196d0476158811c808f069c02342dd8d260b72376c4250fe51b7e1798f7483cb079464f469185ee3e6a2fac001156913d63768de485f71a44352867685f318b408042f385f6079600081e505e623ca0f2c2f905e6079448042f989ea0be21ccce6706ca2c942fa42f987320bce179800103ca0be447a42f380020be41798d8f11811aae2cd80a50856) (ReplayFast.packedGroup 6 0xa2c45c42f9921621aa11cc5a9047101be4c7806e844b243443b41a7814a12cc4a3417d951a3b04524406f85ea015c0a4857900ae053c112806f10ea23cc4778057014a2f0447a867f06361e941ce87b711b61c2c20983a5027231640558b43035a03b40fe817d02e601e2037c5350bee12a402b814f0a6a15e40528f53044a010c49d84751f221d9c3b48bed0a660c0c0b98bab03fa163c0e6806f04ea069c17c406f82e6086c10c806f20510c0e02181870606242c1f5430391f6148c3cf83028af314d402b80a51ea6053c11285790fee22c447a88ef11e621d433f8607020212cc3cb87a506360e743db88db0e16104c1d28139026e02ac091902d1e39181e0b786070ea915e629a85790bef21ec4808bf911f115e602b80a508ea3e443b38bed0af221dc5cd887c8af311d47c8876b18621d9c5b3890b1172420c18a8d4311c604e402e8413200914d65e08224832b06540d2452586a21eaa291c18d052e295211dce4d1171089634582250a3627e2112c057029e08ec3458225008623d4479833d0cfe0c1c3ab423b8d16089402184b9067a0c1c11d8253030e15f4393423b860e11cc021823b0d09146e0a7805689930c5411dc4730df61c1c3b58c24844b015c021833d060e053c112868b116a08e643588b1184622e2112c057029e089434589f8844b1a2c02b8043067a0c1c0a78225120221ec61188f2844b015c021833d060e053c30689f510ee21f454f887483cb27fc11c823b044a278a0d4c0ad016221c20abd0ab0ed9017e02f90c280af3d1402b41138e1a36ca082c47b05421322057c043122a0cf2036ca6712ce06a450d405780da044c02b817300862f04057853480db14d4089805702e6010c03640af829a12140828e6e80af14d40a68057109222dc43d828d1b661c1c6188adf1cbd015e29a80010226010c7998057090a053419e80af02e604160ab8d6702fe12140ab81051671055e29f9044815f14d402b87610a6a015c08980430fda05340008f3302fe02bc021879d1a1a000419e8f33202a1e5c08285c702ca3fac75a83a109d2127c16a8578815f055c02181130a6a015c000833d0fda3ccc0a6817f090a2ce4082817702ca40542e384af021604040f28203075e3c7416880ae83cb010c02b853500020cf479990150b8e042c08082cf015d055e08985350002010c02b833d0fda3ccc0a6817f090a2ce4082817702ca0e8425790150b8e0ec425182d102160404057c9f3015e432c45c4105895e00047968549020a081c0fe83af168d0416257800107820ec40ff816905aa3c7202bc0430a6a044c02b817300db01b483a8b3b2156148c0f2406d822605cc0218b3b00da11f425681051a261f0c28b851b220a06fa036c11302e6010c0ab8eab00da36ac6ad86df1755055e0b981570a4739e43f9436f8476284a02bc53500ae42ac02b85350002010c799822e80af214429a814d008600040898f331046148c0ba86f508fa0dbc6f285f710322a840e28d9700ae2dba291c8230a6a0534021800102263ccc0e08f2d0a46149427a88430de9208e4288de70a6a053402180011e6612bc37a847d10451bd637a81009047397449b89511ec6003c67842df87422ddc16f801e8deb042c31c86f5140e208a428cb3b0a690b7e16f821f1c51208e31c86f5104620e4599886a903301dc40c436f88fa397449b800f01e236241b781c49087397449b80f116a5208e88088fe8f3311b42dd47819b761ecc3b18c310e422182393c8ff08e61c9a2c6c3170b1a39523bac27901ea09d2393cf990c921dac70787268a6b1c940a94113822614d4448472580860c7479c453582261c940a6883510ce1a2c29a47579a921bec3d947258226010c445868b112619347d48d3e8d9f0a6c6fc45358a6a224a345c2f50d15044e17a81128833194c24390408607121c46b41138d16044c0a683030d9e1064603887a8d9f21f40c68297062a36cc3838c310e42329c80d41138d160f9c08984190d9d044e23a81128d9f212c19489008d17010c799468590ee214443e46618d1e2ddc17045bb8c8a182c7da8d248b1b11d423d88f0820b11f4082450d86722ae2194c4751d0e30cc7c843039092106442541f9893e126c1e681f9079506b61f783f106da2e720c3c11f1115010e4c78042823316b447740438232053402141198086053c18181ad1782046444988351db6219a08cc303008606b41568485032a2f0419c82f5050e2cec2578b3900f6061c08081190b19061e3cb8187034219643368446835b06b4021832921560402194c1ad0b76010c21a822e856f26444c3843712bd08be59d84270b3612bc68041ad8b760c0c15b8287065204040d689050a1906b60218303056e0ca419c830305ea2cec257807b0aba08bc4bf81ad159d0ca619c804305ea11f4686826b065219661dd8c42845f093c37b86c1045e0b6a2ddc0430672360422d8c050672360432b845b05ea1a3c367804306060adc6cb8b4f0b8a0b6c2b38d328b1b20d42c68832823311bc089805f08de046434588b88b530c6c4354557916e22d471a88b88a1b4374449444b98c63602117c1ed03d60f4a021c22f00860c0c1f3c8f511e61064445422f845e0c0c14383e716c222443ba87230e023a1c0a4884887cf08bc02189010606224c23a8f910ed630c47438149109509fe480890b10f5))))) (q (q (q (ReplayFast.packedGroup 6 0x227a118c135007e08c444f8261114609960a4886912162f044534261826a08c444f8e11114a35cc7cc88950ed6143437d4231829e00fa09ac135113e08c445184851fd200fa118c897026a099444f41358532229c44b81350462228c130885511490a6644b81350462228c13083f7007e1a3c14c889b21a622842028321113221a41d28cff1baa21fc2de86ed113a11a414842998d1e098445287d30fa20fe41ff88991142121c2a68dbf19f237142db85b30a860a1c601889d17d62fd2130c7d30fa20a644508591113a0984592429987ee00fc3e987d107fe1014190889b113221a425b83a5090e37548308c59197e169c44e8ed706a62f847fa88a6846304d444b82ff072a0a6445283211142229c3228e471ef6180c7e982a7065a12e46e58230872b0e54434832315710e567cf889685ff225c34a83050afa229c14c829305fe326c7cc4321807e0ffc202889b1882226217fc919042a430217dc2af05f50a667cf8868826b225c090c47504c2130208dc4a91e6100fe41b803f113e04d444c840705fe229c18b8121112a046c14c8896823742ec19088a105fe229c18b864d106e00fc44f81351132101c238811b11461f4c3e883e70f5a19fc1ca43e78642228401f889f0236228c3e987d109520e562c888a486430bfc4538837007e227c09a889908e21d02090c11b11460c8444b82ad05fe229c18b864d106e00fc44f81351132101c23881211752227425387ad092a19fc2bb88a510d20c746a0432185fe229c09a88991fb620da17fc837026a226408d88a31782404c44b429985123f7209ac11b1146121c14c88970f7e04d214cc11b1146121c090803f113e20dc09a876b18623a1c1ca887e8243046c4518651114e0c5c320803f113e048441b829910d20bfc44c847120b22fbc3b388a517da1b0c33e812d102d0bfe08d88a30ca2229c18b86530c9e190422d81210fa61f4409a876717da36ec3638b9b114a169c4508cd30a9a105c2f441358236228c01f889f024220dc5928135113a102c1a887a111410a6608d88a30ca2229c01f889f106e411c05687671a962c9482c867f113a226483088a4823700fc44f8473106e046c4348db30e0e2d9c3908767053241648078f9110fe226445088591149046e01f83eb217600fc44f811b114e337c44b411b807e227c1f5889d164a1dcc39a908d064100fe01f883707ce228c17f811a87cf4054090403f807e0f9c4348523114e422c45184c908da182c5ff4523807e100633f8ba487cf04841f3901511450f9e63e8836826b30ec800905919222274452889920c2228a090c89b026a229c090889f080220dc058829307cd100641b889f080211d4260876716ce36cc4348321912e0c8408d83eb201a228a090c135114e20dc29190fd112e046c17f81208a47053444b830904ca422c4514265807e11ec264860b16b504d644d8837016216c4291889f026a21a4132814d174a225a291c40108ea41f46794265891a19fc01f8265113d04d62d88135113e0e7433f803e8a3710041888265091a122c73a84550d710f9e41b840107ce33421f5c837113e2f741f544c9913a132444b82ff029e20da264c89d08fa12b454d44379b521e543d9860318623ddc49b42ff85fe0fae0b1889885ff0fac856889708fa12b401f82a7086e14a420482ff17323e1434c8c4a886f42ac45043f3a1262f921f5c3eb08fa12b47f288a687d731f444b831f1e7611f406784ad098a04cc63789da87cf1cac399874b166a3aca1c5c36307f211c41c58e9284633f3c44a88a708ea0924118830d0c9a38246db430395d62b5a0f7c1ef1c190be617c8ac31596174456642f985f217542e98ad085f323ac56242f591920c6c43642d983b627b421b8a7084a7079c56a423b8c16184c45a408b8116023c2ba84a2830f34242158fa50be6151c701411d8966028c7ca40c183be29f2057c2d9011e128a044ca250e2e24aa037c25d129d016e5b5873e80af34244dc404da08624aa021c72500b6146c02687f50fee061c46784790086222c044868b11e9010e021806f0182015c0b9854f04763aaa02dc0c105e6010c02b806f1e66013428d8e1117c6016a026c72500ae01bc70880af023a201c401818711aa0304179847500863ccc4808089023e05cc2a7804c84772d7c75e418780de015c0218431128102be06082f300863ccc0c3887d08ea02ba0c3c0c100de015c08e881305e6010c79984a9060e146c4858bdb0ece2d9c09c90830156238c1f98d67032e17fc0c3411d823a030417980431e660f9c060804310fa132447f40c18182146c45880430b090306060868b11720304485872510d5030617c806f1c22010c17a8f330e4a030408e854f1b4e1fb411d8ded0c0601bc70880431202201c43d85891c0e1e74080411d85ea1c94021806f1e66384412940c1808601bc17c80c11b4e3ce43018307047615ec08e8301895219fc283869c8477010c03782f500ae153c79983011fda17ac075841f04063abc772411d80ae01bc17c80431c221fb417a854f1e5a369c2848ded1e66203411d810109021e7408e858909d203a486440c185ea1c940218f33060621f4060887886070c0c1f3c51b0b190c0e17a804300de3ccc708851b13ea23fa17cc68b05f201bc28d8e1107cd0be6392868b023e0fac181828b05f10fae0218aa48607) (q (ReplayFast.packedGroup 6 0x8fc4f040458086249c01f401794d23bc451a401180fa1f7413d87d70022005c0228f8b0f89011613e81330219005e195827b002212a400b82e70fae011414487c50ffa413c824829908e2202c3018cf90fc50cae0b581691b0e00443eb9049101504360b4816b021a202a13ec4a908e6190a126c475053a2fca086cd870f89006e301864680230044401401780221f5c13d8909060e05a40b5880305d6005c4058d870d1e1f141268e70802f0bac484830702d205940864011868a1f1432e8045068e1f5c13d801b0012005c008880b0d1209f4144830d06561ccc59a8b2506861b621a3c3450fae09ec3fe87c502d205ac1a38d8710150d1e14f816902d61a240968f6105ca0b9c1838fde868b09ec1a283431f3e1ff21a2c27b0fae011434487ef04fa11a482743439fce30e2086c50709521a8c2bd8166808b1f5c13d8045021908b61888bd709850116175816902d61fe402287c51b0e42cc405404589520c3c86b80450aca0cbc091880b08d22ecc34787ef016635ec3f4410d900608b4086827b1016242c3e2422d821a05a40b587f90fae202c0968f6105ce431a086c10d04f605a40b58d871f3e1f12086c7fd04f605a40b2801b0012005c0b580110fae316c6c3810d0db21f141168469094e0b9c2b2427d85ce0ba42cc803e84f71fd43eb816502d6002400d8107000208b2126c16902d6048c17141ff825a3d820f2cf45007d07463e7875a833307944f3418182d205947a98e49007d059e0ff892b007d01f60c082f703020cec03e8199101e05940b38a8c833301f40af8043218a066400480171df906660b28043007e05a40eb407d808600fc272816902ca059c269816b03320d0c03e89a31366093413d827d046a0ac431b8a6280fb066427284d3068a0ac403e863703a20f247f39080868b06640218009002e3bf486243438302059400d800902d60cd47e3427b82ca059c0e08043007e139427081690012134c0b589271366267c2d2822704f608ac2a78637143109360b4816502ce05ac4d189b304fa28520ccc181008600fc12687cb06760662126c181008600fc19a87cb02ca290a0e8c043007e05a40b2801b001205ac53489af046e041c4f0419982ca059c0b5816d051629043dd8a168303010c01f816902ca28720bfc4cb1259043e24c8c80818b002c0b489208153341c0c080390405007643b8019921623ea009c29b0731002e009800b096a02a400c800b021e1fdc6b1880d121a007200cc0190026002c25a80a99a8a1f1a00cc7df068e002c00980190d063d54091875f00390066099801902fe00640998a2d02a900664cd800b80260314005847d1b2d002e009800b096603141a1834700320f34209815a8033006400587f7003a11ec06284df068a13447fb85a7100e3e443b38bed1ac2203431185a5014a056a00cc00b002612cc062834319b6056a005c1d10086002c00c81990152053c3fb41d18086066400980c50686002c1a384df068a006426880a909660e4466d87c70b4a242c7f7880c8333004c0628343068e137c26884b30729043e54580138332138c08784d107da18d426c80130ffe07442aa8e8f162d074659d81d0833307441a981991dd107460e88416803b043c3ff401387da043c005801d0032004c40387ff0c161b620e8c7f7008600fc208824d03a216043fd41d18086137c26883ed049a1694021803f09c6043c26883ed0c6a137c00c8b19103a0bcc0e88320849b104427184d109ce09346938f3a849b0404126880c8823201c1f6c46d07da1044087880d0ffe1f1c48687f688db10444cd8a2d02fe0fb623680430032137c17b868907d911b62368d5d0fed11b6208800b003a0064009880d0db2043c3ff87df089b32745924417803a004c00580190db2105c3fb441188221fdc00e80130016006436c8d63082f1f7c59287730e6a043c84687fe8823134426c80c50836043c20885550ffe3a3c567441189623c821f6c1d107cf0c74775419981d2037c226410f821e0f9c0cc80c509be136420983ed1782170a087c3e70332031420984111e22043a208c199018a0d141c8815487eb25e41c08abe87cf1d840cc8e150fce06644ec880d0332276454c87f708e2386c1f343eb88ea330a0ccc19907d612140ad43eb9d0206640ad41e383c628d20ccc19909be010c00c81d109a20fd42d283ea87eb2f040cc895902fd0fae021800b003202a41f541998086002c00c80a9018a0d1c26f834503a206644128a3b08220fd20ccc4df008600640e8800b01520c741f584df008600640e88bc100161364268881303120664158819a8333031400584d9002601d40cc89710992105c2f3846c8993004c26c8199001601d41f68e17133a11b60d087bc8823178c1f5c043007e002c2688203124e0bcc0c443e78daa1f1a1cad03d079a10442d2420394da080c01f4353818a0d0c1a38f6e86432ad453e81dd15a90c561e08b3885ff0c3c43542a1874e15ac1e5429986162f12132c473176e3e62130c2a10c1a1df2118c469094e12fc3b98735061a30220c5c2eb15d904d66ce904b0c5628e201fc03f112e0c2409a403f807e371c18a813480db063403641358462228409a803f029e052444f886908ea4094811879b0e460984451864914be0d9465a8cc916520a1402e887f0a4e21740c58f2a84c300fc09a814f04ca) (ReplayFast.packedGroup 6 0x376a2c2c1d31a0d15f60e98dd88af3074c370457783a62e822bac1d316d515ae0e9857489cb163c01f41f783ee00fa0bac175007d06260e9818883f707ec01f42fd85fa00fa0f5c1eb007d07ce0f9803e814f029c01f41f183e200fa0f6c1ed007d07a60f4803e839f073c01f417382e600fa0c2c1d3030913462cd803e840f081c01f4201840200fa22fc5a1007d05de0bb803e88af165401f41fd83fa00fa21dc1d30b490c160e98304813b027401f40a1814200fa0e6c1cd007d0f9e18683e711660a24198872f18622eb21f3cde906f7064447b435b880223ea18dc5a3007d0c6668680010c4a24f47504047808e21147f888ee808f21140b688ef029623dc23d88c3054e23ec43b864506261e5478b87930df238747718ba309d6008c3818b7508ae0dec02340a5814a00fa178c70f11cd05b6477814d11f605b447c867f029e2114178887682db23ec25883191166053461488770c061c0c703876311ce2ca483688f6807b010c01f803d111a05b451a43198ff2134447b84b1029a30a443b86031bf90bbe5e18d4d09662c7a16ccf7d1bc23f52156cb2520b2239c83088d084c31cfc02b413b92d6076c4aa403da1e6010c01e82f70a1206140028ecf007e1bac7a5403d80862dac4a68505030a00f45c5800513be0bdc01f81010dd604ea0c1c183156504ee3ae813b1565060e33581e7132904ee16c8994826f1a241f340a9830602a208fc573065504660a788f5023a0c6c0a788f111e623bc33f8c450f621edc5e7870b023e0bcc08c411f8fea010c01f88b105de10ec63b90210202180c252848f09021e5c7488c151c7e04ec1ad80f120b602cc27288da8233053c4798043007e23bc2c0867f188a1ec45e787b70e1604643da87890bb2149c2ed83f70cfe0c6c021803f073a04dc55a813911b6123c17780ab074a0fbc34e88b108b2117c30182ad0ced04760a7814910e904161308149023e047433f8105029e21d423d856b11160aa418c8c671c6a333430181010a5e304c467456b85560c643c0411d829e23ca005c00b0239069e00581a685bf002c16f45658016311a225c00b08950bee00582fa8ab3002c4044537801614da1b0c00b06c1155600589348a87002c76f45358016439a291c00b202d143600590d48a0f002c71444f7801634ea098c00b026113be0058a5289d3002c75a44e780163faa272c00b1955138e005877e80d3002c03444e1801630ba26fc00b1c1513660058e5689ab002c6fd41038016040a269c00b0c610446005811089a3002c39e44c980161af2236c00b0b91113e0058f1c888f002c7f944198016368220bc00b0d4910460058b7687db002c6ff43a180161a1a1ccc00b18050e560058c6286a7002c60e434780160e821a2c00b16990d0e0058b2a8657002c274401f8016007a082c11f029e23cc0a788b1062e0412130c14904c10b06005842b09663f22130c11f1cca09fa128c6450cfe098208fc901029e23d408f814910f9047e32d825109522f6c3b58c310266196c52f8d0b01f6040465788d70dfa047c155872684c30bbc13042a189a63eba14cc00b0cc109ee00589b482fb06740be422186e61562083c22104f6041c016830503ee0bcc83142218442041c016830503ee091416382c907863b9a0a0c00b08ca425c0a08b4884f7041c016830503ee27aa110c107005a0c140fb82f313d609140cbc50120b9041e1798107021506560ce8194820f041c13d802d060a07dc1798671163a0d12083c02d060a07dc17981071cc22c745104107805a0c140fb82a10442135c016830503ee1684259827b03a60bcc0088a21058e03d40cb82c107660a640838af515e20cac0188dc28583002c26b8f1c844300b418281f7000212cc17983af0542288407a822102a90a862fd834484f7002c15085150ace09ec179801109f22dcc274427b80160a8428a82f3002213e42b384e90742195413d86cd20220b0415e8d7b0c72306a13dc00b05421454179801109f2159c274865504f6002c150851505e6004427c856709d2186408542a185420d0c2fd802d060a07dc1a2ca35154a089c54b43438542135c016830503ee0bcc51085fd04f642847bc432b948a057457842a1805a0c140fb82f3163a2884005802d060a0bcc0088eb50a2e07dc0f88e61207e110c27a90710832067c72182c3058235ec44680010946222c4438885075e436c6154299888e120459141c9946a2a941208ad8832f06740cb81a4805b002c0218ef3007e0bcc008802d0a0239845ea903f0902159c2b4856d096613540eb83c70c7641ec1e383c105e6416c150402d80860a640e4832b068600b4607856d14f90d0e51082c705922e0a016c32b078e0f040e4829906862a0450f8a85150e00b45444343876e0f2416582cd09450cae14c8043007e0bcc0eb856d05960b341628c0f0b4a28843398503065612cc08088b7179a22d2195ca35154a2b0456784a3005a0ebc56441c98532010c01f81c903ae0f1c1e4886305e60cac01b83431826111c748810708b63de400a8729177e2ae40a480e7038e2924482434385e6042a195c043007e07240eb908103550a660218ef305e634246b5829903571f04080402d89ee00b40d5837d1bee13ba14cc4b31dce3984227427b974e042a11fc00b10c616942708567202d0436021803f03be42e453e407d946a))) (q (q (ReplayFast.packedGroup 6 0xbac14e822c853f052c259829f11ca052c460867f1a4622c4087c14b0032230426187b90e6a0c4433f8ad70b8e0e441b685c313d240ec2b3810f014a1a8a14fc019046230d425284970976400445d83ff182e22f2128cfcb0ecd08c623a8b09098507fe0a58149012e23cc4808561118d04de2e38a3f16e60e447d0836d0d7a13a204bc0970bc603e400c85c721b62b5a04bc0f9026e033c0ff85b304a21a241188a7d13622b040ef802700fe20ac56a8097074e16542ec86e913fa13cc56c425183fe04dc31180391e9507fe09b84b705e61a240ff42318bfe167c65041ff8d6e09740ff413783ca023c41541298252236c1fd88ce825310141ff88ca821f2304151888a81f310ac07c810f09a202940768129021e05c438d81370d4a1bda0c2c4e11ae104de08780a502e203e421580ed06a21852094c1bb0be5043e07c842b0252165c08780ed1f4a1b742d985750f0a04da087c129021e0ed4415410f885604a42cb80f90462061407384b71c460f2c08783a704a21aec53082f30312132c27f85cb1fc509460b285ff04d2134c29d82c11fc5061625b8575030a07d40878f2482530524094829f118e052c4798251046d0a7e1828129029609c413dc2ed156909c626d88c084a30944463426784ce09c4479906b11e909c623a82371f221dac6188dd284cf230446488c7117a22ec23a867f07f229aa128c2ed120215844794237824a2402118c039006603b2094c5a1025104de03986f6825305241828c8c81f302d411b80f9096604a425b813701be3e9410185750dee163c6c8413782920c12094c0f9096605c437b8f87016a02e40b281710082007c07c84b30dee142c05284b7017a1c6c179813704a2080c094869d085612247778f3c8253340c321857309c103e607c812904621aac0b8849d0e3605144a2423181f204a4003821d0856061427f85f2843b14140c284d0825310ac07c81650172138c05a801f008205c41e7858505e602d413340f9816a02e4215816504e203e400f804104f503e60b28271085603e42f6853b09fe04a413e83a70656127c24e80b50172001c0c48145055904a605c80b504e205cc0bc8165003e04a404582f301be080a07cc29f04e202f405a80b90856059411882b105e605cc0bd81790b1e007c10181370bd20b042e5832b072a0d4c710821d01f21802160c53b0a410ac621582711dde09c42158231030e05dc05e81650b96051426c42ad85be07a4340429f84e2192a13ec42b0d5616cc1e54231816a02e42b8856f046109c605a823789a219042cb82710b3e08da138c0df016a0bcc26882678c823d2a07cc2711a5203e2128c271124603e211bc149060a3d2a118cc4f044b059400f84e300820f3209bc267049e03e2023c4ed06fa143c3bc403d93fa2a5c11b8ad8803b2f2c61f400b89663a7420f83a518b23a7c1a382c100163eaa00cc137003a05b400c8101094e23ec01e88b305ee314447b829b044a0c5c02387670c5d011e326871f17da0a046a482150cfa318201ec01d02da006408088fb0446042c07f828d094e19344a188f714120ac401e401991f600740b68043008e22cc00c8877046223dc12888f9063a04b434482f71eaa023c1704231803a41b409b4019803a00640b6404791f600740b68047121621da023c047026f00740b688f916c223ea023c01d0c6612d41798043026e19cc6e4401d918623ec156831104fa011c326801d11ce3c3c14f401d855a011c00e88f7089a23ea00ec8fb055a0c4413e804705de007459b823111cd0bbe47d864d055a0c44023829f9a7e23e213ec2ad008e22cc47d82ef11ee09f447c829f08e619147238fd31772199419688e70d12217a177c8b311f60bbc82488f885df23ec156804705de22cc18c8bf511ce30e407d845304990c6645982e903c90bbe14488b2855b0a4c17788fb0622407c47b83310e561ccc5f68b35055a246c47c42ef91f623bc1778319080223e218cc31906f50bbe47788fb11ce0d6c1f388f883a7074c177426183a60982054c1d301511af60e98b78847f074c11f42a183a60a820d3c1d31cd5022e0e9808a80b7074c02d40af83a602ba0c3c1d3030d00fe0d3803e80af074c02b408983a60222026c1d300990b7e16f803e83f307e401f46b9925e00fa117c22f007d1aae616803e8d4b1aac01f46598cb200fa021c043007d066e0e9819a8d47214c01f469d8e8600fa34ac1d3213d1226244803e8d17074c431468783a63a2a342c1d321e919de0e9909c8ce7074c4b7467183a63b3a335c77b007d199e0e98ef28cc3074c7eb465d83a61fc232ac1d31785194e0e98d2c8c9f074c40f45078a0e00fa274c4e9007d191e0e990ce8c87433401f464183a61baa31dc1d31e0918d6829803e8c63353c01f462b8e3a00fa312c1d31de9188e0e986668c2b3c9c01f460783a63d1a136c1d304d917fe0e98efa8bfb074c5dd45f783a628ca2f4c1d30fd5179e0e98ea28bc73f6401f401583a600522edc1d3181d17660e98bd4840b081401f45d583a63eca0b8c171007d17260e98614887f074c21f426f83a609ba2dbc1d314a116ce0e98d088b63074c73645a983a6380a2d2d087007d168e0e989068b43074c7ae408f83a6023a2cdc82d007d0d660e983588b33074c7a4459583a63d622c8c1d31d95163e0e98d528b1b074c5b4458983a6) (ReplayFast.packedGroup 6 0x55c08788fd10f20bb420d8530821f00042578c5f084e34340b1827b02ae12bc0a58c05021e119c62f841b11aa238481b86490abd058e0b886f70b3503463b0842702ae224c47f8901054e11ec15d832d02c623b430584ab01a2052c16e824d0e5a1cbc299876308723c2433142dd814a0ac407680ab05b903463b080d111fd058e3b0816311fd0cb60ab84270ec20aec44988d700ca224c47f88d70a5e2404686898b11da42c47b542bb82ae24042138001167601ec686827b0c290346068884a80bf0cb43b0842702ae0004021859b057600046868b3b021618e403d8765107222d402f8880865b109c38d832d09a20f3c55185f2865b1c6c0d38585079d0c5e3058b6485ff12bc213808f10620bfc04283168633021421384af011e20c418bc03b1c5d0bfe04784af084e0f443208c05090611f476342ef930a264434c898c85bf01a4083898885bb0cc45d9824b849621f2083c10712ad0b2643e833f11fd0b0e0ba820685830a9c78c88b70aae10dc791424b849621e2158c30f062221f2068c5cd032100a606880d515b227dc5158ac300522aea068c9bd1392274c4df8029139901a60688068853f0e942c98446851b0a3455d83c7134d0a361e083bb13490096012804685071044171426f84de0a3400d426f85060c140efc26f15aa0bcc2ff89b103be29f414f86a90d5e023c251428386762a92137c57905e616cc14185c90066000c13782c105610a0e35682f30506199c773903e85831ab417984b3077e18e4182854f1a2e3b92158c2f30d5a0a7c2bc83050b9210fc2fc85090b660944002801b0c820ac4172429f85e616cc2ff849b093e0a7c356843f0cce0f3421580011cb10ac619a8744853f172424d849f21c5047e28a811e85070bcc3568f4d0bb1066e0db8624820714940cd810309cd099e4148c5a821f0c9c6608151021e21ca125c6bf054e21ec193887d02aa092c439847d095a0fca126c2ed21a1043e43d82a7049621f420d88710866359443d82a708f60c9c4378363049a0d240b8810f06fa3eea126c60b095629ec21c85270eb217cc3d4857b09a20bb434f424b862238d211bc08f07a106b616581ac806b13f401a4077846e30dc03b42378092441a11acb4b1b7d08ce11b84a906120932118c01b000223cc82488f480f30dcc03c41fb872a41c20fbcac106fa2b220f8ca65041a2b5a0e8c245003504de46488c716c22302083c0d312a5034606a80d080d3264c4e5403189a201a401881f70466006a07bc01b0d5a0742034c2bd0002010c0ad80f1020e0bcc03486ad0a0203dc1638713028e0b24845866d01ca038405e83c300320e6c57585c7050501a601881f700d2006a078c00100860552034ca3513fa092c56c403186360bcc083810b00860ad42408069000200c4096815480d3042c83f84b31c9500c602182f3020e0acc0ce810b086a0ad40fb81fb00220004018815502b6422c00c8069088a110c09b8ac120160d3c86d8a4e80d3422c0f881f703f6006c07880ed082600642e3806881e30064000814501ca02f41728231093a15a4376812880d3436c5278ae7046a2c6a018c0430002056c1798d3d1ab20044018801f01e2041c02182b300ba0ad4085857b00020b9c039815500d2422c1618d7b04cd0a0e0948b10820f006c17e810684c70efc3d742518bf641ea119c23313f908c6525801a83a3074451e8ae90496280a0cdc6191825006e00d82f3000222c200dc19b05e6006c454419b85e6066c118825117820c7c45a8e5b0d9d0946179819b0462242c45c419b85ee0bcc45b847505820bcc17b88b70d1e0524308804305ee0bcc17388b30b0224a40168ad4807f057c3f6819a80370bcc00d88ab04c622d4141813305620a7c19383050022000401f815a80370bcc00d88b304c622d41418133056222dc14f84a9025a12ec3b3874b04a222e434783230ca21b442d384b31af6128c7d188ac84a30bcc00d88b3056222dc25482510975006e17982b1116e0a0c13188b5211622e433f8133053e04b400882e708320b7400d8c1285bb0bcc45682b1116e19fc25488ab08e20fe472042b1850604cc13182f3116a1d4414f428385e608c4173828311720c4c582832e85070a4c179868f04620b9c17f832d17ea2ecc5fb88af0166048c6bd88ac84c7098c179857f116d098e17982e704c622e418889e484c70bcc14a82e704c6329445742638c920ac4179829505ce098c25a88b305060ccc455872f08fe2132158c2e7052a08c42398e24855b2c94457429f84620bcc1568469053e010c17e88a9116e422c66188b8853f0ab4158829f08d20bcc45488b717820b0667288b885630bcc1738327060a181409288b8855b0bcc457429f85e60bdc454423185e621aa068c9cb01a2269a116c5a1191907fe149828d115106b616e85f6812f03e400c80970b4e402c86d411b8a0a1af2087c30505da2bf204bc0f90032052c04b88f5021e104c1d28c1711ae1014564410f8b8e2b5a04bc1ff01f200640a58149012e059414f810f1182046c0d685c7117a0ffc1168b1108e2109445d41ad8296230400c8413017a401c1d281ad182e28fc09b88bb014a101418286bd1e6908b6254867f07fe12f43b38bed1b5a1b140558d30823711841c888bd08ea0c5c32683ff0235043e0ff80f90292043c1188018821f00640a5810f1162)) (q (ReplayFast.packedGroup 6 0x5c445981af1156081c00581a91159002e0b5832702e222cc005841b02a9081e0b5886b040e22d40b888b3001602cc456841b1f3e22c20d7c16b10d60c9c10388b502e222cc005847b06ae106c2168ccf115a22bc45b80b304760b620d4c16b10d60e2c0d44171801605ac4358171116208bc45b84b10e9210bc30188ab035e0a9c2948f8f1f0108be0b5886b0faa1f6410381cb1169081e0b88ff1116105c60b583271ded002e0b5886b1172002c4598171040e22ac20285ad1af1081e0b58171001622cc45c886b040e20e482683131c4d081e0b8822f0ece0ab40b8822f0ece081c8308c8b116d08be0b5800b116622e443590651c563c540558b411159081e0b888b902d621ac48688b482e322e40898401116d044e458800b116622e40b5886b022622b46b4883902e206be7f888b482e3002c0b888b2822706bc00588b3107205ac4358113117106be458800b116622e420e8f111e3e22d2005c00b03530024458400b917205ac43581a9015a20e405988ad083e02ac00587671e2a169c803400b80222c9400588ae835305ac43583130022006c8328767164a06a445788b7122e22d4317848f091a2cc47e241a99a6e246a0b5c16b116606a400d8be8835306bc0d488b1116e322c3b3908b17da2f9445c41af916e06a445888b5035e180c13241af916e22d414a81a9116205ac45980110036396c6458c9d15da2be445c82ed0d320c8c57b845709b106a60b58009116505ae0b588b108ea06a43df84c08353102c20283ff035220e20b5c1af029605ac41c41af835e22b40a58839159210544558fdb1e16363445c8307201a22d20d7c14b107212bc35983850e561cc4455874b0de21e2421083dc835322ac62088ac82e33c7c45c416b88122cec455416386a2304c413835d0c3a0e9c195415787f23ff4753413d8d1a08d209dc2b105e9036e20180da80b7016c02b413187f618fa08fc08f0085043e32e804281fb066c2f340d182d2047a064c927040102be87b804280df05ac2fd832a80bf24242834047a1b6006201bc3111ce900ae7a581fc80532894103402589323b22004c0090ec200ac423802b005200940048427006e19fc41d80fd029a182c6338832806f00ac0048157109100ae0128157029e231c0158029006e053c0128047117e043c213805f167622ea02fc60b095604cc23d82f51a7216ec78b83751f71011e0148037029e19fc01287dd00162bca01bc14f004a052c436402b8ec200940b140298012043c4258025021e053c4644025821e055c012802900560c9c48082ed00020ac41928aa6805300a40a5802902ae1d84087803711fa19fc01282ed0ffa12bc213800104960c4c1ce8cdd1f2e237c2d3812300162cec2368daf053e1bdc06f8a24806f055c3b0810f00561b6c125402b829600a60128009021e1d840ab88471092212c15382ed0f4d009608780090ec2055c01284af108e212442582a7062238d4420847d07e50096268810f0ec2055c052814b004a240406886a305910096087876102ae052c12584d1095e02947d0802511fa40d446f4025821e1d840ab814b04960c4c000859b054a0b040b984011121002611780cf05fe00dc21384af02ae03240a680010ec202bc59d82bb025a00940c0829f0b2600240148d0d06bd00a60008e49095e0f34303849d05c621940b8875c804b00dc2c984270ec203240a68157021e02bc59d8001052e06740968009019e12bc2e686770d0e38b434a8e2f078e0a7c098853b004a206c7b481c3056a09ac5ae8e7b1aaa00a40154025884e1d84064814d02ae043c0578b3b052e00dc2578593019e002471781310a7604b4343829f078e1a547168093033a17343038e7b1aaa017c01289890057256c4b9897b12ee00ac0234025833a009406a806f051a2b0c56c81af0696197c126402593a227344e58025139101be06a8e95158d017e5ae805f13aa0354539820b14b5017e4ab89690416258a01bc4270ec203240a6810f015e2cec0008297025a002406784af04f602241e883cb02ca1bdc87786770a1616cc23e865300de10641a3869305b614ec0a185eb06e204f2004c0cf095e109c000800500be002413d81a906320f42004c001084e033c3b081570192053459d805f05ba02bc15d8297033a04b40048005095e164c320813b006e00e401d83b71b72113c29d8d5500523d944b0413b80d204ea16ec0050d2a35d401982c38c82392214bc0cf057201ec12680bf852e366202fc00109a21ae405f805e8577033c4d08695098d09ee1d4808f035109364e2896d01aa2a72117cc05021e11f4117413d8a3a119205fc0a7058502be08780af084e343411740af8002033c06480bf0b1204f40a290ab095e109c59d8dcd093a1b0405782e0817f032409e80bf019e247a0d4c2030bfa059a0b8d0e905da238446a90b711f902fe2138d0d019202fc06784af02e200240d4803b08d906a61d284af084e000467d83cd0c820d5437b8e4882e30e9425784270b122cec6e640c9819e12bc21380c9074a2cec0d48043180a343422c8b511e3605c20d4c0cf02a105c62c48dcc80ef0e9425780768193033c0d480c913a9043e0878c0508b610f46c58150821f12bc62f814f0296043c0b888bb10da106c45e90830c92417a0b8c761021e058e0a788c4821f00042578c5f084e34340b1814b0ec2) (ReplayFast.packedGroup 6 0xec02dc82b02a100ee01d84ad08fa002402d8d6f029a0eec2248d3d0282010c32780010585016e021803b0c9e016c00081410112053601d80430c9e09240a0c03b029e010c00a82a48077016c021803b028200040d7414180b6010c0c480050c8243dc257826a8113061421d403b80860004742803b008600046ef403b8076053c02180010112059c00284af151e1ce487b403b82160504021814f000200a4044803b0355050602d8009095e010c0008a1d008615b4614843a821f15b421d405b80860504327810b00b612e4004816d021e00040a085090a0a1ad427f80430b66193c26684cb029e0534080817119d22cec2e0869502d505c602181410c9e040400085090a0a16cc0c1416b96c620bc15b816b0c26183c4a4416b862e05aa087c0010282142428280430b66193c26784cd0022137c08781010cc2060a0a0c1710a0612bc021800102822874047883082e31334021800104e605c44954273808609260008a2482c32be41248a08813302640b0426b874e438a12dc511067908ce10c801e83cf079c4a9423184b63f82050c23105ce006c0008233026d027606f809d014214d2130c5ed00310976179905a84870bcc5c04147848605cc0b282f30ca20c8c09685a3123232340a3825d0ae6117417d4243855e0bcc15d824302d224645af821b082d090e1798c8c8393171c588416388fe058c1a8853920a904fe09f81c9003504fe12182f309f62e5c31c863704d610d402182f3027e1b940ce8b23033f29141a78af0827f010c00d83730aa204fc0cf826084d70bcc1218639086a37945cb8de717260dcc0ce826105e6010c5914261948a0d345784243803627ac27d803105e6074438986af0b4908ae01c84ff031106b6144828f1189026e01384f10135043608689f0807f00fc459411584e60454459407d860a005e03e80570592006c19d81d1002e0b34179810b096606b203ec05705920c1419d82c51446032400d82f3170201f2114c05700360c1419d826b060a0cec02b82c9003626bc5118241146904360868243034f08a454a410d93f608ac4f7405780ae26c416483050676006c0868ad480af0c1419b82f30b6609bc1648011034e16a426584cd099e13fc26f82d904c20b7425980570d0a336c22d80e91b02170417c42dd80360404309860f11f9015e259805684c316cc00c8933177e12cc22d826085b309bc56c42c9860a0cec01642c195aa2b5c2e88ac8855b1a240d6c2bf058a06b2152cb7f0fb50a860b2816902cd0a0614089a6851742d41954275967a1b342b38394847f17cc2ad85ee83fb0454139803e83330e5436541858ada39220a1c275007d04fe144828b051e244a09ecddd05c9016e0a18b3b095e04fc09e80010052080c02d86f7023e0f4a0a1c143027e06140218429000243bc1904185827e010c0008167010a163479d413f827a0004004813f0a0a05040a1c3871671050602183c11d0904fe021877106720a8435e8360827b00047994115833227fa001c4af0006121400084c5022a059c014900d07622d1a08ad04b090a19442628bc11fe2045409f83e4822b0ab42428651027a19e413485090006001c5e08ff1054a00240008115040615cc80885c50c7a147c0c2813fa01a050c0a84115890a13147f883b1201a1a3c08a413d855a142424284c500062f047f882a50012000426a813d0a7e148c1a9813f04060ec408ac115094504fe6d183e3168d04f609e82ad0a120a943368485098a000c00380090ca2000457085b10c6a135c29186751b46179459f413d855a0a94284861b1fe22f0409e8ecd065504f626a813d022b04fc0a840078002437a001d0150006121418a4003890a12bc26280010006001c0fe83af168e4032003c68f095e001c24286510cf200246df8bbd14ed001e1568269000607b42428bc11fe213140038a0b16760eec1d78ee702a20a94328848502821a3c6ac83711b79001e24282ad04d2000c3288e99054a0024000866b207e139426b85c50a45000e24286511d320ab41528009000208fc34184b1175e370478886270c2e0d0c18a851f0ce600ac3118003000e098c232813f02290ac63a783e0855b31fc49282a500020ab40dc853f0a92148c15882bb8ae6159c0b342b1854a2494156853f0a92148c004848520310ab659d8925001212143478dbf177a40cc5b642a582d20594242800103020c540b3429f8092007a009c2a708e60c2400942978b0a09bc6d3428d8502174c55881e114610a0655581e1145509ee742801b04d70b14510425184a21dd407a8247007d099618f82da84a704144fc425184f21d9401f424d800212c4776424b811e2d1a02dc04308fa12b432782ab00b502be2b680ae807f002401f423b819e38ba11ac235143908e62c984d8845f1904002906e82bf14041e38250807f057c75d803e840f2ad412989b082bf02a400d820702be387a103c0a9007e38444588881065222da01fc03f0153002c454403f907205240a78e110086006c10380a902be3ccc01f822f116908d6190859f1e95081e021801b1c26081a117c2391171081e021801b02ce00a407480850af906be50e85a91e95004e1988b5b0e561cbc399871f0ec630c459a82810cd23e442758012835311d48538c8a82e3021487b416b90b6243c1c489388017002c41c816b10d60c9c0ff8c708017)))) (q (q (q (ReplayFast.packedGroup 6 0x10c002824f033e0b3c11440018002053212dc00104b5095600082a084a3000412841fd800207f2126c00105190456000811484930004132424780020bba012c0010049091600082828487000464c422d800208b2120c001053106060008180846b000432c422f800219aa02fc00100bd08ae00086c0845300047a54227800239f210bc0011e7d0816000820484070004101420b80022462014c001005108260008be8840f00047fc4201800224220ffc0010f1d07d60008f3483df000479941e980023a0a0f3c001075500ae000802a83bf000463a41dd80020d120ecc0010d6d075e0008aa882cf00040b341d3800228120e8c00105c106de0008aac8363000452b41af80020b8a0d6c00105b506ae00089c6834f000457e419f80020cf2002c001008606542cc8005015e08d20cdc97903ba25a20cbc1e712f1065600082070085062e0008321008506261f68f5a830f273c0ee89c28307000425b83a10306187c35b418380020e841a18c9880271924009416d874a40b20b5c00100560f040b3415f804e07920a1c001191904fe15182a9118904f6149830d20f104961c98e9b1f6e1572086c0011c2503f60008e1309a103e65648ac106fe25fa07bc001040e1cec19040f180022612065c001156903060008e77155902861918534813700040e78095123102666bf9036812b13ec037407f967619ec80a8a3f0195015e0008afe809b00047104045864e056a01ec009108900ce0008327007e0ad40c540318012056c07c8154805f0004742402d80020a02013c00114390086000804c8037000419040178002091c0a140158aee17b2008c2070003009c00880430002422c05040018022010c00d81ad00620bcc00b8001002a0ad457b40018022010c00d81ad00020bcc15a8982802f0044021801b035a015c17982b5150100560088043002a033c1798021056a0044021801b035a005c4db402180fe008404c4027802203c200bc011014a0052008c017060a1a241798011004e167c01680f7058e2e0a016c011004e005c182801501461a2412e8b82804f004400b83050d120bcc65085ff018100460138015002e0c1417985b318221a240008011012a077c086859d0b16165401682c7057a098c22580ed012e3b72016c03d0035005e17b82f3005e00cc2cf80170b26161c022833b05e600b40f7810a808b005c0198593005e0054179859f0146015c19b833b005a05ac5c0905b027900ce0608015005e0bcc2ff81f5030e08a2017c09500ae0bcc0eb802f0219005602b82f3002a095402181d7021a0254017c26f0b66165457281aa802b0bcc12a8043002a2dfc19d82f7005a17fc342818905ba2b62016c01b05e603044f582450792057a000c02d027e00044d8402d824a000402b82f30022006c021802f136e00cc4cc80450482089c4dd89b30d5a0b1c73181970ab200b2019c02f008600cc086402f80860bcc017809b0bfe03f456c80e70bfa34f41ac82f705b9026e04d80c10085026e092809b02d7006c4f582431441026e1e08043024a0bcc00885010d5a00b42c3809b01ce074c32a84a11f2615646a6412586760492060c057018229f2092c13f024905660178081053d04960ac8124804f015c013415980ae0bcc021819b03ad04fe0738254824b0bcc1598057036e009e0eb80268137006c179816b048a07bc73140018002024c02b81d70002024c02b802780620802000c09305e600cc5bd810d0062000471b871b024a01fc09f80cf0136158c013409b819e01fc58a8b071d5203ac587402780362b64560809b0c26009a09fc093006604340218254824b015c53e400180ae29f404981b100660434532820b13aa08240008ab8821b0bcc2cc80948003010c000814502b103060ec8a34812b015c56a80c11361015e02b82fd00ae010c15f816d05e6006c0f482c5012a0ad4122409585e6015c02182bf02da0ad402b82bf008605b40f4813f05e6060c31c8441088a10d45918195033d01f60928ace804f009c10b87910129015e02b818300fa015c182407d8d5e0ab202bc0571c5a015c0d7810d0676006c17382c503fe0744137807d05ba284c0d38b0083a30cec08682c503a107fe02b802d058a0bcc00d8297048907be179801103fd043619d80570ada0bcc00881ef005a04342c9810b03ff1e74240828a83df015c0d7c6b10d5a30a2086c10d00ae0bcc2ca833b0c7209ea086c05709660b342b685f680fb015c179826f15ca41ba02bc33b00ae09bc08682f30022006c17b82c5057e0b2c122810b00fa1e7422184810c5242d4277410d80ae09bc350805705e60bdc7a681ee80af015c162801b0676288202bc18306760bcc0c1804305ee0b1400d8057021a09b42f580431a7a16320c4c04305e607d41158f2883070afc0b6818303d20c14179818303d20b341178ca0830b055404b815a83070b1400d8a2105e60ad20b8c573089505b680680a082d7006c179824520ba27aa092cad50b9e2b5a050c16b08d604943a880a082d711ac0928751118e0004138412580020b9c0b5816d02e20a1c0c1812511d9060e173800108de060c47a830d19ad060e1738ca482e30bcc085816b03fe28220b6c01b000222fc1bb88c082d7006c67182f305ce006c00080ff1f9a049609288e4829b2aac6658ab08283116c6eb4089849a12147f48f11075e) (ReplayFast.packedGroup 6 0x88c04b829d056a3434474810b01fe074a04bc00305d60ba411788fc80f70a545da403d9a42050a003c0970026082c10a811900f6001c14a809d007a19245c487930e3e2e1a04ed089012e046403d8013000e11dc2d3809d0a5229fc3c3876319d5027604b811900f60644003407b9b16001423183231a5e116c63d8003013a00cc42782b9017e01ec4b2409d86460804007822d02ee050c84484631a5e116c63d811d0386038c04e411d864608040079089000604b4347854707d2275a089c4091ea102760e18077148d025e8459085012e0c8c100822d001e037c07284570c5608fc01440978646080459e9085001e02f40bf4089800a0c8c096815b013a00a2003d08b000e022466388f08113004c0a59013108d001e04480970ffa23f44788749000e140400740978006181447940898026422c47e8089025a1a3c40b4089809a23dc40887670e961014096868f11be0d8c25b84a307460f6484c83da8027025c044801311a1025e00981128113025c08e4013800a004c0ad8135023a022446b800311a6004c0944135823a022446b800311a621bc08fc20b042a0a9c3248c6a8027022408e88d7023e235400988d30006331c467411f8026234c08e808911ae099c4668003119e1efc5924013800a022408e88d7002621bc187811f11aa0d5c23d8f2f0e91047e009886f023a1f843f281ca802704740a580128113047c04488d50cfe2e9408e412998fa20f208fc11d0ac2233a044c089022700244684089823a12e435f8089022637a478f88d28113088c08f808911a5047e78f811d800a22ea04bc0050412235400988d3023a02a404b904911ad047600988d30fc6233c08e908b026a21bc1878475052200ca08ec20911aa233c1f588d68027196c467801311a50466002815a822f058c4744033822e046444980331116047466f888e823b045c08c88930c9a0c44019888b023a34fc448411d8232224c019888b041222345cd87b7166a2c94408888520c2222208cc1170066222c18481190c12219a08cc117023200cc4458605198e224208cc0331116045c009888e822f001444140338066002408c888f022e224c0ff8b3b0a562b3a08bc0050232223c0048116823300244468003090a40544498fe91676221c41a88850b560f7a08bc88d1e3e220a019c11d000a220c001803310ce0c8c15c80bf15dd00ce00288830006223c44882a70232045c15c830b083600cc44386fb0e0e40da046c6dd011904760028883112210044494119800a224444182950232224c5f2830d19c104664468891022f001408b88670c92220c14a820b042a31aa08bc00511061f243e681ca821325f407840c1818206c2082c005117a100c461406f80de0772080c005019e056a079c1d701e20dfc0d340af82c208f41b74097a116000c047c00502a9010e0b68719200d009e09488d111ba0fe44774025805e14241148011021e15b425b86a70bed003e844832302e2050a002c117001e0534002849d093e047c0d74005822e003c1328043012e00143648228800b025c2bd808f063e053c08b800f04ca009c0a6800502ca010c2158587004a0aac11482d505ae02bc2ea827101da040473d807308de09dc7638603094a03cc286816d020a047447988f5206a236a082c08f063a0c7c183800f04ca12fc13f876706022d9c43e908311c503ce047831f001e09940138105063a064a012c097022e003c0a680430aea283c01283cc812f003c0ca408f822e003c0a6822b035a077c1328005004e010c04b86c90856023c1e64097822e003c0a681df008608ac00283d3011f1e8c2ba400f822e009c007873b1c5a03a404b8bc1011e0be4130408f822e010c007808521ee13342d48e2d1daa1cec01380e901be025c410814f1782196c04783f10292153c2a9801901e6011c094827f0b022c32079c119004d025e01381491e76054c0c9400f8316003c08b8165004e010c4ef83c9076e167c1e383c11d1205ec04b8cb301e6186c084811b00320c0c53e81b303e1042601385870a6e143477285b916b903ce08b859f079232cc4ef8511078e141401c80431d2209dc6ce810901e6191a04bc027022e003c0bd809703121a440cf4193829e27e20c4c14f004e045c4ef8511001e05ec06f859f0782141401c816503c63844344858b0306187c00c82451592064c0b681890251078e08b8027012e067e0a7825282f7045c1db83c904b60b4416984a2801f045c0b2831f001e141412e400f8d1e0c7c0e8849f022e079c1248027001e09f412781ee801f0c7c08b803902ca0904347802703ce150c0078249063e010c6c08b3d1df205fc3d18670829f053c0134153804e43cc0824117808600ee0868082804f00ec021802f0076010c0138082810f1a241214027807638b401380428107032c0f18ad4807700ec04189df0086283c11440838086006c87780108077067c0a9824b0072067c021803b067205ec2fe80870106089c2578b3b001239ec080869506be09cc13689fd1e26045c15b42738086092c877801a8497067c13984af0086092c1144273833e054e18e815284e308a404784b3094509be0ed8a7884db128c3538646844f1cdc303419f8086089c0cf82ab0d0a001203ec5c700f909ae2578d97081e0e9423e8dcc84cb1a2402181950b1612dc131c5f7045109763478274829b)) (q (ReplayFast.packedGroup 6 0x484097897482430df41c1897281330e6c04c80128233075c0a089a481df019c0434099958625dc1bf8abc80f7065c0654067896e19cc114403d82ca05a40af402381b60ffc06c400781320c2401188f3011e04640338007007a04841ff8c4111c1019e04c85611201008e04c813d0006002c5488099027a000c005864906120a4c40288010ec630c439081471dc601ec142818f004603bc10a818d041621ec07b8133019e052447c8c4918e6019c09386d6829310cc564413d827a02620a3c09906ca002c001813d9202002409e88f8826704cc0478099028e002c0018c0b1201051e149830b08f619245ad8f8306d61cac397871f04be30c487d8c6b031e0a141bc85130682399c1ea8a5c82830784514413f838e2924019409d8382027209dc0151f3904e61fa8aca825f2aec1c08ac282471094009410b9c5a057a078c0f1036e0e040eb410386ce004a058c01509a10116058810b1096011400480270c9a0c3414981028217042c419830f008a002401380030016192484682950e561cbc87d8b670ec620fc09c8c4901562cfc009410b808a000c08f800a820702c412c884a808b011405840a38906004a026cc5d0025009e0138844807b001c1918201004e10c40a184d90b4218c2013c02705e200f40098019004e1fe402688dd074a10a462c868f095e3fa422d84a31972150c36682d5025e028c112802a809b006400188f70c9211ec63287930032000c47b864905362ca470c86030e9223e201ec03d004f025c0858877004e00641058215009a23dc08188e7182641fc657410391de2c943b3871f00f50136477810b10ee006423a868f0646009c3fc86050206048c36988f911ce1da43b985330e6a05bc01f81470099048e4778019164a3e44473826711f1009e47780970032001c43b813b002611c43fc830b1f3e309c005802708260e9465d8033027e048c2478495097e1d9c3478b671af63f5447380ab07de116440b88f90eee00fc80386510b7a16fc1cc82fa827f0c2c4778019164e2ff45b388e70ece099c7c888f8804f23bc00c800710ee004c23888dd004e13043b38b670e962c9c2498f068277025c2d3813b11de004c2388019000e21dc260876716ce3f5405580b32012237209dc8ef002611c400c800707ee009c80380ab012e21dc7ea8b670ece3e4447c8dc11f3e23da002c005027d04de002818480b7001402d4135800a3f0a054c005015104a60028136822f001409d410b800a0d5a07fc0050dcd03ee00286ee81ef00140a840db800a22f206cc005118102c6002883a813300144634097800a230a049c00510d9022600282b880ff001419240778342070c0194031840e2c4a00ac0310b0e0f1c00a84a10936098a018c0110062059c1de85770bdd00c61de80f70bdd005600a810d000a00c200ac011078a0f1c5be80770b0600542ba8088802b0f1c1de807f0a1613f400a8166811315ac0b3407f878e2df41de85f30a76155400d40778012046202ec39b0025007611480110d9200ba005c05d0012002c42388f700ba007446f8b3b0026102403b400b81fe23dc02e801d11be052c43c830f00162d0c20680df015603842d3907302722f4c2bd87090a4e3e9a005c0ff11ee002c47f801d11be01740a5887916160a1c0448033083a34341d28d9700fe19ec22c8a3f07de31540708b910389002e07f801d11be01740a58879011200cc187841d095e0e946cb809708b2002c1f780df04d62ae40bc8b470055022607f801308f20c3c1518e7f06d50176478801d11be017443c8089191623f41d2882a81131dcc39a86b301fd017647880ff061e1822026ccbb0065007607f83d7003a0174478809311ee01340444093861e02cc1ff85af1899013607f801d0166013447e8fd516ce1d9c02e8c8b11e102361fc8814811343e447f839d092a042a02ec0ff003a002447b809901c500f6257842e806f02ac60c401d803a21e41eb90f90b4e422200ec879006e007401e808d11ed00f602e842501fe00f41fb88f1108e12dc28d8451011223fa01ec05d11e20f5c07f88fd011a23dc01e88ff062240bc3db8425166a2b74423408d8846017201ec5cd0079007601b88f110f20f5c3fe801d11ee0ffc0e48b1102fe003a044c78b0af6085a00ec879006e023402e88f101fe013447e801d195e03ec0d4401d91d203fc02688fd11e21ff400e8777164a002c3b98735012632ec176803309a205cc044401d91d203fc02688fd11e22c943b98735197600cc04986970039024e7fd80fe803b001400e83490ede056a046c0ff10f200dc02e88f111fe024c0468d4681271ff425484a7022e23f2046c7b7166a2f6c478405d91e203fc009800707f211c447f831102ae36d4260403790f200dc004814b11ee0f5c423840302521d4c3a586f30f06017400381c880bb12bc20180b107ae120c3c585dd01b603642bd852700ba024c1cf81411b9e02342308e3a8253211c058909501c500de01b8429108e02c484a811d8842004a01bc0090e9e1ed43a5878307ee03fc43c88f70852211c2108013000e0d8c47f80370f16130c33e857b048623f2085c0b3073a369457d84910e12115415840ff800a2312046c4af090610841cf89dd1b9e023203bc40f019e004c03b905081c72cec00940bf874a3754009409d834a00ca04cc099127d025e00280030852) (ReplayFast.packedGroup 6 0x6401280070b0202641e78dcf04062b2402b8133010e163c04582ed012d026600c8025000e13e40b0810f017e032c090805104de26b200dc0a5004a001c04c801b018a00642c080df0242027c056802301b601440a58093016627440b089ce818b02940a681470ce200ea00dc01b01320294012800701ce037c090809f018a006204fc025000e16045628161200e057200dc099014a0094003809f01ce037c09080c500320fec06d90070b1a058400d40c5802a03e204cc0c5078e039c04c40c5814a027c0aa858d0035025e2578096817319bc59c409781b2101405f8022803f251400f406380c60f3a048c005019101f60fb8ace805f004408d802e80f313442f7402d805a04641be81e880eb049c09e407180e2053c02e4063800a00a2030c0bf11b5016e2f8819680ab01cc03340518b5e036a027c2cf02cd012e4f58279015101067e880da807b08d4002c349000a042c01e804107ee012c0048185081e00642fa800701520bac06d847900c20d8c12b404b8082047401e4041807a142c0208193167100f62858165011e003c09b400d80fa0062002c03d0096003401e800502e601042858165009e014408084af032632e407b812d0222321425183a7076a021c0638b8d00aa13846e8801280a30474080404f803200cc020850b02b61024031852d131225dc1dd815712f21e143168109000d00360b9803d0246054c0208075009202b40068165009603dc05080470b8e01a4563404b8012040201ec0a502e6010401e804b043a080c0e68009000a0594027801f01fe2512027c03d0096002405c808e807b001401e83b9075a0614251812d011d00f6052817300820594033803d043a002410181cd011e028409b404b81ca0104285804b093604b404781930989012e002804102ca0f0c025804f00a207441228219012e01fa028c1cd018a251409b81450199013e0b980410a16059405c8051017603ec0e78107071a1322025c0a5000a01042858165009602e40288055009e073c1ca808f03261192027c3c30405012e00283c3014a010410181cd018a08644a2820b019a03fa01ec0e1000a00f40b980a501d604ec0208165009601e402781cd0142038c047404f848a0244119404b8082142c0b2800d00d6012c02780a102b612cc31084f700b6064c047413b814a01042858165025a10446e7806b0096013c272815b072a2d4c047403d81d600f46868136807b0014020850b02ca056c74d804500d600f408380e10159001624c8005009a04ea0cdc04715ad04ee347813680cb102c20188da806b32f400540058d1205cc020850b02b600cc003803500ca087409d8063048e09a431680051305019601a81730a1601040ad8165068e019428b81571f6e18b47af8ba680cb05cc01980190a5a05cc0198065131500d601a8173024604ee0528187027500d60b98033003214b401a8ace832f0c0c00c416f8a0605ba0cac9b101ae25fa0c9c0a308fa056a0aecfff01b505061fe8192820f171c0aa40d58aca02b2069c4c510ae028a034c01900d2041c06a80d312f617444bc8e2d041e25a2083c019081201a408389d1035617444e78e2d138608344e087111d8626fc0ce81d502ba0f1c4e44107803227442e989cc81a72b5c03483f7003217442e980d31c5a041c0a081b5042105067168140820f38b40838141841e29d2083ce2d1d7e0842069c0d302aa3afc37140d382aa06d4371406980321024034810713aa034c0cb85d10ba626ac0a089a91d861d320a0c19d135204cc0a081bb134a00ac0ca8996832f034c4d64195821e0572034c3f700d1064e20388da825f04bc0094191807208ea0c7c505021e07b20c5c2ed01b104960b383c7005500d601a81248313053400c415585f217b400c41498292006209ec13d004d04ee36e813b09a1013608e804c815b0e94056411f8012006205ac4d10031025e05a801e804f04bc0aa40198032009c04b908b0015025e00c8097023e009a056c10307dd009e04b8877004e02b41878bb31811033e067909a80eb033c03a40c7819e031a091c0cf155d03de06780f6808b048c022407180e20112039c073008901ae0358044814b02940224187885601120c2c4290089060e209804481cb039402240e981d2011206fc0df008903ae07580448297052c02240b98172011205dc0bb008902f605e8044816b02d4022409f813e0112073c0e7008902de05b804481c30384022401d804a0072050c12d0141026e04d814282f7066c065417984020972087c025021d04560fe81148237009408d4177804a1af20b8c0250bb505be012843a82c700943454161804a16da0afc0250635056e1b9835e82af0dcc2ae4013873e004a0aac3970025054e1c7801282a30d44009414f86aa004a038c071002505362a8801282931534009407380e6004a0a3c545002505062a58012827b14f400941338726004a035c06b002504be1b48012824f121c009412185da032a085c02503c903b62a98012810f0b7c033c0ed0089016e32b8464804b021c0338025076e016a077c1f501aa061a012c0870b2e009201ec04108220f0a012c03d096e009434481d8807b021c01e83c70026039c07480f8807b021c077803d0a82277c085403d810e03bc27c803d0242060c2cf41218216021a077c08701de0f1c07780e701d202661cd80130132))) (q (q (ReplayFast.packedGroup 6 0x248c018400b802605240c4800b154a0a5409a4013800201042048003002602b40718064802700d400f800100263ab40a18eb6802700040168035003e0104204840b00260004096849b00821024026808e802702ac28a85a7008a009c0098025006e017c6bd8b4b060e042c0038527095e036447288f509861e643da800b0e2a03b4109818d006501161d2800102861a3c25184af1d7500d602080010812102c20180030069007e00080410812100c2058003003e00d60718060803f00040208515005a007c1d281cf002600d40e68169000601140969039095e0402022c0010812000c05680c3009206540004035805a07340e78169000201042048003014e07cc0f58045008e1454009801f015a00d40618053037e01b40194035805a00040208409000600d406a404780060b02022c001008210240018045017e03740234045805a07ac0e781690002010420480030a2a004c00f80ad02b2293401ac20b013603d4025402d808200d40228085005a00040c88082808b00d401680010812000c1e781511d360004001807b010e035c2c789ab0ba226b201ac0010812042c00180450406058405f8034808b0004001804502ce00e42c880cb02f603bc040823a808b000c000840902c202fc0858035800e048401a402d89f200b2020cac90007000c0058057023e04742078001008a169c53f87830f1a1d2c3808747008101160008057081e047408f800300162b5c37f80508007015c08f840f000601147568ad680af0404000401980ae006202dc079003101567818018808f173403440458b9a011a021c5cd02ad00f60588018802b005400c40378b9a43c201ac5cd020900be07e8018802f005c00c402d8b9a043a015c2510031009e2e68a3e804b17345b940238832006200fc5cd169d00762f08018803716d400c40138b9a170a006c5ef003100262a38018800b12140054001800a00040c38019030a060c02280e901d60394009803d0012006c296803302ea05cc085800d031e00740a1808e803b00240008185026d003600380a90302006410180f102720bac2e7869b039a036c06c808d001a02cc05080928037001456740098002061402281870032001407580e5002600f40b5813f030601dc68280e90052057c00d857b07ee002400c401b800e14a429680f1001600cc157808f01520bac60c8128802700040748187003900160008183030e00142bd80190a4e06141fb804502be01c4004c0070bbe1e0c3c6874b17da2cd438280d911b63f04261813110ea00dc47a40058002001401e80a51b2a060c0c380450052080c6d1800902e6004c0ab40098002061c0c18005014a080c6d18029007a3654022810b0012004e6df819a8013001c05484ff0016055c746860d177a06e427a8047163500162938001030e00640c18045030a0fdc01280070b02177c3c1878d0e962cd438288db03160d8c2d783d90916175a000c01b005600240008023095e007c28180130b8e05dc5c8899d0086001407080768027000400d8023095e007c281814b1672343433d805b03263a6c00940238046009c04740238012000400d802f000a00d404740018056006c00483cf005a139402a80010b8e170c011816c800300ac0008027022e2ae202ac0010056006c00484af02960f3408b83a50b8e011c5814001800200b4015807f006b0024015801b004e171c10280bd02d9009e004802b033602f4803400180360f3c016845f001200ac0008055133a01fc01381bb04422b5c28c8d1f008d00b600d83cf001201cc00040098056006c000800900ae005401a8137005900d600d8057002a0f3c08682290b220172015c01b030200ac02b8015079e01d411c402b803600d4015868f025a08b41e180628057006c7ce8181079e019c015856d000201ac22f83950d9a01d6191803480cf006c1e7818f028600d6033801b00ea018c22f803502f101d6033801b003901ce114806b8ada063c0b8816f0059019e004808e80bb1754033405789a2018a01ac035011d0156002807c806b006c00e806308be13940c08001006a00ac00281f91f3a0fa402a8198806b000400d84af003a018c01a8b4707660e9402ac05700f900d600d818100c6117c27281fa803f080c11b806280273b740334001803e1a3c00f801b0002018c009845f09ca06040cc4027828a019a00fc013017e000400d806309a2066a009c0010036018c268801f095e028c00983cd093e0e9468a8057004d004e00f80a30002006c03184d1000a04940098a770b8e015c6828003025e027403980888027006c00080630766053c00f80a3095e117c0c080ad020602ec070801308221454227401f8002006c03184d1003e02b4011c0bd011d007e000801b00ae007c039805d000a3ae4092401f8036000402b80190066007c00283cf14ee01d401a401f8036000402b85c700aa00640c080290056057c6828007034601dc060802300d60bac04780a90d1e0734191801e80e3145453b405782fe404428a80d114ee02441e74055803601c40a785152005000600d8001002a0f3c07e8001003600541e785870b2608a42ea80550c75000601280070036006402b808b012e000405f82ed00a226b456681db049a063c53c40978036015c045816314ee046c2b380ad005602dc87b408b80360f3c014820302aa15d42c7805480af) (ReplayFast.packedGroup 3 0xc004800b003a00f405a801f017d002e0098003001a04b4003800902ca004c001805509fe0d1c011801b0656002c01c8b7d0e7606bc03782310436087c01f8b7b01aa02bc079400b8006004400c40098026000c0038055025a000401782550052008c004801b0042029c0058095022a01640be8033031206fc73c80ce8017095400b802b009e15940954009802600bc0044007800e002c0098003001e005401d801f8b2203e200ac013000e000c02d400f8006005402d400980060032003c0130016001c27f800902fa00ca003c01d0a2a047c12a800f025a042c00180011e7a172c0ee816709ba13dc00381410966)) (q (ReplayFast.packedGroup 1 0x1e0008101001600240038003095e02e4021804c8017000408f81008013001c02b81bd023e12bc00180d30001001e0038013023e023a003c013000e) (ReplayFast.packedGroup 0 0x57023e12bc00380030002013459c81130009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25347 : (runProg 6 (evenMask 217) (s25347,get4 s25347 0) p25347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h24 h27 h64 h76 h78 h87 h88 h93 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s25347 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4181 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1144 u88 88),Z7239,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2058,(R Z2942 u105 105)⟩,⟨⟨(R u65 Z221 65),(R (R Z5075 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u27 (R Z1383 u11 11) 27),(R (R Z7596 u64 64) u128 128),(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,(R u107 Z2271 107),(R u45 Z3113 45)⟩,⟨⟨(R Z484 u14 14),(R (R Z5192 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1558,(R (R Z7796 u64 64) u128 128),Z1558,Z1558⟩,(R u113 Z2553 113),Z3437⟩,⟨⟨Z930,Z6846,Z930,Z930⟩,Z1853,Z2749,Z3816⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4464,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1304 u91 91),(R (R Z7423 u24 24) u88 88),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u102 Z2086 102),Z2982⟩,⟨⟨Z285,(R (R Z5098 u14 14) u78 78),Z285,Z285⟩,⟨(R u12 Z1429 12),(R (R Z7648 u24 24) u88 88),(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u109 Z2327 109),(R Z3181 u64 64)⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),Z5494,(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,Z1608,(R u113 Z2614 113),Z3575⟩,⟨⟨Z992,(R (R Z6973 u24 24) u88 88),Z992,Z992⟩,Z1889,(R u102 Z2779 102),Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4762 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,Z7445,Z1322,Z1322⟩,Z2197,Z2999⟩,⟨⟨Z344,(R (R Z5152 u14 14) u78 78),Z344,Z344⟩,⟨(R u93 Z1495 93),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u80 Z755 80),Z5785,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u49 (R u1 Z1694 1) 49),Z2664,Z3644⟩,⟨⟨(R Z1037 u88 88),(R (R Z7083 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u102 Z1985 102),Z2834,Z4036⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4867,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1344,(R (R Z7509 u24 24) u88 88),Z1344,Z1344⟩,(R u107 Z2239 107),(R Z3073 u64 64)⟩,⟨⟨(R u80 Z384 80),(R (R Z5176 u14 14) u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1516 93),Z7703,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u113 Z2517 113),Z3339⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6781 u24 24) u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1784,(R u49 Z2682 49),Z3719⟩,⟨⟨Z1112,(R (R Z7190 u24 24) u88 88),Z1112,Z1112⟩,(R Z2022 u47 47),Z2867,(R (R Z4153 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4185 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1159 23),(R (R Z7256 u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2068,Z2957⟩,⟨⟨(R u65 Z231 65),(R (R Z5082 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u27 Z1414 27),(R (R Z7626 u64 64) u128 128),(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R Z2294 u76 76),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5240,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R (R Z7831 u64 64) u128 128),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,(R u113 Z2557 113),Z3464⟩,⟨⟨Z934,(R (R Z6873 u64 64) u128 128),Z934,Z934⟩,Z1862,Z2764,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1310,(R (R Z7427 u24 24) u88 88),Z1310,Z1310⟩,(R u102 Z2090 102),Z2986⟩,⟨⟨(R Z294 u78 78),(R (R Z5117 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u12 Z1433 12),(R (R Z7653 u24 24) u88 88),(R u12 Z1433 12),(R u12 Z1433 12)⟩,(R u45 Z2332 45),Z3191⟩,⟨⟨(R u109 Z657 109),Z5614,(R u109 Z657 109),(R u109 Z657 109)⟩,(R (R Z1646 u16 16) u24 24),Z2645,Z3613⟩,⟨⟨Z1003,(R (R Z6977 u24 24) u88 88),Z1003,Z1003⟩,(R u109 (R u102 Z1925 102) 109),(R u23 Z2791 23),Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4766 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1326,(R (R Z7460 u64 64) u128 128),Z1326,Z1326⟩,(R Z2203 u105 105),(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R Z350 u87 87),(R (R Z5156 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1499 93),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2505 49),(R Z3237 u47 47)⟩,⟨⟨(R u80 Z811 80),Z5814,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1731,Z2669,Z3660⟩,⟨⟨Z1042,(R (R Z7111 u24 24) u88 88),Z1042,Z1042⟩,(R u102 Z1989 102),(R Z2838 u87 87),(R (R Z4125 u14 14) u78 78)⟩⟩,⟨⟨⟨Z173,(R (R Z5058 u14 14) u78 78),Z173,Z173⟩,⟨Z1348,(R (R Z7567 u24 24) u88 88),Z1348,Z1348⟩,(R u43 Z2243 43),(R Z3077 u64 64)⟩,⟨⟨(R u80 Z394 80),(R (R Z5180 u14 14) u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1530,(R (R Z7732 u64 64) u128 128),Z1530,Z1530⟩,(R u113 Z2521 113),Z3375⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6806 u24 24) u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z1818 107),(R u113 Z2712 113),Z3759⟩,⟨⟨Z1126,Z7200,Z1126,Z1126⟩,Z2035,(R Z2887 u128 128),(R (R Z4162 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4280,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1167 23),(R (R Z7282 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u102 Z2078 102),Z2964⟩,⟨⟨Z244,(R (R Z5086 u14 14) u78 78),Z244,Z244⟩,⟨(R u27 Z1418 27),(R (R Z7635 u24 24) u88 88),(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R u45 Z2309 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u107 Z551 107),Z5373,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u23 Z1581 23),(R (R Z7841 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u49 Z2579 49),Z3496⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R (R Z6883 u64 64) u128 128),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,Z1877,Z2771,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4732,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1314,(R (R Z7431 u24 24) u88 88),Z1314,Z1314⟩,Z2094,Z2990⟩,⟨⟨(R u23 Z310 23),(R (R Z5122 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1457,(R (R Z7657 u24 24) u88 88),Z1457,Z1457⟩,(R u109 Z2358 109),Z3204⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5636,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),Z2651,Z3617⟩,⟨⟨Z1018,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z1018,Z1018⟩,(R u102 Z1973 102),(R u23 Z2807 23),Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4804,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1336,(R (R Z7488 u64 64) u128 128),Z1336,Z1336⟩,(R u43 Z2212 43),(R u107 Z3031 107)⟩,⟨⟨Z354,(R (R Z5161 u14 14) u78 78),Z354,Z354⟩,⟨(R u93 Z1504 93),(R (R Z7682 u24 24) u88 88),(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R u113 Z2509 113),(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z5869,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,(R u102 Z1768 102),Z2673,Z3686⟩,⟨⟨(R Z1091 u87 87),(R (R Z7115 u24 24) u88 88),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u102 Z1993 102),Z2843,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨Z180,(R (R Z5066 u14 14) u78 78),Z180,Z180⟩,⟨Z1353,(R (R Z7571 u24 24) u88 88),Z1353,Z1353⟩,(R u43 Z2247 43),(R Z3099 u128 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z5184 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1540 u14 14) u29 29),(R (R Z7753 u64 64) u128 128),(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,(R u49 Z2528 49),Z3395⟩,⟨⟨Z907,(R (R Z6821 u24 24) u88 88),Z907,Z907⟩,Z1833,(R u113 Z2719 113),Z3763⟩,⟨⟨Z1130,(R (R Z7228 u24 24) u88 88),Z1130,Z1130⟩,(R Z2046 u111 111),(R (R Z2891 u88 88) u128 128),(R (R Z4167 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4354,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1286 93),Z7409,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2082,Z2975⟩,⟨⟨(R Z270 u38 38),(R (R Z5093 u14 14) u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u27 Z1422 27),(R (R Z7643 u24 24) u88 88),(R u27 Z1422 27),(R u27 Z1422 27)⟩,(R u109 Z2316 109),Z3176⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),Z5441,(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨(R u27 Z1591 27),(R (R Z7851 u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2604 113),Z3555⟩,⟨⟨(R Z985 u87 87),(R (R Z6945 u64 64) u128 128),(R Z985 u87 87),(R Z985 u87 87)⟩,Z1885,Z2775,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4755 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1318,Z7435,Z1318,Z1318⟩,(R Z2176 u41 41),Z2995⟩,⟨⟨Z331,(R (R Z5126 u14 14) u78 78),Z331,Z331⟩,⟨(R (R Z1464 u76 76) u91 91),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,Z2435,(R Z3208 u128 128)⟩,⟨⟨(R (R (R Z749 u11 11) u16 16) u47 47),Z5650,(R (R (R Z749 u11 11) u16 16) u47 47),(R (R (R Z749 u11 11) u16 16) u47 47)⟩,(R u80 Z1657 80),Z2660,Z3633⟩,⟨⟨Z1030,(R (R Z7033 u64 64) u128 128),Z1030,Z1030⟩,(R u102 Z1980 102),Z2819,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4835,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1340,(R (R Z7504 u24 24) u88 88),Z1340,Z1340⟩,(R u107 Z2228 107),(R Z3047 u91 91)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5172 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1509 93),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u113 Z2513 113),Z3324⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z6745,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,(R u102 Z1774 102),Z2677,Z3710⟩,⟨⟨Z1102,Z7149,Z1102,Z1102⟩,(R Z2017 u47 47),(R (R Z2862 u24 24) u64 64),(R (R Z4139 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5070 u14 14) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1359,(R (R Z7575 u24 24) u88 88),Z1359,Z1359⟩,(R u43 (R u12 Z2251 12) 43),(R Z3103 u128 128)⟩,⟨⟨(R Z455 u105 105),(R (R Z5188 u14 14) u78 78),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u93 Z1550 93),(R (R Z7768 u64 64) u128 128),(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u113 Z2549 113),Z3432⟩,⟨⟨Z923,(R (R Z6825 u24 24) u88 88),Z923,Z923⟩,Z1844,Z2731,Z3794⟩,⟨⟨Z1140,(R (R Z7234 u24 24) u88 88),Z1140,Z1140⟩,Z2054,(R u113 Z2924 113),(R (R Z4174 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4182 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1145 u88 88),(R (R Z7247 u64 64) u128 128),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2059,Z2946⟩,⟨⟨(R u65 Z225 65),(R (R Z5078 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u27 (R Z1384 u11 11) 27),(R (R Z7604 u64 64) u128 128),(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,(R u107 Z2273 107),(R u109 Z3134 109)⟩,⟨⟨Z495,Z5203,Z495,Z495⟩,⟨Z1560,(R (R Z7816 u64 64) u128 128),Z1560,Z1560⟩,(R u113 Z2554 113),Z3439⟩,⟨⟨Z931,(R (R Z6847 u64 64) u128 128),Z931,Z931⟩,Z1856,(R Z2759 u38 38),Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4588,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1307,(R (R Z7424 u24 24) u88 88),Z1307,Z1307⟩,(R u102 Z2087 102),Z2983⟩,⟨⟨(R u102 Z286 102),(R (R Z5099 u14 14) u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u12 Z1430 12),(R (R Z7650 u24 24) u88 88),(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R Z3182 u64 64)⟩,⟨⟨Z618,Z5503,Z618,Z618⟩,(R u93 Z1614 93),(R u113 Z2616 113),Z3578⟩,⟨⟨Z993,(R (R Z6974 u24 24) u88 88),Z993,Z993⟩,Z1890,(R u102 Z2780 102),Z3873⟩⟩,⟨⟨⟨Z87,(R (R Z4763 u14 14) u78 78),Z87,Z87⟩,⟨Z1323,Z7451,Z1323,Z1323⟩,Z2200,(R u43 Z3002 43)⟩,⟨⟨(R Z347 u87 87),(R (R Z5153 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1496 93),(R (R Z7673 u24 24) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u80 Z2479 80),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u80 Z756 80),Z5786,(R u80 Z756 80),(R u80 Z756 80)⟩,(R u113 (R u65 Z1714 65) 113),Z2665,Z3652⟩,⟨⟨(R Z1038 u88 88),(R (R Z7095 u24 24) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u102 Z1986 102),(R Z2835 u87 87),Z4044⟩⟩,⟨⟨⟨Z160,Z4891,Z160,Z160⟩,⟨Z1345,(R (R Z7510 u24 24) u88 88),Z1345,Z1345⟩,(R u107 Z2240 107),(R Z3074 u64 64)⟩,⟨⟨Z386,(R (R Z5177 u14 14) u78 78),Z386,Z386⟩,⟨(R u93 Z1517 93),(R (R Z7704 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u113 Z2518 113),Z3352⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6794 u24 24) u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u43 Z1789 43),(R u49 Z2688 49),Z3722⟩,⟨⟨Z1113,Z7191,Z1113,Z1113⟩,Z2025,Z2869,(R (R Z4154 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4186 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1160 23),Z7257,(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2069,Z2958⟩,⟨⟨(R u65 Z232 65),(R (R Z5083 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u27 Z1415 27),(R (R Z7629 u64 64) u128 128),(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u45 Z2299 45),(R u109 Z3143 109)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z5243,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u27 Z1578 27),(R (R Z7836 u64 64) u128 128),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2558 113),Z3465⟩,⟨⟨Z936,(R (R Z6877 u64 64) u128 128),Z936,Z936⟩,Z1863,(R u102 Z2768 102),Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1311,(R (R Z7428 u24 24) u88 88),Z1311,Z1311⟩,(R u102 Z2091 102),Z2987⟩,⟨⟨Z300,(R (R Z5118 u14 14) u78 78),Z300,Z300⟩,⟨Z1450,(R (R Z7654 u24 24) u88 88),Z1450,Z1450⟩,(R u45 Z2335 45),Z3193⟩,⟨⟨(R u109 Z659 109),Z5615,(R u109 Z659 109),(R u109 Z659 109)⟩,(R (R Z1647 u24 24) u64 64),Z2646,Z3614⟩,⟨⟨Z1004,(R (R Z6978 u24 24) u88 88),Z1004,Z1004⟩,(R u109 Z1931 109),Z2795,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4767 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,(R (R Z7478 u64 64) u128 128),Z1327,Z1327⟩,(R Z2204 u105 105),(R u43 Z3016 43)⟩,⟨⟨(R Z351 u87 87),(R (R Z5158 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1500 93),(R (R Z7678 u24 24) u88 88),(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u113 Z2506 113),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u80 Z812 80),Z5854,(R u80 Z812 80),(R u80 Z812 80)⟩,(R Z1754 u38 38),Z2670,Z3680⟩,⟨⟨(R Z1067 u29 29),(R (R Z7112 u24 24) u88 88),(R Z1067 u29 29),(R Z1067 u29 29)⟩,(R u102 Z1990 102),(R Z2839 u87 87),(R (R Z4126 u14 14) u78 78)⟩⟩,⟨⟨⟨Z174,(R (R Z5060 u14 14) u78 78),Z174,Z174⟩,⟨Z1349,(R (R Z7568 u24 24) u88 88),Z1349,Z1349⟩,(R u43 Z2244 43),(R Z3078 u64 64)⟩,⟨⟨(R u80 Z397 80),(R (R Z5181 u14 14) u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1532,Z7739,Z1532,Z1532⟩,(R u49 Z2524 49),Z3378⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6817 u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u107 Z1819 107),(R u113 Z2713 113),Z3760⟩,⟨⟨Z1127,(R (R Z7201 u64 64) u128 128),Z1127,Z1127⟩,Z2038,(R (R Z2888 u88 88) u128 128),(R (R Z4164 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4334,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z7292 u64 64) u128 128),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,(R u102 Z2079 102),Z2965⟩,⟨⟨Z247,(R (R Z5087 u14 14) u78 78),Z247,Z247⟩,⟨(R u27 (R u12 Z1419 12) 27),(R (R Z7639 u24 24) u88 88),(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,(R u45 Z2310 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u107 Z556 107),Z5379,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,(R (R Z7842 u64 64) u128 128),Z1582,Z1582⟩,(R u49 Z2591 49),Z3517⟩,⟨⟨Z972,(R (R Z6889 u24 24) u88 88),Z972,Z972⟩,Z1879,(R u102 Z2772 102),Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4751 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1315,(R (R Z7432 u24 24) u88 88),Z1315,Z1315⟩,Z2095,Z2991⟩,⟨⟨(R u23 Z320 23),(R (R Z5123 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R Z1460 u76 76) u91 91),(R (R Z7658 u24 24) u88 88),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,(R u109 (R u102 Z2360 102) 109),(R Z3205 u128 128)⟩,⟨⟨Z724,Z5639,Z724,Z724⟩,(R (R (R Z1651 u16 16) u24 24) u64 64),Z2653,Z3618⟩,⟨⟨Z1019,(R (R Z6991 u64 64) u128 128),Z1019,Z1019⟩,(R u102 Z1975 102),Z2815,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1337,(R (R Z7489 u24 24) u88 88),Z1337,Z1337⟩,(R u43 Z2213 43),(R u107 Z3033 107)⟩,⟨⟨Z357,(R (R Z5162 u14 14) u78 78),Z357,Z357⟩,⟨(R u93 Z1505 93),(R (R Z7683 u24 24) u88 88),(R u93 Z1505 93),(R u93 Z1505 93)⟩,(R u113 Z2510 113),(R Z3263 u111 111)⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z6719 u24 24) u88 88),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,(R u102 Z1769 102),Z2674,Z3688⟩,⟨⟨Z1095,(R (R Z7116 u24 24) u88 88),Z1095,Z1095⟩,(R u102 Z1994 102),Z2846,(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨Z186,(R (R Z5067 u14 14) u78 78),Z186,Z186⟩,⟨Z1354,(R (R Z7572 u24 24) u88 88),Z1354,Z1354⟩,(R u43 Z2248 43),(R Z3100 u128 128)⟩,⟨⟨(R u65 Z437 65),(R (R Z5185 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1546 93),Z7757,(R u93 Z1546 93),(R u93 Z1546 93)⟩,(R u49 Z2530 49),Z3399⟩,⟨⟨Z920,(R (R Z6822 u24 24) u88 88),Z920,Z920⟩,Z1837,(R u113 Z2720 113),Z3764⟩,⟨⟨Z1131,(R (R Z7229 u24 24) u88 88),Z1131,Z1131⟩,(R Z2047 u111 111),(R (R Z2892 u88 88) u128 128),(R (R Z4168 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4366,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1287 93),(R (R Z7410 u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2083,Z2976⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z5095 u14 14) u78 78),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u27 (R u12 Z1423 12) 27),(R (R Z7644 u24 24) u88 88),(R u27 (R u12 Z1423 12) 27),(R u27 (R u12 Z1423 12) 27)⟩,(R u109 Z2317 109),Z3178⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z5478,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R u23 Z1592 23),(R (R Z7852 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2605 113),Z3559⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z6947 u24 24) u88 88),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,Z1886,(R u102 Z2776 102),Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4758 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1319,Z7442,Z1319,Z1319⟩,(R Z2178 u41 41),Z2996⟩,⟨⟨Z333,(R (R Z5148 u14 14) u78 78),Z333,Z333⟩,⟨(R Z1465 u76 76),(R (R Z7667 u24 24) u88 88),(R Z1465 u76 76),(R Z1465 u76 76)⟩,(R (R Z2456 u47 47) u64 64),Z3209⟩,⟨⟨(R (R Z750 u11 11) u47 47),Z5760,(R (R Z750 u11 11) u47 47),(R (R Z750 u11 11) u47 47)⟩,(R u80 Z1663 80),Z2661,Z3635⟩,⟨⟨Z1031,(R (R Z7036 u64 64) u128 128),Z1031,Z1031⟩,(R u102 Z1981 102),Z2821,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,Z4836,Z139,Z139⟩,⟨Z1341,(R (R Z7506 u24 24) u88 88),Z1341,Z1341⟩,(R u107 Z2229 107),Z3052⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5173 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1513 93),Z7688,(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u113 Z2514 113),Z3325⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z6752 u24 24) u88 88),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,(R u102 Z1775 102),Z2678,Z3713⟩,⟨⟨Z1103,(R (R Z7151 u64 64) u128 128),Z1103,Z1103⟩,(R Z2018 u47 47),(R (R Z2864 u24 24) u64 64),(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z5071 u14 14) u78 78),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u27 Z1362 27),(R (R Z7576 u24 24) u88 88),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u43 (R u12 Z2252 12) 43),(R Z3104 u128 128)⟩,⟨⟨Z459,(R (R Z5189 u14 14) u78 78),Z459,Z459⟩,⟨(R u93 Z1552 93),(R (R Z7775 u64 64) u128 128),(R u93 Z1552 93),(R u93 Z1552 93)⟩,(R u113 Z2550 113),Z3433⟩,⟨⟨Z924,(R (R Z6826 u24 24) u88 88),Z924,Z924⟩,Z1847,Z2734,Z3799⟩,⟨⟨Z1141,(R (R Z7236 u24 24) u88 88),Z1141,Z1141⟩,Z2055,(R u113 Z2928 113),(R (R Z4176 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4183 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,Z7248,Z1146,Z1146⟩,Z2066,Z2947⟩,⟨⟨(R u65 Z226 65),(R (R Z5079 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u27 (R Z1385 u11 11) 27),(R (R Z7617 u64 64) u128 128),(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,(R u107 Z2274 107),(R u109 Z3137 109)⟩,⟨⟨Z505,Z5207,Z505,Z505⟩,⟨(R Z1571 u78 78),(R (R Z7817 u64 64) u128 128),(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u113 Z2555 113),Z3460⟩,⟨⟨Z932,(R (R Z6855 u64 64) u128 128),Z932,Z932⟩,Z1858,Z2762,Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4600,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1308,(R (R Z7425 u24 24) u88 88),Z1308,Z1308⟩,(R u102 Z2088 102),Z2984⟩,⟨⟨(R u102 Z289 102),(R (R Z5100 u14 14) u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1431,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z1431,Z1431⟩,Z2329,(R Z3184 u64 64)⟩,⟨⟨(R u45 Z631 45),Z5505,(R u45 Z631 45),(R u45 Z631 45)⟩,(R (R Z1623 u87 87) u91 91),(R u113 Z2617 113),Z3579⟩,⟨⟨Z998,(R (R Z6975 u24 24) u88 88),Z998,Z998⟩,(R u109 (R u102 Z1918 102) 109),Z2782,Z3874⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4764 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1324,(R (R Z7452 u64 64) u128 128),Z1324,Z1324⟩,Z2201,(R u43 Z3005 43)⟩,⟨⟨Z348,(R (R Z5154 u14 14) u78 78),Z348,Z348⟩,⟨(R u93 Z1497 93),(R (R Z7674 u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2482 u111 111) u128 128),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u80 Z758 80),Z5787,(R u80 Z758 80),(R u80 Z758 80)⟩,(R u113 (R u65 Z1720 65) 113),Z2666,Z3654⟩,⟨⟨(R Z1040 u88 88),(R (R Z7108 u24 24) u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u102 Z1987 102),(R Z2836 u87 87),(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4901,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1346,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),Z1346,Z1346⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z3075 u64 64)⟩,⟨⟨(R u80 Z388 80),(R (R Z5178 u14 14) u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1518 93),(R (R Z7722 u64 64) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2519 113),Z3357⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6796,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1807,Z2705,Z3756⟩,⟨⟨Z1114,Z7192,Z1114,Z1114⟩,Z2028,Z2872,(R (R Z4155 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4188 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1161 23),Z7263,(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u102 Z2076 102),Z2959⟩,⟨⟨(R u65 Z233 65),(R (R Z5084 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u27 (R u12 Z1416 12) 27),(R (R Z7633 u24 24) u88 88),(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,(R u45 Z2300 45),(R u109 Z3145 109)⟩,⟨⟨(R Z510 u78 78),Z5244,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1579 27),Z7837,(R u27 Z1579 27),(R u27 Z1579 27)⟩,Z2574,Z3467⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R (R Z6880 u64 64) u128 128),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,Z1866,Z2769,Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1312,(R (R Z7429 u24 24) u88 88),Z1312,Z1312⟩,Z2092,Z2988⟩,⟨⟨(R u23 Z308 23),(R (R Z5120 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1452,(R (R Z7655 u24 24) u88 88),Z1452,Z1452⟩,(R u109 Z2356 109),Z3202⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5622,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R Z1648 u16 16) u64 64),Z2647,Z3615⟩,⟨⟨Z1005,(R (R Z6979 u24 24) u88 88),Z1005,Z1005⟩,(R u102 Z1970 102),(R u23 Z2796 23),Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4771,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1334,(R (R Z7485 u64 64) u128 128),Z1334,Z1334⟩,(R Z2205 u105 105),(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z352 u87 87),(R (R Z5159 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1501 93),(R (R Z7679 u24 24) u88 88),(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u113 Z2507 113),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u80 Z813 80),Z5857,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1755,Z2671,Z3683⟩,⟨⟨(R u93 Z1076 93),(R (R Z7113 u24 24) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u102 Z1991 102),Z2840,(R (R Z4127 u14 14) u78 78)⟩⟩,⟨⟨⟨Z177,(R (R Z5063 u14 14) u78 78),Z177,Z177⟩,⟨Z1350,(R (R Z7569 u24 24) u88 88),Z1350,Z1350⟩,(R u43 Z2245 43),Z3093⟩,⟨⟨(R Z402 u88 88),(R (R Z5182 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1534,(R (R Z7740 u64 64) u128 128),Z1534,Z1534⟩,(R u49 Z2525 49),Z3392⟩,⟨⟨Z894,(R (R Z6819 u24 24) u88 88),Z894,Z894⟩,(R u107 Z1827 107),(R u113 Z2714 113),Z3761⟩,⟨⟨Z1128,(R (R Z7215 u24 24) u88 88),Z1128,Z1128⟩,(R Z2043 u111 111),(R Z2889 u88 88),(R (R Z4165 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4336,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1254,(R (R Z7399 u24 24) u88 88),Z1254,Z1254⟩,Z2080,Z2971⟩,⟨⟨(R Z268 u14 14),(R (R Z5089 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u27 Z1420 27),(R (R Z7641 u24 24) u88 88),(R u27 Z1420 27),(R u27 Z1420 27)⟩,(R u45 Z2311 45),Z3158⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z5434,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R Z7845 u64 64) u128 128),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,(R u113 Z2602 113),Z3540⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z6905 u24 24) u88 88),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,Z1882,Z2773,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4752 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),Z1316,Z1316⟩,Z2155,Z2993⟩,⟨⟨Z328,(R (R Z5124 u14 14) u78 78),Z328,Z328⟩,⟨(R (R Z1462 u76 76) u91 91),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,(R u109 Z2361 109),(R Z3206 u128 128)⟩,⟨⟨(R (R (R Z746 u11 11) u16 16) u47 47),Z5647,(R (R (R Z746 u11 11) u16 16) u47 47),(R (R (R Z746 u11 11) u16 16) u47 47)⟩,Z1652,Z2654,Z3619⟩,⟨⟨Z1025,Z6999,Z1025,Z1025⟩,(R u102 Z1976 102),Z2816,Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4812,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1338,(R (R Z7502 u24 24) u88 88),Z1338,Z1338⟩,(R u43 Z2222 43),(R u107 Z3037 107)⟩,⟨⟨Z360,(R (R Z5163 u14 14) u78 78),Z360,Z360⟩,⟨(R u93 Z1506 93),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u113 Z2511 113),Z3317⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z6730 u64 64) u128 128),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,(R u102 Z1770 102),Z2675,Z3707⟩,⟨⟨Z1100,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z1100,Z1100⟩,(R u102 Z1995 102),Z2852,(R (R Z4137 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5068 u14 14) u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1355,(R (R Z7573 u24 24) u88 88),Z1355,Z1355⟩,(R u43 (R u12 Z2249 12) 43),(R Z3101 u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5186 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1547 93),(R (R Z7762 u64 64) u128 128),(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R u49 Z2531 49),Z3412⟩,⟨⟨Z921,(R (R Z6823 u24 24) u88 88),Z921,Z921⟩,Z1840,(R u113 Z2725 113),Z3771⟩,⟨⟨Z1138,(R (R Z7230 u24 24) u88 88),Z1138,Z1138⟩,(R Z2048 u111 111),(R u49 Z2902 49),(R (R Z4170 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4448,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1290,(R (R Z7411 u24 24) u88 88),Z1290,Z1290⟩,Z2084,Z2978⟩,⟨⟨Z276,(R (R Z5096 u14 14) u78 78),Z276,Z276⟩,⟨(R u12 Z1425 12),(R (R Z7646 u24 24) u88 88),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u109 Z2325 109),(R Z3179 u64 64)⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),Z5480,(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,(R u93 Z1601 93),(R u113 Z2612 113),Z3561⟩,⟨⟨Z989,(R (R Z6959 u24 24) u88 88),Z989,Z989⟩,Z1887,(R u102 Z2777 102),Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4759 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1320,(R (R Z7443 u64 64) u128 128),Z1320,Z1320⟩,(R Z2179 u41 41),Z2997⟩,⟨⟨Z335,(R (R Z5150 u14 14) u78 78),Z335,Z335⟩,⟨(R u93 Z1493 93),(R (R Z7668 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2457 u16 16) u47 47),(R Z3210 u128 128)⟩,⟨⟨(R u80 Z752 80),Z5776,(R u80 Z752 80),(R u80 Z752 80)⟩,(R (R Z1673 u88 88) u128 128),Z2662,Z3639⟩,⟨⟨Z1035,(R (R Z7041 u24 24) u88 88),Z1035,Z1035⟩,(R u102 Z1982 102),Z2827,Z3988⟩⟩,⟨⟨⟨Z141,Z4859,Z141,Z141⟩,⟨Z1342,(R (R Z7507 u24 24) u88 88),Z1342,Z1342⟩,(R u107 Z2230 107),Z3061⟩,⟨⟨Z380,(R (R Z5174 u14 14) u78 78),Z380,Z380⟩,⟨(R u93 Z1514 93),Z7695,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u113 Z2515 113),Z3326⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6758,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u102 Z1776 102),Z2679,Z3715⟩,⟨⟨Z1104,Z7160,Z1104,Z1104⟩,(R Z2020 u47 47),(R (R Z2865 u24 24) u64 64),(R (R Z4150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z5072 u14 14) u78 78),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u27 Z1371 27),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u107 Z2269 107),Z3105⟩,⟨⟨(R u12 Z474 12),(R (R Z5190 u14 14) u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1554 93),(R (R Z7786 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u113 Z2551 113),Z3434⟩,⟨⟨Z926,(R (R Z6827 u24 24) u88 88),Z926,Z926⟩,Z1849,Z2736,Z3800⟩,⟨⟨(R Z1142 u88 88),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2056,(R u113 Z2934 113),(R (R Z4178 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4184 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),Z7255,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2067,Z2953⟩,⟨⟨(R u65 Z227 65),(R (R Z5081 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,(R (R Z7622 u64 64) u128 128),Z1413,Z1413⟩,(R u107 Z2276 107),(R u109 Z3139 109)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5238,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1572,(R (R Z7829 u64 64) u128 128),Z1572,Z1572⟩,(R u113 Z2556 113),Z3463⟩,⟨⟨Z933,(R (R Z6868 u64 64) u128 128),Z933,Z933⟩,Z1859,(R u102 Z2763 102),Z3828⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1309,(R (R Z7426 u24 24) u88 88),Z1309,Z1309⟩,(R u102 Z2089 102),Z2985⟩,⟨⟨(R u102 Z292 102),(R (R Z5101 u14 14) u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u12 Z1432 12),(R (R Z7652 u24 24) u88 88),(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u45 Z2330 45),Z3189⟩,⟨⟨(R u45 Z633 45),Z5611,(R u45 Z633 45),(R u45 Z633 45)⟩,Z1625,Z2628,Z3601⟩,⟨⟨Z999,(R (R Z6976 u24 24) u88 88),Z999,Z999⟩,(R u109 (R u102 Z1924 102) 109),Z2787,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4765 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1325,Z7459,Z1325,Z1325⟩,(R Z2202 u105 105),(R u43 Z3007 43)⟩,⟨⟨(R Z349 u87 87),(R (R Z5155 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1498 93),(R (R Z7675 u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2490 49),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R Z776 u111 111),Z5788,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u113 (R u65 Z1723 65) 113),Z2667,Z3656⟩,⟨⟨(R Z1041 u88 88),(R (R Z7109 u24 24) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u102 Z1988 102),(R Z2837 u87 87),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R (R Z5057 u14 14) u78 78),Z164,Z164⟩,⟨Z1347,(R (R Z7530 u64 64) u128 128),Z1347,Z1347⟩,Z2242,Z3076⟩,⟨⟨(R u80 Z390 80),(R (R Z5179 u14 14) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1519,(R (R Z7731 u64 64) u128 128),Z1519,Z1519⟩,(R u113 Z2520 113),Z3372⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6805 u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z1815 107),(R u113 Z2708 113),Z3758⟩,⟨⟨Z1115,Z7193,Z1115,Z1115⟩,Z2032,Z2878,(R (R Z4156 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4262,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1164 23),(R (R Z7264 u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u102 Z2077 102),Z2962⟩,⟨⟨(R u65 Z239 65),(R (R Z5085 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u27 Z1417 27),(R (R Z7634 u24 24) u88 88),(R u27 Z1417 27),(R u27 Z1417 27)⟩,(R u45 Z2301 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5245,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u23 Z1580 23),(R (R Z7839 u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u49 Z2576 49),Z3488⟩,⟨⟨(R u27 (R u23 Z953 23) 27),(R (R Z6882 u64 64) u128 128),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,Z1876,(R u102 Z2770 102),Z3848⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4724,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1313,(R (R Z7430 u24 24) u88 88),Z1313,Z1313⟩,Z2093,Z2989⟩,⟨⟨Z309,(R (R Z5121 u14 14) u78 78),Z309,Z309⟩,⟨Z1454,(R (R Z7656 u24 24) u88 88),Z1454,Z1454⟩,(R u109 (R u102 Z2357 102) 109),Z3203⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5623,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R (R Z1649 u16 16) u24 24) u64 64),Z2648,Z3616⟩,⟨⟨Z1017,(R (R Z6980 u24 24) u88 88),Z1017,Z1017⟩,(R u102 Z1972 102),(R u23 Z2797 23),Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4789,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1335,(R (R Z7487 u64 64) u128 128),Z1335,Z1335⟩,(R Z2206 u105 105),(R u107 Z3028 107)⟩,⟨⟨Z353,(R (R Z5160 u14 14) u78 78),Z353,Z353⟩,⟨(R u93 Z1503 93),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2508 113),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u80 Z823 80),Z5858,(R u80 Z823 80),(R u80 Z823 80)⟩,(R Z1756 u38 38),Z2672,Z3684⟩,⟨⟨(R u93 Z1077 93),(R (R Z7114 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u102 Z1992 102),Z2841,(R (R Z4128 u14 14) u78 78)⟩⟩,⟨⟨⟨Z179,(R (R Z5064 u14 14) u78 78),Z179,Z179⟩,⟨Z1351,(R (R Z7570 u24 24) u88 88),Z1351,Z1351⟩,(R u43 (R u12 Z2246 12) 43),Z3098⟩,⟨⟨(R u1 Z414 1),(R (R Z5183 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1537,(R (R Z7747 u64 64) u128 128),Z1537,Z1537⟩,(R u49 Z2526 49),Z3394⟩,⟨⟨Z906,(R (R Z6820 u24 24) u88 88),Z906,Z906⟩,(R u107 Z1828 107),(R u113 Z2718 113),Z3762⟩,⟨⟨Z1129,(R (R Z7227 u24 24) u88 88),Z1129,Z1129⟩,(R Z2044 u111 111),(R (R Z2890 u88 88) u128 128),(R (R Z4166 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4342,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1279 u29 29),Z7401,(R Z1279 u29 29),(R Z1279 u29 29)⟩,Z2081,Z2973⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z5092 u14 14) u78 78),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u27 (R u12 Z1421 12) 27),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u27 (R u12 Z1421 12) 27),(R u27 (R u12 Z1421 12) 27)⟩,(R u109 Z2315 109),Z3165⟩,⟨⟨(R u12 Z579 12),Z5440,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R (R Z7848 u64 64) u128 128),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,(R u113 Z2603 113),Z3553⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z6934 u24 24) u88 88),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,Z1884,(R u102 Z2774 102),Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4753 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1317,Z7434,Z1317,Z1317⟩,Z2175,Z2994⟩,⟨⟨Z330,(R (R Z5125 u14 14) u78 78),Z330,Z330⟩,⟨(R (R Z1463 u76 76) u91 91),(R (R Z7665 u24 24) u88 88),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,(R u109 (R u102 Z2363 102) 109),(R Z3207 u128 128)⟩,⟨⟨(R (R (R Z747 u11 11) u16 16) u47 47),Z5648,(R (R (R Z747 u11 11) u16 16) u47 47),(R (R (R Z747 u11 11) u16 16) u47 47)⟩,(R u80 Z1654 80),Z2659,Z3620⟩,⟨⟨Z1029,(R (R Z7000 u64 64) u128 128),Z1029,Z1029⟩,(R u102 Z1979 102),Z2818,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4828,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1339,(R (R Z7503 u24 24) u88 88),Z1339,Z1339⟩,(R (R u43 (R (R Z2225 u11 11) u41 41) 43) u47 47),(R u107 Z3042 107)⟩,⟨⟨Z366,(R (R Z5164 u14 14) u78 78),Z366,Z366⟩,⟨(R u93 Z1507 93),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u113 Z2512 113),Z3319⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z6736 u24 24) u88 88),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,Z1771,Z2676,Z3708⟩,⟨⟨Z1101,Z7129,Z1101,Z1101⟩,Z1996,(R Z2861 u64 64),(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5069 u14 14) u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1356,(R (R Z7574 u24 24) u88 88),Z1356,Z1356⟩,(R u43 Z2250 43),Z3102⟩,⟨⟨(R u65 Z446 65),(R (R Z5187 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1549 93),(R (R Z7765 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,(R u49 Z2532 49),Z3418⟩,⟨⟨Z922,(R (R Z6824 u24 24) u88 88),Z922,Z922⟩,Z1841,(R u113 Z2726 113),Z3773⟩,⟨⟨Z1139,(R (R Z7232 u24 24) u88 88),Z1139,Z1139⟩,Z2049,(R u113 Z2921 113),(R (R Z4172 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4460,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1299 93),(R (R Z7422 u64 64) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2085,Z2979⟩,⟨⟨(R u102 Z277 102),(R (R Z5097 u14 14) u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1426,(R (R Z7647 u24 24) u88 88),Z1426,Z1426⟩,(R u109 Z2326 109),(R Z3180 u64 64)⟩,⟨⟨(R u12 (R Z589 u11 11) 12),Z5491,(R u12 (R Z589 u11 11) 12),(R u12 (R Z589 u11 11) 12)⟩,(R u93 Z1602 93),(R u113 Z2613 113),Z3572⟩,⟨⟨Z991,(R (R Z6972 u24 24) u88 88),Z991,Z991⟩,Z1888,Z2778,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4761 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1321,Z7444,Z1321,Z1321⟩,Z2195,Z2998⟩,⟨⟨Z341,(R (R Z5151 u14 14) u78 78),Z341,Z341⟩,⟨(R u93 Z1494 93),(R (R Z7669 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3211⟩,⟨⟨(R u80 Z753 80),Z5777,(R u80 Z753 80),(R u80 Z753 80)⟩,(R u49 (R u1 Z1688 1) 49),Z2663,Z3641⟩,⟨⟨(R Z1036 u88 88),(R (R Z7070 u24 24) u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u102 Z1983 102),Z2830,Z3990⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4866,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1343,(R (R Z7508 u24 24) u88 88),Z1343,Z1343⟩,(R u107 Z2238 107),Z3067⟩,⟨⟨(R u80 Z381 80),(R (R Z5175 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1515 93),(R (R Z7696 u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u113 Z2516 113),Z3337⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6763 u64 64) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1781,Z2680,Z3716⟩,⟨⟨Z1105,(R (R Z7162 u64 64) u128 128),Z1105,Z1105⟩,(R Z2021 u47 47),(R (R Z2866 u24 24) u64 64),(R (R Z4152 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5073 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u27 (R Z1381 u11 11) 27),(R (R Z7587 u64 64) u128 128),(R u27 (R Z1381 u11 11) 27),(R u27 (R Z1381 u11 11) 27)⟩,(R u107 Z2270 107),(R u45 Z3108 45)⟩,⟨⟨(R u12 Z475 12),(R (R Z5191 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1556,(R (R Z7793 u64 64) u128 128),Z1556,Z1556⟩,(R u113 Z2552 113),Z3436⟩,⟨⟨Z927,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z927,Z927⟩,Z1850,Z2745,Z3801⟩,⟨⟨(R Z1143 u88 88),Z7238,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2057,(R u113 Z2937 113),(R (R Z4180 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25347 ok25347)
