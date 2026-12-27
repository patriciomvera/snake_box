import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s17365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564659515416) (lf 57349) (lf 57349)) (node (lf 3691323417) (lf 122607358967856) (lf 3691323417) (lf 3691323417)) (lf 876645) (lf 3260711)) (node (node (lf 1171471) (lf 819749700785061918) (lf 1171471) (lf 1171471)) (node (lf 97926681115941660810297348) (lf 7674638242969750470664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 131957033566408) (lf 3309923)) (node (node (lf 999903581619609742) (lf 900819992575541302) (lf 999903581619609742) (lf 999903581619609742)) (lf 131405666967695) (lf 141303419363565) (lf 113254932439064)) (node (node (lf 1062946280693907596) (lf 9371900858127027437632) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1777863) (lf 14093884496544902529118) (lf 1080963977066709046))) (node (node (node (lf 1409392645) (lf 1080963973643681816) (lf 1409392645) (lf 1409392645)) (node (lf 173731159212093) (lf 140752454975524) (lf 173731159212093) (lf 173731159212093)) (lf 1925315) (lf 3178813)) (node (node (lf 1225023080049508360) (lf 1008893186003435550) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 13893181639) (lf 140748226936846) (lf 13893181639) (lf 13893181639)) (lf 13429788193594314408036) (lf 3457393)) (node (node (lf 1315106069458231330) (lf 1135019267827138636) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 62127843418185) (lf 111830139851395719213236274) (lf 878301993499017246)) (node (node (lf 16040583339) (lf 1144046255204139120) (lf 16040583339) (lf 16040583339)) (lf 8120967257) (lf 141304224686273) (lf 1144021520621748288))) (node (node (node (lf 2617368583) (lf 1144024264971190296) (lf 2617368583) (lf 2617368583)) (node (lf 140200686117023) (lf 140752455024682) (lf 140200686117023) (lf 140200686117023)) (lf 16443580645) (lf 3490121)) (node (node (lf 14295408773) (lf 1080963973643681832) (lf 14295408773) (lf 14295408773)) (node (lf 8560262142083443769480) (lf 1153012775078117412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8855504637150434525356) (lf 3506553)) (node (node (lf 22542605918217) (lf 7600923349557583544374) (lf 22542605918217) (lf 22542605918217)) (lf 132506252353741) (lf 8121147507) (lf 116561319460904)) (node (node (lf 16174817457) (lf 1004384090159480844) (lf 16174817457) (lf 16174817457)) (lf 2056415) (lf 3293443) (lf 116561319755860))) (node (node (node (lf 13422895236) (lf 1080987063388209176) (lf 13422895236) (lf 13422895236)) (node (lf 141300197744801) (lf 1062977070374420584) (lf 141300197744801) (lf 141300197744801)) (lf 16040927463) (lf 3539285)) (node (node (lf 2080595979) (lf 954875276826345512) (lf 2080595979) (lf 2080595979)) (lf 100344827939109294114947084) (lf 17114718443) (lf 13086556184)) (node (node (lf 1342130965958639626) (lf 8855392018564662329398) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 102762089264516544363790356) (lf 2072827) (lf 123158389948512)) (node (node (lf 16376021156) (lf 1004393985898496014) (lf 16376021156) (lf 16376021156)) (lf 1826975) (lf 3424537) (lf 1008893184392282136)))) (node (node (node (node (lf 155655) (lf 116559775957016) (lf 155655) (lf 155655)) (node (lf 8120705065) (lf 129757338665068) (lf 8120705065) (lf 8120705065)) (lf 942183) (lf 3260715)) (node (node (lf 10671480971) (lf 954857689606422558) (lf 10671480971) (lf 10671480971)) (node (lf 125908377247941) (lf 7674701293364533772296) (lf 125908377247941) (lf 125908377247941)) (lf 7449960523) (lf 3342697)) (node (node (lf 123708011454623) (lf 1008906383632629814) (lf 123708011454623) (lf 123708011454623)) (lf 8781650092566125265038) (lf 141303419347177) (lf 123158389325848)) (node (node (lf 11879669903) (lf 9371900864724097204300) (lf 11879669903) (lf 11879669903)) (lf 2023635) (lf 9445881521099734106334) (lf 107214598504502))) (node (node (node (lf 4630683653) (lf 900825483422728216) (lf 4630683653) (lf 4630683653)) (node (lf 69823350956087) (lf 1004417077253636134) (lf 69823350956087) (lf 69823350956087)) (lf 1876069) (lf 3350935)) (node (node (lf 3422724115) (lf 105564659515432) (lf 3422724115) (lf 3422724115)) (node (lf 57729796874311) (lf 96767761154096) (lf 57729796874311) (lf 57729796874311)) (lf 132507057873101) (lf 3424627)) (node (node (lf 15369347237) (lf 1008922876307046484) (lf 15369347237) (lf 15369347237)) (lf 7583965261) (lf 68727329415253) (lf 1008913529518686238)) (node (node (lf 16040386703) (lf 1004384089891045384) (lf 16040386703) (lf 16040386703)) (lf 8120901657) (lf 1157564759124345024) (lf 1135017070347386952))) (node (node (node (lf 1122313) (lf 1135019264605519896) (lf 1122313) (lf 1122313)) (node (lf 1564831) (lf 1044957720908464176) (lf 1564831) (lf 1564831)) (lf 15906676933) (lf 3490125)) (node (node (lf 2080563219) (lf 900825483422728232) (lf 2080563219) (lf 2080563219)) (node (lf 5167996939) (lf 8560226090190170095654) (lf 5167996939) (lf 5167996939)) (lf 62129856929871) (lf 3391869)) (node (node (lf 57727112241161) (lf 8855337975369133785142) (lf 57727112241161) (lf 57727112241161)) (lf 1080987069898670284) (lf 17114783987) (lf 138551552344104)) (node (node (lf 1378164161762451490) (lf 1004396184787566604) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 6510321741) (lf 3178765) (lf 1135030262339436640))) (node (node (node (lf 2885804043) (lf 131949449314328) (lf 2885804043) (lf 2885804043)) (node (lf 140750441922720) (lf 1099008066416705644) (lf 140750441922720) (lf 140750441922720)) (lf 66527500738633) (lf 3359067)) (node (node (lf 1310860) (lf 1008919572671741992) (lf 1310860) (lf 1310860)) (lf 130305886871693) (lf 1974385) (lf 13087637528)) (node (node (lf 97318390292645) (lf 8855446061760190873654) (lf 97318390292645) (lf 97318390292645)) (lf 972894631594852500) (lf 2072701) (lf 11544060024)) (node (node (lf 1499191) (lf 1004417075643023374) (lf 1499191) (lf 1499191)) (lf 1585320401457348696) (lf 3440927) (lf 1144001175226662936)))) (node (node (node (node (lf 1597573) (lf 138550008840216) (lf 1597573) (lf 1597573)) (node (lf 1405189058732671016) (lf 1004393987374891044) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 1925349) (lf 3260721)) (node (node (lf 13892837519) (lf 1144008873956327454) (lf 13892837519) (lf 13892837519)) (node (lf 8412670170696942895236) (lf 8707800026287440527368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726059) (lf 3309933)) (node (node (lf 319523) (lf 1144014372453990454) (lf 319523) (lf 319523)) (lf 62127843434573) (lf 132507057660081) (lf 138549404860440)) (node (node (lf 16040468647) (lf 1135020364117508174) (lf 16040468647) (lf 16040468647)) (lf 2023575) (lf 9408965512754617893054) (lf 1144021519950659638))) (node (node (node (lf 10000375941) (lf 1080969471201902616) (lf 10000375941) (lf 10000375941)) (node (lf 1581247) (lf 1004399485335765034) (lf 1581247) (lf 1581247)) (lf 7047258149) (lf 3227973)) (node (node (lf 1220629) (lf 11543707688) (lf 1220629) (lf 1220629)) (node (lf 99135754527527676485877768) (lf 104464342564924) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132507057823949) (lf 3228021)) (node (node (lf 10847144912192706764834) (lf 1080987067414872160) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 7584096337) (lf 13724936101522781798484) (lf 1144021518340046878)) (node (node (lf 1071961176328683662) (lf 1004407179635572744) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 761931) (lf 1157563658807279808) (lf 1144026468625399884))) (node (node (node (lf 2751668233) (lf 113257751363608) (lf 2751668233) (lf 2751668233)) (node (lf 17114325175) (lf 1004410480989077554) (lf 17114325175) (lf 17114325175)) (lf 15369543845) (lf 3440975)) (node (node (lf 12282159251) (lf 1080969471201902632) (lf 12282159251) (lf 12282159251)) (node (lf 8634004080183119200394) (lf 8560226106682844512324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13503521126143666995278) (lf 3359103)) (node (node (lf 2751766537) (lf 7822338321638029361206) (lf 2751766537) (lf 2751766537)) (lf 942163) (lf 1144050111280365750) (lf 100067101401142)) (node (node (lf 1466515) (lf 1004407179904008204) (lf 1466515) (lf 1466515)) (lf 8389369933) (lf 3457297) (lf 1135039060579942512))) (node (node (node (lf 1155085) (lf 139646433427480) (lf 1155085) (lf 1155085)) (node (lf 1614019) (lf 7674512142180183867400) (lf 1614019) (lf 1614019)) (lf 108807751488355205487820840) (lf 3408225)) (node (node (lf 34636696870935) (lf 1135030259721961512) (lf 34636696870935) (lf 34636696870935)) (lf 1062963875027697860) (lf 62129856913457) (lf 107214597963800)) (node (node (lf 130303739125925) (lf 9298239977124063477814) (lf 130303739125925) (lf 130303739125925)) (lf 729111) (lf 14020088513050675216444) (lf 138551552737404)) (node (node (lf 34638307680295) (lf 1004396185324437524) (lf 34638307680295) (lf 34638307680295)) (lf 123709622460577) (lf 3178789) (lf 109955994943512)))) (node (node (node (node (lf 1597587) (lf 918834384642424856) (lf 1597587) (lf 1597587)) (node (lf 16778772650) (lf 1004407181514620964) (lf 16778772650) (lf 16778772650)) (lf 1925351) (lf 3277107)) (node (node (lf 3288457225) (lf 819742001653530654) (lf 3288457225) (lf 3288457225)) (node (lf 4899528711) (lf 1153049057083326472) (lf 4899528711) (lf 4899528711)) (lf 68726792478797) (lf 3309935)) (node (node (lf 1368227) (lf 927853684967718988) (lf 1368227) (lf 1368227)) (lf 62128917192783) (lf 8892402629997261095088) (lf 107213927727134)) (node (node (lf 12819194023) (lf 1135023662652391508) (lf 12819194023) (lf 12819194023)) (lf 5973385289) (lf 141304358904033) (lf 954870336271843392))) (node (node (node (lf 13221666949) (lf 927851479636181016) (lf 13221666949) (lf 13221666949)) (node (lf 106115691372703) (lf 1044957720505810986) (lf 106115691372703) (lf 106115691372703)) (lf 7852564549) (lf 3375433)) (node (node (lf 1243039678253408274) (lf 918834384642424872) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 128107132035209) (lf 140753058922600) (lf 128107132035209) (lf 128107132035209)) (lf 139104127590573) (lf 3375481)) (node (node (lf 15503646887) (lf 1144046258291196016) (lf 15503646887) (lf 15503646887)) (lf 132505178595529) (lf 16980549845) (lf 100060054863912)) (node (node (lf 7583834161) (lf 1062972116733624328) (lf 7583834161) (lf 7583834161)) (lf 1007691) (lf 3227907) (lf 113262784872526))) (node (node (node (lf 109960357789828) (lf 1080980466318344216) (lf 109960357789828) (lf 109960357789828)) (node (lf 35738356260913) (lf 1071979319612260414) (lf 35738356260913) (lf 35738356260913)) (lf 7047274535) (lf 3391829)) (node (node (lf 1677910037) (lf 954873077803057192) (lf 1677910037) (lf 1677910037)) (node (lf 59928551661581) (lf 1153051262549065832) (lf 59928551661581) (lf 59928551661581)) (lf 16175194343) (lf 3473791)) (node (node (lf 163830118498314) (lf 8855364996966898057270) (lf 163830118498314) (lf 163830118498314)) (lf 1728659) (lf 8523849851) (lf 113262785298510)) (node (node (lf 16443138213) (lf 1099000914021089292) (lf 16443138213) (lf 16443138213)) (lf 778271) (lf 3227925) (lf 86864103194648))) (node (node (node (lf 11610988677) (lf 1008893184392364062) (lf 11610988677) (lf 11610988677)) (node (lf 46734412161093) (lf 1153011673687425032) (lf 46734412161093) (lf 46734412161093)) (lf 131957033582820) (lf 3514795)) (node (node (lf 10551960982613777399822) (lf 1144046255204073512) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 100949364644900102929465414) (lf 13577312605488510795824) (lf 107215269134360)) (node (node (lf 130304007577741) (lf 7822320312737077985344) (lf 130304007577741) (lf 130304007577741)) (lf 974871) (lf 140754468946156) (lf 918841538581725238)) (node (node (lf 9076653868811560468630) (lf 1044957719029415956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1013431976446263456) (lf 3309861) (lf 8053391384))))) (node (node (node (node (node (lf 90117) (lf 109962706092056) (lf 90117) (lf 90117)) (node (lf 8120623145) (lf 14966587452) (lf 8120623145) (lf 8120623145)) (lf 942181) (lf 3162411)) (node (node (lf 2080497675) (lf 900814494077878302) (lf 2080497675) (lf 2080497675)) (node (lf 97926681115943859833552900) (lf 1153018270757289992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925227) (lf 3178857)) (node (node (lf 999903581552427150) (lf 918834391085056054) (lf 999903581552427150) (lf 999903581552427150)) (lf 8781650092566125297862) (lf 132507192107217) (lf 113254932701208)) (node (node (lf 1062946280693858444) (lf 8265069196502723313736) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 2023641) (lf 14093884496544902398014) (lf 1080971125167358006))) (node (node (node (lf 2483134469) (lf 100063611633688) (lf 2483134469) (lf 2483134469)) (node (lf 173731159212093) (lf 1004396186532397094) (lf 173731159212093) (lf 173731159212093)) (lf 1990851) (lf 3195197)) (node (node (lf 1225023082331226124) (lf 1134993975838441502) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 15503843527) (lf 9002947934765865107470) (lf 15503843527) (lf 15503843527)) (lf 13429788191944845590604) (lf 3482023)) (node (node (lf 10773348921001831055364) (lf 1144026467081896012) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 5436448841) (lf 16443662515) (lf 878307491057238046)) (node (node (lf 16040419471) (lf 1144052852273938552) (lf 16040419471) (lf 16040419471)) (lf 6510288921) (lf 141304224555201) (lf 918844288233209928))) (node (node (node (lf 9597689991) (lf 954875276826345496) (lf 9597689991) (lf 9597689991)) (node (lf 1564855) (lf 1004407182319927344) (lf 1564855) (lf 1564855)) (lf 15638241477) (lf 3375437)) (node (node (lf 1745045) (lf 100063611633704) (lf 1745045) (lf 1745045)) (node (lf 1663051) (lf 1153018272636338212) (lf 1663051) (lf 1663051)) (lf 9298240007368015970476) (lf 3187075)) (node (node (lf 3288670247) (lf 7822284278442500816950) (lf 3288670247) (lf 3288670247)) (lf 132506252353737) (lf 8523817079) (lf 123158389325864)) (node (node (lf 132504104607917) (lf 122606285062156) (lf 132504104607917) (lf 132504104607917)) (lf 2056395) (lf 3318163) (lf 1135023667417153620))) (node (node (node (lf 1138699) (lf 123153356161048) (lf 1138699) (lf 1138699)) (node (lf 141300197630113) (lf 1071984269629177960) (lf 141300197630113) (lf 141300197630113)) (lf 15638257831) (lf 3359063)) (node (node (lf 10805747853) (lf 1008918473160097832) (lf 10805747853) (lf 10805747853)) (lf 100344827939107644646129676) (lf 17114718439) (lf 11543011352)) (node (node (lf 1417387) (lf 954863184614424630) (lf 1417387) (lf 1417387)) (lf 102762974726248130400632852) (lf 2089211) (lf 131952939393136)) (node (node (lf 16376021140) (lf 1004396184921784334) (lf 16376021140) (lf 16376021140)) (lf 1843297) (lf 3490073) (lf 1080950779503951896)))) (node (node (node (node (lf 155659) (lf 123156845821976) (lf 155659) (lf 155659)) (node (lf 8120705049) (lf 130856850292846) (lf 8120705049) (lf 8120705049)) (lf 942187) (lf 3178801)) (node (node (lf 13892706443) (lf 1080958479173025822) (lf 13892706443) (lf 13892706443)) (node (lf 8412670172896167502018) (lf 7674728314962298044424) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449960491) (lf 3195245)) (node (node (lf 15101075617) (lf 1080963977670688822) (lf 15101075617) (lf 15101075617)) (lf 8781650092016033906830) (lf 132507057856721) (lf 131952334995480)) (node (node (lf 16040468651) (lf 1008918474770874444) (lf 16040468651) (lf 16040468651)) (lf 1827015) (lf 9445881521099733975230) (lf 1135014320695902262))) (node (node (node (lf 4630814725) (lf 927847081589604376) (lf 4630814725) (lf 4630814725)) (node (lf 69823350956063) (lf 1044957720237375526) (lf 69823350956063) (lf 69823350956063)) (lf 7315726437) (lf 3547567)) (node (node (lf 3422740499) (lf 112161729380392) (lf 3422740499) (lf 3422740499)) (node (lf 57729259970569) (lf 855780696961564720) (lf 57729259970569) (lf 57729259970569)) (lf 132507057873069) (lf 3506547)) (node (node (lf 15369281669) (lf 116559776251988) (lf 15369281669) (lf 15369281669)) (lf 62128917192777) (lf 68727597867093) (lf 1080971123556745246)) (node (node (lf 16040583311) (lf 1004392885984198664) (lf 16040583311) (lf 16040583311)) (lf 15101272277) (lf 1157564759124213952) (lf 1008918479804039244))) (node (node (node (lf 1677795335) (lf 1144026463994478616) (lf 1677795335) (lf 1677795335)) (node (lf 2089151) (lf 1062972119417978928) (lf 2089151) (lf 2089151)) (lf 15906676901) (lf 3539277)) (node (node (lf 2080563207) (lf 927847081589604392) (lf 2080563207) (lf 2080563207)) (node (lf 5302214667) (lf 8707800048277673082928) (lf 5302214667) (lf 5302214667)) (lf 69826572574799) (lf 3416479)) (node (node (lf 3288670245) (lf 900819989085880374) (lf 3288670245) (lf 3288670245)) (lf 1080987069898670280) (lf 17114783975) (lf 139651063988264)) (node (node (lf 1378164161560985618) (lf 1004399483322499084) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 8389402717) (lf 3244301) (lf 1135030264486920288))) (node (node (node (lf 9597722763) (lf 1135039055815114776) (lf 9597722763) (lf 9597722763)) (node (lf 140750441808032) (lf 140753462091886) (lf 140750441808032) (lf 140750441808032)) (lf 66528037642313) (lf 3391835)) (node (node (lf 1212556) (lf 1008922871206674472) (lf 1212556) (lf 1212556)) (lf 114912724033677) (lf 62129856946281) (lf 100059182293016)) (node (node (lf 97318390292621) (lf 1008906380142968886) (lf 97318390292621) (lf 97318390292621)) (lf 1098997070630109332) (lf 68727329366077) (lf 11543707715)) (node (node (lf 4228309043) (lf 1044957718626762766) (lf 4228309043) (lf 4228309043)) (lf 1585320401457348688) (lf 3473695) (lf 11543052312)))) (node (node (node (node (lf 1138823) (lf 139649520484376) (lf 1138823) (lf 1138823)) (node (lf 12819259563) (lf 1004396186398179364) (lf 12819259563) (lf 12819259563)) (lf 1990885) (lf 3162419)) (node (node (lf 927828394254614662) (lf 7379517371482252951582) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8412670172895966150788) (lf 8781587002582412951560) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943787) (lf 3342701)) (node (node (lf 352291) (lf 105564659974208) (lf 352291) (lf 352291)) (lf 5436465229) (lf 141303419314353) (lf 138551552344088)) (node (node (lf 12819243151) (lf 1144027563506466894) (lf 12819243151) (lf 12819243151)) (lf 9076798002143725928598) (lf 141304359002353) (lf 900827140743299136))) (node (node (node (lf 11074117765) (lf 105561169854488) (lf 11074117765) (lf 11074117765)) (node (lf 12953575583) (lf 1004407181917274154) (lf 12953575583) (lf 12953575583)) (lf 7852630117) (lf 3260741)) (node (node (lf 46730922074131) (lf 138550008840232) (lf 46730922074131) (lf 46730922074131)) (node (lf 99135754527527676485861384) (lf 140750240350270) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139104396091597) (lf 3277173)) (node (node (lf 10847144904496058220550) (lf 123156846018656) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 114912858317001) (lf 13724936103172250566740) (lf 11544059944)) (node (node (lf 1450033) (lf 950373879711924232) (lf 1450033) (lf 1450033)) (lf 1007709) (lf 3162371) (lf 954876383787122766))) (node (node (node (lf 4899151881) (lf 1135020364117164056) (lf 4899151881) (lf 4899151881)) (node (lf 140200551833759) (lf 122609505796156) (lf 140200551833759) (lf 140200551833759)) (lf 1892455) (lf 3457359)) (node (node (lf 10671546503) (lf 105561169854504) (lf 10671546503) (lf 10671546503)) (node (lf 1679437) (lf 1153035866970128452) (lf 1679437) (lf 1679437)) (lf 140203907735787) (lf 3383707)) (node (node (lf 7046766629) (lf 8265060179407863906358) (lf 7046766629) (lf 7046766629)) (lf 1745107) (lf 8121131113) (lf 107214598930486)) (node (node (lf 1990835) (lf 1004410478438940684) (lf 1990835) (lf 1990835)) (lf 794719) (lf 3522833) (lf 138551552344184))) (node (node (node (lf 5167489035) (lf 1144052852273938456) (lf 5167489035) (lf 5167489035)) (node (lf 1630403) (lf 936836692550746120) (lf 1630403) (lf 1630403)) (lf 108807456308923179341512744) (lf 3440993)) (node (node (lf 34636696838159) (lf 1144037459110920232) (lf 34636696838159) (lf 34636696838159)) (lf 1062963875027697804) (lf 62129856716849) (lf 105557411520536)) (node (node (lf 130303739125901) (lf 9372026953419035902006) (lf 130303739125901) (lf 130303739125901)) (lf 679959) (lf 14020088509751603462204) (lf 139651064365182)) (node (node (lf 855784546461073558) (lf 1004399483859370004) (lf 855784546461073558) (lf 855784546461073558)) (lf 141302345441441) (lf 3195173) (lf 116553870016536)))) (node (node (node (node (lf 7158066364012550996100) (lf 927841584031383576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16778674346) (lf 1044957720103157796) (lf 16778674346) (lf 16778674346)) (lf 1990887) (lf 3309875)) (node (node (lf 5436219407) (lf 9297978755151535980574) (lf 5436219407) (lf 5436219407)) (node (lf 6912860231) (lf 855771899660582926) (lf 6912860231) (lf 6912860231)) (lf 68727060930661) (lf 3375473)) (node (node (lf 1400995) (lf 954875282731991116) (lf 1400995) (lf 1400995)) (lf 6510223439) (lf 9445818463007429755056) (lf 819741997224189982)) (node (node (lf 11476983951) (lf 1135030259722158176) (lf 11476983951) (lf 11476983951)) (lf 8120901717) (lf 141304358904001) (lf 1008913531800387648))) (node (node (node (lf 13221798021) (lf 954873077803057176) (lf 13221798021) (lf 13221798021)) (node (lf 140200686117047) (lf 1062972119015325738) (lf 140200686117047) (lf 140200686117047)) (lf 7852564517) (lf 3408201)) (node (node (lf 1243039678052057092) (lf 927841584031383592) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8560262142083443769540) (lf 1099008062188847212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104127393965) (lf 3408249)) (node (node (lf 1035927981061849222) (lf 138550008840312) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 132506252353743) (lf 16443547861) (lf 107214597963816)) (node (node (lf 1369155863667154984) (lf 1071979315988381704) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 614427) (lf 3252619) (lf 1135020368882270286))) (node (node (node (lf 109960357789828) (lf 116556286296088) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362592305) (lf 1062972120760156228) (lf 4362592305) (lf 4362592305)) (lf 7986864231) (lf 3424597)) (node (node (lf 1677893641) (lf 1080973869248479272) (lf 1677893641) (lf 1677893641)) (lf 100344827939109294114947140) (lf 140203907735759) (lf 3506559)) (node (node (lf 163834346430498) (lf 927841586850152502) (lf 163834346430498) (lf 163834346430498)) (lf 1744981) (lf 8389615731) (lf 116559776604244)) (node (node (lf 16443138197) (lf 140752454778892) (lf 16443138197) (lf 16443138197)) (lf 1843423) (lf 3277077) (lf 94568603435032))) (node (node (node (lf 13758472325) (lf 1080950779504033822) (lf 13758472325) (lf 13758472325)) (node (lf 55531042086981) (lf 7674593206973476683784) (lf 55531042086981) (lf 55531042086981)) (lf 1080992019110461640) (lf 3539297)) (node (node (lf 10551960982613777367054) (lf 139646433427496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 100948774286038799349235726) (lf 13577312605488242360368) (lf 109955994902552)) (node (node (lf 130303739076749) (lf 8855337980866691924032) (lf 130303739076749) (lf 130303739076749)) (lf 103367511432038938879508502) (lf 139105000128748) (lf 927848737836482614)) (node (node (lf 4362526761) (lf 1062972117538930708) (lf 4362526761) (lf 4362526761)) (lf 1153045214564909216) (lf 3326245) (lf 138546786926616))))) (node (node (node (node (node (lf 155653) (lf 112161729380376) (lf 155653) (lf 155653)) (node (lf 8120623129) (lf 122609506451536) (lf 8120623129) (lf 8120623129)) (lf 827427) (lf 3195179)) (node (node (lf 2080497671) (lf 918828892587393054) (lf 2080497671) (lf 2080497671)) (node (lf 117111747322053) (lf 7674647250169005228040) (lf 117111747322053) (lf 117111747322053)) (lf 7449976939) (lf 3211625)) (node (node (lf 12953329823) (lf 927841590339813430) (lf 12953329823) (lf 12953329823)) (lf 8191291231262545068174) (lf 132507192074417) (lf 113262784528408)) (node (node (lf 11879669927) (lf 1144024264971583560) (lf 11879669927) (lf 11879669927)) (lf 1777815) (lf 14093884494345342271550) (lf 100063611633699))) (node (node (node (lf 4630618117) (lf 1135007169977434136) (lf 4630618117) (lf 4630618117)) (node (lf 1564735) (lf 1004399485067329574) (lf 1564735) (lf 1564735)) (lf 1990819) (lf 3244349)) (node (node (lf 1225023082331226120) (lf 1144001175227400222) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1646665) (lf 1153055654555844622) (lf 1646665) (lf 1646665)) (lf 13429788193594314358860) (lf 3506545)) (node (node (lf 1315106069256880132) (lf 113261241368654) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 62128917192781) (lf 2007157) (lf 927848736225869854)) (node (node (lf 12819161231) (lf 1004379691844468744) (lf 12819161231) (lf 12819161231)) (lf 8120901705) (lf 141303419248833) (lf 1080973874818842696))) (node (node (node (lf 11208302727) (lf 1008918473160097816) (lf 11208302727) (lf 11208302727)) (node (lf 12819292319) (lf 950367285326413872) (lf 12819292319) (lf 12819292319)) (lf 15638241445) (lf 3391821)) (node (node (lf 2080579607) (lf 1135007169977434152) (lf 2080579607) (lf 2080579607)) (node (lf 5302231115) (lf 8560226089090658467876) (lf 5302231115) (lf 5302231115)) (lf 9298240007367613317292) (lf 3219847)) (node (node (lf 26940786663433) (lf 864791192066850870) (lf 26940786663433) (lf 26940786663433)) (lf 8855446076609906966728) (lf 8121147447) (lf 131954482479144)) (node (node (lf 131954281685164) (lf 1004392886252634124) (lf 131954281685164) (lf 131954281685164)) (lf 137453853360330) (lf 3350935) (lf 1080987068958376032))) (node (node (node (lf 1006739467) (lf 1135030259721961496) (lf 1006739467) (lf 1006739467)) (node (lf 106115624206496) (lf 1099005867393450088) (lf 106115624206496) (lf 106115624206496)) (lf 16040911015) (lf 3424599)) (node (node (lf 10738630796) (lf 1135019264605519912) (lf 10738630796) (lf 10738630796)) (lf 100344827939109294114897932) (lf 17114718415) (lf 11544059928)) (node (node (lf 1400971) (lf 9298113876334496874550) (lf 1400971) (lf 1400971)) (lf 134704470204565) (lf 2056435) (lf 131954482970736)) (node (node (lf 134152365310100) (lf 1004399483456716814) (lf 134152365310100) (lf 134152365310100)) (lf 12986944728738600517712) (lf 3522841) (lf 86869471903768)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131952938975256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8120508441) (lf 17181597856) (lf 8120508441) (lf 8120508441)) (lf 106994141370981130044981282) (lf 3211569)) (node (node (lf 10671480967) (lf 94568604172318) (lf 10671480967) (lf 10671480967)) (node (lf 7822338331541218279556) (lf 1153029265873731592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960235) (lf 3244397)) (node (node (lf 123158188531870) (lf 100067101835318) (lf 123158188531870) (lf 123158188531870)) (lf 1712209) (lf 132507057856689) (lf 131954482479128)) (node (node (lf 12819243175) (lf 8855446074954330406990) (lf 12819243175) (lf 12819243175)) (lf 2023647) (lf 9445881521099197104318) (lf 1144014369366392867))) (node (node (node (lf 9463472261) (lf 954868679756480536) (lf 9463472261) (lf 9463472261)) (node (lf 69823216672799) (lf 1062972118746890278) (lf 69823216672799) (lf 69823216672799)) (lf 7852597349) (lf 3178821)) (node (node (lf 10134659219) (lf 116559775957032) (lf 10134659219) (lf 10134659219)) (node (lf 99135754527527676485877828) (lf 1062946279820984368) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 139104127639725) (lf 3178869)) (node (node (lf 1026915284114751620) (lf 1135023665873649748) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6510223433) (lf 68727329300565) (lf 107212987891742)) (node (node (lf 1071961176731369638) (lf 1004396184519131144) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 14564368585) (lf 9482770506746634698944) (lf 112163273244748))) (node (node (node (lf 1677795333) (lf 954876376337989656) (lf 1677795333) (lf 1677795333)) (node (lf 17114325151) (lf 1071979318672736304) (lf 17114325151) (lf 17114325151)) (lf 16443547845) (lf 3359055)) (node (node (lf 3691241495) (lf 954868679756480552) (lf 3691241495) (lf 3691241495)) (node (lf 13893214411) (lf 1153051258790969392) (lf 13893214411) (lf 13893214411)) (lf 69826438324303) (lf 3441021)) (node (node (lf 26940786647049) (lf 9298059833138968330294) (lf 26940786647049) (lf 26940786647049)) (lf 1080987069898653896) (lf 17114783927) (lf 100067101294627)) (node (node (lf 1499315) (lf 122604942229516) (lf 1499315) (lf 1499315)) (lf 6241820749) (lf 3293453) (lf 1144037463741677664))) (node (node (node (lf 11476770955) (lf 1144046255204073496) (lf 11476770955) (lf 11476770955)) (node (lf 565315) (lf 7674476113383164837896) (lf 565315) (lf 565315)) (lf 66528037642281) (lf 3318163)) (node (node (lf 10738630796) (lf 1080980466318344232) (lf 10738630796) (lf 10738630796)) (lf 130306155323533) (lf 62129856946257) (lf 100066497314840)) (node (node (lf 130304007577771) (lf 9298167919530025418806) (lf 130304007577771) (lf 130304007577771)) (lf 1098995421161226388) (lf 14020088513050675347548) (lf 13087637624)) (node (node (lf 3691405351) (lf 1062972117136277518) (lf 3691405351) (lf 3691405351)) (lf 1585320401457315920) (lf 3490079) (lf 100059182333976)))) (node (node (node (node (lf 1597575) (lf 864791188308672536) (lf 1597575) (lf 1597575)) (node (lf 12752142506) (lf 1004399484933111844) (lf 12752142506) (lf 12752142506)) (lf 1876163) (lf 3195187)) (node (node (lf 1006739465) (lf 7822239229252087496734) (lf 1006739465) (lf 1006739465)) (node (lf 1630279) (lf 9002947931467330224136) (lf 1630279) (lf 1630279)) (lf 15772246187) (lf 3162479)) (node (node (lf 417827) (lf 109962706485320) (lf 417827) (lf 417827)) (lf 53331750412361) (lf 132506789224625) (lf 139648916504600)) (node (node (lf 16040583345) (lf 1008922872817385556) (lf 16040583345) (lf 16040583345)) (lf 1777753) (lf 141304359002337) (lf 918841539252813888))) (node (node (node (lf 13221601413) (lf 1135012667535654936) (lf 13221601413) (lf 13221601413)) (node (lf 17114341567) (lf 1004410480452206634) (lf 17114341567) (lf 17114341567)) (lf 7315693637) (lf 3293509)) (node (node (lf 46730922074117) (lf 864791188308672552) (lf 46730922074117) (lf 46730922074117)) (node (lf 128107132035269) (lf 1044942876427747396) (lf 128107132035269) (lf 128107132035269)) (lf 139104396091565) (lf 3309941)) (node (node (lf 10847144912192639614982) (lf 1135030262943416416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 132505178595533) (lf 16980549875) (lf 13087637544)) (node (node (lf 4362477609) (lf 1004417075240370184) (lf 4362477609) (lf 4362477609)) (lf 761883) (lf 3187075) (lf 1008919579315667022))) (node (node (node (lf 4899282953) (lf 1144027563506122776) (lf 4899282953) (lf 4899282953)) (node (lf 1581121) (lf 1004417078864248894) (lf 1581121) (lf 1581121)) (lf 7449944167) (lf 3539279)) (node (node (lf 12282224791) (lf 1135012667535654952) (lf 12282224791) (lf 12282224791)) (node (lf 59928551710789) (lf 1153049061109858372) (lf 59928551710789) (lf 59928551710789)) (lf 16175194347) (lf 3408255)) (node (node (lf 7046832169) (lf 918834387595395126) (lf 7046832169) (lf 7046832169)) (lf 1728707) (lf 13872496543863466164312) (lf 112163273670732)) (node (node (lf 16308953267) (lf 1044957718492545036) (lf 16308953267) (lf 16308953267)) (lf 778319) (lf 3178773) (lf 139651063988344))) (node (node (node (lf 5167489029) (lf 819741997224230942) (lf 5167489029) (lf 5167489029)) (node (lf 1663171) (lf 140748226887688) (lf 1663171) (lf 1663171)) (lf 108807751456828358694338600) (lf 3473761)) (node (node (lf 10551960965571011592206) (lf 131949449314344) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1062962225558880396) (lf 62129722695729) (lf 105564055535640)) (node (node (lf 97318390243469) (lf 1135007169977974838) (lf 97318390243469) (lf 97318390243469)) (lf 974919) (lf 141304224719085) (lf 864791188308672547)) (node (node (lf 1107989974220161190) (lf 1004410478975811604) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 141302345375905) (lf 3227941) (lf 123151745089560)))) (node (node (node (node (lf 1089541) (lf 954863182198259736) (lf 1089541) (lf 1089541)) (node (lf 21206925373) (lf 1062972118612672548) (lf 21206925373) (lf 21206925373)) (lf 1892547) (lf 3178809)) (node (node (lf 3288440841) (lf 9371765731446508404766) (lf 3288440841) (lf 3288440841)) (node (lf 5302181895) (lf 936836692953399310) (lf 5302181895) (lf 5302181895)) (lf 68727060930637) (lf 3408241)) (node (node (lf 1466531) (lf 1080976072298594380) (lf 1466531) (lf 1466531)) (lf 7583965263) (lf 7852679219) (lf 819744752982736926)) (node (node (lf 16040419495) (lf 1144037459111116896) (lf 16040419495) (lf 16040419495)) (lf 5973385241) (lf 141304358772929) (lf 107215269593152))) (node (node (node (lf 1105927) (lf 1080973869248479256) (lf 1105927) (lf 1105927)) (node (lf 12953575583) (lf 1071979318270083114) (lf 12953575583) (lf 12953575583)) (lf 6778560549) (lf 3424585)) (node (node (lf 1220755) (lf 954863182198259752) (lf 1220755) (lf 1220755)) (node (lf 7969930299079227113608) (lf 140753327358060) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9298240007368016167116) (lf 3424633)) (node (node (lf 26940786663461) (lf 139649520484472) (lf 26940786663461) (lf 26940786663461)) (lf 123709085556937) (lf 1135041812513980628) (lf 109964249595944)) (node (node (lf 12953460909) (lf 1099000913752653832) (lf 12953460909) (lf 12953460909)) (lf 1007643) (lf 3260675) (lf 1144027568137027662))) (node (node (node (lf 109960357789828) (lf 1135023662652096536) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362575921) (lf 1099000917779185732) (lf 4362575921) (lf 4362575921)) (lf 7449927751) (lf 3473749)) (node (node (lf 10330573011789929414664) (lf 1135017065582231592) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 100344237589254090412032012) (lf 17114734831) (lf 3539327)) (node (node (lf 1342130965958639626) (lf 9371873831031705026614) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 64327135043605) (lf 8389615723) (lf 116561320181844)) (node (node (lf 16443023509) (lf 122606285078542) (lf 16443023509) (lf 16443023509)) (lf 1827023) (lf 3293461) (lf 819741997224149016))) (node (node (node (lf 13758734477) (lf 86869471985694) (lf 13758734477) (lf 13758734477)) (node (lf 46734412128261) (lf 1153012773199069192) (lf 46734412128261) (lf 46734412128261)) (lf 128108541542600) (lf 3162467)) (node (node (lf 999887088878010510) (lf 1144052852273938472) (lf 999887088878010510) (lf 999887088878010510)) (lf 100949364644900102929465358) (lf 13577312604388730732592) (lf 109955995164696)) (node (node (lf 792728653582860428) (lf 9298059838636526469184) (lf 792728653582860428) (lf 792728653582860428)) (lf 1777875) (lf 140754468897004) (lf 954870335600754742)) (node (node (lf 4362526745) (lf 122606553661476) (lf 4362526745) (lf 4362526745)) (lf 1153045214564843680) (lf 3162407) (lf 139646432772120))))) (node (node (node (node (node (lf 90119) (lf 113261241024536) (lf 90119) (lf 90119)) (node (lf 4362412057) (lf 127558315409512) (lf 4362412057) (lf 4362412057)) (lf 876647) (lf 3244331)) (node (node (lf 5301854223) (lf 927836091842150430) (lf 5301854223) (lf 5301854223)) (node (lf 117111478853765) (lf 936823494652952584) (lf 117111478853765) (lf 117111478853765)) (lf 7315742763) (lf 3228009)) (node (node (lf 15100813471) (lf 954863188104085558) (lf 15100813471) (lf 15100813471)) (lf 8781650092566125297806) (lf 141303419363537) (lf 116561319460888)) (node (node (lf 12819243179) (lf 8265069198701746569292) (lf 12819243179) (lf 12819243179)) (lf 1728711) (lf 141304358887615) (lf 100063611740214))) (node (node (node (lf 2483200005) (lf 1144014369366392856) (lf 2483200005) (lf 2483200005)) (node (lf 35738356211743) (lf 1004407181648838694) (lf 35738356211743) (lf 35738356211743)) (lf 8929278100447367282850) (lf 3277117)) (node (node (lf 1225023082331209736) (lf 100067101294632) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 57729259987013) (lf 1153029266679037972) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091627) (lf 3359091)) (node (node (lf 11611185285) (lf 1144027566593523790) (lf 11611185285) (lf 11611185285)) (lf 6510223437) (lf 68727597867123) (lf 954870333990141982)) (node (node (lf 16040583335) (lf 1004380791356112904) (lf 16040583335) (lf 16040583335)) (lf 5973286937) (lf 1157564759124345056) (lf 109964249989192))) (node (node (node (lf 11208351879) (lf 112158239719448) (lf 11208351879) (lf 11208351879)) (node (lf 17114325175) (lf 1004410480854859824) (lf 17114325175) (lf 17114325175)) (lf 16443613413) (lf 3457357)) (node (node (lf 3691192343) (lf 1144014369366392872) (lf 3691192343) (lf 3691192343)) (node (lf 7181279307) (lf 1153018272770555942) (lf 7181279307) (lf 7181279307)) (lf 1957999) (lf 3375485)) (node (node (lf 7046766631) (lf 9371810780636921724982) (lf 7046766631) (lf 7046766631)) (lf 1008921229322191048) (lf 8523800631) (lf 13087211560)) (node (node (lf 1378131176212152338) (lf 1004393985764278284) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 6510321749) (lf 3547567) (lf 123158389522528))) (node (node (node (lf 2885787659) (lf 1144037459110920216) (lf 2885787659) (lf 2885787659)) (node (lf 140750441922736) (lf 1071986468652433516) (lf 140750441922736) (lf 140750441922736)) (lf 1908841) (lf 3490135)) (node (node (lf 1310868) (lf 1144026463994478632) (lf 1310868) (lf 1310868)) (lf 112713566560397) (lf 9372026984762366017742) (lf 11543273496)) (node (node (lf 1925291) (lf 9371900852629469298742) (lf 1925291) (lf 1925291)) (lf 1098997070630109380) (lf 2056427) (lf 11543707683)) (node (node (lf 16375906452) (lf 1004407180038225934) (lf 16375906452) (lf 16375906452)) (lf 12986944728738600517712) (lf 3359007) (lf 1134993975837704216)))) (node (node (node (node (lf 1106053) (lf 11543707672) (lf 1106053) (lf 1106053)) (node (lf 1405158271735889944) (lf 17181696160) (lf 1405158271735889944) (lf 1405158271735889944)) (lf 1892581) (lf 3244337)) (node (node (lf 13892706439) (lf 1135001674701570078) (lf 13892706439) (lf 13892706439)) (node (lf 8412634141899923931268) (lf 8560226073697495678984) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726091) (lf 3260781)) (node (node (lf 303139) (lf 1135007173199233078) (lf 303139) (lf 303139)) (lf 44535523156041) (lf 141303419347121) (lf 13087211544)) (node (node (lf 11879637135) (lf 1008919574282502222) (lf 11879637135) (lf 11879637135)) (lf 1826967) (lf 9445881518900173848766) (lf 1144014371850010678))) (node (node (node (lf 13221568645) (lf 1008911876090232856) (lf 13221568645) (lf 13221568645)) (node (lf 12953575607) (lf 1071979318001647654) (lf 12953575607) (lf 12953575607)) (lf 7047258181) (lf 3195205)) (node (node (lf 945853788350218387) (lf 131952938975272) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 99135164195684672269221896) (lf 140749435043890) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 139104396091621) (lf 3195253)) (node (node (lf 10846928731713944436742) (lf 1144030865128407124) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 7583965257) (lf 13724936103172250681444) (lf 1135014319085289502)) (node (node (lf 1071961176731369614) (lf 122604673794056) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 15101272265) (lf 1157564758318907584) (lf 1135019269370642508))) (node (node (node (lf 4899020805) (lf 1008919572671741976) (lf 4899020805) (lf 4899020805)) (node (lf 12819292319) (lf 1099000916437008432) (lf 12819292319) (lf 12819292319)) (lf 16443547813) (lf 3408207)) (node (node (lf 10671546515) (lf 1008911876090232872) (lf 10671546515) (lf 10671546515)) (node (lf 15772262603) (lf 140751447654460) (lf 15772262603) (lf 15772262603)) (lf 69826438291535) (lf 3506557)) (node (node (lf 57727649128485) (lf 9371846809433940754486) (lf 57727649128485) (lf 57727649128485)) (lf 696403) (lf 16577781943) (lf 100067102187574)) (node (node (lf 12282388627) (lf 950363984375562252) (lf 12282388627) (lf 12282388627)) (lf 8389369941) (lf 3375377) (lf 131954482544752))) (node (node (node (lf 13624500363) (lf 138546787581976) (lf 13624500363) (lf 13624500363)) (node (lf 581699) (lf 7674485120582419595272) (lf 581699) (lf 581699)) (lf 66527500509225) (lf 3375457)) (node (node (lf 1302559) (lf 1144030862041055272) (lf 1302559) (lf 1302559)) (lf 130305886822541) (lf 62129856946225) (lf 100060054863896)) (node (node (lf 95119232770189) (lf 1080963974181027894) (lf 95119232770189) (lf 95119232770189)) (lf 729159) (lf 14020088513050675347516) (lf 138550009159804)) (node (node (lf 4228309031) (lf 1071979316391034894) (lf 4228309031) (lf 4228309031)) (lf 141302345441489) (lf 3522847) (lf 105557411561496)))) (node (node (node (node (lf 1597579) (lf 900819985864507416) (lf 1597579) (lf 1597579)) (node (lf 16778772658) (lf 122606552842276) (lf 16778772658) (lf 16778772658)) (lf 1876131) (lf 3227955)) (node (node (lf 3288457229) (lf 8264961087021922041886) (lf 3288457229) (lf 3288457229)) (node (lf 5302198343) (lf 1153035862943596552) (lf 5302198343) (lf 5302198343)) (lf 1941613) (lf 3285391)) (node (node (lf 1351843) (lf 1144024268058640456) (lf 1351843) (lf 1351843)) (lf 5436465225) (lf 141303419117745) (lf 139651063988248)) (node (node (lf 16040468623) (lf 9372026969911710318676) (lf 16040468623) (lf 16040468623)) (lf 6510288981) (lf 141304359002305) (lf 927848738507571264))) (node (node (node (lf 11074183301) (lf 1144019866924613656) (lf 11074183301) (lf 11074183301)) (node (lf 12953575607) (lf 1004417077522071594) (lf 12953575607) (lf 12953575607)) (lf 7315693605) (lf 3293511)) (node (node (lf 1243006692703223812) (lf 900819985864507432) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 128106595131529) (lf 140750643003460) (lf 128106595131529) (lf 128106595131529)) (lf 132507057627309) (lf 3252619)) (node (node (lf 12282290311) (lf 131952939040880) (lf 12282290311) (lf 12282290311)) (lf 123709085573321) (lf 16980549861) (lf 100059182333987)) (node (node (lf 7583703081) (lf 1044957718224109576) (lf 7583703081) (lf 7583703081)) (lf 680011) (lf 3219847) (lf 1080977173353726030))) (node (node (node (lf 9195012228) (lf 1008922871206674456) (lf 9195012228) (lf 9195012228)) (node (lf 4362592317) (lf 1062972120357503038) (lf 4362592317) (lf 4362592317)) (lf 7047274567) (lf 3375445)) (node (node (lf 819742003734659206) (lf 1144019866924613672) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 59928820162629) (lf 1153051260938453072) (lf 59928820162629) (lf 59928820162629)) (lf 132507192058063) (lf 3441023)) (node (node (lf 7046766601) (lf 9371864823832450269238) (lf 7046766601) (lf 7046766601)) (lf 1990867) (lf 2056315) (lf 113261241720910)) (node (node (lf 12013838485) (lf 1071979316256817164) (lf 12013838485) (lf 12013838485)) (lf 1040479) (lf 3195157) (lf 1144052856904466556))) (node (node (node (lf 1207006482449645572) (lf 954849988058611742) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1613893) (lf 7674584199774221926408) (lf 1613893) (lf 1613893)) (lf 1080992019110461640) (lf 3490145)) (node (node (lf 10551960982613777399830) (lf 1135039055815114792) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1062963875027648652) (lf 62129454063665) (lf 105557613084696)) (node (node (lf 130304007577765) (lf 1144014369366933558) (lf 130304007577765) (lf 130304007577765)) (lf 581655) (lf 140754468946164) (lf 878307492667850806)) (node (node (lf 1107989974220161174) (lf 1004417076045676564) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1153045214564909264) (lf 3260709) (lf 131948911853592)))) (node (node (node (node (lf 2483101701) (lf 1008906378532012056) (lf 2483101701) (lf 2483101701)) (node (lf 173731159212093) (lf 1071979317867429924) (lf 173731159212093) (lf 173731159212093)) (lf 1990891) (lf 3211577)) (node (node (lf 5436219401) (lf 9371900839435329765406) (lf 5436219401) (lf 5436219401)) (node (lf 98531217785703672605851654) (lf 1098966279539032078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 68726792429645) (lf 3441009)) (node (node (lf 1315073083908046852) (lf 112161729740876) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 53331750395977) (lf 7986896947) (lf 819741998096760862)) (node (node (lf 12819193999) (lf 1135039055815180400) (lf 12819193999) (lf 12819193999)) (lf 6510288969) (lf 141304224686305) (lf 1135014321366990912))) (node (node (node (lf 2617319431) (lf 1135017065582231576) (lf 2617319431) (lf 2617319431)) (node (lf 17114341567) (lf 1099000916034355242) (lf 17114341567) (lf 17114341567)) (lf 15906709733) (lf 3457353)) (node (node (lf 1220741) (lf 1008906378532012072) (lf 1220741) (lf 1220741)) (node (lf 8560262138234951729288) (lf 140753864228980) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9298240007368016167084) (lf 3449251)) (node (node (lf 2751782949) (lf 7379562420672666271798) (lf 2751782949) (lf 2751782949)) (lf 132505178579145) (lf 2023543) (lf 113262784528424)) (node (node (lf 16174686381) (lf 1004380791624548364) (lf 16174686381) (lf 16174686381)) (lf 104576584825608356753915930) (lf 3285391) (lf 1008922877850550356))) (node (node (node (lf 13422895238) (lf 1144030862041055256) (lf 13422895238) (lf 13422895238)) (node (lf 141300197744817) (lf 1071979320820219984) (lf 141300197744817) (lf 141300197744817)) (lf 7449927719) (lf 3490133)) (node (node (lf 2080595987) (lf 1144024264971190312) (lf 2080595987) (lf 2080595987)) (lf 100344827885064449117683724) (lf 16175194319) (lf 107212987154456)) (node (node (lf 1342130965958639626) (lf 8265096208204882935862) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 102762974726248130400632900) (lf 17114833147) (lf 123156846370912)) (node (node (lf 11946721428) (lf 1004392886386851854) (lf 11946721428) (lf 11946721428)) (lf 2089183) (lf 3375385) (lf 954849988058529816))) (node (node (node (lf 918828891447050372) (lf 1134993975837786142) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97926681079912863791333380) (lf 7674611221371986198536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131957033582792) (lf 3228003)) (node (node (lf 999903581619609750) (lf 864791195556511798) (lf 999903581619609750) (lf 999903581619609750)) (lf 100949364644900102929432590) (lf 132507192107241) (lf 112163272884248)) (node (node (lf 1062946280693907620) (lf 9371846814931498893376) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1827033) (lf 2089087) (lf 1008913531129298998)) (node (node (lf 8120705079) (lf 122606956314666) (lf 8120705079) (lf 8120705079)) (lf 843877) (lf 3211559) (lf 100067101294616))))))
set_option maxRecDepth 524288 in
private def p17365 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1dc5408a8704ba008454a8a910ad607b4094843304460b4c149845106b60eb417b81d7150a1474110853085ef26cc1b5422380ee2a04543825d00422a54548856b03da04a421982230c4e16fc34782f6804b01dc5408a8700422a54548856b03da04a4219816914da2a2c136802505b2111413f82a50a3616fc34784a509d213d456f8a8f08c211ea28dca9100422a5403b8a81150e09742b58627043d11160108a95150e2a442b5843300ee2a0431885bb0d1a0bde2e584a483db05a40108a9516060774545803714e20d7417b416980ee2a04543825d00422a5401981dd02de05ec53f8a91022615ac0b481ed043d077603b8a81150e09740108a95022e04b4222844b151e2a4427a81550ad622bc45488b30b42146a010ca870bba113c03b863302e205bc2e68a6d00ee2a040ee81d914e22a14010825d022a02a410e86210c4618942da85b70b76184c30685d9085a06ec10080b68c67113c03b8a81022e04b40ee81d9003a29c4542825d022a02a410e86210c4a16d42dd86130bb210b405b81eb04022a2411888a88bbb113c03b8a81022e29fc08985dd025a00cc5438a6d0c5b097423a45dd94fe044c03b8a81150e05a430185b50c42097410e45c58b8a1a4a2ebc6c30bf917365488a810b9713a427a8adf151e172623084788b87121c0ad45338aea2a5a0b4c16902b629b4243817b152105a6033815882bf17fc362860480ef01dc2e6807702be044c2e1415f82d2057c5818a8b0b922a5408b891b006604b4222844b151e2a442a98a8714e20d7421c82570ad614cc110c6b10b76189411045c982d229c40ec8a85150e02a40f58257038e161e2c386128b87061453f407780ee2a1a216c0a9038d01de53d8077151210b453f825703de04440c58189152629bc22f8041026a17f42c3c5b50c420872216c15f00ee2a2412b8a7b085a2a542278111022e11d4536852f806604b223ac067043a05640f6c8ab0c4101de53d811102d229c423a8a91030e29fc297801d006600ec5368a8b00ce10d416c85cb00ee2a142e480a903da16d430981c68a5f10b454a844f02be120e08b812c88eb29ec2168a95152e113c088815f0a1e15d425f8483091a12445498a7f08be064c53780690082057430285b70bfe04d40f681d9150910b653d816914e2057c08b85250c5a07bc544842d151e1114581812d151600cc1ae82f70a1a2a5c12f81c4885b057c0f78a89150e044422c8147085a15a42b58a91152e112c28784bf0906124453f819314de01a452284718bfe16dc302815c885b051c22c8553085a05a4538852f08ea0a942eb85330d5a16d42fe8553085a05a4538814708b214bc23a82a50bae14cc35a85c30bba1acc2df86330d6216ec31284710a4a161c228868b15151146138803b08a20a3a345c16914e20a942eb85530a4a26cc13b836d02be24aa2c3c16914e20b4c2c38a8b04da00a4141458783de2a240b48a71136609c401d845105220dac1d58587160e2a422c3c4e909d62a5c549825f0b0e16ba2ebc35b06ba2a2c138803b08a20a42297c553085a05a453886830d0a16d42db85fd0bae188c34586af0a6614bc1ad835d08162a2c138803b08a20a4c1698b0709462a42583ca8705de29b41118021028e116408881fd016e0024099462d94f605a4538815f16062a2c136843900520d745838a8f0aa611640a38b090a6615a458785fd0b6a18b4341828308e20b4c274849d08222a42587c14708b204440984b0d8b861772584c14708b2044435685b50bfa04c248dc16901d50bde5368a8b13662a4417b82d906da246a583c15f02d2111408b812d006603aa455c6c30c0505a60af8117006e05a4548844b02591a462ff86c50c2917360c68a8882d305a40bbca6d01c629ca0b4c16914fe00dc0af8b0300e2125c0af811715160bdc16c812d02be111454788ab028e061453d416980ce2c24543415f960e2a2c228817715222a1c0ba8a6d02d229fc0938067090e2c24538815f150a076454a8433152a15ac538802100ce121c4d98b0d094601dc348866d0b992c3613882d3051e0a4c585c3ad06d5057e010827100ce044c054815f0c0616d42e485d500ee02ec169835b05252c26243811303ae07745428a95086615ac28e815f0c06181c2da85bb0c421ab430b821f0a5e07fc0e44b0782ea29b40b48a7f00ce05dc548848702260b64012815f0c0616d433f45cb804a09b40eb81d914e22a541ae80770506172c582c6b70c612c0e08b803b08a204b2523c6b70be919fe2e48076898b16ec33f840c89870eac1fc4411898610442624a458226010409945e78da6179a3f6c20903fe082c3f648f58406083440a48ed807e1164099463f91ee23d429588ec87e7049c05f81e680df01bc1e243f187b60fcc1f8858907860c0a240c6a30c7d11fe240840f08fd27465238a450725273e4e789d10725159e2b38565084d2c061388365089a0a4a57fc7db010e201a57ec67115f71b2c32c4af98d9619c257bc2c505b92bd61ee82a1059a0ccc1824af38ac22bc60b1821886130f6c19b82a106112bbe2b1858c95db15842bd4aeb859a0bc2574c3df0a9a158c2c881a304312b9e2c185ed0cf21b6a572c3d3072e0f1c1f44ae3819a03da570c3c9064e0b7256fca93152213bc5404add87a60cc41d183ec87cb0f241e9832707460f9256dc11302b5) (q (ReplayFast.packedGroup 6 0x454a851d004229dc21d810f00ce29fc0928a7b031e049c537806902c2181c35b85f50c2e0562092c06714fe008c5428001152a14740108a7702622a2408781f10392186434b86010c12049453781971526122c22f8212824b01a4020868702c1019e0118a8500022a5428e802114ee04c4544810f031206140c58a6f14f62a4c0f8804108be072434881348003008453b81dd000210a421b843115222a3c286806702da124429984be80cf077400081311512008c542802114ee29fc0338a6f031e29ec2ee81f10c0e1adc201810f0249019e0988191004229dc0ee800108622a3c21b8a910102019c0d8419183ba00041ff81311512008c542802114ee043c0c58191032e29fc53d8a6f03e201040348471026907760988a8900462a140108a77021e101c0938a7b03e20774549818b032e29fc537804100d210cc09a41dd804229dc087812714f6101c0118a8502622a240f8848b14fe06245378041026a17fc362861508160722093c1850322101453f400182622a240118a85000207ac22981271526064453d8459151e11042828478824f10240118a85004229dc087845f14f606140c78a7f14de01a40b086070d6e049630b81c88003049c548802114ee000436285f30c0a185431a8a7f00462a140988a89030a29ec0f8802114ee043c0e380050249000654b85ff03ba2a3c289844102622a240118a85004229dc087847908c629ec0f88135000208820eec5ff024e2a440108a77021e07740a98a7f0b7e170a093c1270443008c542802114ee04c4544810f024a17c436185fd0c06056c2e58a7f14f606240f885d914dd084e2228134826304c40108a77044204c40108a7702962a020acc125000a072a098c02114ee043c0988a7b0332069c0d28a7f152629bc0ae86070d6e17d41f84131826229fc0108a7707e21a342f88a6f0d8606ac23a413180462a140d08a9308be04c413185fc8047008453b80231502056453f85230be21b0c2fe82131512052c149815914fe06740108a7700462a040ac8a7f150e148c2f986c50c1a084c544825b029606ec27485f50d6e189410f856915262b7c2788491151e10fc2da415980462a040108a770296043c2e685230be21b0c30185b302b229ec03484a48b9b008453b810f1526122c0ad86070d6e17d4291c02114ee008c540814b07e1084e0108a7700462a040a5810f042629fc1f885f10d86180c316802114ee008c540814b14fe0fc42f886c3021e069c2d98a7a8047008c0c38a7f0a46008453b818d03261a3c53d45238046008453b8221827e063453d402384422a2401181cd150e095c47f88a904022002131c6c30be20fc2110ca7304c62a5a033c50d0441008e0108a77021e019c0118a7e80cf008453b80670b9a29ea033c02114ee2a1c087818f031a29bc544806904ae056430386030d6e1b0c2fa862100ce148c10f8a6d004e05e45388a910ad6076c54a415d891605721f8c02114ee043c1f845cd827e17340c9868f94de1a36020810f0d1a04cc1ff8407024218cc0ae468d821e17f42ff86c30d8a17c43028121080205722e6c02114ee04fc0878a8903de173436185f107e304842db811f086e2a540938a9087030e041c183f08c4f1a5c313468b8abe15da0aec06902b9148e0108a77021e049408f8431027e2a3c2918a7a804705b40b58a9114da10dc01181250be21b0c2fe81dd804229dc0c2818714f62a2409f81dc8b9b17f430185cc8bbb008453b810f0bb91a1e20381348c6b043c2e14633915617c22eec5bb0bba0562318c66d0c6918b6202815a8bcb10fc260841908f10ba617483c48bbb01a4549819714dd0b9e17383c48bb3010409a45cd82b6056420380070269172e0c88185152616ec53f4221887e08822e3c0690a6116fe30386b70bea04822ddc48b15b5049e223802114ee0074015802700462a2c5388a6d04e20d9409345b7821e10ec09044759526117c24584748b6b058c25f45b38c0617f40ad8159080e001c0994531821e0562033c067004229dc011810f0be214c40ae8401024914c62f8802114ee008c08786070b76185c2988a7b027e047a298c5f1004229dc0118531151e16cc542852388c604640108a77021e04942148437087610f45488a951516148c13884ab884e12ac23c45b38a622a3c23181190be2008453b8023021e04942018429086e10ec21e81c903962a4454a8a8b03d202a409d8a71001e2c0425b84788a6317c40108a770046043c21881248a3700e458044a5835229ba23dc6b70d0d11d608985fd0c0604cc222c00702b910ce2ff85b70c0a0562202c48b15250bde2d9800c8527077453d42818bb21adc3124131822204c409981f100822a240cf8a6e844709d41e241dd822207bc098812f08be010454981a314dd05a6138812785de0a4a03bc5d50d86184a01dc259043900962e385e480432a1c0108a9500ee2a0412e8169004a00ec202843915162c0c0b88a7f14da11d4543403b804a008454a807715022a5c0ee8223151e14244d980771502008454a81dd006e29c401d8a8b06ba088c5478a8704da0074012844b04ba049c0a18a7b08c611ec15282810c6216ec312821c824f00dc01d812706da22b2111c1550aa6049c458422188c611e20eec16914da00940ee817114fe044c54380770c5a2a020f6c27105250096012803b04e2) (ReplayFast.packedGroup 6 0x1ad657d867107d11ac6061853c89f3150c2ac8582839f127427c40af839e02ba355c44d051d1aa616683028d4f0eec17d46a3878e14ac34bc3e715fa0d8a228c36d08a2079a34ac5c10cc90be616282f88d1307340f94681892e0bca33ec2a1057519e6292842d892e15b21eac3d50d690fb61cc86b0812f10f404b4149841223d208ac115085904be0a488ec81f30f6407c4111822204ba0e5c3d307d9071e08a81ca82c304540e34133822204ca089c11302c109fe136827e850709b41414121821e048217dc3d505f50d8e1a7836286bf0d3c1af43eb87a60faa2c1c3d70b0503d61ec80f481f70f6407d458187ae160217fc3d505fd0be61ea82f885fb0f5417e411f821e047a2dec6790b79190633c86408b731adc2dc462f8d8a18ba311c6c50c4517ce36285f28c8f1a8c32345d18d461742290c6bf0a410dee35f837a8cdb1afc35e46378d9618da322c6cb0c89199e3698666877f1b4c1df46298c521a2214fc66d053d176e34b85da881b1b0c20642f78d860bda335c6c30d29148635485208cd31aac29046678d4e1482206c67d08191996340840c877f19a41df46378cd60efa1bdc66506f516f6333837a853f18dc14f400d8b7a00322dcc5b900191b461d183e787a60f9a1b3c3ad06cd16161eb858480470d4c01145d987be17621fdc3db07f50576089815c86b30f7c577428b84e20a2a148c271052102be1ac80ae8277046409d43fd87b60ff21fcc3db07f10fde1ed83f686db0d4c1b6436986a60da2168c27505a10a36138828c851f09c4147430587ba0c12183c3dd060d0c0e1ee830286170f74185459187be16422c4c3df0b1116361ef858c81fb0f8407e40ff87c203fa080c3e10201162e1ef858a8b1f0f7c2c7433d875e0cf2367c10503b918d611d86348d630c8c35846c980e2029a360c0d5049e040e1f081028d6b03d41dd82fa895f00b402b4479841a1782220c9130bc20834400441b888214f420d8478894f12bc253857886d70d4c061836a894f129c2a444af895e14dc2be433d87b60cf41fc46498cf2192232fc65f0d9d04d61ef856302690fa61e983e881ef0f6406280f68c7b1afc31e440b8b26157c20546b38da60f5c368858288170f7c20546178d6e185a358c46f00aa09e415946af80e20b821b0c34f06c11ab624685488d4309e456a403783c200dc0f145c1801a19b42e041c987b20722349c3d9045a2b8a004c3df001104b61218618806f00dc096465f8cf2197a315c47f1571174e31585d28c9b1b4c32646918b3e17f21b3c35306cd00861a980208d1f1a8c3504687848e08e62b182388cc7091c57486628ca70f5c3294613816203722f0c6130bc21ccc39a822f039a08540f98165080a04dc05e8677817e006a331c3e101aa040a32dc5a10382099a32cc4dd0b61178e1e983cb0ab2178a202c40503c6113c0ef4609879e18220fac1cd030b08540c281f383e60e440fa46098ab2150c1a7839b0a5618222d9c5b30aa9194e57380f68c6b15342f6462d845e18662b082388bdb0f7c2cb85ec8c2b0d3c295836286d714e41b54009848e0022309c7eb1152082c45841f187c207c2304c3630cb2197c36586790d761b5436785550b0213ac2b6460595f61aea098c3d307420f2c098460386a62c2a300c34f04f20d7a2f0c8b10bc2229a2a5c6d30cc60dea2a4c5490a96109a2ffc3bd03f117f61ed8343075e0fda2fac6d90bdf1a8c32945ed8abe162a2f1c58307e20fa22f0c2050fd50fee2d183fa8bbb0f8412680fe8bb316541fd45cd87b6041c0f845cb81ba02c42e1c1cd03c50d5e117826483ab159c0ea41f786ae0f120eac243042e08640ea81f68b7f125c57645b58112006a2d9c375056114ce1218ab28a6315640fc452f86ee0372291c05301b9147e1f0823301fd07260e480c50cf603dc28ec62b0bdd143635f85e08a0b15842bb44e187c2092407f44c387be090407f44a587be158c126859088eb0d4c1b54367850a0d9a238c25d155501861a9836680bf19e433b400f80be003c030444580e203aa219c4e109c6109a205c4dd0b1110260e682148473073410b41dd87c208e40ee440581d614bc0ef414f829e19621ffc55915ca07e41f8c66f05831b4c36842938ac2098e259857884430f5c2a382290b05084e05880e683f30f5c2a3822d0b0507de0b3842683e309140eec0d501fd04e609c81f883930e8c1f441b187b60fea0c8c2a10581062e36586c882ef0acc0b6c6590d9618ea0adc6bf0cb505661eb85590246160c364814f8d961b5209ac24b0b1504c62b883e915f21b22093c1cd03ed049633c85ec824715642b840ab87b6130a04bc02b0245008e1d6836880430a141b440098ac615342c5400180022a040118a85004229dc087800914f602ac547814f07e217c436186030c2604940e5800b015214c404b8a70824b0004540802114ee02ac547814f07e217cc362860d0be21b0c301800914f604c4544810f0816056c53f819d152613c40dd8259150d025e53f819b14de025c0bb40ab82622a240008a81150e09642338023150a008453b810f03d6052c1f885f10be61b0c36286130c3e072421681c7041e084428f851d01560ea42aa80dd0d8219e42f1400980022a040108a77027a008c5428131151207c408783f10be21b0c2fe8613025e00240e34067887e11e2000c023150a))) (q (q (ReplayFast.packedGroup 6 0x1b9e062845b878e0d3c1e9844115ca19bc33886730582116c0c5866d0a561af410289110a8615642c081230a96155422e821d041a10bc153847308f6189211cc44100ca1b9c11c84408e6b13742c746e796061ab440646e39102081426446ad8b3608d42c6c4dd06b10df611685e286570704041c23104cd0196220810b0882020c583844100ca020c316892906fa1b94374880310121ffc19583c7020a0f9c3ed866f0bce0b04118858d0bfe204a1bec1050e9e1ab41be8adc8d5b2b9433786730bce0b0422d866d0c7a14343568883120217fc48b40838106110440584e9161224240c2c237047207342d38184810701944948441010611e44018809102211ac1e38ae50a5619bc33886730582062c336829b0aaa204c2a282390ffd1ab619887348107020c4074635842a07cc05e80bf0667059409b801a8107020c199844109d213ae2d387668667110456e845b0cdd020e2208083047308ec11c4083961e2432032c44101060194199880b161219d44844333820a0e0c19988090fb62b9433785e7058213ac3ff86351622204a275c5ff102608d42f6433388f20cca1bec66f0582179c082874f16010cce56e866f0d5a19d422d406580ca049e275880a80cb24a404182a506fa019440488111026203c572852b0ab20cca032c929010611041be8105070a0e0c09380648ceb0e141c18127845e049a199cb050ce101962208add0cde19c433985e70582062c3368b01078e116c032888f066614ac14d4065840a019222dc93312190df6152837d0dc61b9c4048811101e2b9429586bd066219cc33a86a30cda1a3c014845a86fb11041c2838306fa08ec093437d86fa1a2e587890686fb11041be820509920196062833115ca19c40c586450cde179c1e382a5121e1d343a8852b0d7a1a8c3b58029016603d403289b312050df62b18383046a164457283310cde193444084c706fe0df41e282c309ca249404382fc8107020c220868b160f202c584862d12112a0636b85fe8d171104041868b08822a04409880915ca041458387da96232b94583c66f0582179c2ff862d0ffd2a06220862d15012c0649789070bfe2222540cadd15022a2623c890c950319bc10289338582179c49e85ff11011a2e3a786e50dd21a2a3a7c6350d5a08143a787530d151ab63b687690d1708d42c6c4fb0abe165c2bc84470bda1ab42c644fb8b2e1a2a041c441010613ec58085e08107110404188110936243c27dc4fb0ecf08bc2a0c1cd030b061413344fb89d2098411c85a68937081449d40839252020c40582a515ca19c457d8331079e1d9c1af8363005219d434786730cda1b9c371880f08b717840db846d09f6155427e848508b6150424e849b0cca18c413f47678a56203a041c08309d519fe2b1821689d711e4499429b8ab2150c2b6855509d61602041c441010611e4440408395ca19ec2e9867103162bec322866f0bce0cc458183cf12520a6c1af836304da00a405980db0bc203140db820d014a029c3b38083010a019417b867e8b97021c54082fc8537031457286730a1a149429585290a5a172c1988ae50cde179c3268b07018a19c457d83cf1512119c14d4b0f84021782585c909161308144994b03960617824d9c081010e2bd44824065893a15cc2b683bd077203d4170821d00ca02144d94b03841a08044864881820a22323b5c3bd16091326082888086670414448429b86622b9433785e70c9a2c1c33a868f0ce22bec32283cf0092013406d836104ee0af414d891f093a2c0c27e429b8ed61d9c15282d3066609fc4928631010e244c14d80f50cca0eec26482fc9513012406d8a88960f0a54150891312492c160c58afb079e0d7c1b185710ada00a410e849d09361894582827e92532c1c40483a312512c1e1ce839710152c0e04e809915020b82580c8090402241a53dc55914f61b1c2b646c5810e1b12324c6490db52bf61af86058c0a155257cc0cd0a62151c1bd86d695df179c07c44c5898a1892575c08715392ba62b1859095cf29cc0754ae385420c0a56fc3b905c129b653682da956700d414646b58d6a0d8a046c10301130224046801a860f020419a82cd060d23fe14b88fe95570cd45754a9780aa11bc2d94a9588de1782549c087152311140504a8995120d82545c5250af52a2613b82be950f132c542c2ff05fa0ddc540c3bb01e929fe0db85e094f70b043268559099616041ba82fe94ef09dc29280608e6b014c39a425384a603fa0bbc279079a05dc1b04a73806a0a3a32fc65f0ad916f61eb80c70a8e16f436d85809003200436c46bf818a021c06e850d0d7d29c61a1852f875e0fe21aec2b305620d742974a6f85c229b61dc856c9367189c006491b818603aa247c561091d22c62ac85431161244e06288ff810e0f5247ac5630b1523b62f785ea891f15e42bb83c5088e123c26048b38ab21602458c4cb0b0122be1dc85808d27179c16085ff8bfe1a4a456c3ab06d522a62ca855f0a9a09442c548a787560fda400c5ef05f91fae2ac816d8a861602068c2b302da0d7a057c0d1015d1afe2f4865107a907e611686bf03f1004e016807f0026016239ac3a308d60acc158837706ea03741ae85548e67150c2c146d384f21af2365c5430bc51b1614b82fa8d8711ac2d946bf8db6049407d430789be0c1a35ec3c70a562b9435bcafd06bd) (ReplayFast.packedGroup 6 0xa3c00e848b02d217c42fb88ab0bb6044c00180270186025a005c2a502be0074245801f001618cc08f401d947202ec00e415f886213c422a88830241002e152801f023e17dc2fd85db0c52002c21884f108aa11ca005c00b147202ee15a809f146d002e1ad800b013e030c4fc82b513ed01a62dd8a34804f00d41778169051e0d6c005801d935a0adc51c400b8226002c05d4005887610c421e8403080210a400e8003000a007c01380690226181c30b815f13ea29740ed81c714a1057e177828f012e146c532844b1379025e4d482b713f101a651a89f1147e0bbc1b281ec805f001c0d9803b02ea060c03484e9012e183c523811f005e048204bc3db07c206ec12a810d138501a604b83df07b610ec4ec806913b500be21d89d90862275421e89d3003e009c4d2802f1381025e09085f70c4e276c4e683df07b6025c2b485af04aa087a04bc3df07b6169a034c5750b4d001e1c5838d071e0dfc2768097000e05ac0c389ce800f00ec04b815f0be222ac2768007033201a4346818d13ce065c52c418d832a064c4f7406980d206320ccca33032a28f2034c0690226121c2da817909dd001e0af85f11156175c250848b02ba044c0038303031b06640c9818d13c106664f3818f144d025e276803b02ea272c521819902fe28c404b85f10bae22ac0d08a4d034e06ac512868d13c90686245815d0226279400381a5060628920ccc4ed1486272c01d8173149610dc09085f10bae067c0cc81a113ca28945268041060513b61e0822515e1025e087838b071a0e3c1bf8097023e16dc4e88027149e0bbc28d89f28947070c2d3415f821e025c08f8121003e009c218843b086e057c251817913a626944e0802f13b1128e4dc89fb14d2296c017c365005d12860df81bd07ba0f6c4e48179147610dc24281210bf6171428484a309420b4c2768349146d14261ef83db0ad216b452044ff808204ca0afca6102f2275201dc175078227140b1803b02be287c27f8a15032a086227fc261036605fa130c46107ba0f7c24684ff09cd057e0af81bd0a12286413089fc8a13131c1ee83e1044a14220afc3c102be0862284c1af035a117e03580470125057e5098509031a057c22f8a108a1305fc1ef83db144214242d7430388be04ca01dc17502c6284c4e288e9143a05e4499807d13fa038c12a8a15142e079c22382611432099c01d85750c42189c45586110b7606ec50f84e9060509861308a20926705d41ed83e1021a27f2474ca1b092e284c1e0817f043206540af8455143d057e0c681950326284450f89df148a057c0ae48e387ba0f6c474831311c524c60358042925f0f040e6821a82eb0f042f68175125b0f6c1f0810c89df13bc52b45c98132278a021c043012516d61c5838d071e0dfc4e589d7032a273a277ca67034e28b20bac129138605bc0bd817513fe28245018a0104ba13bc50585b509d213d42e48a068b6b2804501825d090e16d2277c48709de16d60dd85b50c1505560aa8a4902a628520aac14b02aa286a26bc0910d810c0e24684bc8547135c151830285130b3419a84b105120bc2017c2b7088600bc14844c1873e0c541f3449180fa03aa225c02f08860adc14741718922112c0b884c09253046c08e8214922f1124226857c8d2f0e5c34b475f875606c2324c10501d1184e17e83b107cd16260668545074208b4309845b88b60fa2271c549084e138c2c445b591562b6a16dc3d10ab212741d580ab061a0b1445886d50c8a062c16d8a770ad9039616284cb05c219242c040c18ebe039407f81010182034c2da4021875a0082484c031006a0da2072c0ff0ebe0e14069810101ca0da403580350035241e1d183e88b17158c11a859b0b15220e23986290bf522062d082628ed7151c2f146b5878e1ad23b0c10501cd147e1198100819f033c28f475f819e03fa180c30106911d6e16282fc8ea312d42bc463582c60852063c0c70c691d3e1cd83a51075130e2ce81b1070a130a3a6c09102011afe14b86be8e6b0e8439a41ed807207b235fc0530d7d0fc61f883e68e6b0e6c1d488568dcf0f341b146e390b60e8c4ca44c989920f9a1b0c27906c11ace0a785308d17150c2a288268c6b031444c461f86760ff2309c3b50766194a2f6c23115e1165e1a083fc89f70ebc0d84287850e0304011437d86fa0aea264c6b30cdd12be317861e80cb110408580648473153439a406580ca110411c862d044612bc1958930895f041425788090fb61ffc24d8812895f1a2c37184af0657168419544af9272242c24dcae508b71a4c33743ff808a12ba1bec02f03d9088e27d85970abe15e422383df046a0d6410c85ed091a046c1c482230a9108e6494844104720df4404880b1022203c1e3852b15ca19c457d83630162116a1bec44106fa1d843af822f039a18d422d437d888204141be8889111e22041e3852b15ca19c457d849a86fb03141ff875b125a0f2c1be83e887ff03141ff876f15ca0df6339850d06f90ffe1e38ae50ce219cc57d850d07fe14ac24dc3630162110422dc22f039a085c0f181df0aca1016227853c87ff03143b4837d839a178420280510c2508e611c8441020a0df4404880b10221f6c3ff83ff10250df6585823908820414494806506fa222444784c9018e116a1bec2391252019424d892d1256241c497854506f9126e373849b121d)) (q (ReplayFast.packedGroup 6 0x9f457d81a90c2a037c10e8281016d06160c28831030a0b5610688d08353062c57d83d1073614ac1af82d503510c4618f82790d6e0f9a0c2c18506210d460e7856306a60f7c1e2849505a201fc48484e507062ba2037c3df0ac601bc10c4301837a099a15cc05311b5061615c818506010d1e1a38474830b15a40c242d585aa15b21a3c3ad08a10ae615c8347039e203215cc2b9068f08141a2c20d11810c06180886b040a06144b8430186020c463f1820d10f50c0631683010c5a088c188820d11f10c46188820512d10c462a183e50b1219bc16082ed044a158410c816312150c0e05880db15210c0611182b885db00ec2c142b990c221b42c48820856f125c54542b58556029a0e3cab3038e0a320b8c57b02e2078214fc39b0dce01a432b83bd15dd0a46115855909f21b5436c818b0d1e15b42a984fc83230ebc19b819084b3073c1ed859504b109861308acc83f3179c16081f8851f16542af85790aee12b425c853509c5098655683f515950966125848f071223d2129c69b0d3a0b04322858304430ecc56f421f84862bca0fcc22b01ef1ccc1de80f683df028c2e781ed8bce0b0407c83bd0e6507661218688825f0eac09741cf8496158c57841c980f2071e05f80ec837709cc1aa8392835709e42378ad4826b092c09a865915d106a61a783cd0c6d05d6190846b02e9069e26f8ae2834b150c0d0c4cb0b0a17d43ad4069873601a20cfc71d0e42006a0cec16502c601fa0ccc249020105662a1822b02b1065e07380e9006206320cac3af066e0fe20c9c49d111506362b08af30432034e0b2807e815b034c056801a830f11b423587f083070e7c3694177819a07e20bac39902ed05ce1e3869682df1cd43714169872e1af20afc3510ccd05761a8866882af0d44290415584de0a7a021c44d0085054e2ac822082a30ea43a7414b81aa094a0a3c2450c31050e1eb8608827f0eac1b4413b8212130a099c271025f030c1b4412184ae11c208fc23104c9044e36a8111831615b2072c31101c9043e1d5806080d314ac03440bb8186039a04fc3dd013709d41aa8561078902662af83df012f09d41aa83c480d30f3c32f836280c70ca40e7405b867219f2024c16302fe076410a404386ca0a42020c56f076615ca01ec3a10d4500ee1d983bd039100be26c84d5084d0076265808713dd001e00180010881000e0178a0f000600ec12a800100b600740248255005e000c507803b007a010c00383ff0081016e28781c4809300cc01f4045823a046c10d40438a2600aa020c041143604fc5154041828e054c508403f889e120a01ec0010bc100ee074802f84aa24b200ec3c10af60f7c1ed85aa800300040de81bf005600040de892d141d00061e085ed0782058c10d800103ae00ba000c3c102c6086c0e9811d125e00040aa817f003a10fc231813b002a12aa017c92d01cd007e04389dc803b007450a813f144900760a1814b1421002e0b780ea800f001c0ab81511435001e4db8153135500161e0875080030f042f6892d000201c40744003940609745004001807605d400381b30006000400f811f0be217cc2eb88ab0c1a0014005818313ae098400e89d4801705d401d80070006000400f811f0be2175c45585f30c1a00140b9806d001500ae1ef83db0b5d002e1ee83e10132002c04981a30336067c01e8a2f14b207bc088400b87b60f844f789dd001606ec013c255021900160d9810f02fe05f4002802700560984017809913d604bc4f0402f813e06ac01784e90a0606ec52a825914a500be1f083dd00d6024c01e848d07be0f6c2738453026600bc514402b945e00fc099840715b5009e1ee83e108be009c04c89ee804f0f741ef848d08ca139c2818099013e27a2002ca3d04c228e40978a2303521722000c003000e06cc01d817502c605fc0be8001147a26ec01389ef0d1a28bc016802b14c610c409080050be100ae022805b0572026c52f402787ba0f84498400187ba0f841308001147226dc013893113d5009e130868d1456009c30580059156171a000c431024217c42f988ab0c1a00144d689af0002171c4d3400187b600ac27484f7000200be1768300805706ec12c81ab1361001621881210be618341ee83e1004e00bc4988431024217cc3068005005606ea017c3dd07b60bb42818348805713dc51b89e90d1a28a2013c48d07ba0f7c0d4846509ce13a428180050375007600e819d138d007622c81330082068c4df400b89d20f741ef8493033a139c0d1845308c2002c27a89ed09fe28b2005ca2b09fe27aa001c1630005001612a83db07c2001404d810d13b900161ed83e1021a2812001c03b000e00bc0d9817502fe00142f885f90bae22ac3188003001600741ee83e100c6026404f89e900d6024c01e8047060628a200ec04907ba0e2c1ed837f057a0afc176850b0691002e034802b087a0074152815f00150076021827f012e13cc01382ed0039025e02183dd07b6018c00e8317065a263425b898680c70f741ed82ed068d00761ee83e10039010e1ee83db07c20b4c1a3801d07ba0f6c19383130646260a013c3dd07b60f8427484f3068a007651b89b50916057408989e900c6010a005c069054a09fc16985bb135a28e415c8a37064e238a001c005006a0bbc2248169051e0a94005815f0005001608f80050241000e224803505de) (ReplayFast.packedGroup 6 0x42c11c83c90b3a09a411d83c0879302c40618239101a0954077800102160f240fac22f03ea0d5a069c25501de0004085823f01a505ae3f982031039034e06181db017e09540778001021602c41e882390732034c074816b07cb0f2442c886d10421acc30a43c9840a2584091897282d708bc1ab816b0429034e12a80ef0002042c16980e901a6085411783c1901a0814485423984aa03bc000810b0b4a08e21dbc08705f50e4e13e839282271564089439f90be09e442041e5822e079211fc59d047d0e661cd83a910b10e4e169807f05a90d961b28856871f1a1c16a435982d6034a188c31106b1044e08984f882f305e420842d585aa207c1b4c2030fe90d56223844906d90c46209841f09790bb60de826485ab081416a427d8216039a11cc1c104d506164268601107100060c2800104f609f411c82ed0fce16842b08579096a1f6a176c239040a02c406182ed06aa14943168895064e05ca176c20d10fd08e611c80b1040a0bb211cc23901620bb6193803d01861f7a11cc2390ab202c406182ed007a01a416b816885db083443b423981620c4411c80c305d90c4605880c306210bb6176889486230bb444f427d87261f8213dc0010162061413d827d040a0c4406186ad0b1221cc42f832706aa14940b943118162081406186ad0b12217c176c327007909f613d8001030a09f41c7820504f509f605883d1040a1ab443385310daa2bec06187350c2a215a13dc001030a09ec176827d06220cac412431185da02c4193803d0186207213ec185000209ec176827d045e02f405f81cd0c5a08540f987130e220cca13ec185062208bc06180bd017e073410a81f3023609f418fc70706650c4611c80b1064e00f4061885e85db0f9433782c1041a0da41cc831f0a860bb411281c106210c7e18f88c68733083411780bd017e0734316821503e60e2e08d874906650da61d080b107ca08343388afb079218541b480c311790da61f2867115f60e841e480b10c2a083411780c3017a02fc0e6821503e60b1e08d8741066509ee13d881f045e07341b4427b830a1ab40c28001017a02fc13d82c7039a18b4117821503e61f2c3e4833284f7000405f80bd018602c413d812312be07341178215071607ca091c5590a860f4406283a907b20d3c295861500d2195c57d815b041a127c24c82c10a961aec366858108ba1554091821d0c4a188423d866b08e60a5c268438b82361efc199427b841a23ca000c00104f60e2c10287e08727083443c438b84f600040c282050d5a219c1c5838f865621921b4c36904290e2e0e082310ab205dc0408087109e137c0d7836982c6202a1b2c20d11d50d66223853c867317a4540427b800209ec1c5881e835b058c0d642d5841a22fa163c32b12d909ee106800105a601fc45f408f811e006a000c001030a09ec10282c384061f6213dc20504f60e841e486ad08b60cac439427b840a0e841e486ad07d219bc160853104061ff2136c20d11f9060e10688ee800300040c1838b0fb9060e000838b0047083443a4001830a060c000838b0046150c1d083c9064e0f9c339866d0ce20b4c075826d14e60db429285390aaa0b0c40b882508de178c0e0822504f50b0e2a183a107920c9c1f3866f05820bb411283a107920c9c1f386710a7208340e0827a8503125c024427b8a4a062c2f088c50ab210b4024426d85a614ec228402386a60b4c011882702ab0834463402387be166c11a856306b201bc1e284d309b60b42000c38b0306008c13b86030a7614941d6813306a60e841e483e90ce619b400085430aaa0f241d083e90ce2191415280eb00e205541938ae115ee0b0c0d3881a82ab01c42a183a107920fa433782c1018a19c432285e707a60c9c5708af707760ee41db82c701ea16042a5808508aa055434c84d080030f241d083e90ce209dc07580710d5a19141e4878f064e2b8457b89110586257400083c506720a8c2b34183830609b41c5889484db09ec0c182d300fe224c14087dc8307060c169807f06c9060e073827b05a601fc19382d503060b4c03f857f04da0cac1b4426d87420f2419383e70cde0b042a182ed044a196c140894c8307150c01e818304d90b5613d82d300fe0b541c7859b047d0b5616a838f929e209c140c05305010b5616a81c300c909ee1c5827a871b0704132438b85a601fe117800b045e01b2005c1cd042a002c0ef406d839a08540ef80eb00da00cc03f42398476166c11c4369904e209413ec52b04f909ee13d80e6847f08fc134427b84f60c9c2a183790a7e0da42c5882686d308341b488c6871308c4024436987920e841f4820d0cde19342f3823f0b36163c26384db10ea172c45d427b864e09ec1b2c81d06bb083445e431f8446231213dc27b063d0d562d08504834f0ce40d3431f84620c7c32d8824863f083403281c30623099c2d088c484f70a9401e826d879214ac0b4827b04da0d3c03281c305aa0c443ee827d104d0c461d083e90ce619b42aa867103160f4c10680d906f6115c23986830d0a188c10e81310246156c2ae878d08190b562cd823504cd0a061d083c9063e0f9c339850d0c7a0c442a9835c830b061414082d510610a063b080bf0502192408282050e1608cc38680ac85031b3c08287810f06192411980ad81fe040403580ac84fb15641d083c907a60fa40b481310ce2)))) (q (q (q (ReplayFast.packedGroup 6 0xb1404381cf106e22c426588008473069c0d28441066e229c10dc1cf0b51069e0098835034a0f0441b85590882058c10d83c1106e069c26f83090786020457881770486205210dc82b010e05dc40a82430811076e18982fa834b004c41a83d110520e94191818d105a09e4295835f0cba2bec24086bb152e1fba0c6c2d306f905e619182c50d8905d62cc824b0b19004e105801282e3158410c816702ca1a441d783db031a00b401a817105a20f141c382bf057a0fd42f2857882e30ebc1508337057905b61218304825304a40bf40b3850e02ca091c59f0ea1004e11c801281a319140c58a6e816b02c422240258146174c325401380260314012820d040a02d40ba812301a205b4096894082db083410284e905a622d42b085430752073430c821b044a05c407b85250a6e1ae42aa84670321048e27483af018a16a41fb833701a2232a05ac205004a004c0628123115a0a1c27483af0b520fdc19b80c3016a03444a0412380260a1c1028947018602d2068c329010e05b2012c013041a009434888d0804b083410288b5041a081406888cd02ea23540e682d3024602c4075802503bd05d610688d681a30a1c06188b5016b02d4075403387ea1412012c033004902d616980b3839a00961218178802708e4169837d002602cc1068205081602d403880eb0162009446440b5840a0ca405a83cd075211ac13c802501b60acc068863b0a4a1914576849703b502ce1ec80b301620834466817512fa18244bf417580a605d2059c4e90b520b4c0758ab3041a233446484e90349004e169837d0752083410280b3002602c4137802512f625fc49f859f0c321414112852501ee195c3734025879a03141d4802484df03141d489791302250c029861901ba089407b85de80270b4c1be80eb1566102c468859f0026036c1378aa680270b4c2b0837d1566004c137c279016b04b449f40138b3e15e454684b5002502ce10688c905a60df41068205080e02c40758071119a02cc05a88d711aa150c13c83cd069e03141d483d90a5615641af86570cba2bec0ad80f70a96191c35d86cd044a09bc14c85550ae20aa4220821d05ba002c31282c90eea16e2205c12d1285101e06283a9080e23341e6802586c21984012852286fb030c1be440792fa25fc091897888070a5c489437d81d604fe1d58909027d05b6265875b0caa17bc28e86d901ea0ef40b64191866e0a841d7837d03210ff6224843f057509462a682510b210f2604084c706110e062cc84db0676187c1c083f6878316642fe42b985720004185882e872707fc40f400d801a176c05b430b84121fd215cc20b05710c160e686348573000410688ce84bf164c253840a847714ec23a4239839e110207bc5e7058203da0d5c5ef0cb906762078238830f105420e847681070c2c28383048003000411d80830356097c0ce85a302160fec1d784e9030e18aa0e3c0550fe50676000823b0106097c0d584e902160b4c42e819d0b3a13ec41f81c7034b11fc15c419d800208ec041825f0356042c16988730a860e4c0ca88530652021c26581a50eb608942f786d901ce160407485570062067410c4393800208ec041825f10ba06ac274810b05a620fc2358279038e11fc55a425f8356097c274810b07f60ebc2d1847f157211ac23682050c5a22da12fc1ab0216097c27d84e9001e11fc1e082d588da2ae212fc2d50216097c1068205118a039c0e681f301d200c405e838b04290b56085811e857311ac35041ab82160b4c16a82b907260fec2d183af05160f2442c81ab10790f262d1810b08050e4e085886b0b4a29c41fe883f0ff6003c28a846f00aa2a6215cc2d502160e4c1fd85a3075e003c20183c9057229d2201c3fd0a2210062b0857887270e4c1ffc20d11ed0e4e08585a514e2003c1e483c085ab0e4c16a810b10d621742d28a710c3e0ff441f8853061a0b14043829705f6194431e83ed0ff506ae3fb847f03550ee61dc83c980a229d21dcc3b911bd0f0646e83b980a629d21ccc00f14e90a2e48b828a8727042c16a835704d61694102897085ab042c2d1826a8107020c31682d486cb08c41accaf300c9020e0008083037a24d2041c00104aa03bc13d893509d2020c0e785a686ab0db4301835515cd0b8e0618346847708ec08580ba827f0eac23a86ab027d0b7e10288c48477030c00082d302d6219410688f083b70b7c1d882e482d714e41a3400180020e640b5836482f3067410a416b821614ac0fa816b041a081445e400187260e641b281db0216000424e8abb05a60f4400084e9093a076c08580b10ad208ec2ce80e900e205e41328357044a0b8a11dc10b157d076e0858001093a13a405883d10ad20b4c188841b017e076c11d80e900e20d64112822f05c7044c171435984ca0d6410a423b8b3a13ec1348ad9030e08ec235846d040a22da171c3d107920e6c30a80690cba0ee432382e305c209e4186852f07810f961cd86148793217c1c7c20512cd0d961cc8393000202c424e83650ab20e3c479820d10cd0d9603483648783253c10288408733030c1c94321874a11ac19085b28473106425e40d380a6014446c40018186034c12a80ef0002042c2b4823907820e642ce8abf0a5618fc10688588733030c12a80ef0002042c11c83c1073202c41e881f507c90f062d281c304d508e612a80ef0002) (ReplayFast.packedGroup 6 0x454054861b161a02e405b802902d10026004800f00b6082c1c9405b84160e8403a867115f60f2c00480bb03fe05c440e4009841607a402d800f039a028c0048aaf10ce0e841e580750ce22bec033816907ca00a403b40a3801e09542d580738ac601ca02dc20b001e09542d8805b016605d41cd8a0d000603bc0ff8159103e20842b18075078a19ec07482cd0ba601c403e833103722bfc0514175841602ec0be40b384aa003c2d880090166082c0acc86710da039c0588331007902ce004820b00cf02ec42f405b816605640598255001e16c4033835b0a562afc1888abd093a07fc02d81cf12e502ce12a800f0b620024059884b041a239a059c255001e16c4033835b041605d2033c255001e16c403380b30176254410188e08167095400785b10166127455e84110176082c0c240b38176082c42c4067801202cc0338abd093a02ec4c44067801202cc0ce80bb11de019c16a40b38176265a02dc411157a016c48140778152058403b80b680b71274485400f8416003c2bf825502f2016c059817d81d201f4404405b801e05e41f180bb00b505e611086d515f60f3c0b8c21307c9016e0008842801f016c00785970b32082c074807d1025003e02d833d04aa05c42d48179001e0ee20bcc86d108211ac315417184161a1c07481ff00fa1ffa02dc17100b6082c425417590da217c24e852b157a0c4455f417180b61a1c0acc1ff041620620a8c43315d102561d0822b0a8603140fc803b0cde02543294125874201d2091c3cf07c902ce055875f068216a204ec387078902561da83e8810b01f4074407587960fa2039c4dd04a1016e1f18000806708ec2a440258a9a091c574400d84121782000c00105720094019800d05a60962006c013004a003401981ff1152157c37686f104bd00ce0a8800d004a004c169803300b607fc0398543045601d40ba8329013a1584059812d103620740ac818d07361ae434d84670aaa13f429285be80eb06e40ba405b8026009401986910ac2048c401403382a200340128013074a0c8c01981ff0ac201cc2a1822b024a0f3413c8175037211ac02d81a70a4a15ec24b84fd0d4a094c3208095056501ce096882680670c8c1d28151001a0094009859f041201cc19d85610a0a048c292803304562024042880680e7167c15282d305162b4c13c87f280670a9442f83cd0355003601280130df21bd40068837051e1102006c0130dee1bcc0128543006620ac043831302a220b400688290d2220c40d281a0801b0f341cd834f06260b141ec829704f205e432786510c8a2bec1bd82dd06c20324065807500e60032019c02500260b4c0be8831065205444168033105215840c6846702e214942bd8497034a056434d84fd036e1fba0b8c025002606541cd854305a6155435c86bb0cda056457d8339044a1b9c40a80b1043e05c4075418d85420cdc1d78191057611341fe857a8067004c0a8882d079a00940be88310652150c16982a508d609e4220818d034e14941f9828d006611fc56841a787362bf20d2c225045a186440a418d8ac209e41e6839b01ce03a4058807106c2197457d86470d760b9415b855482fb0b4c348859f067620a44538323105a09e41458ad282eb04b4410415b88ce14942aa41598a860b040f683c90b0905464568024824b04b440e40b3825a205a04ec329010e0682012c1a5004a004c10487fa810b021c0f686430c720c4c1e6839b052e09e402d82af013a054202dc1ed0cae0f341cd832306c202d40f7404182fe05f424b86ae804b069400980b3034e02cc0d2801300b60104092808507a2217c42a886d058a021c18981b9093a204c0ac829f016203ac038802505c1010602d81a500820ebc009833707ee16a4092c1ff0d0e073c3ff405b8166069402080130782016c04282090ff9021609287010e0602144264159844a089c182882680b701041e080b3034a0ebc1e8801304121ff42a182210daa1b5c57d866d02b615540ac805a82b70e6c3f9415984ee086a042c39b0109049604382c50456088436c86db0bde04940ed837701f505461898af6816701040d282d30fda030c05980ea8227159c1e2405b88ce016a020c1a5002606340a8804110761bec37e80851082073c40140858a560f441ec822b0ab2044c0ac82210daa2bec0d483e506be037c0708029016e0b6416b825d0baa07bc04282f6808305440ad823902ea010211cc52b109a05e42f786d9044220240c2c1cf10bd05d60a883d1030a08840ba81aa830b1b5436c8afb0bde05e40c241ab90be21541cf817903560d7a0adc32302a20f440ad80410a5621640dc849d0522217c34381ff103901061e8804110b209e41af865705820884436868703fe2082110c22b09f1056e1c0815b034f14ac10487f282b70c8c0a883d102b6069c2a1822b09f2056436a86d70db22bec336863d0ba22a5c2aa825d04360b6415a421b86be1fca0d3c15110be0e7c1af865d09020fb43fe415b82a20f44089885f073e0d7c32e815b0c8e1b34536404183720c8c24e846b09fa1a7c33686a50c821a740c586450d36179c1e880410ada0c841de8221012a095c07c41138456044a0d2c013106a0f440d388310652127411c882d0a5611040d2882b010e073c53d8836834b069c0d28441075e0cdc10d83f68473004c41a81a710620ca422082391056)) (q (ReplayFast.packedGroup 6 0x38c05f831f00d21c4c19940298b12150c2bf83e304aa03bc274827b0742209403a85590cde0b042c081c1098e01bc2a18559074201d433782c10b020f641e583730bc603c41df848901e6032406586730cda19c40c58afb00be162437586ef0afe013c0a7861502d214ac02d80290ada15540ae80b7085611540ed404f8a8615641d080750cde0b042c084890cf6174c339863d0cda1bb437586ef0de2044c061891b10360084038831b099e0b2c40b80a100aa013c23485c10d2a186c293816102ad01be1d080750cde19342f383d9023201bc0a74119874201d4339866d0ce2062c33783cb069e05a4295854b0ada155424b8467054e146419f881680df1bb437881130186206c010831b11fe205a033c04300f6019c19583e304aa03bc274827b0a86046406283e304aa03bc13d83d9041a238403788e482330464036c22f0186002e005806c8233162410688b880cf00e403340db8b420a4a033c07b0a860f8c12a80ef008613a413d83a101b6046403380750ab2178c3378225058224a42c084c702b6030c248815482b70cd408982730d510556010858912020e8403a866f0c9a179c062832d11fe241208cc0c50a86162427483d900ce01bc1ae406787c6083403340db811e01ec2a180db018a08341ec804309d20f8c12a80ef04f601bc11780af039a08540f9803f017e0b1a06dc22f039a08540f980af007e02fc106838a811f08bc061803e80df0e8403a86730cda19c457d866f0a561554106806e80f70f8c12a80ef008613a413d80db00f6168404782931095023e111807b81b60f8c12a80ef008613a413d807b0d5a212a03dc0db07c60954077804309d209ec1d083d9011e1c5c38a887300ea19bc33985e70c9a19b403d868b104e033408c814f0226215418d808711fe0f544208295067e0d9c14283ad02b60aea089c35307ba0b3419a82a3022504661d080750ce619b43388afb0cde14ac08c407b8742036c047887300ea19c457d83cb045e00fc05880c30c2a217a01fc1cd01d6002c0ef81e300f600fa08cc20300de155206dc0430656036a01cc0430b4212cc2be8263007201f412a853900c9036e04783e304aa03bc02184e904f6046406d820512ad036e047811902aa0e8403a867115f6060c33d85d30cde19342f3804301b6008410280c5129e0cb402988ff15220c1c4ae40db874201d43388afb030608141d080750cf6174c3388afb0f1e1e444b38169024609dc06d819d12ba0f74166833505462aac25884a902f9067618d8a9283070f2c1d080b1018618541c74155811e09b208cc0af011e0f8c12a80ef008613a413d8237039a05b40ec8215023204dc0b281550f6219dc0364155841a1d2c00d807b017e03aa047c6ad00870554047804310da16244108543074218b443683e30b4e21ac2f182250a810556047804302aa060c2c48344830708144b9415587c6010c0aa856909d50556047862d07fd02a60438a86811f010c1d083e30152023c2b483cb00ea169c33786710ce60b040c5866d0ece0cc40aa852b029e246c06181ef03050556345829b0aaa11b43fe414f903a162442f408f808602a4047815504622bcc0a74155904a03de2c488728153010c12a83a107c607a407b819d079601d433786710ce60b040c5866d02aa246c061807103060a6c10280a912ad060e1f185690b4e14941aa8603069a0cc40d54155874201d4339866d0ce2062c33782c10796060c14d820502a906760f4819d03da14e410682de83db067407b82e2833b07a4021825506ca08341f181ec81ef07a402183a107c603dc2b483cb00ea169c33786710ce60b040c5866d0c7a067448d80c300420cc40f7829b040a06444a741ef8a4a0db417782eb03572b3c2b58ad6833b0e8403a86730cda19c40c5866f05820f2c0c1829b040a06ac4b34183874201d433782c10a5608340c18531117903de0f480f7034a030c102819c834b158429c836b06fe02f207bc33103d2010c12a83a1039619bc0d2820503de03dc112835912ca0674058817283df09544b381a102e506960f4804307c608340d281ed80ce09b20d2c561034907a6021808f87c618b4275408b8116023a0d2c52504aa15ec25d806480df0f2c1d0834f0c2a05a42a58029085e115c153847304fe18bc34240438ac608d410c8043034a0d4c48d806f06a1076e5868664808708d433f81d30ac601141ef8043034906ae1d080750ce22bec1e582550355010e1a980bd078a14ec13a80428357068430a41a98636172a0d3c0871509069612a81cf00c90686058849100c90676248890e80870b3c02140bd86a6246c06182e706d902be05e80ae8323014c361418d8606037202ac37706f20ac4156855500aa013c21c852b041e12bc141418581860db201cc3c305e60cfc1e1803901d5044e144811282fb109c2b381f682f303d42e583b50c9a19bc36841758bd6179c2f7866f0c2505c65478ac502822b220acc60506c504e61218138808715240a8403985ea00e4021414f902616243ff412584ae096c554412181022bd2068c121156102e614b830f055d02ce32a851d01e902a61e583a101de09ec24e832507ce034433840a389f2053c0914077844a0992034c03d00d20c343404067918a162447840098012082410587fa801f16ac2994009801e002411086db00be0494105830a80b7) (ReplayFast.packedGroup 6 0x322036c009054a02d42d1844103fa082c4864067825a018e40884791275013610584408027081c2f04009809a1104004880304162452004c04d00da004c19e8805075e11040ca88070372037440880631026203c004814b00cd03761fc830d100a0f8c2ec880f102600042a184cb0fb6039436c85ef0eb6020407e80d500cf07fc3ff401380da0cf41d7804d08820f8c0ca83f90026176406e8067124a000408c888680cf11041868067041624f2033c0f9018a021c115806701f503e610581fd111a07c448640e58b0a08940cb401389d20cf420883af07f20c3422081b901ca03e422081fd121e07c44478013127503e624e81c504c1039622080dd8416247a036c04d14e20cf448e80dd00da222a06ec80d002624da036c7650ec603e2004c0090fb50136090806d067a1b3c026891f12060814402404d80da0ebc1fd804d032a03943b7877101b9039607287630eca0372072c0e50ed21db406e40e58d9e04ec0728813040a2442072c0e50eae1d6406e40e58a86156424e83d101ca01c4324406d875e0fec19e8125111e2214538806d07a20654446888b03261674443889105b622c42ac88890daa14ac0884125875e0fec19e8125124229c4036819507f2247c48e859d12320c3449180871162019c36c85ef150d04961d783fb07c629c40368001032a167449e893b126e249453f80628243200c23c891481af005400c80d703750306082823d018104661248196819715a406541138b520332033c51d0dba17ac2f780870996019a050c053062e0282084c52b0d6902960da80a4817309e405c40ad805202ea018c031049202b207cc10701ce092404740f390420d144b740c9941a032206ec23301b903c62b1824d0431038e014800081c3042428f406389960c742ac80630d36193416082f906ea160206ec10901b9023e05f808f01d1037e2d2859681bb039c32480bf011d034e0de826a81a30e8436540cd820e06c2065c029001103262b080e905d2100205ec12501a102de06981c7107502d602983988167169430f40a9847a1d3203cc0bf00f203aa053c141029a2b1a04ec23105d9023e07180ac80f7041405d406f87c2025a033c2ff05fa0dd4457404d820e29c2025c31b00ce19bc026804a80db042c0d8404f809e078a034c52b0261019e32685e7034d017e2f581750bde0dbc17f404b87d6072c1d8804a807f017c337803e80ab069402a405b87ae2be201fc087063600fc0e583b507620dbc07c88ed076d012e1b8804a809b0ed41f5404b810e02cc17e403989ca00e2019c693006500fe18d83eb00be19ba01dc07d096e058c0df81808073092c57440338cde0faa013c9a3004225d200dc01b01de0f8c013401b803603bc1f1810d039e00cc032403787960f1c4cc40338ac608d410c81670cfe074c02283df012e030c01980bd0a7600e2010c3a3018a08b42a3845b00760ed4329401b803603bc1f1810d0ac222043168029006e25dc43889a115ba19bc1008020806f03bc1f1810d0c5a069401480371046126c42d4037874603142b080ef07c60434440862d034a00a401f890708b619bc339896f0bce1934286833100d2014c0548036807f0ed41d983c712c608b42a386528037006c07783e3021a13ac00d8029007e012c02d833110d1012e1d18add00ea267a01fc0ef07c6043400d8029007d00de06283a3009600dc090804c809719ec2e986730a1a256402588ba809b19ec2e986730a1a22dc4a4804b80a206dc03640378746031433785e701ea019c01b80e101be013402587390e6e0bdc30e821080db037405a80a680d3068406e4067818a19ec2e986730a1a063201fc66f058208c41f185a7004200fc438886f0a62208a01fc67b0ba619cc28680c50746014406e82010162099c4b780eb03660cc436440218582179c46185ff11f5006e00d8020806f0e8c062867b0ba619cc28680510319006e07783e3021a08bc0e682170aca08540f980af125205b409b8165007e023c05f801b082a14f401b402181de0f8c08680290041017e32685e7010e03ec07c83770d4d00860e082311252017c010805b0636019a02fc4df00da017a033c99110a20e8c03a405b83960fac1d183cb10dd008633785e70c9a0b0401084c709be019c06685ff0352264a010c1c1046224a4034806d00b60082036c3c3066a1aa415182730ace12c417884430a310086118802080d3017c02d823100be008633782c10c9a179c494802100ce03342ff85cb1325019e32685e71046256c06281a88043008402dc31b132221444c9895b07960e8c22d40218cde0f8c010805b072e05ba02dc66f0582179c02d85ff10e2080447d405f87ba0b3419a809d0d51016e33d85d30ce61434337864d0bce25d44bb882312b61e143c38963099a031448984cf010e0a7418180f501ba05cc07080df009a14a4296869480430b0432685e7018600840ad805b019a17fc4c988ff1309016e32685e71296208c201895a80ab030c0b54033870604cc019404f880a077a021c11d03c900e60228150805303bc1f1810d00170f8c0778255008613a413d807b0b12019c0148819001618b4424400b87c60954077827b0b1220642a183a1079601d42f18671044a2bec036800b108602c430a40298072010c03d8067005208bc49480af039a023c10b821503e6155c1e1803f0162))) (q (q (ReplayFast.packedGroup 6 0x166c09d402b803a001409b803e803b001401f83e300020014077803f012e158c211841d0006042c0fa855107b6035c1d7839501ce02c4022801d0dfe1e8c00fc3170d7d007607780970ac6108c20e8415023214f408581f50aa20f6c06b827104ea108406f8085097e0bc41f7805d157d0046001800501de00fc0228423002e105400a8011009e1e7c3cd80970232158c29e87990a5600040498795010e2a942d483411546015c18b87928023000c002803f002211040658770802300fc00183e3000a03bc0228017002a00a404980871542073c2d54003800a03bc01f8045002e0054008800301ba00743cd809b0052024c00f401d8b42036c00c875501c6283c04d40198ac217b2008c011000a03bc0228017002a024c00f809a8023026400c85610022025c3e24011884210742738019002215a4022801d09961f341ed8072803b01c4015809a80330014014803e8023001401f800b0022108420e822309ce007400c810b0f99007608587c48033029402240118842107411184e7000a03bc01f8045002e00542d1809b00161f343e28093003900160088005007e0064384803d0d9e08143bf403d8032004401f870904161e6a00cc0050b9a001406e803f008a00641c28107007a033404b813307f2155c2b1830d0b520384073808101620144389878b0fae1f443e183a90996017c1a786d90b7a17bc14b875b0f520cf43d7405180a20164102871702861c1a02cc79102861df2028c0f3040a1c3201ec03d007e001400c8385019a169437c82050eed00f60028019020e0e1401e80cd07f2145c12480bc807b001406e810f04aa00641c281128033001408384e1000900460028019020a08cc08081f1007a0054008805907c600fc022841d082a09940e0818f037a11f402880b706960c6c241817080a31cec10286e0807b00f4292827100c21b3c028803d007e01bc01f86cf0a560f8404d8067840a1e2a028c03d007e0f8402887070a56026c389403d824200fc022810500ce1c1c1f0809b0e26039c058831b0079019e367803f00ce01be102877c80cf041401f83a104261ad2028c52504e2018200cc005007e011407d8019009e1e842a180fd0f3e15641e583a10df204cc1c283ad0f260c5426084c90cf608942e9810301020144050404f807e082c10486e0803300fc07e801900ce013c1058712809f00fc02780d104521df40b6875c809f01bc2ab804e80cf00fc211841501fa14f402287990f3e1be418d803d040a02c42e18776809f00fc29580d104ae04c200cc0fb0f4200fc0ff877302da1e42003c779040a1bfa002c0a3007e019c02280190022005400b87290dbe00143978205033e0c6c0278141000d013e21184150a7a04cc05d86750219001e138842306da07340274005800a168400340058136001438c40a5899601c2051c0a3008a019c394872b0632108401f83a1083a03e439884e7099629ac04d872f07960fc445840a380ce00fc36f80a3017216bc2d3862d0dbe004400c8017002a029205cc0110032005c00a8025014b08140cf40a38842107407c84e680cf019c391803f04161b7a033c3db007e0464085809b0e4e039c11f872f01621cc40518143044a019c395407381361f5a038ca6b0135014e02980b880bf132c2a38580800f001c04d405180e2246a01fc03f008a014402f8081010e0384396405f80a208c401f80970ac61f5408583db013604640fa87890a8e1c3c3e0839d069e1f4c2ab8045002e005402f809301fe0e1406683f90b4a0c343e784cb116616f436c82970bde1e9c3ad833d0f59017e070872d045a2a6a028c03f0e1e01143ce80970aae158c3ea80510e5a17340fe878880a3021c0bb878902da1db201fc70f008a1f1c18d803f0e5a014404086c10f1209240cc81030722017c3e983cb0da219bc16081050f3a04d40a987d480bf00fc07e872c80a300fc39683e1008a053c38787c706360f2c368867b0ba601443ce810503ba1e24100874680a31d1c02880a4807f011400b801501de024c38787c700be131c04380ef063605443ce810d003e026c01f8aa1044e16c42d580730f11017e06280870636017c0bc4151809605443ea84cb0f9e08c40e081af02c61db20a8c1cf0ed9053e04d87d2829b0c4c57540b7816e11ac2378744816f1e94236873c80bb046408582710022005455b84fb030e2ae402e8a75016e0aac29587a88297021c54f41418162030c01e872682771e44102871680c30eb4030405784e200441398015075e0d0c02b413780021eaa092c271030a1df2088c5170a1e044202bc057057904861d6813282330eac099411184e209d4178410f8ac6025e1ed809681fb158403740458e0a01143cb82070e7d000e001809a81f7158c03740f987be158c04b40e984521daa06ec3db0135011638280450ef608143dc4045808a18b43dd404581ba1ed43dc8045017603743da87b9008a084c3dc87b301ba1ed4072c3a1021103762b487b904e2108c20a810b047e039c3de80b10d62043c3d980a3028608943db80678b4a09a2022c00b020a1c92018c06300ce041c1ed8561013603a40738045006101b60fe81ff101d019e036810b00ce032622080dd0192082c3ff40dd921a07f440740b58fb60814446406d80c6019c036880f0fb61ffc05a85a3019307fc22040b587c6203c000880507b6) (ReplayFast.packedGroup 6 0x3a006c00d000e203a006c00d04061782007c039100d002e00380031025001e0088b0304aa00ac05d800300162c0c36780071121002e3438b02800f0024014893c8007000c00483e3000e043400740078016001c00b80c300120054009800b0012203c01086751219005601480e68027002c0048007002e0dac03183cb018615fc0078029101e006c1d1807f0121003e00380bb002d002e00187db08f22232001c007002e0024001800b0882203c1d080270ffe08a43b5805500c5002e00180070046005a001c0090746002c003801700f611042bf80090006015448680e900c5002e003801700f60132003c007001e07c40058441002600540fe8753005d0056003800f03e20052009c00701cd003e007800b088200b43ed400f80120f1c1cb800b0882116c2bf800f0ffe0254048400f825a002c22080090456001c2bf83e3001d001e0038013002b1ffc005806d0881004e005801180261102003c00907c6002c2bf810d000700241f1824509ae24a4001800680170d6c12a806503ea00340048397078e116c00580b50019002e0058063003e0052005c0110cde0b04006854711662c0c0548807099620340e0800b101d00465728008801b2a243ff400b8cde0b0403b84f88013049c018800d0882042c0048035003214ac1e78037016200442a18a95001500460938035003200c401b80b1024619742408033001a11040858009003a004449c804f0166204c4918053124d00460938035003200c401b80b102462bec35d865d090214ac00684410216002400e8011102500de093800d04fa110201ac80f024e0034220810b161e07d44864033824e0034220810b00120e941d3880e801b0034009880e805f092402c402d8416223200ec6870192049c085823e800f0734057814701aa1b0412285ab000e007410a81d5017e17840cd8189025603ac016805e805701940fa4027818603ac0578027030a010c1388035007d009e29d80d5048a07342048217000e135c00180608033006400b40238dd21b940604019801a11040858009054a02ac061812f01da0bac09f4017925611e44044015820a08cc02c80e6800300640b6800102160272000c071000200540e7801712d622844ce899b018612444c5834707a214942ac86930d8e00aa00bc1cf0002005401383cb0186124400b83470746149403a86710316008c45288990ab21dac2b68225037a0a02011c3a300ea19c40c585250796008c4bb8559005715b424b81bd0711008e1d183cb08b601aa00bc7e5010a00ca000c0710046005401588970002005c4a9402b840a073c01187e10002026404f4023805600bc01181cf0052028a017c1cf0fba209c412802901a2089402e402b840a15141d081cf002a026c1e5802b0fd2156401781c301861fa42ac83cb123612441a38075046201240b1867102f6062c046402f8fd2169c3f18331012e1322015c0ad0029005e03e891a802b00ac00a81cf002e26541a7807112d6266c4ce8559114205dc02d8081010e0a540478057131e020c2d3401780e2073c00a8017112e00044a9808f0076169a00bc015040a0da200ac071002e00dc0e7807300560fa433786710bce191402880c7013a01a43c488990036255419381bd0bda08c404781630c6a15942d381d100f200bc0d681af0102022c02380f501260eec00a81d7008101a601b8051040223ec010887c80a302243f24017839e005c08280510b4e034a00bc1cf07a600ac12a80a1014a00a4102889d1136225438f871b0a86178c2ac83cb00ea0d3c07281690a5601a4337867101b2005c160854b0316057c3f5856d043a117421a8485098902960e780a381a6169c0e1811e814302843ee8029013902860e7823100ba00a4161409b81361f9a013c0271145027e2d3808e80bb0174132405f8142027c053805e8143027c53c813d14f9027e54180a7158501c611981051252033c08081c900e1026e07b886e806721c44118033108d009e013886e813300ec42240858036021204bc22506010246486845b1279023e1188300811b079c33c817e8113208c22d887080e7047420b8117084a14f40f0406b91f608044bb402f8a0204a40174005800a01ac078406f840e01ba00bc257002d01c60488003011101be0a48201128901ae0d1810080cf052401e40618236159a02fc145158101762518268808b095402240599252023a008c32f002100ce193803280af0f0c2f64051847a0e32027c10b01bd00be26f8003005d011601e87ed040e07ec411403f81aa093c046403d807a1fbc3f687f8807b00f445a820511a500f60fe87ed118500ae0b78735072e0e74431401f813e000a00ec2490119005e0f585870229005603580ea80230e940c8400b87360562003c54f027100162ee83910949000e0088003000a03bc01f8045002e005400e80070126002c384820d0e85002e07c83a10016039c058801f021200ac05d87068057002c07380b10742042421184150d6203e4102812506ae08bc13481110b4d007e1d08713010e0c6c00f8a9d15421ea419f85a6800f001401f802b001602ec0018423007e105429e80050056002c0778045002e0054049814b000a000c01f802b001607d400380670e25001e01f8003003a00140158423082a14f400581f5000e00540778017012601142958125010e05342c48aa10692)) (q (ReplayFast.packedGroup 1 0x60008003800e000c4098007000a1104004880f03fe198c3ff4005800e000c4098009020a09040024009800e0024005800d0a9a009426387db0096) (ReplayFast.packedGroup 0 0x3000200f4022806700de20ca001c16d0005)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17365 : (runProg 6 (evenMask 217) (s17365,get4 s17365 0) p17365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h28 h29 h64 h76 h78 h84 h87 h90 h93 h110 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u28 Z1413 28)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s17365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4956 u22 22) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z1421 28),(R Z6248 u16 16),(R u28 Z1421 28),(R u28 Z1421 28)⟩,(R u49 Z2491 49),Z3503⟩,⟨⟨Z300,(R Z5210 u22 22),Z300,Z300⟩,⟨Z1755,Z6823,Z1755,Z1755⟩,(R (R Z2680 u84 84) u124 124),Z3773⟩,⟨⟨(R Z774 u77 77),(R Z5445 u22 22),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2032,Z2868,(R Z4093 u76 76)⟩,⟨⟨(R Z1145 u94 94),Z5778,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u107 Z2228 107),(R Z3232 u64 64),Z4498⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4998 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),(R Z6348 u64 64),(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,(R u113 Z2516 113),Z3598⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5304 u124 124),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z7067 u16 16) u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2756 u22 22),Z3829⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z5486 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,Z2061,Z2916,Z4208⟩,⟨⟨(R u87 Z1189 87),(R Z5870 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u43 Z2248 43),Z3305,Z4588⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5028 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1608,(R Z6448 u64 64),Z1608,Z1608⟩,(R u113 Z2550 113),Z3658⟩,⟨⟨(R u78 Z503 78),(R Z5359 u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1888,(R Z7410 u64 64),Z1888,Z1888⟩,Z2783,Z3863⟩,⟨⟨Z992,Z5665,Z992,Z992⟩,Z2089,(R u43 Z3002 43),(R Z4292 u84 84)⟩,⟨⟨(R u87 Z1236 87),Z6036,(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u109 Z2320 109),Z3325,(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5047 u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1661,Z6676,Z1661,Z1661⟩,(R u113 Z2602 113),Z3715⟩,⟨⟨(R u45 Z633 45),(R Z5391 u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1967,(R u87 Z2828 87),(R (R Z4060 u76 76) u84 84)⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z5694,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,Z2177,(R u109 (R u93 Z3141 93) 109),(R Z4352 u22 22)⟩,⟨⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z6116,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3434,(R Z4932 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4960 u22 22) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u28 Z1431 28),(R Z6280 u16 16),(R u28 Z1431 28),(R u28 Z1431 28)⟩,(R u49 Z2496 49),Z3522⟩,⟨⟨(R u87 Z340 87),(R Z5216 u22 22),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1774,Z6857,Z1774,Z1774⟩,(R u49 Z2693 49),Z3800⟩,⟨⟨Z813,(R Z5449 u22 22),Z813,Z813⟩,Z2047,Z2877,(R Z4104 u76 76)⟩,⟨⟨(R u87 Z1177 87),Z5827,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u107 Z2233 107),Z3258,(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5012 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1579,Z6380,Z1579,Z1579⟩,Z2522,Z3613⟩,⟨⟨(R u1 Z414 1),(R (R Z5317 u22 22) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1843,(R (R Z7334 u16 16) u94 94),Z1843,Z1843⟩,Z2763,Z3837⟩,⟨⟨(R u90 Z927 90),(R Z5494 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,(R u8 Z2065 8),Z2952,Z4236⟩,⟨⟨(R u87 Z1193 87),Z5964,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u43 Z2252 43),(R Z3312 u124 124),Z4616⟩⟩,⟨⟨⟨Z141,(R Z5034 u76 76),Z141,Z141⟩,⟨(R u93 (R u87 Z1612 87) 93),Z6476,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R u113 Z2554 113),Z3677⟩,⟨⟨(R u43 Z525 43),(R Z5373 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u45 Z1899 45),Z7552,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2790,Z3874⟩,⟨⟨Z999,Z5676,Z999,Z999⟩,(R Z2099 u72 72),(R u107 Z3037 107),(R Z4308 u84 84)⟩,⟨⟨(R (R Z1276 u26 26) u29 29),Z6052,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,(R u45 Z2331 45),Z3372,Z4702⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5051 u76 76) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1674 u92 92) u94 94),Z6696,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,Z2642,Z3733⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R Z5398 u84 84),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,Z1979,Z2840,(R (R Z4064 u22 22) u76 76)⟩,⟨⟨Z1122,Z5698,Z1122,Z1122⟩,(R Z2203 u110 110),Z3158,(R (R Z4358 u22 22) u124 124)⟩,⟨⟨Z1360,Z6148,Z1360,Z1360⟩,(R (R Z2458 u16 16) u64 64),Z3463,(R Z4936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4964 u22 22) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 (R Z1435 u26 26) 28),Z6296,(R u28 (R Z1435 u26 26) 28),(R u28 (R Z1435 u26 26) 28)⟩,(R u113 Z2507 113),Z3548⟩,⟨⟨(R u87 Z346 87),(R Z5221 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1781,Z6870,Z1781,Z1781⟩,(R u113 Z2714 113),Z3816⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5453 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2052,Z2882,(R Z4114 u76 76)⟩,⟨⟨(R u87 Z1181 87),(R Z5850 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u107 Z2240 107),Z3263,Z4512⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5017 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z6404,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,(R u49 Z2526 49),Z3635⟩,⟨⟨Z459,(R (R (R Z5324 u22 22) u84 84) u124 124),Z459,Z459⟩,⟨Z1862,(R (R Z7362 u16 16) u94 94),Z1862,Z1862⟩,Z2772,Z3845⟩,⟨⟨(R Z958 u23 23),(R Z5499 u22 22),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u8 Z2069 8),(R Z2971 u26 26),Z4252⟩,⟨⟨(R u87 Z1200 87),Z6000,(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u45 Z2299 45),(R Z3316 u124 124),Z4648⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5039 u76 76) u124 124),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1616 87),Z6508,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2558 113),Z3683⟩,⟨⟨(R u107 Z554 107),(R Z5378 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1939,Z7818,Z1939,Z1939⟩,(R Z2810 u23 23),Z3880⟩,⟨⟨(R u28 Z1003 28),Z5681,(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R u45 (R u43 Z2114 43) 45),(R Z3047 u124 124),(R Z4323 u22 22)⟩,⟨⟨(R u93 (R u90 Z1286 90) 93),Z6072,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,(R u45 Z2337 45),Z3395,Z4716⟩⟩,⟨⟨⟨Z247,(R (R Z5055 u76 76) u124 124),Z247,Z247⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6758,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2650,Z3759⟩,⟨⟨Z736,(R Z5410 u84 84),Z736,Z736⟩,(R Z1990 u110 110),Z2847,(R Z4076 u76 76)⟩,⟨⟨Z1128,Z5703,Z1128,Z1128⟩,(R u43 Z2214 43),(R Z3181 u64 64),(R Z4364 u22 22)⟩,⟨⟨Z1371,Z6184,Z1371,Z1371⟩,Z2479,Z3488,(R (R Z4943 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4994 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),Z6320,(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,(R u113 Z2511 113),Z3559⟩,⟨⟨(R u8 Z359 8),(R Z5255 u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u43 Z1793 43),(R Z6877 u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2742,Z3824⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5481 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2057,Z2889,(R Z4196 u22 22)⟩,⟨⟨(R u87 Z1185 87),(R Z5860 u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u43 Z2244 43),Z3298,Z4568⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5022 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1604,Z6432,Z1604,Z1604⟩,(R u49 Z2530 49),Z3652⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z5355 u84 84),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1882,(R (R Z7391 u16 16) u64 64),Z1882,Z1882⟩,Z2778,Z3858⟩,⟨⟨(R u87 Z980 87),(R Z5505 u22 22),(R u87 Z980 87),(R u87 Z980 87)⟩,Z2081,(R u90 Z2991 90),(R Z4267 u84 84)⟩,⟨⟨(R u8 Z1221 8),Z6016,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u45 Z2309 45),Z3321,(R Z4664 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5043 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1627,Z6620,Z1627,Z1627⟩,(R u49 Z2579 49),Z3708⟩,⟨⟨(R u28 Z568 28),(R Z5384 u84 84),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1962,(R Z7845 u64 64),Z1962,Z1962⟩,(R u87 Z2820 87),Z3884⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5689,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,(R u109 (R u107 Z2141 107) 109),(R u45 Z3108 45),(R Z4344 u22 22)⟩,⟨⟨(R u90 Z1342 90),Z6096,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u45 (R u43 Z2395 43) 45),Z3415,(R (R Z4921 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5203 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1742,(R Z6792 u64 64),Z1742,Z1742⟩,(R (R Z2676 u84 84) u124 124),Z3763⟩,⟨⟨(R Z748 u16 16),(R Z5414 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2017,(R Z2864 u64 64),(R Z4084 u76 76)⟩,⟨⟨Z1137,Z5755,Z1137,Z1137⟩,(R u43 Z2224 43),(R (R Z3208 u94 94) u110 110),Z4484⟩,⟨⟨Z1412,Z6216,Z1412,Z1412⟩,(R Z2483 u110 110),Z3495,(R (R (R Z4949 u76 76) u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4957 u22 22) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z1422 28),(R (R Z6260 u16 16) u94 94),(R u28 Z1422 28),(R u28 Z1422 28)⟩,(R u49 Z2492 49),Z3517⟩,⟨⟨(R u8 Z302 8),(R Z5213 u22 22),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1756,(R Z6828 u64 64),Z1756,Z1756⟩,Z2681,Z3793⟩,⟨⟨(R Z776 u77 77),(R Z5446 u22 22),(R Z776 u77 77),(R Z776 u77 77)⟩,Z2043,Z2869,(R Z4095 u76 76)⟩,⟨⟨(R Z1147 u94 94),Z5797,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u107 Z2229 107),(R Z3234 u64 64),Z4500⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4999 u76 76) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z6352,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u113 Z2518 113),Z3599⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5310 u124 124),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u107 Z1827 107),Z7161,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2759 u22 22),Z3830⟩,⟨⟨(R Z906 u22 22),(R Z5487 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u8 Z2062 8),(R u113 Z2928 113),Z4216⟩,⟨⟨(R u87 Z1190 87),(R Z5872 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2249 43),Z3306,Z4592⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5030 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 (R u87 Z1609 87) 93),Z6464,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,(R u113 Z2551 113),Z3671⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5360 u84 84) u124 124),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1890,(R Z7433 u64 64),Z1890,Z1890⟩,Z2784,Z3866⟩,⟨⟨(R u28 Z994 28),Z5666,(R u28 Z994 28),(R u28 Z994 28)⟩,Z2092,(R u43 Z3005 43),(R Z4296 u84 84)⟩,⟨⟨Z1242,(R Z6040 u16 16),Z1242,Z1242⟩,(R u109 Z2325 109),Z3326,Z4688⟩⟩,⟨⟨⟨Z194,(R (R Z5048 u76 76) u124 124),Z194,Z194⟩,⟨Z1671,Z6680,Z1671,Z1671⟩,(R u113 Z2605 113),Z3716⟩,⟨⟨(R u78 Z708 78),(R Z5392 u84 84),(R u78 Z708 78),(R u78 Z708 78)⟩,Z1968,(R u87 Z2831 87),(R (R Z4061 u22 22) u76 76)⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),(R Z5695 u124 124),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,Z2178,(R u109 (R u93 Z3147 93) 109),(R Z4354 u22 22)⟩,⟨⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z6120,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,Z2435,Z3437,(R Z4933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4961 u22 22) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z1432 28),(R Z6284 u16 16),(R u28 Z1432 28),(R u28 Z1432 28)⟩,(R u49 Z2499 49),Z3545⟩,⟨⟨(R u87 Z342 87),(R Z5218 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1778,Z6863,Z1778,Z1778⟩,(R u49 Z2694 49),Z3811⟩,⟨⟨(R u78 Z819 78),(R Z5450 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,Z2048,Z2878,(R Z4106 u76 76)⟩,⟨⟨(R u87 Z1178 87),(R Z5829 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u107 Z2235 107),Z3260,Z4508⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5014 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1582,Z6384,Z1582,Z1582⟩,(R u49 Z2523 49),Z3620⟩,⟨⟨(R u1 Z420 1),(R (R Z5319 u22 22) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1853,(R Z7335 u16 16),Z1853,Z1853⟩,Z2764,Z3840⟩,⟨⟨(R u90 Z929 90),(R (R Z5496 u22 22) u124 124),(R u90 Z929 90),(R u90 Z929 90)⟩,Z2066,Z2958,Z4240⟩,⟨⟨(R u87 Z1194 87),Z5972,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u107 Z2269 107),(R Z3313 u124 124),Z4632⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z5035 u76 76),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z6480,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,(R u113 Z2555 113),Z3679⟩,⟨⟨(R u43 Z530 43),(R Z5375 u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u45 Z1905 45),Z7674,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2795,Z3875⟩,⟨⟨(R u28 Z1000 28),(R Z5677 u124 124),(R u28 Z1000 28),(R u28 Z1000 28)⟩,(R Z2100 u72 72),(R u107 Z3042 107),(R Z4312 u84 84)⟩,⟨⟨(R (R Z1279 u26 26) u29 29),Z6056,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u45 Z2332 45),Z3375,Z4704⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5052 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1677 u92 92) u94 94),(R Z6708 u64 64),(R (R Z1677 u92 92) u94 94),(R (R Z1677 u92 92) u94 94)⟩,Z2645,Z3735⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R Z5403 u84 84),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,Z1982,Z2841,(R Z4073 u76 76)⟩,⟨⟨Z1124,(R Z5699 u124 124),Z1124,Z1124⟩,(R Z2204 u110 110),Z3176,(R (R Z4359 u22 22) u124 124)⟩,⟨⟨(R u28 Z1361 28),Z6152,(R u28 Z1361 28),(R u28 Z1361 28)⟩,(R (R Z2459 u16 16) u64 64),Z3464,(R (R (R Z4937 u22 22) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4965 u22 22) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1503 93),Z6300,(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2508 113),Z3553⟩,⟨⟨(R Z348 u72 72),Z5249,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1782,Z6871,Z1782,Z1782⟩,(R u113 Z2720 113),Z3817⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5470 u22 22) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u8 Z2053 8),Z2884,(R Z4116 u76 76)⟩,⟨⟨(R u87 Z1182 87),(R Z5851 u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u107 Z2241 107),Z3292,Z4556⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5018 u76 76) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1601 93),Z6420,(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u49 Z2527 49),Z3637⟩,⟨⟨Z463,(R (R Z5325 u22 22) u84 84),Z463,Z463⟩,⟨Z1863,(R (R Z7376 u16 16) u64 64),Z1863,Z1863⟩,Z2774,Z3847⟩,⟨⟨(R Z959 u23 23),(R (R Z5500 u22 22) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,Z2076,(R Z2972 u26 26),(R (R Z4254 u22 22) u84 84)⟩,⟨⟨Z1201,Z6006,Z1201,Z1201⟩,(R u45 Z2300 45),Z3317,Z4652⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5040 u76 76),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1617,(R Z6580 u94 94),Z1617,Z1617⟩,Z2575,Z3684⟩,⟨⟨(R u107 Z556 107),(R (R Z5379 u84 84) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1943,(R Z7822 u64 64),Z1943,Z1943⟩,Z2815,Z3881⟩,⟨⟨(R u28 Z1004 28),Z5682,(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u109 (R u107 Z2129 107) 109),(R u28 Z3067 28),(R Z4324 u22 22)⟩,⟨⟨(R u93 (R u90 Z1287 90) 93),Z6076,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,(R u45 (R u43 Z2383 43) 45),Z3399,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R Z5056 u76 76),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6773 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2651,Z3760⟩,⟨⟨Z741,(R Z5411 u84 84),Z741,Z741⟩,(R Z1993 u110 110),Z2850,(R Z4081 u76 76)⟩,⟨⟨Z1131,Z5704,Z1131,Z1131⟩,(R u43 Z2218 43),(R Z3184 u64 64),(R Z4368 u22 22)⟩,⟨⟨(R Z1407 u92 92),Z6188,(R Z1407 u92 92),(R Z1407 u92 92)⟩,Z2480,Z3489,(R (R Z4946 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4995 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),Z6332,(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,(R u113 Z2512 113),Z3560⟩,⟨⟨(R u8 Z363 8),Z5256,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u43 Z1801 43),(R Z7060 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2745,Z3826⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5482 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u8 Z2058 8),Z2892,Z4205⟩,⟨⟨(R u87 Z1186 87),(R Z5866 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2245 43),Z3299,Z4572⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5023 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1605,Z6436,Z1605,Z1605⟩,(R u49 Z2531 49),Z3653⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z5356 u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1884,(R Z7393 u16 16),Z1884,Z1884⟩,Z2780,Z3859⟩,⟨⟨(R Z986 u84 84),(R (R Z5506 u22 22) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,Z2083,(R u90 Z2992 90),(R Z4268 u84 84)⟩,⟨⟨(R (R Z1223 u22 22) u23 23),Z6020,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,(R u45 Z2310 45),Z3322,Z4668⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5044 u76 76) u124 124),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u28 Z1630 28),Z6640,(R u28 Z1630 28),(R u28 Z1630 28)⟩,(R u49 Z2586 49),Z3710⟩,⟨⟨(R u28 Z579 28),(R Z5386 u84 84),(R u28 Z579 28),(R u28 Z579 28)⟩,Z1964,Z2821,Z3885⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z5690 u124 124),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,Z2155,(R u45 Z3111 45),(R Z4346 u22 22)⟩,⟨⟨(R u90 Z1343 90),(R Z6100 u64 64),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u109 (R u107 Z2409 107) 109),Z3417,(R (R Z4922 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z5204 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1748,Z6800,Z1748,Z1748⟩,(R Z2677 u84 84),Z3764⟩,⟨⟨(R Z749 u16 16),(R (R Z5416 u84 84) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2018,(R Z2865 u64 64),(R Z4085 u76 76)⟩,⟨⟨Z1140,Z5757,Z1140,Z1140⟩,(R u43 Z2225 43),(R (R Z3209 u94 94) u110 110),Z4488⟩,⟨⟨(R u28 Z1418 28),Z6220,(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R Z2484 u110 110),Z3496,(R (R Z4950 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4958 u22 22) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z1423 28),(R Z6272 u16 16),(R u28 Z1423 28),(R u28 Z1423 28)⟩,(R u49 Z2494 49),Z3519⟩,⟨⟨(R u8 Z305 8),(R Z5214 u22 22),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1768,Z6833,Z1768,Z1768⟩,(R u49 Z2682 49),Z3794⟩,⟨⟨(R u78 Z806 78),(R Z5447 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,Z2044,Z2873,(R Z4096 u76 76)⟩,⟨⟨(R u87 Z1175 87),(R Z5815 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u107 Z2230 107),(R Z3236 u64 64),(R Z4501 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5000 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1572,Z6356,Z1572,Z1572⟩,(R u113 Z2519 113),Z3601⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5311 u124 124),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1837,(R Z7172 u64 64),Z1837,Z1837⟩,(R Z2760 u22 22),Z3831⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5491 u22 22) u124 124),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z2063,Z2946,Z4228⟩,⟨⟨(R u87 Z1191 87),Z5956,(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u43 Z2250 43),Z3310,Z4608⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5031 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1610 93),Z6466,(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u113 Z2552 113),Z3672⟩,⟨⟨(R u43 Z519 43),(R Z5361 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u45 Z1892 45),Z7474,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2786,Z3868⟩,⟨⟨Z995,(R Z5669 u124 124),Z995,Z995⟩,Z2096,(R u43 Z3009 43),(R Z4300 u84 84)⟩,⟨⟨(R (R Z1253 u72 72) u84 84),Z6044,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3328,Z4696⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5049 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1672 u92 92) u94 94),Z6684,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,(R u113 Z2614 113),Z3719⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),(R Z5395 u84 84),(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,Z1969,(R u87 Z2833 87),(R (R Z4062 u22 22) u76 76)⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),Z5696,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,Z2201,(R u109 (R u93 Z3150 93) 109),(R Z4356 u22 22)⟩,⟨⟨(R (R u90 Z1358 90) u94 94),Z6124,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R Z2456 u64 64),Z3439,(R (R Z4934 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4962 u22 22) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z1433 28),(R (R Z6290 u16 16) u64 64),(R u28 Z1433 28),(R u28 Z1433 28)⟩,(R u49 Z2505 49),Z3546⟩,⟨⟨(R u87 Z343 87),(R (R Z5219 u22 22) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1779,(R Z6868 u64 64),Z1779,Z1779⟩,(R u113 Z2708 113),Z3813⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R Z5451 u22 22) u124 124),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,Z2049,Z2879,(R Z4108 u76 76)⟩,⟨⟨(R u87 Z1179 87),Z5843,(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u107 Z2236 107),Z3261,Z4509⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5015 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1591,Z6388,Z1591,Z1591⟩,(R u49 Z2524 49),Z3632⟩,⟨⟨(R u65 Z434 65),(R (R Z5321 u22 22) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1858,(R Z7339 u16 16),Z1858,Z1858⟩,Z2769,Z3842⟩,⟨⟨(R Z932 u84 84),(R Z5497 u22 22),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u8 Z2067 8),Z2963,(R Z4244 u124 124)⟩,⟨⟨(R u87 Z1196 87),Z5980,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u107 Z2270 107),Z3314,(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z5036 u76 76),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u93 Z1614 93),Z6484,(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2556 113),Z3680⟩,⟨⟨(R u43 Z531 43),(R Z5376 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u109 Z1918 109),(R Z7684 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2801,Z3876⟩,⟨⟨Z1001,Z5678,Z1001,Z1001⟩,(R Z2101 u72 72),(R u107 Z3044 107),(R Z4321 u22 22)⟩,⟨⟨(R u93 (R u90 Z1281 90) 93),(R Z6068 u94 94),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,(R u45 Z2334 45),Z3378,Z4708⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5053 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6725,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2646,Z3756⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z5404 u84 84),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,Z1985,Z2843,(R Z4074 u76 76)⟩,⟨⟨Z1125,Z5700,Z1125,Z1125⟩,(R Z2206 u110 110),(R Z3179 u64 64),(R (R Z4360 u22 22) u124 124)⟩,⟨⟨(R u28 Z1362 28),Z6156,(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R (R Z2460 u16 16) u64 64),Z3465,(R (R Z4940 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4992 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),Z6304,(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,(R u113 Z2509 113),Z3555⟩,⟨⟨(R u8 Z354 8),Z5252,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1784,Z6872,Z1784,Z1784⟩,(R u113 Z2726 113),Z3818⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5478 u22 22) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2054,Z2885,(R Z4118 u76 76)⟩,⟨⟨(R u87 Z1183 87),(R Z5854 u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,Z2242,Z3293,Z4560⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5019 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1602 93),Z6424,(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u49 Z2528 49),Z3639⟩,⟨⟨Z474,(R Z5353 u84 84),Z474,Z474⟩,⟨Z1875,(R Z7378 u16 16),Z1875,Z1875⟩,Z2775,Z3848⟩,⟨⟨(R Z962 u23 23),(R Z5501 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,Z2078,(R u90 Z2979 90),(R (R Z4256 u22 22) u84 84)⟩,⟨⟨(R u8 Z1218 8),Z6008,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u45 Z2301 45),Z3318,Z4656⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5041 u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1625,Z6608,Z1625,Z1625⟩,(R u49 Z2576 49),Z3688⟩,⟨⟨(R u107 Z557 107),(R Z5380 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1949,(R Z7826 u64 64),Z1949,Z1949⟩,(R u87 Z2817 87),Z3882⟩,⟨⟨(R u28 Z1007 28),(R Z5684 u124 124),(R u28 Z1007 28),(R u28 Z1007 28)⟩,(R u109 (R u107 Z2139 107) 109),(R Z3073 u64 64),(R Z4340 u22 22)⟩,⟨⟨(R u93 Z1293 93),Z6084,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 (R u43 Z2393 43) 45),Z3412,(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u8 Z260 8),(R Z5196 u84 84),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6778 u16 16) u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2652,Z3761⟩,⟨⟨(R Z746 u16 16),(R (R Z5412 u84 84) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1994 u110 110),Z2853,(R Z4082 u76 76)⟩,⟨⟨Z1133,(R Z5705 u124 124),Z1133,Z1133⟩,(R u43 Z2222 43),Z3195,Z4473⟩,⟨⟨(R Z1408 u92 92),Z6208,(R Z1408 u92 92),(R Z1408 u92 92)⟩,Z2481,Z3491,(R (R Z4947 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4996 u76 76),Z35,Z35⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z6336,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,(R u113 Z2513 113),Z3581⟩,⟨⟨(R u8 Z365 8),Z5257,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u43 Z1802 43),(R Z7062 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2748,Z3827⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5484 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u8 Z2059 8),(R u49 Z2902 49),Z4206⟩,⟨⟨(R u87 Z1187 87),(R Z5867 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2246 43),Z3300,(R Z4580 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5025 u76 76),Z88,Z88⟩,⟨(R u87 Z1606 87),Z6440,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2532 49),Z3654⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5357 u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1885,(R (R Z7394 u16 16) u64 64),Z1885,Z1885⟩,Z2781,Z3860⟩,⟨⟨Z990,(R (R Z5507 u22 22) u124 124),Z990,Z990⟩,Z2086,(R Z2993 u124 124),(R Z4280 u84 84)⟩,⟨⟨(R u87 Z1229 87),Z6024,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u45 Z2311 45),Z3323,Z4672⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5045 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u28 Z1636 28),Z6648,(R u28 Z1636 28),(R u28 Z1636 28)⟩,(R u49 Z2587 49),Z3712⟩,⟨⟨(R Z587 u16 16),(R Z5388 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1965,(R u87 Z2822 87),Z3886⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5692,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,Z2175,(R u45 Z3113 45),(R Z4348 u22 22)⟩,⟨⟨(R u90 Z1353 90),(R Z6108 u16 16),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u109 (R u107 Z2419 107) 109),Z3418,(R Z4925 u76 76)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R (R Z5205 u84 84) u124 124),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1749,(R Z6805 u64 64),Z1749,Z1749⟩,(R (R Z2678 u84 84) u124 124),Z3765⟩,⟨⟨(R Z772 u77 77),(R Z5417 u84 84),(R Z772 u77 77),(R Z772 u77 77)⟩,Z2020,(R Z2866 u64 64),(R Z4087 u76 76)⟩,⟨⟨(R Z1142 u94 94),Z5759,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u107 Z2226 107),(R (R Z3210 u94 94) u110 110),Z4492⟩,⟨⟨(R u28 Z1419 28),(R Z6236 u16 16),(R u28 Z1419 28),(R u28 Z1419 28)⟩,(R Z2485 u110 110),Z3498,(R (R Z4951 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4959 u22 22) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u28 Z1430 28),(R Z6276 u16 16),(R u28 Z1430 28),(R u28 Z1430 28)⟩,(R u49 Z2495 49),Z3521⟩,⟨⟨(R u8 Z309 8),(R Z5215 u22 22),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1772,(R Z6850 u94 94),Z1772,Z1772⟩,(R u49 Z2688 49),Z3795⟩,⟨⟨(R u78 Z807 78),(R Z5448 u22 22),(R u78 Z807 78),(R u78 Z807 78)⟩,Z2046,Z2874,(R Z4100 u76 76)⟩,⟨⟨(R u87 Z1176 87),Z5818,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u107 Z2232 107),Z3246,(R Z4503 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5001 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1578,Z6372,Z1578,Z1578⟩,(R u113 Z2521 113),Z3602⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z5315 u22 22) u84 84),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1840,(R Z7277 u64 64),Z1840,Z1840⟩,Z2762,Z3833⟩,⟨⟨(R u90 Z926 90),(R Z5493 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,(R u8 Z2064 8),Z2947,Z4232⟩,⟨⟨(R u87 Z1192 87),Z5960,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u43 Z2251 43),(R Z3311 u124 124),(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5033 u76 76) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1611 93),Z6468,(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u113 Z2553 113),Z3675⟩,⟨⟨(R u43 Z522 43),(R Z5362 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u45 Z1898 45),(R Z7511 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2787,Z3873⟩,⟨⟨(R u28 Z998 28),Z5671,(R u28 Z998 28),(R u28 Z998 28)⟩,(R Z2097 u72 72),(R u43 Z3018 43),(R (R Z4304 u84 84) u124 124)⟩,⟨⟨(R (R Z1275 u26 26) u29 29),Z6048,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,(R u45 Z2330 45),Z3339,(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5050 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1673 u92 92) u94 94),Z6692,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,Z2628,Z3722⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R Z5396 u84 84),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,Z1976,Z2834,(R (R Z4063 u22 22) u76 76)⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),Z5697,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,(R Z2202 u110 110),(R u109 (R u93 Z3151 93) 109),(R (R Z4357 u22 22) u124 124)⟩,⟨⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z6140,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,(R Z2457 u16 16),Z3460,(R Z4935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4963 u22 22) u76 76) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 (R Z1434 u26 26) 28),(R (R Z6292 u16 16) u64 64),(R u28 (R Z1434 u26 26) 28),(R u28 (R Z1434 u26 26) 28)⟩,(R u113 Z2506 113),Z3547⟩,⟨⟨(R u87 Z345 87),(R Z5220 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1780,Z6869,Z1780,Z1780⟩,(R u113 Z2713 113),Z3814⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5452 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2050,Z2881,(R (R Z4112 u76 76) u124 124)⟩,⟨⟨(R u87 Z1180 87),(R Z5844 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u107 Z2237 107),Z3262,Z4510⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5016 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1599 93),Z6392,(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R u49 Z2525 49),Z3633⟩,⟨⟨(R Z455 u77 77),(R (R Z5323 u22 22) u84 84),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1859,(R (R Z7352 u16 16) u64 64),Z1859,Z1859⟩,Z2771,Z3843⟩,⟨⟨(R Z957 u23 23),(R Z5498 u22 22),(R Z957 u23 23),(R Z957 u23 23)⟩,(R u8 Z2068 8),(R Z2968 u26 26),Z4248⟩,⟨⟨(R u87 Z1198 87),(R Z5996 u94 94),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u107 Z2273 107),(R Z3315 u124 124),Z4644⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z5037 u76 76),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u87 Z1615 87),Z6488,(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2557 113),Z3682⟩,⟨⟨(R u107 Z551 107),(R Z5377 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u109 Z1924 109),(R (R Z7786 u64 64) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2804,Z3878⟩,⟨⟨Z1002,Z5679,Z1002,Z1002⟩,(R u45 (R u43 Z2103 43) 45),(R u107 Z3045 107),(R Z4322 u22 22)⟩,⟨⟨(R u90 Z1283 90),Z6070,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u45 Z2335 45),Z3392,(R Z4712 u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5054 u76 76) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6742,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2648,Z3758⟩,⟨⟨Z724,(R Z5407 u84 84),Z724,Z724⟩,Z1988,Z2844,(R Z4075 u76 76)⟩,⟨⟨Z1127,(R Z5702 u124 124),Z1127,Z1127⟩,(R u43 Z2212 43),(R Z3180 u64 64),(R Z4362 u22 22)⟩,⟨⟨(R u28 Z1365 28),Z6160,(R u28 Z1365 28),(R u28 Z1365 28)⟩,Z2478,Z3467,(R (R Z4942 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4993 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),(R Z6316 u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,(R u113 Z2510 113),Z3557⟩,⟨⟨(R u8 Z356 8),Z5253,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u43 Z1789 43),(R Z6873 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2734,Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5480 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u8 Z2056 8),Z2886,(R Z4120 u76 76)⟩,⟨⟨(R u87 Z1184 87),Z5859,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u43 Z2243 43),Z3294,Z4564⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5020 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1603 87),Z6428,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2529 49),Z3649⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5354 u84 84),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1879,(R (R Z7382 u16 16) u64 64),Z1879,Z1879⟩,Z2776,Z3854⟩,⟨⟨(R u87 Z979 87),(R (R Z5503 u22 22) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,Z2080,(R u90 Z2990 90),(R Z4265 u84 84)⟩,⟨⟨(R u8 Z1220 8),Z6012,(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u45 Z2306 45),Z3320,Z4660⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5042 u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u28 Z1626 28),Z6616,(R u28 Z1626 28),(R u28 Z1626 28)⟩,(R u49 Z2578 49),Z3707⟩,⟨⟨(R Z559 u76 76),(R Z5381 u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1955,(R Z7839 u64 64),Z1955,Z1955⟩,Z2819,Z3883⟩,⟨⟨(R u28 Z1009 28),Z5686,(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u109 (R u107 Z2140 107) 109),Z3105,(R Z4342 u22 22)⟩,⟨⟨(R u90 Z1341 90),Z6092,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u45 (R u43 Z2394 43) 45),Z3413,Z4732⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z5202 u84 84),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1731,Z6787,Z1731,Z1731⟩,(R Z2675 u124 124),Z3762⟩,⟨⟨(R Z747 u16 16),(R Z5413 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1995 u110 110),Z2859,(R Z4083 u76 76)⟩,⟨⟨Z1134,(R Z5706 u124 124),Z1134,Z1134⟩,(R u43 Z2223 43),(R (R Z3207 u94 94) u110 110),Z4476⟩,⟨⟨(R Z1409 u92 92),Z6212,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R Z2482 u110 110),Z3493,(R (R Z4948 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4997 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),Z6340,(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,(R u113 Z2515 113),Z3582⟩,⟨⟨(R u8 Z372 8),Z5302,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1807,(R Z7066 u16 16),Z1807,Z1807⟩,Z2751,Z3828⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z5485 u22 22) u124 124),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,Z2060,(R u49 Z2908 49),Z4207⟩,⟨⟨(R u87 Z1188 87),(R Z5869 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u43 Z2247 43),Z3304,Z4584⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5027 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1607 87),Z6444,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2549 113),Z3656⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5358 u84 84),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1887,(R (R Z7397 u16 16) u64 64),Z1887,Z1887⟩,Z2782,Z3861⟩,⟨⟨(R u28 Z991 28),Z5663,(R u28 Z991 28),(R u28 Z991 28)⟩,Z2087,Z2999,(R Z4288 u84 84)⟩,⟨⟨(R u87 Z1231 87),Z6032,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u45 Z2312 45),Z3324,Z4676⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z5046 u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1660,Z6664,Z1660,Z1660⟩,(R u49 Z2588 49),Z3713⟩,⟨⟨(R u45 Z631 45),(R Z5389 u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1966,(R u87 Z2823 87),(R Z4056 u76 76)⟩,⟨⟨(R (R Z1067 u22 22) u29 29),Z5693,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,Z2176,(R u109 Z3134 109),(R Z4350 u22 22)⟩,⟨⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z6112,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,(R u109 (R u107 Z2420 107) 109),Z3432,(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z5206 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1754,Z6812,Z1754,Z1754⟩,(R (R Z2679 u84 84) u124 124),Z3769⟩,⟨⟨(R Z773 u77 77),(R Z5444 u22 22),(R Z773 u77 77),(R Z773 u77 77)⟩,Z2021,Z2867,(R Z4092 u76 76)⟩,⟨⟨(R Z1143 u94 94),Z5760,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u107 Z2227 107),Z3211,Z4496⟩,⟨⟨(R u28 Z1420 28),(R Z6244 u16 16),(R u28 Z1420 28),(R u28 Z1420 28)⟩,(R u49 Z2490 49),Z3500,(R (R Z4954 u22 22) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17365 ok17365)
