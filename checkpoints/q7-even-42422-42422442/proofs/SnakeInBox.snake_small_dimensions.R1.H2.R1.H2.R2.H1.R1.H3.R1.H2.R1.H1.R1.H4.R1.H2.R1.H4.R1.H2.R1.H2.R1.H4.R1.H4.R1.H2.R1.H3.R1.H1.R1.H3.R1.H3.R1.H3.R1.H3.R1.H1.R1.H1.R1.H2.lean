import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s24808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 1315106070263537698) (lf 1071984262045827155) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 100949364644900102929465358) (lf 1153055660595642472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175194347)) (node (node (lf 110510650499207) (lf 131952334995508) (lf 110510650499207) (lf 110510650499207)) (node (lf 167130062790672) (lf 76969975087116) (lf 167130062790672) (lf 167130062790672)) (lf 1728711) (lf 17114783975)) (node (node (lf 26939175854093) (lf 131951999451166) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953526455) (lf 130852622024752) (lf 12953526455) (lf 12953526455)) (lf 778319) (lf 3293455)) (node (node (lf 88520954929289) (lf 94568603615262) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670172895966150788) (lf 1044942872669356080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449927719) (lf 3457353))) (node (node (node (lf 1204363) (lf 13087473688) (lf 1204363) (lf 1204363)) (node (lf 12282290311) (lf 666607517010395144) (lf 12282290311) (lf 12282290311)) (lf 44535523123217) (lf 62129856913489)) (node (node (lf 1006739467) (lf 102264245534736) (lf 1006739467) (lf 1006739467)) (node (lf 837769598262853778) (lf 87970460336142) (lf 837769598262853778) (lf 837769598262853778)) (lf 794713) (lf 8523833403)) (node (node (lf 79724123619464) (lf 13422362676) (lf 79724123619464) (lf 79724123619464)) (node (lf 483381) (lf 1098986071956291652) (lf 483381) (lf 483381)) (lf 1013431976714764448) (lf 3490079)) (node (node (lf 2080595979) (lf 1080976072298594380) (lf 2080595979) (lf 2080595979)) (node (lf 57729259970569) (lf 1044932977064804402) (lf 57729259970569) (lf 57729259970569)) (lf 7584161893) (lf 3424599))) (node (node (node (lf 10000375941) (lf 12483584058) (lf 10000375941) (lf 10000375941)) (node (lf 127555698196616) (lf 1044909887320358920) (lf 127555698196616) (lf 127555698196616)) (lf 679955) (lf 132507124990184)) (node (node (lf 1207006482650996740) (lf 100065759117336) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 7852171301) (lf 738671706910261268) (lf 7852171301) (lf 7852171301)) (lf 1007699) (lf 141304358985967)) (node (node (lf 46732801155093) (lf 105565599039546) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356228145) (lf 801730898994544676) (lf 35738356228145) (lf 35738356228145)) (lf 1925351) (lf 3326251)) (node (node (lf 88521357615247) (lf 954876376337989684) (lf 88521357615247) (lf 88521357615247)) (node (lf 1663051) (lf 1153055657374416952) (lf 1663051) (lf 1663051)) (lf 16846266603) (lf 3178857))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 140746615668744) (lf 130303739076749) (lf 130303739076749)) (lf 9003002017000365523092) (lf 958549)) (node (node (lf 87420906365067) (lf 1008889885857579032) (lf 87420906365067) (lf 87420906365067)) (node (lf 1107986675685277846) (lf 1153052356423565332) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1728667) (lf 3162371)) (node (node (lf 10268893319) (lf 113263120072776) (lf 10268893319) (lf 10268893319)) (node (lf 1663171) (lf 140748629082150) (lf 1663171) (lf 1663171)) (lf 7852564517) (lf 3277117)) (node (node (lf 123708011454609) (lf 116007604191240) (lf 123708011454609) (lf 123708011454609)) (node (lf 100344827939107644646129676) (lf 1153049061109858372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507057823949) (lf 3506545)))) (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (node (lf 15369347237) (lf 720652915320127496) (lf 15369347237) (lf 15369347237)) (lf 131405532684431) (lf 140203907735759)) (node (node (lf 84122371432581) (lf 1080971125838446656) (lf 84122371432581) (lf 84122371432581)) (node (lf 1369155863667154960) (lf 828739302619283468) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 2023647) (lf 7986815033)) (node (node (lf 44533509398543) (lf 12483657786) (lf 44533509398543) (lf 44533509398543)) (node (lf 105565532897432) (lf 1098976176351641650) (lf 105565532897432) (lf 105565532897432)) (lf 1827023) (lf 3277077)) (node (node (lf 101715094446217) (lf 1080958479173025822) (lf 101715094446217) (lf 101715094446217)) (node (lf 13893181639) (lf 130849266335792) (lf 13893181639) (lf 13893181639)) (lf 16577798375) (lf 3359055))) (node (node (node (lf 1597587) (lf 900827138058944536) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 1044923083607834632) (lf 11208532105) (lf 11208532105)) (lf 53331750395977) (lf 62129722695729)) (node (node (lf 10403029131) (lf 139647641436176) (lf 10403029131) (lf 10403029131)) (node (lf 3825639475) (lf 828740402130911246) (lf 3825639475) (lf 3825639475)) (lf 729113) (lf 16846315707)) (node (node (lf 1204243) (lf 15033172020) (lf 1204243) (lf 1204243)) (node (lf 35738356244511) (lf 130852622024784) (lf 35738356244511) (lf 35738356244511)) (lf 843877) (lf 3227941)) (node (node (lf 12550660251) (lf 954863182198259764) (lf 12550660251) (lf 12550660251)) (node (lf 99135754527527676485877768) (lf 1098979471933292600) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16175145191) (lf 3318163))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (node (lf 1342130965958639626) (lf 828737102388068360) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1728659) (lf 7852679219)) (node (node (lf 95117487743109) (lf 112160387203096) (lf 95117487743109) (lf 95117487743109)) (node (lf 34638441930803) (lf 828743699055116308) (lf 34638441930803) (lf 34638441930803)) (lf 1007643) (lf 1153061709118554334)) (node (node (lf 83572884127876) (lf 116560715481146) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953518240) (lf 9002839860469435924516) (lf 12953518240) (lf 12953518240)) (lf 1990891) (lf 3309873)) (node (node (lf 999887088878043278) (lf 7084387493895012302902) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 15772262603) (lf 1098986069003108414) (lf 15772262603) (lf 15772262603)) (lf 16040943819) (lf 3178861))) (node (node (node (lf 11208417415) (lf 107214598930486) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 1071931485487497224) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 729111) (lf 134706416615636)) (node (node (lf 9731956871) (lf 8855301930079440338968) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 90170691403812) (lf 1515577) (lf 1515577)) (lf 9224371956932425629850) (lf 3252619)) (node (node (lf 10671546503) (lf 113263388508236) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115941660810297348) (lf 101159230963760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638241477) (lf 3522881)) (node (node (lf 1008911880453079184) (lf 1098994317488193556) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 130306960629957) (lf 1062977062656868432) (lf 130306960629957) (lf 130306960629957)) (lf 1080994218402152652) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 1597475) (lf 1138821) (lf 1138821)) (node (lf 1324087979878400006) (lf 630578719991365640) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 1071978770998018190) (lf 17114718439)) (node (node (lf 110511187370117) (lf 927853686511222860) (lf 110511187370117) (lf 110511187370117)) (node (lf 92484965266054652776169490) (lf 1062926485121646604) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 2023575) (lf 1693418338862694456)) (node (node (lf 44533509398537) (lf 13825835086) (lf 44533509398537) (lf 44533509398537)) (node (lf 3959840811) (lf 107762877497406) (lf 3959840811) (lf 3959840811)) (lf 12986944728738600517712) (lf 3424537)) (node (node (lf 6789122479188201341064) (lf 9371765731446508404766) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13893165191) (lf 1071984262045827120) (lf 13893165191) (lf 13893165191)) (lf 16040911047) (lf 3539279))) (node (node (node (lf 2483134469) (lf 1409187) (lf 2483134469) (lf 2483134469)) (node (lf 12416491657) (lf 738665111048454152) (lf 12416491657) (lf 12416491657)) (lf 53331750395921) (lf 13577312605488510795824)) (node (node (lf 11476787339) (lf 837748699420852240) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 1062927584633421838) (lf 64324987412501) (lf 64324987412501)) (lf 15101272265) (lf 2089087)) (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 140753058922600) (lf 69823350956063) (lf 69823350956063)) (lf 843843) (lf 3162407)) (node (node (lf 1302559) (lf 1080966172666970164) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 1098979471933440056) (lf 128107668906181) (lf 128107668906181)) (lf 15638241481) (lf 3473761))) (node (node (node (lf 2617319431) (lf 13691543628) (lf 2617319431) (lf 2617319431)) (node (lf 102815948431499) (lf 8707691939896383438856) (lf 102815948431499) (lf 102815948431499)) (lf 102762974726248130400632852) (lf 16846332147)) (node (node (lf 774698310208405636) (lf 131951596797976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855638) (lf 9002812830075578630164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1810635) (lf 141304358904001)) (node (node (lf 116558232961156) (lf 109964048269376) (lf 116558232961156) (lf 116558232961156)) (node (lf 140750441873568) (lf 140748494864420) (lf 140750441873568) (lf 140750441873568)) (lf 1597603) (lf 3359031)) (node (node (lf 106113677910169) (lf 9371900852629469298742) (lf 106113677910169) (lf 106113677910169)) (node (lf 8634004080183119200394) (lf 134148203872318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1941613) (lf 3211631))) (node (node (node (lf 13745036271623) (lf 100066497314868) (lf 13745036271623) (lf 13745036271623)) (node (lf 16040419471) (lf 720654015100207116) (lf 16040419471) (lf 16040419471)) (lf 581655) (lf 134706416615636)) (node (node (lf 10671480971) (lf 100066161770526) (lf 10671480971) (lf 10671480971)) (node (lf 35737953558553) (lf 91270203179046) (lf 35737953558553) (lf 35737953558553)) (lf 794717) (lf 3547567)) (node (node (lf 31337759301641) (lf 116562057658446) (lf 31337759301641) (lf 31337759301641)) (node (lf 125908377215173) (lf 1071957873766367280) (lf 125908377215173) (lf 125908377215173)) (lf 15906676901) (lf 3227973)) (node (node (lf 352291) (lf 17181179987) (lf 352291) (lf 352291)) (node (lf 1062970472097464516) (lf 1071986461069115472) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1080994217999302828) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 900827137522073616) (lf 1138823) (lf 1138823)) (node (lf 1368199) (lf 6789041405042750504968) (lf 1368199) (lf 1368199)) (lf 62127843434573) (lf 1974385)) (node (node (lf 13490069641) (lf 7084234350616960499728) (lf 13490069641) (lf 13490069641)) (node (lf 102816619585683) (lf 1098955282677628940) (lf 102816619585683) (lf 102816619585683)) (lf 5973385289) (lf 2056315)) (node (node (lf 88520417992845) (lf 17047060606) (lf 88520417992845) (lf 88520417992845)) (node (lf 137451504222362) (lf 130852622024766) (lf 137451504222362) (lf 137451504222362)) (lf 1585320401457315920) (lf 3359007)) (node (node (lf 7969822190145161576584) (lf 100067101294644) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 40136939708425) (lf 140753326932016) (lf 40136939708425) (lf 40136939708425)) (lf 9076870068535266164902) (lf 3490133))) (node (node (node (lf 9463472261) (lf 548916) (lf 9463472261) (lf 9463472261)) (node (lf 101166211170440) (lf 765686708812726280) (lf 101166211170440) (lf 101166211170440)) (lf 62127843385361) (lf 141303419363565)) (node (node (lf 1155085) (lf 7527172381168909221904) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 87970862989332) (lf 31339638464533) (lf 31339638464533)) (lf 761931) (lf 14093884496544365527102)) (node (node (lf 12013756563) (lf 116560447045686) (lf 12013756563) (lf 12013756563)) (node (lf 69823216672799) (lf 140753461575790) (lf 69823216672799) (lf 69823216672799)) (lf 1925349) (lf 3326247)) (node (node (lf 10551960982613777399822) (lf 954873077803057204) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1044945627757707400) (lf 1153049060304551992) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7449976939) (lf 3162467))) (node (node (node (lf 2617434119) (lf 14227767331) (lf 2617434119) (lf 2617434119)) (node (lf 8633913990596238000266) (lf 882780298319216648) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 9003002018649834406084) (lf 9224480056519836713138)) (node (node (lf 1171471) (lf 819738698689445912) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 140747421122580) (lf 101717107957911) (lf 101717107957911)) (lf 2056415) (lf 141304291786944)) (node (node (lf 3691192343) (lf 123158187999296) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 828753596270444582) (lf 581699) (lf 581699)) (lf 7852597349) (lf 3178809)) (node (node (lf 123708011454623) (lf 639585919447449608) (lf 123708011454623) (lf 123708011454623)) (node (lf 59928551661581) (lf 140753863868478) (lf 59928551661581) (lf 59928551661581)) (lf 13429734148749317144652) (lf 3408241))) (node (node (node (lf 9740205143287027277830) (lf 112161125400628) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130853293572238) (lf 87970326118412) (lf 130853293572238) (lf 130853293572238)) (lf 1827033) (lf 974903)) (node (node (lf 13892837519) (lf 112160789856286) (lf 13892837519) (lf 13892837519)) (node (lf 4362543157) (lf 107762877497392) (lf 4362543157) (lf 4362543157)) (lf 15101305045) (lf 3195149)) (node (node (lf 84628054252196339615170568) (lf 131955623329876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8412670172896167502018) (lf 5369217072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892455) (lf 3293511)) (node (node (lf 1400995) (lf 1098994319904112696) (lf 1400995) (lf 1400995)) (node (lf 1062970472097415308) (lf 140753863868496) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 69826572574799) (lf 3375485))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 1315106069256880132) (lf 1099005866588143720) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929432590) (lf 1153055660864077932) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203907735783)) (node (node (lf 10268778631) (lf 131954482479156) (lf 10268778631) (lf 10268778631)) (node (lf 167133284139057) (lf 76971183046668) (lf 167133284139057) (lf 167133284139057)) (lf 2023635) (lf 17114783927)) (node (node (lf 44531361898509) (lf 139648580960286) (lf 44531361898509) (lf 44531361898509)) (node (lf 106115288719513) (lf 134151156957232) (lf 106115288719513) (lf 106115288719513)) (lf 1040479) (lf 3375377)) (node (node (lf 101715631349911) (lf 819749700785061918) (lf 101715631349911) (lf 101715631349911)) (node (lf 1630279) (lf 1098986069003108400) (lf 1630279) (lf 1630279)) (lf 7986798631) (lf 3375437))) (node (node (node (lf 1335435) (lf 107213927677976) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 87970057420808) (lf 15503646887) (lf 15503646887)) (lf 62128917192783) (lf 62129856913457)) (node (node (lf 2885787659) (lf 105562780467216) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322978) (lf 1098966279539032078) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 6510288921) (lf 17114816755)) (node (node (lf 87970662170764) (lf 13690830900) (lf 87970662170764) (lf 87970662170764)) (node (lf 532533) (lf 140750643003460) (lf 532533) (lf 532533)) (lf 9445746397716005191840) (lf 3522847)) (node (node (lf 3959676955) (lf 1008922876307046484) (lf 3959676955) (lf 3959676955)) (node (lf 57729796874249) (lf 1153049059901898802) (lf 57729796874249) (lf 57729796874249)) (lf 7584161865) (lf 3490135))) (node (node (node (lf 11074117765) (lf 13087752250) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 140746615554056) (lf 1400875) (lf 1400875)) (lf 1745107) (lf 140753663541484)) (node (node (lf 95117487743115) (lf 102264782405656) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852171285) (lf 738671708118220820) (lf 7852171285) (lf 7852171285)) (lf 679963) (lf 141304358953199)) (node (node (lf 10182981059645083369476) (lf 109963645616186) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543153) (lf 9002812838871671652388) (lf 4362543153) (lf 4362543153)) (lf 1990887) (lf 3178801)) (node (node (lf 88521357582479) (lf 1008922871206674484) (lf 88521357582479) (lf 88521357582479)) (node (lf 5302231115) (lf 107757508788286) (lf 5302231115) (lf 5302231115)) (lf 15906726091) (lf 3211625))) (node (node (node (lf 10134610055) (lf 16107724912) (lf 10134610055) (lf 10134610055)) (node (lf 95119165653132) (lf 882780299124572168) (lf 95119165653132) (lf 95119165653132)) (lf 778329) (lf 958517)) (node (node (lf 9731956875) (lf 7084369463003828371480) (lf 9731956875) (lf 9731956875)) (node (lf 9076626847213796245654) (lf 1153055654958497812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056395) (lf 3187075)) (node (node (lf 12282175639) (lf 116561655005256) (lf 12282175639) (lf 12282175639)) (node (lf 1613893) (lf 1098971775352045610) (lf 1613893) (lf 1613893)) (lf 6778560549) (lf 3350935)) (node (node (lf 864779649745617040) (lf 74773166686216) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 130305886871749) (lf 9003074065242245660740) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823917) (lf 3506547)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 630578717843881992) (lf 125905692565637) (lf 125905692565637)) (lf 1071978770998051014) (lf 17114734831)) (node (node (lf 9731907717) (lf 918844288233209928) (lf 9731907717) (lf 9731907717)) (node (lf 1466419) (lf 9002839847275296391180) (lf 1466419) (lf 1466419)) (lf 1826967) (lf 7852597305)) (node (node (lf 26939175837705) (lf 12886310976) (lf 26939175837705) (lf 26939175837705)) (node (lf 1531963) (lf 101165807681592) (lf 1531963) (lf 1531963)) (lf 2089183) (lf 3293461)) (node (node (lf 101715631349897) (lf 954849988058710046) (lf 101715631349897) (lf 101715631349897)) (node (lf 15503794375) (lf 134148203872304) (lf 15503794375) (lf 15503794375)) (lf 15638257863) (lf 3440975))) (node (node (node (lf 7158066364012550996100) (lf 918841536568459288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 1098966279136378888) (lf 15637733541) (lf 15637733541)) (lf 62127843418185) (lf 62129722499121)) (node (node (lf 11476770955) (lf 7084261372214724771856) (lf 11476770955) (lf 11476770955)) (node (lf 3557187621) (lf 9002839848374808018958) (lf 3557187621) (lf 3557187621)) (lf 15101272277) (lf 16846250171)) (node (node (lf 1812111379) (lf 16107044916) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 134151156957264) (lf 69823350956091) (lf 69823350956091)) (lf 876645) (lf 3260709)) (node (node (lf 12550627475) (lf 1008906378532012084) (lf 12550627475) (lf 12550627475)) (node (lf 99135754527527676485861384) (lf 1044936275599687736) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638257865) (lf 3375457))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (node (lf 12550774955) (lf 7231952413996934955016) (lf 12550774955) (lf 12550774955)) (lf 1744981) (lf 7986896947)) (node (node (lf 112709673787525) (lf 113259898847256) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772796967) (lf 6789203541226405904404) (lf 31339772796967) (lf 31339772796967)) (lf 104576584825608356753915930) (lf 1153061708850118878)) (node (node (lf 954846693886673028) (lf 123157785346106) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17181450424) (lf 1098968476817014820) (lf 17181450424) (lf 17181450424)) (lf 1925315) (lf 3162419)) (node (node (lf 999887088878010510) (lf 9371783759039157452854) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13758980235) (lf 140750642249790) (lf 13758980235) (lf 13758980235)) (lf 16040943787) (lf 3244397))) (node (node (node (lf 13356032135) (lf 109964250415176) (lf 13356032135) (lf 13356032135)) (node (lf 129753983254668) (lf 1098953083654373384) (lf 129753983254668) (lf 129753983254668)) (lf 680007) (lf 16443654372)) (node (node (lf 10671497359) (lf 8265096191712208519192) (lf 10671497359) (lf 10671497359)) (node (lf 35737953558581) (lf 90170691551268) (lf 35737953558581) (lf 35737953558581)) (lf 1810525) (lf 3318163)) (node (node (lf 12282224791) (lf 116561923440716) (lf 12282224791) (lf 12282224791)) (node (lf 97926681115943859833552900) (lf 101160438923312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638241445) (lf 3547567)) (node (node (lf 1008911880453030032) (lf 10738098224) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 121509793800333) (lf 1071984262045827152) (lf 121509793800333) (lf 121509793800333)) (lf 1080994218402152620) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 1204357) (lf 1204357)) (node (lf 1324114369164140578) (lf 9002641686692668473352) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 8781650092016033906830) (lf 16040911055)) (node (node (lf 13490004101) (lf 954875284275494988) (lf 13490004101) (lf 13490004101)) (node (lf 92487031319406406334308386) (lf 1071933684510605324) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 9076798002143725928598) (lf 13872483031964266987576)) (node (node (lf 10035389073414974177288) (lf 14228488276) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816283967642) (lf 10738073662) (lf 102816283967642) (lf 102816283967642)) (lf 12986944728738600517712) (lf 3473689)) (node (node (lf 7969714099905612644488) (lf 7084387480700872769566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8486430125394151096454) (lf 1099005860212703280) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911015) (lf 3375445))) (node (node (node (lf 2483200005) (lf 1597612) (lf 2483200005) (lf 2483200005)) (node (lf 15637880997) (lf 6789149491433807593480) (lf 15637880997) (lf 15637880997)) (lf 62127843418129) (lf 13577312605488242360368)) (node (node (lf 13624270987) (lf 864770297587728400) (lf 13624270987) (lf 13624270987)) (node (lf 3825639461) (lf 1098956382189256718) (lf 3825639461) (lf 3825639461)) (lf 15101272217) (lf 69826975227967)) (node (node (lf 10403094675) (lf 109963377180726) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148511) (lf 1071986464424575084) (lf 34638576148511) (lf 34638576148511)) (lf 942187) (lf 3211559)) (node (node (lf 34636696870935) (lf 954868679756480564) (lf 34636696870935) (lf 34636696870935)) (node (lf 128106595131529) (lf 140749837041720) (lf 128106595131529) (lf 128106595131529)) (lf 16175145161) (lf 3490145))) (node (node (node (lf 4764803079) (lf 13691805772) (lf 4764803079) (lf 4764803079)) (node (lf 129205167038635) (lf 8781478916191355863048) (lf 129205167038635) (lf 129205167038635)) (lf 102762974708232082422267924) (lf 16443662515)) (node (node (lf 918813498284261508) (lf 139648178307096) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104703966975552176150) (lf 828743700665794580) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 2056413) (lf 141304358772929)) (node (node (lf 116558434312324) (lf 112163071557696) (lf 116558434312324) (lf 116558434312324)) (node (lf 140750441873568) (lf 9003074047650059616292) (lf 140750441873568) (lf 140750441873568)) (lf 8929278100447367282850) (lf 3424567)) (node (node (lf 123705863954585) (lf 9371810782835944980538) (lf 123705863954585) (lf 123705863954585)) (node (lf 1679437) (lf 17180524606) (lf 1679437) (lf 1679437)) (lf 7315742797) (lf 3285391))) (node (node (node (lf 13745036271621) (lf 107214597963828) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040386703) (lf 639588116121894924) (lf 16040386703) (lf 16040386703)) (lf 974871) (lf 16443539668)) (node (node (lf 13892706443) (lf 102265185058846) (lf 13892706443) (lf 13892706443)) (node (lf 4362543159) (lf 140748629737510) (lf 4362543159) (lf 4362543159)) (lf 6241820749) (lf 3383707)) (node (node (lf 10330428896601853558792) (lf 123159127523406) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 117111478853765) (lf 1098979471933243440) (lf 117111478853765) (lf 117111478853765)) (lf 16443547845) (lf 3260741)) (node (node (lf 417827) (lf 134154579509296) (lf 417827) (lf 417827)) (node (lf 990904631520952460) (lf 1099008059235991632) (lf 990904631520952460) (lf 990904631520952460)) (lf 1957999) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 918841536031588368) (lf 1204359) (lf 1204359)) (node (lf 1892519) (lf 639585918038163464) (lf 1892519) (lf 1892519)) (lf 44535523155985) (lf 62129856946281)) (node (node (lf 13490135177) (lf 11543904272) (lf 13490135177) (lf 13490135177)) (node (lf 133603213631667) (lf 140746884251660) (lf 133603213631667) (lf 133603213631667)) (lf 729173) (lf 1040507)) (node (node (lf 88520417992841) (lf 12214255668) (lf 88520417992841) (lf 88520417992841)) (node (lf 1126002723126591642) (lf 134151156957246) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 141302345474209) (lf 3408159)) (node (node (lf 7969822190145161560200) (lf 112161729380404) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 57729259986953) (lf 140753461166128) (lf 57729259986953) (lf 57729259986953)) (lf 1908841) (lf 3539285))) (node (node (node (lf 10000343173) (lf 1597492) (lf 10000343173) (lf 10000343173)) (node (lf 127555698213028) (lf 828737101985349640) (lf 127555698213028) (lf 127555698213028)) (lf 62128917192721) (lf 141303419363561)) (node (node (lf 1206973497100812292) (lf 86871619387416) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 64325255864357) (lf 1098966279941685268) (lf 64325255864357) (lf 64325255864357)) (lf 1007709) (lf 14093884494345342271550)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 140753864228980) (lf 1581121) (lf 1581121)) (lf 1990885) (lf 3162411)) (node (node (lf 10551960982613777367054) (lf 927853678659469364) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262138234951729288) (lf 8781713129760258621496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315742763) (lf 3228003))) (node (node (node (lf 9597689991) (lf 14228414548) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 74772159905800) (lf 95119232770189) (lf 95119232770189)) (lf 8117540287063797563540) (lf 2007157)) (node (node (lf 17043571204103) (lf 864774695634239512) (lf 17043571204103) (lf 17043571204103)) (node (lf 135802102669491) (lf 9003056024455457079316) (lf 135802102669491) (lf 135802102669491)) (lf 1826971) (lf 141304291655872)) (node (node (lf 3691241495) (lf 131954281152576) (lf 3691241495) (lf 3691241495)) (node (lf 614467) (lf 882796790993633318) (lf 614467) (lf 614467)) (lf 7047258181) (lf 3211577)) (node (node (lf 106113677861009) (lf 950360685572194312) (lf 106113677861009) (lf 106113677861009)) (node (lf 100344827939109294114947140) (lf 1044942872669454404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057873101) (lf 3441009))) (node (node (node (lf 9740205143287027277828) (lf 112163272884276) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15973302414) (lf 1098966279404814348) (lf 15973302414) (lf 15973302414)) (lf 1777863) (lf 8523800631)) (node (node (lf 7600770206283894702214) (lf 113260301500446) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639449) (lf 10738073648) (lf 3825639449) (lf 3825639449)) (lf 15101305037) (lf 3244301)) (node (node (lf 10330573028832560988168) (lf 139652204838996) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7822338331541218279556) (lf 134148203724848) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449944167) (lf 3375433)) (node (node (lf 1466531) (lf 129756532932688) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 8781713156148537688168) (lf 1695823) (lf 1695823)) (lf 13503584177088541573222) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 10773348927598900822020) (lf 1099008065611399276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 113813078204559) (lf 1153055660998295662) (lf 113813078204559) (lf 113813078204559)) (lf 132507192058063)) (node (node (lf 110511187370119) (lf 900827140072210486) (lf 110511187370119) (lf 110511187370119)) (node (lf 167133284016144) (lf 140746883989516) (lf 167133284016144) (lf 167133284016144)) (lf 1728663) (lf 16577781943)) (node (node (lf 26939175854089) (lf 1409076) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639129) (lf 17181179952) (lf 12416639129) (lf 12416639129)) (lf 778271) (lf 3522833)) (node (node (lf 88520954912905) (lf 918828892587393054) (lf 88520954912905) (lf 88520954912905)) (node (lf 5302198343) (lf 127550328799280) (lf 5302198343) (lf 5302198343)) (lf 6912794663) (lf 3391821))) (node (node (node (lf 1597579) (lf 107212584681496) (lf 1597579) (lf 1597579)) (node (lf 127005875298439) (lf 828750301493657608) (lf 127005875298439) (lf 127005875298439)) (lf 53331750412305) (lf 62129856716849)) (node (node (lf 2885804043) (lf 116557896908816) (lf 2885804043) (lf 2885804043)) (node (lf 1089971177395601554) (lf 140748226936846) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 729161) (lf 17114816747)) (node (node (lf 87970662170760) (lf 13825065012) (lf 87970662170760) (lf 87970662170760)) (node (lf 173727132631092) (lf 127554087092304) (lf 173727132631092) (lf 173727132631092)) (lf 1153045214564941984) (lf 3178789)) (node (node (lf 10671579283) (lf 864791188308672564) (lf 10671579283) (lf 10671579283)) (node (lf 99135754527527676485877828) (lf 882806686598283320) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13282160193960349040712) (lf 3359067))) (node (node (node (lf 13221601413) (lf 12885426211) (lf 13221601413) (lf 13221601413)) (node (lf 1342104577679573002) (lf 6789203534629336137736) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 1728707) (lf 140753663541480)) (node (node (lf 112709673787531) (lf 105563317338136) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 9002749779680795328532) (lf 64324987297813) (lf 64324987297813)) (lf 1007691) (lf 9445881521099734106334)) (node (node (lf 117108257235091) (lf 112162668904506) (lf 117108257235091) (lf 117108257235091)) (node (lf 1441187619047669808) (lf 828752495550857252) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1892547) (lf 3211569)) (node (node (lf 8191075032088930599054) (lf 1080980466318344244) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7181279307) (lf 1044942872669356094) (lf 7181279307) (lf 7181279307)) (lf 15906726059) (lf 3309929))) (node (node (node (lf 11208351879) (lf 17047249022) (lf 11208351879) (lf 11208351879)) (node (lf 129753983303844) (lf 1044909887320621064) (lf 129753983303844) (lf 129753983303844)) (lf 729159) (lf 7852433461)) (node (node (lf 113809185431691) (lf 7527136356769936703512) (lf 113809185431691) (lf 113809185431691)) (node (lf 1107986675685179542) (lf 90170691289124) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1663131) (lf 3195139)) (node (node (lf 10671546515) (lf 123158724870216) (lf 10671546515) (lf 10671546515)) (node (lf 46734412161093) (lf 140748897517610) (lf 46734412161093) (lf 46734412161093)) (lf 15906709733) (lf 3375425)) (node (node (lf 1008894837821472912) (lf 122604673957896) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713566560397) (lf 1153051260133146692) (lf 112713566560397) (lf 112713566560397)) (lf 132507057627309) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 6789032397843495747592) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 999912930287337614) (lf 16175194319)) (node (node (lf 110510650499205) (lf 927851487487967304) (lf 110510650499205) (lf 110510650499205)) (node (lf 32439284441139) (lf 1153022669072302092) (lf 32439284441139) (lf 32439284441139)) (lf 2023623) (lf 1693418338862825560)) (node (node (lf 44531361882121) (lf 13423181896) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228341811) (lf 101165807829048) (lf 4228341811) (lf 4228341811)) (lf 1826975) (lf 3375385)) (node (node (lf 119307817394313) (lf 6863008537417445982238) (lf 119307817394313) (lf 119307817394313)) (node (lf 13490512007) (lf 17180524592) (lf 13490512007) (lf 13490512007)) (lf 15638257831) (lf 3457359))) (node (node (node (lf 1089541) (lf 954870333587488792) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 140748226887688) (lf 12416508041) (lf 12416508041)) (lf 44535388905489) (lf 62129454063665)) (node (node (lf 13624254603) (lf 94567664091152) (lf 13624254603) (lf 13624254603)) (node (lf 3557187605) (lf 882783597659455502) (lf 3557187605) (lf 3557187605)) (lf 14564368585) (lf 958573)) (node (node (lf 3422724115) (lf 17046683700) (lf 3422724115) (lf 3422724115)) (node (lf 35738356211743) (lf 17181179984) (lf 35738356211743) (lf 35738356211743)) (lf 876647) (lf 3309861)) (node (node (lf 12550627467) (lf 900822184887795764) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147973) (lf 1062950674377605176) (lf 128106595147973) (lf 128106595147973)) (lf 132506789388489) (lf 3408225))) (node (node (node (lf 1105927) (lf 13422362659) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 828737103596027912) (lf 11611234443) (lf 11611234443)) (lf 64327135043605) (lf 111830139851395719213236274)) (node (node (lf 112711552868493) (lf 116558433779736) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638441930791) (lf 801722101693562900) (lf 34638441930791) (lf 34638441930791)) (lf 1827037) (lf 1148555360443678942)) (node (node (lf 116558434312338) (lf 131953878499386) (lf 116558434312338) (lf 116558434312338)) (node (lf 140750441873568) (lf 1044925280483409956) (lf 140750441873568) (lf 140750441873568)) (lf 1990851) (lf 3195187)) (node (node (lf 999886538786652302) (lf 8855301946572114755638) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15772278987) (lf 127550328799294) (lf 15772278987) (lf 15772278987)) (lf 15772246187) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 112161730093132) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11476983951) (lf 140746615816200) (lf 11476983951) (lf 11476983951)) (lf 778263) (lf 16443654356)) (node (node (lf 113810124972175) (lf 11544018974) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339772813337) (lf 1098968479770247204) (lf 31339772813337) (lf 31339772813337)) (lf 6510321749) (lf 3350935)) (node (node (lf 12282159239) (lf 123158993305676) (lf 12282159239) (lf 12282159239)) (node (lf 117111747322053) (lf 1044936275599491120) (lf 117111747322053) (lf 117111747322053)) (lf 16443613413) (lf 3178821)) (node (node (lf 303139) (lf 14161281086) (lf 303139) (lf 303139)) (node (lf 130305886822541) (lf 1099005860212703312) (lf 130305886822541) (lf 130305886822541)) (lf 1080994218401956012) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (node (lf 1324114368157466630) (lf 720654014831771656) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 44535523156041) (lf 17114718415)) (node (node (lf 10268844169) (lf 1144046259834699888) (lf 10268844169) (lf 10268844169)) (node (lf 92487031301390908245950482) (lf 1098955282677481484) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1777753) (lf 1693418338057388088)) (node (node (lf 10035389090457605750796) (lf 15033794656) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 137451504287914) (lf 127554087092286) (lf 137451504287914) (lf 137451504287914)) (lf 1585320401457348696) (lf 3490073)) (node (node (lf 7969822190145161576596) (lf 9371783745845017919518) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1646665) (lf 140753058463792) (lf 1646665) (lf 1646665)) (lf 16577781927) (lf 3391829))) (node (node (node (lf 4630683653) (lf 426019) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 747672310303211528) (lf 15637717129) (lf 15637717129)) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 11476885643) (lf 954842291477315600) (lf 11476885643) (lf 11476885643)) (node (lf 3825639445) (lf 140747018469390) (lf 3825639445) (lf 3825639445)) (lf 14564270233) (lf 14093884496544902529118)) (node (node (lf 12013707411) (lf 112162400469046) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 1099008062188847212) (lf 69823216705591) (lf 69823216705591)) (lf 106994141370981130044981282) (lf 3227943)) (node (node (lf 10551960965571011592206) (lf 1080969471201902644) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1044953874296258756) (lf 8707908139066776682552) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1080992019110461640) (lf 3514795))) (node (node (node (lf 2617368583) (lf 13825761358) (lf 2617368583) (lf 2617368583)) (node (lf 12550758539) (lf 9002839845076273135624) (lf 12550758539) (lf 12550758539)) (lf 134704738771093) (lf 16577880243)) (node (node (lf 7527046280383705464964) (lf 954857689203769368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407757334) (lf 9002839851673342902292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1810587) (lf 141303419248833)) (node (node (lf 1237015) (lf 113262583201856) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1153051257985663012) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 3506487)) (node (node (lf 106113677910161) (lf 8855337980866691924032) (lf 106113677910161) (lf 106113677910161)) (node (lf 44535388872717) (lf 1062977062656868414) (lf 44535388872717) (lf 44535388872717)) (lf 7584194661) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 109962102112308) (lf 40133852274697) (lf 40133852274697)) (node (lf 11409866894) (lf 639588118269378572) (lf 11409866894) (lf 11409866894)) (lf 103367511432038938879508502) (lf 2023543)) (node (node (lf 10671480967) (lf 105563719991326) (lf 10671480967) (lf 10671480967)) (node (lf 3825655833) (lf 93469226434602) (lf 3825655833) (lf 3825655833)) (lf 761941) (lf 3211529)) (node (node (lf 10330573011789929414664) (lf 139651802185806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125908377247941) (lf 140749836845104) (lf 125908377247941) (lf 125908377247941)) (lf 16443547813) (lf 3293509)) (node (node (lf 1351843) (lf 101160640446520) (lf 1351843) (lf 1351843)) (node (lf 1062962225558880396) (lf 140753326932048) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 69826572574827) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 1080971122617221136) (lf 1335431) (lf 1335431)) (node (lf 12282290311) (lf 639585919246123016) (lf 12282290311) (lf 12282290311)) (lf 53331750412361) (lf 62129856946257)) (node (node (lf 7379382255801213173892) (lf 9664102416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 133602945163411) (lf 1153055654421626892) (lf 133602945163411) (lf 133602945163411)) (lf 5973385241) (lf 1007723)) (node (node (lf 88520417976457) (lf 12482723892) (lf 88520417976457) (lf 88520417976457)) (node (lf 1126002723126591642) (lf 17181179966) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 141302345441441) (lf 3440927)) (node (node (lf 1269787) (lf 116559775957044) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 140753863868464) (lf 57729796874309) (lf 57729796874309)) (lf 7584161895) (lf 3359063))) (node (node (node (lf 11074084997) (lf 12215148598) (lf 11074084997) (lf 11074084997)) (node (lf 127554490237064) (lf 882780298319101960) (lf 127554490237064) (lf 127554490237064)) (lf 696403) (lf 141303419347177)) (node (node (lf 9887797105876965343236) (lf 11543969816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864341) (lf 6567779561946705330196) (lf 64325255864341) (lf 64325255864341)) (lf 761883) (lf 115457101795695841518534718)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (node (lf 4362592313) (lf 6789203550022498926628) (lf 4362592313) (lf 4362592313)) (lf 1876163) (lf 3195179)) (node (node (lf 86441664369572064459407374) (lf 954875276826345524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1044953874296258696) (lf 9003074058645175894072) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7449960491) (lf 3309923))) (node (node (node (lf 10134560903) (lf 14227767363) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 1044909887320473608) (lf 130303739125925) (lf 130303739125925)) (lf 9003002018649834406036) (lf 958579)) (node (node (lf 43432789811215) (lf 918817891967991832) (lf 43432789811215) (lf 43432789811215)) (node (lf 828762948696850582) (lf 1153049057888632852) (lf 828762948696850582) (lf 828762948696850582)) (lf 1728715) (lf 1157564758318907584)) (node (node (lf 10268893331) (lf 139650862661696) (lf 10268893331) (lf 10268893331)) (node (lf 1614019) (lf 91264834322470) (lf 1614019) (lf 1614019)) (lf 7047258149) (lf 3178813)) (node (node (lf 123705863905425) (lf 1004403881100640264) (lf 123705863905425) (lf 123705863905425)) (node (lf 100344237589254090412032012) (lf 1098986069003206724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057873069) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 116553870114851) (lf 84122371432583) (lf 84122371432583)) (node (lf 15973269646) (lf 140748226920460) (lf 15973269646) (lf 15973269646)) (lf 2023641) (lf 17114783987)) (node (node (lf 1187857) (lf 116558836432926) (lf 1187857) (lf 1187857)) (node (lf 4362543129) (lf 127554087092272) (lf 4362543129) (lf 4362543129)) (lf 14832804045) (lf 3293453)) (node (node (lf 10330573028832560971784) (lf 131956428636256) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412634141899923931268) (lf 17180377136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047274567) (lf 3408201)) (node (node (lf 1351717) (lf 134154579509328) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465414) (lf 1153051262549065832) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203907735787) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 11611185285) (lf 5239505895649074839560) (lf 11611185285) (lf 11611185285)) (lf 131405532717199) (lf 16175194343)) (node (node (lf 13490004103) (lf 954870335600754742) (lf 13490004103) (lf 13490004103)) (node (lf 1369155863667154960) (lf 828739301411323916) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 1827015) (lf 1144050111280365750)) (node (node (lf 44531361898505) (lf 12215222326) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953526425) (lf 97867272945714) (lf 12953526425) (lf 12953526425)) (lf 1843423) (lf 3178773)) (node (node (lf 101715631349909) (lf 927836091842150430) (lf 101715631349909) (lf 101715631349909)) (node (lf 98531217785703672605851654) (lf 129749620490288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040927463) (lf 3457357))) (node (node (node (lf 1335443) (lf 878301993096364056) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 87970057682952) (lf 12416508069) (lf 12416508069)) (lf 62127843434513) (lf 62129722695761)) (node (node (lf 9597722763) (lf 123154966773776) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376418857106) (lf 78070694674446) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 5973286937) (lf 17114816699)) (node (node (lf 87970662154376) (lf 14227767348) (lf 87970662154376) (lf 87970662154376)) (node (lf 35738356244535) (lf 129753110380624) (lf 35738356244535) (lf 35738356244535)) (lf 1153045214564909216) (lf 3195173)) (node (node (lf 10671579275) (lf 918834384642424884) (lf 10671579275) (lf 10671579275)) (node (lf 99135164195684672269221896) (lf 101160438972472) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132506789404873) (lf 3391835))) (node (node (node (lf 11074183301) (lf 12886237248) (lf 11074183301) (lf 11074183301)) (node (lf 1342130966965346338) (lf 801715505831755784) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 1990867) (lf 140753663525096)) (node (node (lf 112711552835723) (lf 109961363914776) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 801722100888240148) (lf 1499191) (lf 1499191)) (lf 614427) (lf 1153061709118619870)) (node (node (lf 117108257235077) (lf 113262180548666) (lf 117108257235077) (lf 117108257235077)) (node (lf 141300197695649) (lf 828752496758816804) (lf 141300197695649) (lf 141300197695649)) (lf 1892515) (lf 3244337)) (node (node (lf 999887088878043286) (lf 1144030862041055284) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13893214411) (lf 1071964470836232254) (lf 13893214411) (lf 13893214411)) (lf 16846282987) (lf 3342697))) (node (node (node (lf 13355835527) (lf 11543273524) (lf 13355835527) (lf 13355835527)) (node (lf 129753983303820) (lf 1062924286098538504) (lf 129753983303820) (lf 129753983303820)) (lf 974937) (lf 7852433461)) (node (node (lf 87420906365063) (lf 7822284261949826400280) (lf 87420906365063) (lf 87420906365063)) (node (lf 1107986125593821334) (lf 801730904363253796) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 2056347) (lf 3219847)) (node (node (lf 12282159251) (lf 139651399532616) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 828760191729549360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443580645) (lf 3440961)) (node (node (lf 1008911880453079192) (lf 950360686377500692) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 130305886871693) (lf 1153052359644790852) (lf 130305886871693) (lf 130305886871693)) (lf 130307497500845) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 630578718783406088) (lf 1368103) (lf 1368103)) (lf 1071978770998050958) (lf 17114718443)) (node (node (lf 10268778629) (lf 954873085252239432) (lf 10268778629) (lf 10268778629)) (node (lf 63225610018867) (lf 76971183161356) (lf 63225610018867) (lf 63225610018867)) (lf 1630359) (lf 1693418338862825528)) (node (node (lf 44533509398541) (lf 13691617356) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228341803) (lf 140749837697080) (lf 4228341803) (lf 4228341803)) (lf 1843297) (lf 3408153)) (node (node (lf 119309428072601) (lf 7084369466302363254814) (lf 119309428072601) (lf 119309428072601)) (node (lf 15503843527) (lf 1062977062656868400) (lf 15503843527) (lf 15503843527)) (lf 16577847527) (lf 3490127))) (node (node (node (lf 1409359877) (lf 13087522846) (lf 1409359877) (lf 1409359877)) (node (lf 15637880999) (lf 6789140484234552836104) (lf 15637880999) (lf 15637880999)) (lf 62128917192781) (lf 13577312605488510992464)) (node (node (lf 10403045515) (lf 918828891647868944) (lf 10403045515) (lf 10403045515)) (node (lf 7852171315) (lf 1044913185855504398) (lf 7852171315) (lf 7852171315)) (lf 14564368537) (lf 1711434936395595868)) (node (node (lf 3422740499) (lf 102266795671606) (lf 3422740499) (lf 3422740499)) (node (lf 69823350956087) (lf 1062977066146562152) (lf 69823350956087) (lf 69823350956087)) (lf 942183) (lf 3326245)) (node (node (lf 837756402512576650) (lf 918836583665713204) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 110514274869385) (lf 1071957873766563896) (lf 110514274869385) (lf 110514274869385)) (lf 16175145189) (lf 3440993))) (node (node (node (lf 1006706695) (lf 13423370312) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 8560117987306438590472) (lf 15772000427) (lf 15772000427)) (lf 102762974726248130400632900) (lf 16577896691)) (node (node (lf 112711552835717) (lf 123155503644696) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307680295) (lf 801722102901522452) (lf 34638307680295) (lf 34638307680295)) (lf 1810643) (lf 141304358904033)) (node (node (lf 954846693886673028) (lf 139650460008506) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17181450400) (lf 1098968476817162276) (lf 17181450400) (lf 17181450400)) (lf 1990819) (lf 3227955)) (node (node (lf 88521357598865) (lf 9371810780636921724982) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893197963) (lf 130849266335806) (lf 13893197963) (lf 13893197963)) (lf 9224444023324234301610) (lf 3162479))) (node (node (node (lf 1122313) (lf 123158389948512) (lf 1122313) (lf 1122313)) (node (lf 16040419495) (lf 1153055654153191432) (lf 16040419495) (lf 16040419495)) (lf 974919) (lf 134706416615636)) (node (node (lf 13892722831) (lf 10603626526) (lf 13892722831) (lf 13892722831)) (node (lf 3825655861) (lf 140748495519780) (lf 3825655861) (lf 3825655861)) (lf 6510321741) (lf 3514795)) (node (node (lf 1253401) (lf 139651667968076) (lf 1253401) (lf 1253401)) (node (lf 112713432342661) (lf 1062950674377408560) (lf 112713432342661) (lf 112713432342661)) (lf 15906676933) (lf 3195205)) (node (node (lf 319523) (lf 14966587454) (lf 319523) (lf 319523)) (node (lf 130306960629901) (lf 140753058463824) (lf 130306960629901) (lf 130306960629901)) (lf 1067481769849749676) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 107213927612432) (lf 1597573) (lf 1597573)) (node (lf 1499303) (lf 639585917098639368) (lf 1499303) (lf 1499303)) (lf 53331750412365) (lf 9372026984762366017742)) (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (node (lf 92487031319405306755432466) (lf 140746884104204) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 6510288981) (lf 1693417238545760312)) (node (node (lf 79724190736521) (lf 16107536496) (lf 79724190736521) (lf 79724190736521)) (node (lf 137451504287898) (lf 129753110380606) (lf 137451504287898) (lf 137451504287898)) (lf 1585320401457348688) (lf 3522841)) (node (node (lf 7969822186296669536392) (lf 9371810767442782191646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57729259987013) (lf 1071986461069115440) (lf 57729259987013) (lf 57729259987013)) (lf 15503777959) (lf 3473749))) (node (node (node (lf 4630814725) (lf 1335348) (lf 4630814725) (lf 4630814725)) (node (lf 15637880969) (lf 6789167505832317108232) (lf 15637880969) (lf 15637880969)) (lf 53331750363153) (lf 132507192107241)) (node (node (lf 13624500363) (lf 1080943082922737680) (lf 13624500363) (lf 13624500363)) (node (lf 7852204085) (lf 738678309751390228) (lf 7852204085) (lf 7852204085)) (lf 778333) (lf 14093884496544902398014)) (node (node (lf 12013723795) (lf 113261912113206) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705567) (lf 140753327358060) (lf 69823216705567) (lf 69823216705567)) (lf 1892581) (lf 3309863)) (node (node (lf 10551960982613777399830) (lf 918844280247222324) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 972888033719779464) (lf 9003056044246666379320) (lf 972888033719779464) (lf 972888033719779464)) (lf 1925227) (lf 3539297))) (node (node (node (lf 4764852231) (lf 13826023502) (lf 4764852231) (lf 4764852231)) (node (lf 15772115115) (lf 1153022668803866632) (lf 15772115115) (lf 15772115115)) (lf 134704470204565) (lf 16846315699)) (node (node (lf 918828891447050372) (lf 1008900884732313624) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 1044916484390387732) (lf 101717107957927) (lf 101717107957927)) (lf 1827019) (lf 141304291786976)) (node (node (lf 2080579607) (lf 116561118134336) (lf 2080579607) (lf 2080579607)) (node (lf 565315) (lf 1153055656032239652) (lf 565315) (lf 565315)) (lf 7315726437) (lf 3522871)) (node (node (lf 123705863954577) (lf 9371864829330008408128) (lf 123705863954577) (lf 123705863954577)) (node (lf 59928820162573) (lf 140753461166142) (lf 59928820162573) (lf 59928820162573)) (lf 7584194637) (lf 3375473))) (node (node (node (lf 9740205138888510980100) (lf 109964249595956) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15973302438) (lf 87970325856268) (lf 15973302438) (lf 15973302438)) (lf 1777875) (lf 1040503)) (node (node (lf 13892706439) (lf 109961766567966) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542169) (lf 10737926192) (lf 35737953542169) (lf 35737953542169)) (lf 761933) (lf 3178765)) (node (node (lf 10330573028832560988180) (lf 123159530176596) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 117111747289221) (lf 107756703432752) (lf 117111747289221) (lf 117111747289221)) (lf 15369543845) (lf 3342661)) (node (node (lf 1368227) (lf 116010825416760) (lf 1368227) (lf 1368227)) (node (lf 1062970472097464460) (lf 140753461166160) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 69826572574823) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 6789068426640514777096) (lf 15503646887) (lf 15503646887)) (lf 62127843434569) (lf 62129856946225)) (node (node (lf 1138699) (lf 100065222246416) (lf 1138699) (lf 1138699)) (node (lf 133603213598867) (lf 87970460073998) (lf 133603213598867) (lf 133603213598867)) (lf 6510288969) (lf 1007675)) (node (node (lf 720655664502898824) (lf 12885426228) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 532539) (lf 107762877595716) (lf 532539) (lf 532539)) (lf 1153045214564942040) (lf 3473695)) (node (node (lf 2080595987) (lf 131952938975284) (lf 2080595987) (lf 2080595987)) (node (lf 44535120437257) (lf 9002839868166017318962) (lf 44535120437257) (lf 44535120437257)) (lf 7047274569) (lf 3408215))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (node (lf 127555698213000) (lf 74772159791112) (lf 127555698213000) (lf 127555698213000)) (lf 942163) (lf 1153054011731837160)) (node (node (lf 1207006482650996746) (lf 10200973336) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 3557072917) (lf 6789140490831622602772) (lf 3557072917) (lf 3557072917)) (lf 680011) (lf 141304358985975)) (node (node (lf 46730922074131) (lf 139650191573046) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362592305) (lf 801730897786585124) (lf 4362592305) (lf 4362592305)) (lf 1876131) (lf 3244331)) (node (node (lf 88521357615255) (lf 1080976068271767604) (lf 88521357615255) (lf 88521357615255)) (node (lf 1044953874296242312) (lf 1153051259327840312) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16040960235) (lf 3342691))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 1098953083654225928) (lf 130303739125901) (lf 130303739125901)) (lf 9002984002601856041108) (lf 958565)) (node (node (lf 9961376916589078724614) (lf 954846689523826712) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1107986675685277862) (lf 9003074038853966594068) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 2056403) (lf 141303352131776)) (node (node (lf 10671562903) (lf 112163608428616) (lf 10671562903) (lf 10671562903)) (node (lf 1630403) (lf 1098969576328790054) (lf 1630403) (lf 1630403)) (lf 7315693605) (lf 3244349)) (node (node (lf 123708011454617) (lf 74772361379848) (lf 123708011454617) (lf 123708011454617)) (node (lf 100344827939109294114947084) (lf 140750642348100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307900154029) (lf 3482023))) (node (node (node (lf 9731907719) (lf 116561319460916) (lf 9731907719) (lf 9731907719)) (node (lf 62126769446929) (lf 747674508118507532) (lf 62126769446929) (lf 62126769446929)) (lf 1777815) (lf 16577880247)) (node (node (lf 9346855575561) (lf 123155906297886) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511056563710617616408) (lf 129753110380592) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 794719) (lf 3326221)) (node (node (lf 88520954929301) (lf 139653010145376) (lf 88520954929301) (lf 88520954929301)) (node (lf 8412670170696942895236) (lf 107757508788272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274535) (lf 3424585)) (node (node (lf 1315079680977813508) (lf 17180549200) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 100948774286038799349235726) (lf 1153052362060709992) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507192090831) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p24808 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c165829504210036370800c915b326451a45f1916e07d44cc856b041a010c456827114b617c430c8c130b8a17aa456ca11001228fc50e8121020222b22f8c999045628d42f88a4d147e0d044cf4999916e17c4526800914ca08fc10b8a5b13320b245238c8d0d1629aa654c1ab062d329e0f782cb052522de51f85f1149a0d0c12e88b704e209b46098a3514b6267e1418c95193122de51f85f1149a0d0c12d8a1104ba002450e812102020a043a186e30e62267c51a822b04de304c32088b6933f326452d45f1947e089c1198a3514ca07bc2bf899f0be2096c508827114b6287419f805502020854458c7310fea1d0c14045f1933e172c458830b046629940fa8259002202ac2f84ca58d5a299a372c6e50019267e1198a65147e29a431188b1061600240fa8ca5133e19042b885c5041a004412c4ca5846629a4458825d14ce19046528a47061a296a652c23314ca28fc311830b063e00240fa89b506021ab4151865314d522c6458823314ca28fc53486230012327412e824b0c8226c2458c23314ca089c51a857f03de28fc2e58271143a015410a87310dc61d0c52d88b1067e0a0c30c862914ce328e2b885ea916328740048a3f04b6092c5088121020222c264ec0091209326e3a586e30e0e050a64cc1ef059a084c108858100aa29a41388a1c992318642f54c8b86ba321e1f6838087d30fa41f184e898d30cfc18783248e2f05ec378c6f10e2d1f2629a87c90fea1ee24d0c067092521b61ae83808f9b01ac24947bf8df21eee3fb8744809b07d46344009809a0c8400446ed8dda1f32147c7f50e6101360fa81ef03e207cc51a8a39148e089c526828f056a0adc5108a6b026a0132147c1ef146a089c52681f3148e07d46488a21008e08342ba89a0809b092c6364009809a291c00482a9149900260268a4710da002412e8a3f046629945338629044e28d42bf828f04261cc437187430506156e19f8a5a851f089c51a82cf14b50026436823314ca089c51a857f009a291c51c8c87190a0a3c39e86e70e660854004855b14ce155c3df455b844e28d41198a650afe21b451c8c850e7a1b9c39982150012000439f86e90f761cec371804d148e321c147820704120ab41578a2114d6156c53185b788ae19ca2adc76d0ab614d42db85bd14d2322c64c836b0896289c0c3815299330f4c2f44c8b8c7229b2436c04d148e21b402382ad144121b60268a4703ea08342ba82af14d51cd637487348be307d4106857714c615c45338a3f14220fd41ec886d0be11efe64185bb0e8214d437687be88130d7c03384090b220e4a026c1f519162884023804d041a14ec2ba8c0b14d604d464c404d9916288409a804703ea326c51c8c9d194629341138233190e28d453282c7190a15fc605873d0a9a1aa43738733042a013401581ad0631328e6458a2103ea328c60586531341328e64e820905360adc3358a6a994317a464fc5c10b8613a264ecc9b1916288409a81f518da0a8453582c7190e0adc5264c87990e28e264dcc8b144204d402381f5049631b41508a6b19330adc52683050291325e1418c958e621fd43a142258aa600ac112855300561a14649c16d05c9322e64882091915324615a8a4d147e296c161833f14d63234180890a991f1d0c1424c8d83ea15d4329820d00260a92645c2c314d63226329866a990f089c1198a3514ca15fc10987330dce1cf4642cc81048e28442dd826114cd320e2dd82469903028c1224c7f8e6631f63fb873c98f704b4148475d81460c941228c750eb931e61ae804b0aee0df263bc35d009615dc1bf470b83de084a375c6eb0e1531d63fa873a98e71ccc3fb874c852b001c14a43f988fe0b921fac3f909a20fd2638c3cb07ed31be25a83bc8dfb1ea437e47718fca1dc2636c653054d31ae3f2872898d315d432982a7002608324d0c2b714d521b62cd886d041a15c453382710c5219044d048af8dd21eec29a45f1942228740908101115d17b627c84ab0a4114e62f685390be1319e0f8805504293196402871898c715a42da4c618ca619ba62fca31057e288262ec663136d316e21585a317d13166028857f0429315e11f82390ad616d205bc0b709d1315632985670cd1314e283851d0d8a138c20547818fbe1e02628c50709621482627c507088612ac2494c3b8a0e30ea5dac50918690ec61d883ad09252db65b6862d0c562ed25b6cb6d0c4e2dba626c5c70c2d312e18d8c498d561aa42a94c47984607341dfc1a700550ee61df847b077117261ae84570ae60e022e3c5c90b8e13a2622c4b5032d310e25a819898831eb43c7c7fd0f290f761e183dc8ddf1bbc3c74c3f83be23d2236c47308da1ada61ec509071230ee1e3840c9873092c13d4c3784960c6261ac389082130ce1c48507081930c635386c8985f141c27d851e985b0f1c1f84c2b8a161a0c35386cd185309c418c4c278e3220143864c258a0a068c35081b9062b1adc0cdc7210f6a20320c8c19b08fe0642189c31509ce0c4a611c165034a0732610c2090b6208ea60fc5670b6930760d481c698370a341684c1989520bd434844b7865a3052231c43d08c612dc2284c1789fe125c2768514982b056c0db4c1394d2299c30f8a3e982313fc21d84a30a31303e2518510815b02a405684e8981b07c41878246981704d41524c0983da080a603c04101a5) (q (ReplayFast.packedGroup 6 0x20143b2429382c61a0c170429182be3072109c5070bd9080e01b8202825f13f41b6845a80b30bf4254817a8067165c2ca8492805b1a9c005c6830d8d001e02c8a3f14b600b45238009146207b41098007146a04bc53280330e4a1c9c3fa87f70e761d2c3a28291052e002c2e48a3904de29a4311833f05050a461098a3f001228c40978a6500661ca43f287cb0e4e1fdc3a287250fea1f3c3a5873b000e28d402c8a5b005a291c0f685330a5e091c51c826f14d2188c2fd8283065e31ec5108213000e28d415c80fd00b228fc0048a3103da091c51c826d143a0404508804101560344069825f07a6299c2af85d8825f084c0038a35025e08bc526412f94b628fc19f859b042601640168a47001228c40f682c900661c9439387f50fee1d2c3ad829318f60a4417f864b0c9204bc254868d02ea0d063f882cf8f6a1c5215cca3f14b60cfc15c4007801228c40168a4714b60b3c02c81ed00661c943fa87310e960844003829085031cf43fb874505010c462b985b68573084c15c87470fca1ca401942b9850228fa109c02d0622291a02cca5b005a0c34523402d94b6016451a88670e4a1fd439d8731005a29340048a3103da0b3464c8213042228e4296853080b3296c0168a4d147e0d0402c82b9001228c40fd81ed076228e4136826f143a0e04508857914ce304c2af8283061608021c0c381147d15e62e280ab04be09621d8c8670e4a1fd439d857904e60ec22bcc57914d10e06080886705020c2e3dd872680b3016451c88670e4a1fd4398802d149a296c4568059147209bc51f80591472219c39387f70e8a00b45268a5b06820a0c30c8a691826188c2e28a650aca1b8202cc30b001228c40f688b710ce1c943fa873b0702091451a80a500b122de0048a31061607b453485bd048e1cfc3f2872910cf00b4526800914620acc01942bb949a00241598a30857300b4526800914620ae415d8a2114d61d660fd8758858f15cc33541ff8b7a1d3a019c009146207b410082c703fe157c535803314cd1dd603184928ec311ec23e8c528ebb1f4c3b04759826a31b23a7c0a504911d3627c845c8e6707ec32982a48df31ea43ba46f387ce0fbc27446e98ada19aa373c1350dc701040a4452b87d613a2094c5890aa500b6094802d147e04a41378a6914b614ac311822f14c90ec650e80a5076100b651c802d0e4a1fd439d83b1014a28741398a6914b615e62de8c0c8a5700b419f87270f760a0a1d8c00914621ba42e4412982521fd4392802d801228c40f682c714d60ec4533855f0402080c62f802d006e04d42958a62876307ec3298579001228c40f689e113ca15b401981ff0406317c2b1855d1816298c53282db06ba012422b83b106fd00ce2b68009146200b401b80330062298c5108a1106ba115c64342c783da15841608200825328d416381288b07028408080ba858f1cec3988009146207b41638583042214b42c0800500aa29a450e824904e228e2094ca35147e07ec09482a1054a14ec2a4865314d600245188561061607b41c08a3914b60cfc16082010e4e1fdc3a282830d5a186453386e1849617aa1c0c73b0e62091c122852d000a0852094ca3f03f6002451881ed002600a40948139026a288401986e1054614ec32b865314d6158416282050e561f4c3848ca5001228c4162803313c227940a1844b089a298c1f483808dc30c2c0048a31144200cc0f68a5b18be0cfc0ff87290fca17c63af83248b9307b412245858c3217a22c1c009146207b416382d7042628d22bcc2d9026e0a922adc4ad092514ae22b8150862300241558a30859701242e44009947e17c451c81f10012089c1158a4d14ca32741a18a5b061e321439d86e30e860a0c14086230c5229a453382611422040402cc273143901360d681ab0055002651f855b0be228e451a804d046629942bf80090af21b8c3a18a3f050618a453382cb009a08cc5328a3f0be228e451a857f001215e437187430506188c534862914ce16fc2b88c90801317c451c8009147e07d42dd8a670ae20c4410680431422296c0f88058862317c451c85bb14ce0b2e1308a1114b617c451c81f1001228fc02cc30f067e1d72026c5f1146a28e40f88009149a01640268a470596084c39986e70e7a1d341888ca70a66091a026c059149a17c451a8a3903e2296c16682130e661b9c39e804d061e3212026ca4d146a296c1668009147e0d042f88a3903e2016410987310dc61d0c14186190e661b9c39e876d047e15ac0fa8867041a09dc01680430096011c2c38a1114c6288462b80a319020e54124830b0a5601341b4844d14d515e60f887310e760854298c00504910a563fb86f880b3293451a86e1052a28d42f88a3903e2016400282110e661b9c39e86e91909016652d8a350be228e40f8852d04921cf437387330422016402a873b0dc61d643a182950b02160c2c2823f0b3629340048a3f13c6277c1a0828305020bfc25484750f3a1bcc38187d7022602e431785d104cd0a562bc85310a5a14a411f856b149a17c451c81f1147e1d3c01680430096011c5088a631442028c14a824914b6291c39d83410dc61d0c3b682830c32315c1ca8369089611346308a6a8e9f07d411f856b04191ba61878a5a8dc30b3452d42958be228d451c81f1001214b4297857f0492299439e873f04661b9c3748a4d0e66) (ReplayFast.packedGroup 6 0x3092101c56304051d3e0f7874e83e307c4641451983a630fa0dcc505037108460f7821086cf13fc28c429783e60a5a10ac1ef042909260f88248848b07c4122424783e2091a1abc35706cd0da61ab836886d70d5c1b54453887a114a100c1ed04010ffe28083fe88a310f4228444f887a113a28bc4ff0a2d1ade28186b6837b14140de41b58a0a06d20ddc50503751ae628186b88d6b140c35a46bd8a061af2201c50108050ff628083fc88031404200420583da08123cfc7b50f3d1b963fb86e48edf1fdc3b747278fee1c9a3c3c7df0f0d11d63f684748f531fb43f547a18ffa1e823c2c7fd0f09132e40284ca8ec71d8c3ea47a78ec61f1a3bbc7630eed0e1e3d483868e031ea438047098fa61c2229ac7f50a6900363fa800c8f4b1fd43e7464d8fc6193229ac7b90a691e8e3de853489971e9426547a18f4e132a23ac7a108e91e7e3d184748ef31e7c23a43878ef20e1a65ec6a1034632f2288c4ff0a21343e0ad81b78a0a06da289c4ff0a25116625684fd08b134360af81c68d77140c35d4c198cf2306225bc505096d342e0f0879883ff07c40ff4c318a1630c2106c1f504190de61ae837886ff0d741bf4659888e196209dc4490275149628385248a47141c29145218a0e1482230c44308c1116e221845a88bf110c22f43d186c20f421bdc35d06f50df61ae837c881b142420645278a0e149a1c9c35f072509660fc8258881f1424207440b8a12102a208c5090821104e28484128d9b142c36646c58a161b12364c50b0d910a9e0fd82a6854b07ec15242a183f60a82151c1fb0545302e0fd8c0a839714340e541c58a1a07120e3c50d038d072628681c88d8f142c36346cb8a161b2a684c4b11441266633e89988af307e42bc4d07896230ba611c50d184534160ae81929a0705ac0e6c50d0399340621785d717e933fe0da84c707fd33f61e183da981f128c27f817b1422303a67dc3c707ed1c5e38b87b699f3321c3484cf782b20b52667c141199d1d1e286874699eb0d8c1db4cf382d60b82510c5071441165e1c283dd074e165c3c24cf18a161a9c36340e181c2039c015451589fe14523fdc1570ff533be0bd83410d2933b627d83f099d7074c3874ce98a0a055c0db42b985720d12673c13d11591dfe3f6877e986b183461a4ce58be6166c32248038d2a1f9c402850310061ada671c50b0c161b22670c6a10a060cd433d86b699bf06941df4cdd8a0e075c292452f89421a8419b852e99b719e434a400b8a1a002a66cc0b907bd335e28684d5038d1dee3c4877a986b143461a4cd5819600aa61ac0f91869334e0af81cf19a3143407581ca999f1994299451f8a0e147a164c505059133361c283a88dc314143704ccb82ae05da60ac50506723052016c50b0059332625a8097024e049405380d7008a01041db848f03251c4e3c087128ed703bc61947058ed61c123c4c8050f1105f62c3861682e705f423481728523141c0e98290998f1cc43eb4cc588d2119c16a445988861162097c443025d1f763ef87dc998705ac60ec1a90a1a307451881cc99831d941a24cbf84da0b923fdc69f0cee32f216fc2df0ff530ae0d48c2b197132f619b83158a060c52656c4a9195932ee64c8690997314340b581a9039932de247848d05c132ce341850b196532d61e384e8996700b435386cd1963182c36f4caf8d220b0c0bb43818942305c3328380987b13fc278869b18791e5627a8794995b05dc1a086909957141c369802c85bf1ff43f442dd85ba124416f47958d3619dc21e849b0cc21e52653c6d10699291e523868c862b0c540db4ca589a6135418b4c9d887a1984228470f8a1a1c3a164c1b705920d1238cc4af08b9133626a84cd0e31200604b8c428f33141c36a85248f2b11443ca87990ffa1ed43f4880710021a3435a861b0d5d32663c787e88ea320143a84c918fd21a42646c60f1909321e39887e68f3b20143ce8474990b19f43408552990313243904c7b8a0e12c428f47698ed61da2636c80b0f1b1f7c3c64c6180ea05ea62fc2e90691306e33c82ef1835314e27f86790d420cd461ec6b70e761452614cc29116d309e28681a901d60722609c4a5181b168c34a471598921c52288c49f086a1442534c0ed18791c5618b831905361c52533c075000d2996056802a948f11bc1d44a398d361c8251ac0ef187928c607581ea8e9b110c3a646e18dc2055c3db81b70e471dac3914a2189f614823a9c7ed0ea528463d787118fda1c424f2c28b062d0ae615c880293c7143460e49e18a1a0a424efc50b038e139c363499f8d4a1a8c2a94999888e1a8c32c48b78a161a9c366445d888613f422e48ad8886117222cc36d08b1219e22184588f671ed43d947e5984e05da3e5c50b0c161b2a3ddc60f0aa51df630786110aa51d6e2fe86030aa51d5e17682d08a5f140c297474b8a1a1c660b581c68a5f14543d588050e32200c2974747834e03840e24533893a10f4299473d8ed61d5a2afc55f0f291cee3d58731900a200a394c5030cf60cbc35b47218a0619ec19c86b68e2b095c2a9470f82d63072370c4a30a29192e1c483bc8bdb1ff43fd45c98a0a0ca40d181b68b6f1e542cbc7fd0ef9165621e849708a2310460b455f8ffa201a299c45102ee14c63ca87fd0e1d14be0db84730d6d0ec63da872087031a4417fc7b30f6a1fc2164c7190573))) (q (ReplayFast.packedGroup 6 0x354a714c66319f31a6c67c86b693a319dc33c89d09c4f1a44712c2ff0a25388e25487a90e221a5423981769bbb12a46ee4e0589ea38123f0c3650fc138861558aec95cf0b045734e1f897a12ec18a4e1d8496098a70dc2530aa51cf639e880e9c33126c33084f51b21385e0ac8cac9c2b0cd460d4e138962148a63ecc7d0e89384633c8cf919c1377627886631bba14526fecdfd0769054e25885b3076905360a980130299383e33086909c0b05643338e049c1b02c40154df1810e00aa651c0f9082523562e28ca2864b242c19288d503b222f448b8df11225382e30686449be337c44838e098daa37e26f8c66109ea23b40ab82f51be214ca703c69b1aa5381617685329c07134428f4e01841e08fa6ffcc810f5537f601f886c9baf0d8427448d591aa0c944858917122624542768dd71bfa246434d8c170f561eb43d787310bda1ea433086770d5e1a3435a85d10b3617cc3204dfd922e37ee3688df89baf24544898dd7117936563318d949bf30c041a54397872e1a4a6fbc6d11beb182c6184df39a2237be17f8c1699eb18242054c5588f6102a2dbc19b0d750c964858325117a244c0ec88ed03c2226c27a8cf5120e19841808df312321b4c3418def121a10e42d185b708fe0b845fc8c5517dd37ce28287951be305044824def89621b4c34186c709a6147a2dbc49d087201d42db8365185e243a67ac4f5117a1274476889b0cc237b40378075121a12c467a4ded8cc2352a6f5c6150d9537a624881cc9aa301d42d18d509a1f0ccc0d187ab18ca343a6f3c7550ea60ec460ac8091829379633b86909bc7085c11d4de1847e021c049802a9bbf16ac2d885529bbb0bfc60c4325864a244a6edc6a7062d376634d86770d5e1a3430d86b49b3b03746ce8400806b00d40dd4dd7982e1ebc3d48d11120d00d619981b5099200d23b8c25706311d7e06e81b48bab0a2c10782d2864b235448a8c170f5a1e3c45e8d47120900d62f6878f09ea113c22886af006a0c942eb85d50ebe1dc41ab49a38bae243a46bc3370d71235646b88d50946268a46bc49d092e235a3bbc7770e5d37562b7837c9ba70e4c2494d2582b634926b1c3b71ac60ef26e8c0dd1a7d1f8627983dd0fc2113a64cc44f19321a323cfc79f0fe1373e0ad8a390cf611d44044da59b4a06d26e6c39101ee30ea60fc567183e372e2a1866a9b93026c2d984b31b8e0ee41658daa9b8f16cc1de4dc58ca219aa6e1c0dd1541370617786909b7f0e242054dbd810605840c9437b808a0dea6ddc4e507ed36e61c288049b6f0dfc2b783f69b6b07346d9c0f101ea00aa69ac3c71a6936c630684109b5f02540c84dad853619626d5c47b091e065a6d4c67b1a5d291e3bf87a9148d369e2bb886c870319e41c047b18f1a1ec26d2c47107fd368e20b88049b430ccc0d18d0e9b3f17e4201840108e2367626381b49b371cc43c4869b0bf21ad4237840280bf017c11d4d9986c6196c4334d97891a104a6cac2fb0d21364e1d4877b07f9364665d84509b1f19dc2f986b49b1b01141be4d8b8cae302a6accd5910153626306840a9b0f0ff463686b49b0b1c443e34d838922071a6c0c38501ba1f1c3bf83a89aff0f7c26286ae9a8f13d40a0866708a10eae253865b08c20d8c1d58d47074d35f6238817a9af7087c34285989af31a0c3664d25834634926bbc05b013935d634d8d678cee359a6b9c09d003605226b8c78d0e3d35be0a085329adb1a6c35a4d6b85f605dc6b4c4730d21359e2fc86b49acb0fc4022837e9ac716c443645318a6205ca6b0c4c50d69357e26486b69abb095418c4d5b81260dcc1db4c8198ca1cc460acc8118291f7e17d8665028232b22ffc4ab0fbd0f362a983cd0bfe102a6acc78d0801355e34d8d558cee1ad26a9c721190e30623bcc43d077a0ee41c183630ef21e3c2274d519a860d0466d4d4f835207326a6c021029116de1d585b7089d1f1e38e878b0f8d352e6a18341183133d624e843d02ae141433c8c190fce1fa43ce878f070633d42274d49867234e43904d4788e21a2c0bd4ce78d42171e33b86b6880f196c67343d18b8e101c1e84cdb85ea336a6a2c389081931061b28c409a87056417a817a9a8319dc61e4d3f870a0ffa523c6610b46291a69ec2730d9934ee1e484e88fa705b43e94d39901a0ec40dd4d3781de103a69ac60d081d31062768661182e310422747e18f0e1e5a377c3fd0c5e1bbc3f04d3382ca00aa698c6771a5f1a6c35b4d2d89ca104a695c57306f934a664c844e9a4f0f1c2054673870a100a336c6730a7619b2648c49d0cc213d422885330f1e11cc6484d258d420ccc18a430b98120c2c1444d2387860ffa690c4ed0cc2144c62084509a3f059409d4d1d8b6e0e9a68dc6830d8d346610b827c9a2f085c1724c93843a324a623cc470d1930963d48c25187e0d8c32d84609a2b085c11f4d13801a1c1a688c661183133fe02585770419320e17f8366988f11bc1d24c3f8b461a5a612c77f0f52168c1d2846f0d2920161e183fc8ffb01241be47fb81d632e23fbc21705b91b962fc83fc827f15a41bc4077805e04fc03b86e50de91fd601d803f08b51fb60b687eb80c2124a3f1c65b027a117a3efc4f90a3d1f56023845e8fa7059c01547cf87b60ff43c487828f8f140467f47bd8a1a311a3dcc1a30ff514be0d1852e8b2b13b42ca47b5866e) (q (ReplayFast.packedGroup 6 0x12fc1ff4e618c2a30c272fc4a902ed397610980349aa312a46a844078952101c60c4e5b898a0ff272cc1cb09ca123c2094407880e05da729c4ab09f239443298c0b1ca5385e33c8e169caf194c3744e55895613e4024c867009222b2729c66b0ae6116a728c8ad10ce04d4024c0490291393e26984d50631392612580cd04cd391e10d85989c7f1a6c643c691190e1ad271dc60b0d961b2423e868109a6116c4568573133d38866118d8b039a1ef427283910819362e2478169081a32361e7802a91c31044207848f09ca07323d1c4ad025d1bc60758cd103921bc423f84d50ee70104022845a81c31ddc070476d8632362c1894709843209d2070c0e1077f1ddc0e581c902d20efa378c77719a203ac0b481c9023e069c045802a8d3b3214365444181c603a40154397811601fc01543818086388201ac381006a0e5c49443c58d8e32343644399886e0e621cbc8e1072e0e0418086610de2246a095c02f0f0a13c427f85d7085e014c1ed83690eda1dcc29a87090d3a050c220812b0f41014e25f83c3078a1e743d18053070d37be251851491c30e0449347a7971a042c54d46eb885213c425184ff181e05dc017839b07421e7425f844107b6174c3d186eb02851cbe2d287a70e5d0e5e1c08035060e0c0417488e111be23641cb86790cc237bc3484e3983aa334270ac4e307e132be0d481c896af11fc24783ba84df09bc11e479b81320eda378cdef18310e065ab8307006a0e5c65783810cca13b40a084510f1e1fa43cd86f11ad537b600982a487032d5c657830706020ba41c088c08fcb02643f24d1f99c21cf470a4caf860e00d41cb8b5706020ba433184f10a2a1ebc3d486910cf224e261ec5150f5e1ea43888cae97b319ec61e4777834a05940e345958cce16521abc77706ad2f5e0d28d1e96af00d418388cf006a0c044bb866505d21f7c0ac893a95c7092c133481f855e0b42349c03901a516de20b81798786100201ac03505d20c041838693068e07642db81790cc619b4571815b0a66234c3ef897a8a670ce45ec4179917623f447889030952390c33281410cf2140c299817909e623dc68388f88b6f00d41748301060e38ec349834703c20764336866315c616dc45d881f11f92b8e49c88c1103f390c3ef45b78cc616dc410881f06422b8c46182bf0d4e30c45ab88bd0d8e183c1048c848b6f056c33187df0b6e22923efc1411c7116de254815b0cf2198c60c8bd9173a352c3ef87e7066604146328949122606d4353824b033a0c6201ac2e906020c1c349834703c2076419d891b117e23bc721889d124e12a45eb85b7125619b43308ded173a354460c81050fce1fa463280349bcf092c18945b78be619e4305892d067216dc0dd80dd0c1a24926e3c4b11b8d2f5e493843d0a0a2f5c4958de7125a1b2c61886c908fa123448e8699185e38fc6d081a31246249438d84f51c91379e19c84a90cf234946f3891d05aa0b44107828b04fa329406c8c7b0376248438e80751ca12f5e723892d06722df45eb862517a5391e4938c31123a0ccc336866117b138fe304840b1c7b138c3644e378bf21aea709c3131c2306ac1524d338cae0a9260dc1691a651b9621583c3070a1b92566c0eb0391277e1558acc8f331b541a746938f3238fc183830105d22334460849b0cca19e434986d51c8a392c46388c909e638f2349ce3f0f320c1c466866509360c0446082e90d2605540ad88bb13c6230c70888d313a31b4c4ef4693860e1e644688301118219e471f88cd0cca126c174869311a61a443f38c650ea21cc470a88c313a222ec0d481c91aea03e446549d186020c1c46082e906721c8416a86bb0992083c2f981bd01b209f2349c8d1119a199424d86d30d26168c4638d091c26232426984d50cda0c842eb88c31c8e300a349c6d313be22ec33c86930fce1d4460d88c30d4e1b1c23e85268f3338fc33183010f3238fc4e88e369c8705640ab88f093a30ba436989d1028238646c1c6790cee24fa4e8c4a9127225e44e8897b02b2198c34d86911aa61f9c47e87510e6238546ba89491c8625c24efcd830a4611f423f89de8f3f1e7c34a4e0789620ef26c1c4d509a6360c36347999c7e0c0472789390f32134433686630daa39144b18e4b12d6394c452852708f6381c4b8841517f1381e206840b01da182447e8e0712f5394e36a8e4512c6392c4b5842d17f139463888d429c9f38fc0a086651c7619b455d4e4d8cc232ea725c4fb0a4938fe4938e3f0cda198459d4e4987861e82723cc370a71391625885269c7f19b471f89269c8706a4720c0f9039138fe180891b09361b5436982e90cf224b427a86610d361a443f387e90e6217b435a86af1256187430f8b8a9c7b0d9465dccbb089d38160a08e049c770c1c0a64c1b8666306a71cc4f50a6538de3368b3a954704145514c6b8cf23862475c25904e21fce35286cc8df731ac37d47e58b660ee2231c57504190e5e25088ea82f310f41cb87930f361e3c3ce86f10fd205e41cd869288a7055c3f28ce8873301d46074397887a118c229839902f21c34378879d0fe60e5a1ccc39907421e743f386929c6b1cec28948eb893612a44754e3389e61142718c58b0b12124a717c5750cdd2c263c283de95cf2c241578ae69c4315c4130820c961338845844e2d8cee38626c8c66509e63642715c69b0cc6) (ReplayFast.packedGroup 6 0x1044207839119191b26368834a8ab707444f143d18d0219f44cf875b0d910ebe221855a816713a405983d080c301841d783928f9f0f0c3e74c0d8786303243fc6630cc221fa73bc8071ceb17b43574e73895613e44334e7186c20d7c736c0ef081933b61ae836119d91e6e1ae835f09621e6a5f5c35d0a9a14f4257866b10cd22465f48b850c3e2faa2bec4ef0af906de23981b6911b1a0c736488b9116105c214888c9117224420e888a9cdf0d741af8097096a0eda67ac36106be33d2736c163092539ae0a0885e9cd305ac1724e6785fa397a072c0e5079e1032732c4f908b534862508d20991712ec26486e098b301142b78c8a8c03181c300855293a707ec0fc831a83df07bc62c44db834633a226cc4db09b230da4cbc9d3132d272619b89c899df055c6774d258cf634924c6c62305051bee198832f0656263205dc6fb0175264e19c83351325398e0288e2493a70ccc4e940a5814a0922397c5bd049108062ae86230af61cbc1004e5d81fa034a71dc33b0db538962c082149c3f18644f54e178bbe154a6ffc0a701f5344e2e8826499a301542bf8214993712cc29145ef8ae209742f74c878146321a64ac0311811321e2de828518fa0922641c0550afe0a1464a82148a5314a429685d89597320c56582bf1679320e15682ab157d304625981dd144130361c2841d07fd2d5e25981df03292bde07c8cb8959b076c1a444ff8072045c27f49eb8b7e17a2302c605071e102a4dbc133015e00aa4d8c49f06cd26b6405880d0f1a1ecc1fe84650a2502262578089028e064a41ccbad16d618a45d5483590c6168c42747e38cee321a383c3950b69162600980d28afb12842178e2686b707440e34143806a0d2a097ce250d2904ae27c84ab0a45027e2c4868680e70ed411b83b680e3022c092400d801a3992029c4a10a2900be2d9864a801b15f41b1835d0256397449484a3005e00d4225830105d20d6c4778837107220d444e891b0f8a19e40ac89ad12421eac3d687af095a04bc1b987510f521c4420389231832336c6a1817709aa13ac218807300e2197402982d3025a050c3bb81c9038e1c1c031800d013e00aa2bece5d1252128c01a830105d215f407e891b0f8a05644d689210f5e12b43d4871118321f8c0bb45d389de144a2acc4ef085e144a29ac04509ff029c069412b860204ac48d41f38156034a095c1591cba24a4251803508960ba433c857d01fa1f140f98839106a26b449087ab0f5a1ebc256812f0ea21ea43888407124630640bb817b09d63294218865b027a0a2c22f865d05a60d8c66d80538f0a13fc2ac857f0256014c2d283db0f82174c29a47c5894610dc03a83671422350a2bec35b11390e1e1ac857d070e1f142d241f3923a0d6c72e8929006a0ba40f989ad0f561cc4670892c935b128c28a8367113a13bc21b8923025e24820f9c6791cba24a425182e903e626c434a41f382b2397449489ad027a07cc4d8c7f10f661eea4d6ce5d12520ba472f87110f5e1eea0f9ce5d1252128c174859b068e05641ad80350f761ebc3888d431076397c037859d03e51eee25186eb89e214522cec1f703ea08f20f9ce3b03e624ac44e87ab182107ce174867902b21d4c0f984a30e22350c34885590cb6112c71d889d107224ac60880750cba16743d6892102561164491435b805e0d6c0ea88ee8b43166c5ab435b805e23bc01a83070eee334423f86eb0a9e16841ad46f1808e012c22d46eb89aa2b322d0c0170de1153e29f80150a9e052433588ac86b720ec070402f9cba24a42d086eb060e22fc4db8e5d125213c42d0815b0cf20d6c250803505d214543d587af18ca36843dd840709a61b241ad80351cba24a425085a10cf2056c17484f10a2a1ebc3d58c65136e36843dd802f080d1eee23e84ad0d8e1a9c4d88c0d135900be2d080350896397449484a10cf2056c17484f10a2a1ebc388817b0f5631943a88e5f027a1ea434a859b0d22197432d835b09a61b1c23e867d0d02117c1ae802f03ea15dc3dd402f80de00bc6d0815b047a083c169812d19360a5a4dbc2e91cba24a42d084f106b619e425085150f5e1ea434a859b0c1619124d7c15b0cf2128419c8e1f133737fc28a404f805e33a40dd84c30342067c027847502860d6468945a18602246a1adc3011236398c1a38e5d1252128427f8035060e0ba433c815b1cca30344cd89af095a04bc27885150f561eb43d787510f0a1ea438881f31832336c72f817b0cb616842ce862d0c5204f422f836312460f6c1ad865d00a526be33c8c0d1241266e0ad8af70666266a203c7a90e22101a4cdc9eb0cf2303425084ff089613c428a87ab0f5a1ebc3a8879d0f521c440f983591832336c72f817b0cbe19742ce812b133626dc62e499b825e266c4d74c0d894210d46418c0c825f12b422c812f0cb604f470b49b78cf2128427885150f5e1ea460c8c130cb61164490499b93d619e425084ff0896266c27885150f561eb43d787510f3a1ea438883591832336c6098e5f02f6196c32f865d0b3a07cc09589b7095a399a0f9c1ef03e60b4a4cdc6190a722bfc2eb899a9ccf092c1898e4f1ca1399618388be96132c243d64e639cba24a4180891b12561b44375c4a109e214543d58731147224b22cfc59f0dd512fe25f83fc9cbb00d472e83470bfd1c7e38f878d0e3a141406e838508ea)))) (q (q (ReplayFast.packedGroup 6 0xf7e1ef8f2f04260c8c27b8929094214543d587311e3a24b21efc32309ee3cf449484a10a2a1eac3d687af0f6e31943a887850f521da479a8f3f0c32246c179832d02b612dc3b38c83068a06ec26386ad086204041ef4c838cf20bcc196815b05aa1a541a28c8303753cfe1918f3d1e6a0cec36f891b065a2c7279ec2131e5d3cee0ab81b4874b168c25287a9074a11bc6094f39863e3cde191891c9e6b0cec6594f338d9e149a623c42b188d3cc6367892c9e5f3cb4330866d16360cfc5814f2d8646249a795c24b1c9d236617982f905fa236265dc4171a45272619c89c893ab0d9422749cd939a26d44ea86791975311e27983650b46311a227c49b09e6113a017c09b005d35c606e83c31ae13ca634188b69e4f15bc1bc4c47894a311a792c163060a065a791c16301360c146224f178786037478b4c998936326266cc26504c6174466c4d71837635c478b4f218d063c42623c44f0f2e1e3c3c087e9188d3c7e20d83dc9e3b0cc46984f1b8be622da78cc6611db135662fc8d589e2f106c1ff4dd1885a0f0c6e847b58cee1ed278ac6cf1be91d36255874c9bfb12c41c483b69aff1e142f68d7e934b0bec17a89a49b331b3c01646f5871212c46fe8eaa8d2f0a5437a43a58f521dfc34b8d9907493c4e03a80dd070a361402c4d5f85fa12a433b83311abd3c4636787ca9e1f183432047618d9e182429287610a3d09f610b827c8e37141438d446b88d61e8238dc3c301ba106c75481b508d61e8438d4f0d81b230ca785c3630cb639ca1a0c4a900ea168c0bd83410d1d32c62d986408ecf19e417986908c931d9c096c2fd0f521c443a98cdb1832399c02c82d105aa1924096829718e607ba35bc6c719621b32027c2fd02ae12a4282867706621a6c35b85c7101220343f3870d07621a4402c81770cc2013a2e3cc650e62171a784c67909521d943b387510f521c441688c19056205da783c78d0f2d372e29b8dca9e0b0afc5a44f038a7a15343354f018b2608fa2a0c5370a811a1e2a2854d0d0e3a6a77fc53d0a8a16d22a3ce310b6914fe29f854703ee07d42da823a9dfb058c17242a785ca0b7433f82a69b4f012c6d348038cee1a8419b88029abf1a443f38c650e62357c6744efb80de166c6774ef9826a0a9a77bcc791ce53bd6255874d1a563992779cbbd16e618a45db4baf8c3e2eba778c1f503f2098a112c1fb0532089275cc5a317dd2d9e1568b668a471b4c75c85229ddf04040da4eed826a0c5a775c49b19392eee01a834896df2dbc5dd862517593ba62b785c30bd10da601b856306d21be637c872d03d93b9e2e285e89dcb15942da85418a8217a25fec6ad17f93b8e0ab8cac9dc33b4c3744ed98d363b6259ac5d716693b7e3698d1a82cf085c16e82e502ce0a9a76eced31d913b6e34186ca9db339dc6984ed7842e09d276ac6531d6d3b4e29d85490bd13b462198b269d9f0e341de45d3882e174a766c2ef1c513b2e12883189c5319dc7144ec98ada19a260ac71d18293b1e3068d36875f14241c483ae9b230bec6c84ec5842e3b0e12582769d8303dc01540d584ca035202fc05f04813afe2cd8d149d7b1b4401643d187a21f2a75dc6610cc626a22eec5dd0aa50fe623e83f880bf017c04e4ce7866e339a6b5c4a10a2a1ebc3d487111ad53ae623e8cf081cb0e240724dc18cf2370275bc5750cd53ad618982d785ae09da759c56d0fe727ac3f985e8999f0bec66749c58cc2198c4e24eb19b8a19ac14d83169d5f003411f4d1586023452756c4a902f61a54037859b047d37860fc821704ae09546ef8de09423332c4e5ca111bdd265623e847f1a2d26463fa819286530cb419489ca8df71bec4c88994999f36442398cce9d5712c43254ea9878603740da8d7107fd3a9e0ab86771d4e3a9663287311d49333e2798cce9d4f0bf425487e70e1a1a441618e669be312c41c483b5077a00fc6f84ea58662171e2e384c919d10ae619582b91cf53a8e25482fd0d2933be2548cee997732ec75182ef0b462732751c4a509e60d943328c9885bf0b7c3574ea18b5216bc4cf427d8c1609f274fc6790cee273a4d9c6630cc226ca74ec2170fa6093413a4e9b86be11142494e99818603240154d05895e05146824d29893634a2036c0e9044201b274bc15d02753a5631e8381048101b61c6806c93230ca44c84e9399e232c445b483d90b6217c015407b907e20f4015407980f2000403d468f8d1e119c34b4e918c1a36fa0bccc6d02f134a669486969d1f058c04a8e8d860a06622d0c49b0cc2113c34b83630b413a2e3418e8982c60c1468b4cbb894a13cc1b28665197535160778d449d0f18345da4e858d0619f415246ef8bae168c21583c3070a1bba741c4f706ca39326c8c4a902823642740c1cb039211fc26a85209cff0cac193893e9cfb05ac0e54e3f88f614826adc6150821352e28187310f3a13042e34b6d8a4211ec23f840d09ca07124c8c3270656264241ccb6d10711f7e33b8e3e8ccf199c3ef48eb816223aa6a4c4a91a95310624f8c409a8f056c6a44c3f893e30fa4c9c32f132517be2e285ee9a8712b46ad4cdb8952336a326c4a91a8510fe21f864c893b1a6c394435b82be0d6a101c49d1a8d07b60f682028f2b140c3ca455b82be156a732c4ab1cc927460ec89d09cf71a8419585c696af0c0c0b18b569cf317e472d86b8991b) (q (ReplayFast.packedGroup 6 0x7ec0fc83128d6f03bc6d845a1827a0642016c02d163a009c04a887b024d157e2f2826a805b009c4a9802d004e2c742af88e50d6e19842d08ae9188e27322d0c66109ee24c404b849b087a12cc282815b0cf21de4473859b0b411ade35b802712ad157e0168b1d096613dc35b80271e66149c4728e9f12ae198424d855f12a20d947418c9905d2166c04a823f024a049c1398e950c81157e25984f7012e157a473c0970d221a34174859b1002123c703455f8936198474f8505126225740ad8a390ef220242cd855e91cb00b458e84b31d1d21de1c28415074d1ade109802d805a1ada2d0cc990fce0d8c3ce8383076d00b60138953005a2c444f88877004e13c42508957162a256c04b84b5085e144c69087ad0f5e04f43c787a90326064417485a090ef1b7c01388e511d221dc47349f19622009c58e89f112a613c4250850512ae2c544988661012e12d40ad86790b661de24f8cb1d1622009c4a9802702c613c4250891f12ae2c541908097100212d44a0819305d204f470c8c9d1e0e27c258ec02d004e231258dcd0500552c662b7856d10cd2c5e3318dc0962300b401386b7118a128437587af0f5212bc250891f0cc63704747893093e32c5c2378675116e17cc3048da312a926763c88723036921ee066890a8f3f12a417a86790f3d00b6013899d005a1adc1098157004e255c333891e8d6f009c4ac402d8a1e12a40b780270dd621ec3d587af0f522c4435b895b0dbe27c458c895d005a24c46888c1919b6255c32d85a308b2254258cc7310952055c2828d750cee25543ce83c7070639b235bc0270d6e267617d891e8d6f2c4425486eb0f5e1c443d480270a1e05bc43d815702ee04f44ce89311a2230644d789570cb6257427e88ad0d4e11f435b499d89521bac3d7850f16221ea43d58731004e2674016895d0d3619dc35a8ce50d292c460138b0b92820c8448f487b90f6009c4a988c516160bec6ee8321161e24c44a086df161e2c3436d84170d4e1a0c4aa86090d9921ee5888b0b0132198c17484f10942009c4a988c51bde333c3d587af12ae1e243d484ad10f61a3c34889410b3619d423786770c9625744aa8f1b1b452c5e33b895c8eb71a0c3ad487b89e2009c4628def0f5631940ab81a310f606d2588cb1116152c564ab8c4112a12c46174866309e2009c4a988c512a210a40ab8def181e1ebc03787a90d1e242c1d0812716562c7c0648d2a9617009c48f4ae9804e25423adc75b116d1b8619986e0938b27143f84a119012157e3d4868c86eb34c42af8374938b1ecc1ef49c18116047a3bac0670ee91b8627886e0937f13c4508459f99b6197432f859e937b126c70749bb8cc2311a4d5c4a51d0512de6db83f285930cb40ad82c8852f3574015419f863e128437587af0f521eac3a88c650cf20bcc196815b1e7e3d0425b82d50d2a06ec32e819f00aa15fc14b8c730429269e34186b680b31c3402c499d8db623763538f12916b04f4711488386862c12440c4b3144121f6128831a90f7036409248798ac6081243bc5d70cc22cdc76e8b3a90eb258c20a897090e31dcc069476187b63c2c35746c58ec2182426884d30816123436247d1882a36e23b7c77d1af1155610b854f8d060b92027c4a1066219dc0ab8ea519161eac79e8314804f0c8c013804f1e3a20343d9892907bf1284375404f804e0c8c1ef804f09662884491437589ea3baa027c3230426013c3308d5f117d013e43e804f11bd009e0138257864624b2013c31f004e3cda0c4c4fb1c7e349a013c3df0646009c2a789230d620cec7498b1d0cfa1b0c36f8b190aaa2c6c330892716362c74361868308fa1a9c27e845d10ce0d741ba818905e61a2c4388b15190a18f412b41898d0619f4605867506762c2c18481891252128437587af0f521a542cd859d062624141298c848aab1864336866b089615542f083750aea159c58b8b1115d22c542dc80370af617ec1b5876f0fa1153e2a786610646084c493454f804e153a2edc4b30a41153e58d82130cd9009e353832307be0cec19680270a9e196c65989a71d7621cc43884fd1d2611f433e868110ce0dd41e2877d0aa6176c36f454f804e0cb4191833b0a9e26ac25086eb1d261ebc33a87a9067a1a422a7cf35004f0cb4191891b06460f7c01382e905fa3d1c46e402793761a9c32d86831b5a22dc6cc866106460f7c30a88791a1221d443b85a310f63a2c68488750c2a009c46f89c1116a107c6b4402789f612ac739835d06ea1df4013854e90f7288425589c1083e2c345928237024e03344ce48778cb6220c440887b138921d643a8877137221ee3be83751ce521e634188b70d4e196c6d68d990cc226fc43c887b137a1df473983710ad215bc62e85a30d5a2cba4ddc32d0646246c7a1832307be1a0c6cc88b713763d141748f47932a28827a2c683116e17cc6cc8f43064624ac30a85a3124a1a3c20f8f44937717cc4df86150b4626ec20f8f450d1e0bf446e4f458fde1f7419f863291bb3a2c46e4f4386463d0c68489209e870c8c1ef89229e7f19e40ad8f3e8bb7176c12bc3c904ae173a79fc2d10eaa1ecc1d88f3e9e831d9c3f387f118ca1ecc79fc4b71e7b12f428a4f2f89e2389e2508e269e27182c6bc4d6982ae3c4a648c1411921320e0ab86668f6f11a46b443df86460f7c263c31f12390b1e22d82c71159) (ReplayFast.packedGroup 6 0x118e37884629b03129c03a8d809817194c6054f8983aa0d426b9c03b1ae53e1e0538c068b9f17f42e74f8583b6329a2cbc3650b2d3df67be89049f0707643874f8183aa1d2a7bfc1dd13dd3df60a089129ef7037c38087369ef312bc43348b987aa043445c4f09872a0272324cf090c913dde0ee802c9eeb075c7b8447188e23182784c1591e111ede6d987bc82e305c43db440782b2101a0dbc331036d380e2588e031b7d3dce18181df06a13dc60758e7c8a9f0c0c2a74f6f870a10842014f6d893633e6330867719f138f61258ae3023209ea6cec1e700591b2e0ea83488d1736745fc43ab9c7a1b2a0bac01901a505c61d5813d02e605d434581709ed7057c6a74f69872a0d942168a7906f62c7a3f0c4a50cc21f827b3c6d706953d9618983191ec706ac3994f6184961d3a66bc15f03a6335a7afc36516fd3d763d489bc9e8f19b45e04c6789ca13541b780cb07e52abe0af8f46955b07ec0fb82dc8e9f06a43538318849316042de82488a5b0a3c63a8c670a5a1d3a50eca1d155d1aee33b86ba943b28741d08aac9eb715942f44c4381f21b3427184e70826123c0e648eb8136310a13ec21704fa182c475488d8a1622327acc661114929960ae8a649eaf10e42d18b849e0b069c0e24bfd97fa300255fcabf05863c1259ec2c116790abe1578b489eab00ac0268eca831f073c4f04183831e060c2494ccd894a10843bf8711199a1a246304f538f121cc4402846f0d693d4612d83129e9f10bc28b4f4d8daa39127a5c2f518253d260e883489a8312846a04cd799ae326a69dcd3b0aa53d1e0e984b31d2606540e3417782b20bd40bb4de99bd21b327a2c485089213740e683f107ee01146d94b158fea2c527a1c4f90fea3bd27a0c0c7019e00aa518c1c714620732649c7790d4e1a0c18c8c93009902962dd80a493df12cc29349ed93de27b42494b438bca0fd2568cb43057e0b041558ad096873d0415682c316853d0655e82af15891d060818a768e731ce43a08249842a001412445358a6a13fc1db4f3f82d635e427381cc9e7b185479bc0f911c13cd60ed811f199131862538c609e6706940e24f1b83be326a298c1410a62080a073c161039e039c0e2411f823e076c5dd48018642249a08fc097023e07d40fb83070471047e73781db012e341408f8e9902c20c1c400412f894204ba785c6630cf23cba08fc307012e076c08f8d050322051c2204f078cc63cba584c3c3082e175c58485169dd7075c6284245848a31fc38549b78942168c28882ff0d1906560cc819500b600ec4db4b959dd62e543108b8c9dd718943118bee9dd3057c0e881ca932312bc0a389909dbb10946e740b3816637a2238c46908e20ea2614c1a90d4e30a20b8c4a708e205c41d44ec183be0c925a4cb4916860acc5cf4b4985520aac5a4473b9b9e199e39d8e7a88031e24398840085ef0bdc3334d218f1231946904ebb89de10c428b4ea58266052274fc09b1d553a5619d802c9ac300341844401880610042378d6096db03b45b681d709a21354206848f03893a4636a8e4a8bc31b442f04d998f561cc473d87af0cee0564197812c8973109474887ab1b3212e2749c15f03a6072a55fcad505822afa747c1db1d1d0d36369834c83730cc43988c6503713a463c48c651b4939b63c68465080512e628b8367097239b26e7c4f10a2d1bee01a830886530ca437d4b6d83ae2db26d6c67f1b590f8e1f18ee8880f0bd42034c25894a3092523c499148d1c7e210871e9b1705946c54d978a06373a2cbc4150b2d1786671860b0f961a9432185e119091b2e6cb86ca9d070f242e74e1982b63862736c4691339366625e8516933b03744ce84009903185445b446d81ba109428b87ab0d9a31943c485f31b3106ee6408e6c837306e40dd84c908d939e621b89b0836f319439886b90d7613240db4e6d8f56145a023c04704192a9e15b86ae844b0a6c1124a7594ea042c5534e678892111c1524e3f8d7611bc73c4c8b8e1a1c4463287af1915338e3688ce29c471ecc1d88c8b9bde12f467443158946055c19c867b1336322c25e83149c3319ec18a49bf894626fa4d2c0dd1a8d238e0ab81ba91b7269446d82ef11c5332e2508cca9c1f11fc1734dd785e60cb41a24db9888a375a622c5e507ed1f260c2823e8bb310ec1b3457b8b4618ba2abc0851889067e0ab8e66810302040cf443f8d1a155c2dc82a90af6176421f87c8987b0bec33b84a109e230f26dbc3c7081d32d62848cb49b630f1c7484d9f81ba367a45ac4a10b46272c21a87af116a30926cec6ad17e90f9e1f3840a81e703cc7604d999b3210946ce4da581ba36746ccc471080535a6330868c9abb1854695c3c71b7d23ae475827699970bec6654d2181ba3692688c4e31af12996242816114c9066e0cd81bc99cb166c3174297809a0a5a64ec5f912a9305617a840718291b9621586e50bf20f0c1c2878b1b0e130423a4c73915a11842568c7889db13b40a086651ad5317610b8238981f15bc4364377895e36f422d837700552cbe02381509107220c5874b1d9d32047a4e5c43506cd114e2298ccb097a272a58ac45b1a5622b2588c32d066224fa574c24b04e927c60ad832d0375273617982f912350ca6198832891cf04f422948e58d1618d2040c2f909420cb47a082af1e7d01b6040816d00d921ee30a89708ef3))) (q (q (ReplayFast.packedGroup 6 0x100e17483031c4e19e441f412d803e009443084eb01a206c442b80fb102a12e42f98c391065046e1e9851509d6034442b84fb100a218c08d81df1b723044684852301ba100a08dc515100a218c06888570a9615144108f930952055c36988650c2e1a6c6b3811b101620343cd878d07622054213812c8a2b212c191883a8a2712cc0f1415586020d22096c8631b3e205208dceff0a0220d44318865109e17e433b8385041a280423a40d189d6046c4178515025a3e0c38781d702aa0344226c4ab104d05560b5870f0a1a1a9c341800b0a3a3a6a068c85702aa03440a98017003e02742a6853d0cd220a422688a51126223c20d8a66889b20ac42941558a9a14f433488570a96151430b86d910ca218c00b802902960d742fc844d10bd04b60aa8857105e1454289847f025a274441386868807219442785f908051a1e4318821002e00a4012801f00f612a400b8029004a007c17a8865107a17e40e4c6610fbd04b6096884a82ab20bc28a85131f1e1a1c0968799109504b60e48f8f0a2a144c0aa812c889b30142268be683933e3c41785150a261a1c24881a903911a1e24881550d0e04b43538cf10a363602096c82110ca005c0148025003e01ec33b8323065e127409688088a2720bc28986a713c6353c6c0851b0f173e446184513905e144c4f1868783b2212a289c82f0a1a1a1c25584b10f16075c28e854d0a7a19a442b88650f8a213c20f85128f8b2fe45e98661065e221a289c51308421f12201c3851aae202c3c684030fa23dbc20f87c59036034440e478b93c620ba28ac82f0a1a057c2758515023612cc67586868237046c4304515905e13ac08d82911e5621ba106c78b1012361a08dc82f023608340e882c5860e0d22106cf8f1086145444481a9110a0d7400b80290f8a05ac65c8f03104e052423e846109a613f461b888b041a0d1c65f8e4e841b14f400b820d17f22b645a882c510751f1644481d5035222143e2824b102d208e1068238902f0d7400b854d00523c0c1528149063a134c23047c5904621ac43487c5102d22264f1847f104e2eea442c515095a209e1ae801700520524781845e8a2b208442f84ed1075046e417811b09d73e3c421411b909613ac432851509d6143c2868857104e12b408d815f0d0e1c3c0e789ac8237046c3d583de82370d741af8731110a2224387811b197122261ae869b1aea1f9444448858e62143c0f5870f002e00a4012801f093a01ea413c50f09d6145436d84a110ae005c00f89a7102a10941b387ab0e6228c40f5809d0e1e28b424e882700ea2212518c4a110ae10941b387ab0f1214340af84af1da21a1c65c80d9109e303442949a78a2a13ac28689a702be12bc0e7870f0d0d269e4278857083a26c43d583850942143c33b81a9002e00a4012801f0ff628c40aa8d4b065e01ea28ac9a71096217c2788677094214546a087af067a3d724d3c4eb10c911362268ae089d71a9c6c084eb094214543d787a9134e20fc58b883a934f1a9c28789a69f2309c43a7411b82360eda4d6cf9503d52066369834a900b13ec68580d08c9333b47c88f968a27106c20a881888df0bc43244467882e13bc233846f0a261ec440241b7936206dc3d5489589de0f0c4d68f530d6a1eac2338512911324f444a872911113e5e1ae836109f60fca4f7c6d513dd17562ea83129e571a9c7958d809f2b12d41ae835f01360eda350c6a11acd3e4e6838eff109e20d420f8bee9f2303342f54f8f864220ea653c307194d370e0ed8303194d20b620d8dc29057213c1ae8f8e90530d744158829105a3e3e20a866106ca2f72788c47d1e21326e36a8c9a868b09fc1a2479f82b21e7a7bec1d71c9503461ae801706c20094068427d8d0609f25a1c0cd16853b4627e8bea9d1f075c1094e5b85d21552068c4fb07e203441f9415386ba0d7c0a940d18bca03425a4c27303992cf65a48b3d056e2d2238dc1570e3536e64298c1110291e063c088769b0314340d48db896af005c014815116ad35be27c8bea9ad307547b8470185f635ba2eec1571b01037e2f185dc817b1bf438080bd0002037a3bdc4990b4635a21ffc38506ca0f0c43b877b07fd27fe37584671a5d1e864ff87a09c7f07e40fb80eb04e9309e19a8c268e7b0cd433d873d19c1309e61389089983075c61342458afe0912324c27f065e1c7c66042b985ea056433c832f057219226c3c385083e17e472d8d5488e303e469a42cf80ea168c21c8c130fde1fc43c082cf08e1067e09e819e8eaf13941f8473d8e7a1d5a4f2c9e505a11b1636786c48eaf0564146875699f319fc14d82e0985312bc7474c1586062b324f0c15718291c7e39887890bf2109c71f44cd899a243468489e11e9a30a429c890f122e1c7c44d4cc98da60d3a4f0c4cd13c2009c48549e192161d7c4f088ec88d71a6c33b8419078635d42fc846b1b0d30a66848cc88ebf0c7c48441c581d60712235c46b100d1336266890c8c9319241a241c998520722266c4b10a42133430c8d090a72134448785d71da2226c59384190ed62442266c4b10ebe242c48b8e450d9e084c29088bd12320bf42548913004e33e4476832f099a241a3afc90d117a391410986d50da6244c48b89191efa1e5238fc4330bae2c9a261c71f08ea130c3af4f8d898611d27c5c79d0f2627526c2c0dd08420e140ab8d8518c1) (ReplayFast.packedGroup 6 0x134c18182931df2221c33688431e46250a421c6630b462edc15a8ada8a9f1a9c458891d02e2006c461874b12960d6c4a6884310821a8c4d3892f0606153c149858d1df2267c2b585670421269e33184f10cf20bbc4db8e27128610ec484811f11410d6e36886a709ce0d6c47988e7125e370c76d88a10be6182425c894691cf128433189c51b8122c645883210e9624a447383df0f5631946d08e8b1235239e273817111620d6c19088ee9163006c447c321117d0dc61b888be8e9705c436984d31e36006c45f86a706e30c8446142a3830e2b420b8c88f0546247a00dc6a30d4e1d2c34188b1111e0dc448f817112521b4c3a58edb0d0620ec41b816f0d46134c2858deb0efa239c2558889003622e475b88b491cf19b44938661001a2f023a5c6a706e22474447891f02e224a44e888ef03461b4c254816f1ac2246c17a83330e96249c3308f468e971a8c26988e711110dc60b886a706e21d2c4e889a68e9705c4353874b134f0c844a548b58602378a0b3c30102cd1d2e353874b0642252447982fb1905224e19088f28e970dc41ccc6d30bfd0dc644782a38d4e0a361908940828305044ab4171911e1a9c58586a30d4e134c14689a705461a0c0b888ef1bf624ac45888b5137e248409e889282e30a8c4d3828d09e21a8c35384e709a63e040b5889d07be1ebc3d4877f0e220dc477c82c7095a248472d817086e305ac3a5868306e20b841a38eda82e3128c1cc8075086e05c2151c9a70d4e247414684f109a6246c0ac82f50dc223bc15181d507be22743d78399080e12b449046e183461b82151c9a712360bd433c815902de0a3435184e709a60a8c0e3865b08fe0b1c4d6c13d1959269e17d8663051a13c435186a709a60c841ef8d6b1bba1ebc09e892f0f520b1c2568943187e37ec4a644ed86021552151c4e709a6071c3bb847f00910a360b786a30d4e053433684ed05461bec4d3866305f623545cf8939051a25224d3c16f0df61a9c35182a30cda2474493891b05ea19845cf830d175113b6336869909da249c4d3866109e20f7c3d687af0bda1ea4357868f0ba2166c0068bc10da23bcc49549a78d4e1a0c35188b089db1a9c19084ed1291235617d81410cca2b5231fcb190c7e22e62b4856710cd0dc60b58b4905cd006e29b84df09a60124433801b02620dc46e948b185d2059a449c4ad058d223e3538f3891171984493488989560b1a443c4af058d22160af81d3038d21be104826304ca179c069486b82d603ac0e64869878e359467d485786462412425c447088619a22b0c90712320ce447642058ac2081241ac8b11cc512162218449090a11dc0a88196905f110c2248b2e8b4b15742bf85a48c9712d404d864a905b0d94490482b873e22e2414c5090902101427442af855e2cf2108cabf056a0acc15b8ac483e3084463f81f0825319fc094482795f62be457e8ae514ee0f541ce8356904706a46ed481d89e2128471a8d56900b19844ea45e1900a1782324c4f50c910d5e01b835682ef12a40bb45cf8d4a173a2a7c1630a9d206e2558f4286d7158c1b5481784ba2352408ce7100f5201667a807a86ef13f41bb47e586023782372c5030dc91f4621a8c248f8b109c6cf468788363aa2324c49b1c99174e2548d9488a7128c229455f819a157a24fc49f139516f619889c886d700dc1b545a18d6a31b47b745238476062c11e451584423a62275c22305c912463548dac88eb0d0c315828286af158c1ab81ec880712cc36f42818b7a0a041234093847208ec04985b4875705ac1534393872a0e4a1aacb39165a187459b415393c6124445b412d8c2a03e41d58c430d7e37a208dc61502be03e462181cd091a34b2068c54b0a7a192203dc35d00f62184068865b0cc239cc42f40d18a2a054c427811b00f62184429835d002e153401480250a7a007c06881e10cd639cc59083651079034628a811b10a6215c0a9884f082a0e14068807b10c204b44108157095206c42808017004a007c07d8815013a037403a87c7199a276423a415380f6218408d885301a206c442b854b004a14f400f815310c617a43cd84190bae03ec40a80dd156104b642980170a96153401480250a7a007c0ef8d6f0b3e19a441e8b57107e19e40ad812d109e054c43185e9166904b624d843d0a020e147c5407b8942215c28a811b10a6174c3d58789082e13dc068807b1042167c201812d109e37445668814825b145408d885309ee01ec4108857082e167c20184a10ba61eb43c7850f09d6005c0148025003e0d5441e812d1c66076c04b85a086ab2fac26984d5186e20ca03dc8570a2a046c42984eb01a20d740b7852306aa213c3f2885306aa213c25085d30f5e1ea427b80170a9600a4012853d003e218c2f48b090172167c60c807b0602085c04c8ae31045167e331883a86ab055c0b784a10ba61ebc38887a90f5a1e143d5881106aa3104343883f0cf2377417a859f1831148e287811b10a603440d88857004a007c07d881503ca20b208dc51502362184068852307be1ebc388882109420d743e2865b0cc2217c27e8461027a1a1c0bb883e8f8b145408d886101a2148c1ef87af0f52208400b8029004a007c60c807b0d0f0f7c3d7871110420c044ca883b104e39ac66545238a2a046c43084f110ae005c0148025003e3b4441e8661025a39bc427841d159a)) (q (ReplayFast.packedGroup 6 0x11ac4b883891226092c3f18c331b7e14d41398267184227aa235c433078603746ac8d6681af23f403888a512f2066c4a488cd0bc2258c03a80d70fca25ec2d1867719de0bec49340d792c600b44b584330b461f12038c19b129223f42f081e100e2258c62884d509a613444bc802d12d6175c3b58c370a7225c2038c8cd02ae00b44b589790856233425385e103c233244bd85d70b4619dc372862f12e217cc0778d3704f6048c03883cf0496035a0cdc8fd03461a7c016896b09ee23342f0819b114a1c6c4b8846b12f21b143dc897a88d723f445286bd03461a7c016896b09ee233438d897102ae1784235896318f60e2470184d1081a17cc06c81b50e46203c3d0861512f51e8634f88d688d711ac35ec8cd0bc21b4c42e446b91fa068c34f802d12d613dc466871b12e21ee46a8897b137224e20cdc8fd119a055c2f0802d12d607840cd86d51a163d3429384d109a611ec2358ce312f511ae0d1869f09ee141419b86771a621af4403897110ea0f0c3d0419b8bc2078447e81a3005a25ac27b850512f2200c7228c510da613444bd833708d6066c7868970900700b44b5897912c610ac46684a70bae17840f085a316321b4c4bd8c5f100516b62f185ad0c8d05d62f086d50285003e0078174902f18a4592480183b22eea3f2c6d31cc114e620c8539164d178646689770bc2136c466881712ed178649c8ddd124d14ce00d8d1a89b720044a4402d97760f4c01688591316178436a84db185e11f4678847f12f600d468b866d124e24e433185328fc7138c2728c368bc3262c0f088a503be0f4c01685e1119a21644bc893905ea35444b18d07006a1b4c4bd869b0672351c5d3810916d117864c581e1114a077c26d8cab10be23344bd897909521a6c33b8035042e1fdc493829905360bec33182cf0fc6258c2f987e504ed136e4a4898b1352262c26d85e11d2225e22f0c98b03b2237c4bd84db10b617844bc45a18bf2168242ec85d12f526e63418dea89b7136c4c589a989f612cc0ef852089b700d426d881913170f4c01689768337233447e8c0d02ae068c0cd48df919a21763dc88fc8f8b233447e89630bba25c226dc7c506420f4c01689c31352271c46f8ce10cf60cd4404880d0f520ec426d898b03b234247a589b88f8b1f14190885c981b339c4bd485d938e237c6b487b913151f1645283210f8921664bb81d911f91f161e9802d1386271c46f87b91316076468489b90cee317c167402d900200b2325c4d309c60fca2ecc01b19c510fe0b584ec805b143c4b5802d12922f9c49c864b12ae128421f89790f8a22942ec87ab0e6232cc4bd8f1d1aea23f457b89708f8b143c5f3893912ae063c47e87c50f561cc46598f1d12f51f166e7849f0846258c51a8970887f25245f3893910ba216430c88dd087d192e016894917ce24e40b18c0d114a128460f89790bb21eac3d78c650f121ea432584ed12f5192e4bc855b11fa19dc3e289710c961a3433189268c97166c2d1864b12c5307e4a4885d10b218646fb843f92f6249c1ef87ab0e62355c3d787a90f5a17b43d984f10d3619dc25086630d5e10fc6f24c0d97ce305449c4be791ce249a38fc4250cf60cbc38f8e370bf21eac4058e6d0bb12ede0e7870e8ecf08242d78de285ff0bfc3b34b3d8be63b0a43dc2b505863792209c41300f5013e63b855e805b143c59e8949176e330c46689570a1e079c47e804f005a25ec4528f29097317cc25c887a976f233440bc4a30dd61ebc3d48711176e25ec493881708e6174a5dbc6770ba6249a40bcebd12f2217c33689270cc60bec347817b1226166c037803504823bcc103881719252e7e0f2834896cf177c127826696af031466a4b518cf20bd47564b4981f209ea59ec92711ce24e2059c6a7016507160eb8cdd09aa149c23f81c4966b183470140b38352143467880b318612c665f78ee517e9207e135826316323b9a3fcc4f90956307c45c87fc8e431a6c33d815b06721c8440388090bda1d4c3578aa7103d1d862fc869b09ee175c1e18f530f061fe43b046f989f632d21b5c6f906d52106420831f108d2cbe263891e91c3183407688e0828305044624b21885226c2585c60d11c12c2626a831a95ff19e40974afd83b60c1c6d74ac786c22b1a57cc60104ed2b961af8361081601ea570c35f06c2362403d45a78c0e169c3224adb83f2180256cc6430b0e191a563c35f081a01ea300c60d00f61802562cac7158a2b22563cb67158b0ad41548ac6957f0a7417343bf9b660efa4e0c0eb13810eae10b83aa90cf03e403d446388c6219a558c139035d00ee0c2803b029128c6088810514e91a063088681116d16260108588942b0c4c69983189403198c21d8f2e8aaf05842ab49d98db2149235ec40b081a17cc06c819b0d7918be6b68cc70c5d27560f08212939718743128afe8167120c05949c982d636d23fece730ffa1d321d3c4a70efe1c446be83a6934f269c08481111429269e5118107153d22c657d8a27021629e2421c4fd19691d2e27e8cfa8d4b16fc7ad40a5814a0a1663e82848d47138c2698c550a411a76024814c8a9f1a8c352877d0d390d6e0fb81f904ed0a8e0088d4c85273adc77b417185460aba00dc6a7003605c43a588b1123a230c4a5835b129a0a4c4d3892e8527153c35388b1123a05c400d88c30e96252c1ad894d0d46) (ReplayFast.packedGroup 6 0x1c619d807090ef13e4444477181f201ec6d946ab8d561dc21d3c3a70f5d1f2e2f280cd188506560af81951a191e0e46488c7146a232a380c959004e23fa31fc1b11b390f16305835b0da2182c67187cb078a134c31f46658cca1c021eccb2307b22cda38dc71b0f051f1e2ff802c8bc332e42f0413f827e3c9c32345978932165a239c3851ba235c43c68473101634ba389c18516291a2627f8a7c82e739cc3a68363027a05cc43b44c3870a1294282815b0cf2130c3e343af85f614c2194c329075d177654b8bd3021e2df20b9c71302e514061c284210a0212a40ab80dd1b0a17743e386890985273e03a843914d926d6612895a932f13d463646138c26391a030c0610319264e49688d3029a2352474c6151a22102a459c8b311d1263e5ab83f491670bec4da48ab913a0c8445048a5953229ac0858b8a9133042c0888a8e8b7b22ac4528899190622ca1d7c3af132e273a1d7c5bd131d039607283ae877f1ddc1df498f9326263a651c67919ed3276198832f11e1326e19188be992f109c6cd4c958fb618d2647c3cb018e200a646c10f147531fe19c8ecc8b2f13cc2cb4a13821e284a63ec1631d1931b627b896a940f04240878a0694e704345394967885a259a633c411081e11ec26885208c7f11f431f4c5f82ca3cca62ac64f1d6d31461b68c628fd7187c209405d80ba1faa3abc4d50ead310e26a8dba8a570f94295437d8a9a0d8429a837c9633234c03a8966831b06340c084928e9731e43a58c7693430a8432c47c382ae0bda3e0cc1b03991c96173867f0c0103062c78492817f2c641204003817e000c060406381f6018c4d045a58bfe369a031c06301f5092663a82488827325c731437d86be104a10ac39506f900062ae857f0b4a1f043e1828f0e4e08540008c088a5b14b439281ec988315bc6c6462f8bd23d6c3174be797ce233261cc28f191d309664e895c9843308473f894f065e24ba610c94112ba0cd44984c1f8e7a24a2609cec701de18342088c0d89a211ec28f4be79eda234a5ddc96f06ca259a5b4c6610c052cf600d8ede9347268c48b4b1b82923a947764b198072017a4bcc7770755072e2cd88b4832b06540e548ad9daa394215ec4af05790b46026802b18923b2a15ec97911590ac615882bd05a1299619c8e1892ef110c4bb4341859e11cc1a0477f8412378a3b0cc4914c918ce20c87608b4319fc14d8cf28753101c404420d8b46129421c86770b4208341c286330efe04141d4434f83b20d3a1d5c30107552c2e1078b3c8d2b390407c8e5889d71a1427543af8fa60eba179c67905e61a52557c44104322ba23e4c1a91b6902260448b1a874b061c3e4425988720e920d3c60f034e096476b46338b4618ca1bdcbdf06f62a6a433ce9310ce2aba533c1d31101291e21c8a468c6717e431987d70f121cc46c34a659c360c6240dcd731035225620b889493df2b9464649e5818a31c24e9c6d11f1106661af8198938f077c64d484b8ada212a4e1c1e11d21255e2ae8c948c0700b44ab45fd8c0617f4304807b0aa526e62678f449353112c7b442978ef20a5a3f0c48b14c9105620a87e08bbb10842ee498b89f212ac1358265015621c21e6c685079925e6329888692ef02b4438493980ea108400348fd80662be21e6c48d0cfe0f3246fc01b1e2501ce1b6807290bf306c42f48d781f22c2a2a7c3c311ad066629e854d03310f162a783c48f171b7c3c542238446037a46bc4151a7d21f61898e11063121d66bc8aad0a6921a621c8a6690bf06a44e98db490bb312469d485b828a051c6d945b7882e16dc3d8851690b3051474b47d599fe1f521ffc499082a0ffa027cb431a12013a401c4fb1889200603d84408fcb1834693402f896a00ba3e2c5e51c9106663008361194601ea03ec16100fa06623d0c4fb10d11df607c8db68ed706a461b472181f23daa0b6c16d0fa6013443e471b870a10543c48d228dcb1b3c61746bd8bce385a34fc4fb19f518be2b783b88bc3308c15245398d0639a229ac61500f61df226dc5e30b5e191a25fc5e50c8105e60bc8d568973086c57c44a7840e38721a6c75113c90c0e0b5886b01d601b463387bc83e7070427440d78a0219e417a85a3083e304c1c287e70f3e1e2425f40718362078c013402d80e200b447e855b09b500b6016893903e625ec18180d7135e25da06bc0d713de01c20f9c1f31bee035a181c1f301ae01c40ef8977135e37dc4bd402d80e20c0c1a4807101ae07cc75e897b09722294016896b03be25dc218881d0be63b1448941f392920d3449c84b9114a035c0f984a71a4a25ea253cca700e107ce68781f2869b01c418180d70a6a25ec19b84a706a61b541a645359bf6035a25cc07101ae12e44bb802d12d63cd44b1842913621eac3988535127228e44bd80351f0914d660a80708973076c4f741f380e200b44b581df1d7625da06bc02d12d625e42eb84f700e2035c17483031272249c33c86630e4215f44bd897703be332206bc0d7127207cc4bd83390692129e03881df069b35044bb41f381ae24e41a68be712ed035e26d81f3114a01c425380d70691129e6558f29097225da1a6c07103be0d32235c1df069107ce5668070833707cc132417582c2066206bc1df1ecd01c62f0880102ea23f403888a512f2066c4a485e1005a25ac06b84b102861b4c4bd869b006a))))) (q (q (q (ReplayFast.packedGroup 6 0x32a4641834f09521bac3d58731064220ec6ab85f3042e0eac3fb8277053a093c3b38552854f06540cc8979004506560ca81998236008c047803503323d242788c53187906660d480150cba092c0cc876b0d562854354801310de12e42a9402380460c3457f40238046046c186833502c6128401a8aad09d60f7c3d587af042e1cc43d482e5054e19d433f8029069e1a6c50086b50cc617cc34682770b36093c4218de2869f329c4a743358d8e320a186c023032b023c01a8cad002a092c6f3821705363b0c57c863b0efd008e08d808f006a07940ca8023194e0cd46a041e5927623fc4bf892914720ce463f87d105de2024252875312ca33142d98afc832b046c01a84f10692092c6f381e51c9e065441f893f12360f7c25086630d361eac3d687af0e6217b43d4887b1aae1abc2ca85f30ba200b47618265057a086c10c813505a1065627888e7094224b44cd88ee823732cc047c035069e11b40d8808f02362df465481d107562d442548c2301f206544be897f125225cc17d86630bf21f7a0cacc8314221eac39883210d4224aa08dc08f08da0d3c01a81b10dae0d4465481d1023624ec4bf8c1f1295023e236843f08da0d3c01a801b011e2bfc08dc8ab14221eac3d787510f521c4461e888f1616056433c82f50619023e01a81d11dd2057c08d877701ea23ac03d853f0f6e0654047820708fa34f411c446d89861b5c6fc846c8987130c0f289ac89873a2c236c34f15fe22ac479843b0b42373c3d58c65162e3684612434f995a092c1a7874f0dad0d3e6568035069207943a38cad0dae229c01a834903ca13646f3824b069e1a9c61b84e1035611b44be88ff12761a9c4948e851eca0bbc33188b70c2a25cc06e842709862aac4b284b500c511b63538c370356229c6f384f10d4e3a1445b861511e2239c477846d124923c6478846d126d229e44f88a711ce2272168c7790412081c16848f391e62532659c6d1195b00d41a54b5196a222a2654c5a103a20dc22d0c89311dd0b4e01a881881e332e407a80f1033200d40b584eb155a16846f3829905a52d4645388970ba62272508cdcf0dd610ec25188d09403247467388ee85a7092c06f802b15c6010c132428b84961d44398831305160b4a297c52f123926b601a8348925f1a9c0268318869f1a9c008412b8cee19845088d3080e71b54095403580e60d3c01a8301001a275447bcaff0642239c49748f3864224aa350c92d0d422492363c4f1064214be496852f11dd0d3e1a78a008d2b230c4a789e111e50d3e47b8035060e0034039832109f212ac17488c30cc612a433c81590d8e253c4f087df11e617cc0ec834f0d2a1b544a385f912991b1e46184f905d21b4c00d86c7135a2d4247bc8f7140301cc180800d064224ba47bcca9140201cc47b8035001a252c6568861078932a60398ca8995b1cf44bf4a0180e60ba41808a0106420032500ca01129532a618383708047253c4a5892f135e23ca00ac023002a07d40fc8ef101a617941324337918624bc702891c866b0cdc19a88f0994f0c844964ca3866a347c2348e289907230c4a785d31239280650088a098a70c8448d88bf125a128c6294c3d925e3096473891c940324bc48e894d0cf2280258bc92f16170c8448d4aff92960c8449449c589e22bfa4dfc4e509aa0fcc13083f0927b3b4c6f641c9805a234c24d81c89267037426149019eda24b2460cc8519e106b60d6865d80421972169c1590cf60b4a16fc6770d360b7a169c2d316161ad216fc66105be26f22e9c6770ba50046012801900220084612444181d21104105ce99041638722eac4f71ce901ce0398035060e0c04641407380e60c1c7b0800d06020ba44608d8312fe24ec46784a902b2198c58b87df0fce17cc3a8824b0baa3b0a460c073060e00341808f611b0623dc46085d3938a174a47bc8e7001901ce183800d060201cc1748495117623c447f890309462c5c33184f10d361f7c3f485f30bda3b0c357824b044e344a24ac7d1094212540ab88e7187a24fa3e8c97f127638ac467449591a631fc46040739bee125447f800d060200d417488f1120219e433184f11e0e26dc2be842311ee23e447d84ad071201ca24ac6a7060e0034180803505d2092c6368e4f062621f40248655092a12b445b85f30c2a1f4449d897d119e259406b89728fa332444df88e70dd604f449e89330fa21eba648c8e71181320e7298de698db092c61b8f63062501267288ca900913106727820718e63a943b64c258ef23d5238bc4a302ae1c5c6f7437d80f603bc1be4afd81363802061c0e30186048a03ecafd012a036403e8145163903961c48d4301c92e2e2b2826497133a2c45747479d161b5a1bec53d06f917de1b08d4500f5039e2fb839119bd02260d4815f039e1d1c07380950111066e0cd826a8c37186c5c44b7d8dae0d425abca2d160a042c53e4a99841e2a62186ca99041e236c18682d296a311f433e82c6868f0d1c1204b159532083c46d48af8a1e1b5c6fc48438412154a32ec251142917de2218842825f10d42d1812e8beb355c6ec85f70bea197c32e88ae953305645a84713895e1c4a547c2fb192129ae5638d8a91bb2b1c71048db85ea328a46cc8d911b509f646e827c93730fb462041998aa206624d4c445137102f605080bc91130f4c4d445b789de16da027c213009d) (q (ReplayFast.packedGroup 6 0x13342528907123231fc4824199832a12ac27c8907117a278448c419590ae0e644854047808e01f20b4c3231255059e132890a823f2e545cd8bff0c5a2fda08dc11b170a2e3c30e8b908237046c3138621172d046e30d8b8680fb2244312862b17f5011e311862d17e100b6023802d0046305c3d6878f00fa22f4101890480fb008c03e8e8b123101f6023802d182e1ebc3d484970046241443d859480931a6c44a40478046011c48483211209011e0118301023e011c6148048808f047c03e83011bf6046c2878b9f004633fc1808163095e33e40aa8eb708be06140238d14823f01f46fd8023120a24641ef84a10cee198c3d787a903961a3208dc0230ab6241448c85d3117901264ca803599fe00d42698048808f33fc11585af07f2011c22d845f09aa159c758407d80fa05ac27688ae81872fb43568be880fb2e242788023120a23b445e83df0cc60bec38b87af00de1ea475f868e8093329476a845f0faa2c6a01accff08c5008e061807d125200d40118d69006a030c03e8167127500d6061807d15fe012403e80c3006a1b240cc81e4818713c40618023032a24b408d891b023e35a4297411f81860654496811b0332246a08dc0c3023622fc18a811f11dd030e0248023034606b444981d511c201ec3bb8e3f1c7203ac061839702d22c720d6c1a3035a046c0d88334835b01240d1807d1bf623da0d1c11f006a0124364811b034622ec2e989028347066401a80490d9201f408d8494833300d45568049004632b41a487e31bce3b1c14c829b00f60664300863908822b8c28a8ae88333379c14d8ec3044638f20caccb30091059e0118049006a274c0cc897e823f008c01a86ca81cb13f47bc4049804600d43658048812703bc4004049806a01241a5407d804607844d64049804600d402481e10691012601180350dae0124556837d0dae0124072807d004600d41a481db003635e401a8aad0d0623bc49488bf123a0f7c0ab81a30f5631940da80d90c22059c27682170a763a74103809281cb1b5c024807d15fe006c6bc85f3004600d41a481db155a1a0c250832109e2198c1ef88c3129a35ac3d78a8f05f604f43d4802d187e1a444a180e50f46251c233894480fb006c0088035155a008c61b8de703560a6c43a844115d20884105802a80931b5c02480230aa20df2024c049032a2bfc0118035125623bc48d891d106e13c40ad81a30cf20ccc37088bf03b6047c4908511136e1eac3308c65005a06f4257807c832b012447b411b8046076c4d640498dae006c6368023006a0d240ed86d7003601244948035004606b43bc8211040e30dc0d58aaf0099012601180350692076c36b801b00221de408d8195186e092c34084d5035621f402483970a7612b462b85b504320b441a34195805a246c6f988be823700d4011801b0692076c0d68195023506b658d80c9094d065601181db003600443bc80350422081c61b824b0d0213540d5804d188211841cb821908b2318c11f411b805a053446a8c9081832b2c15982b505522af205fca45055628ba04fc6f10ee609aa047c4bb14c9018e10b8af8804700d40118063011e13e425587f70692077c7288ed50ca6378c45c866a811f018c6fc808f005a008c01a86d30cda26b40ef81d9029a264c1b888d5123a1ee4477408f80c632b401180350692077c3bc86d51f0632ac04782070496379c10b8277053209d42f9814d0cda00b44c9869b013e235444e88ef125620ec6aa80f310162034492878d0762109c6d2409f805a22fc46881c9056a1e52047c08f017e092c04f8264817f033c70e409f8496085c6f186a504ed023e047824b042e31746bb8274811f19b40a6821109221de441d824b042e378c13b82650b7e377a031c023006a03041a981d903be046c04780230182027c01a835303be13e4255811b03b2018c05f409f804600d4060835300c6046c0ef809e82370b4c01140c180c6008c01a86d30236027c25584f90426076404780bf86421a5458b409f805a19b41a481d9013e00b41908336811f023c49640638046018c36a8cac80c726b408d80230a0e00d40318cad0fc6092c6f381ad0a3a146c7338e53018202fc1048207026e034c1338ca11da6384a09bcc7707e2098425b40bf817e098a060c507018208245c540c18b6a150c73382a5026e151a031c023135a076408d80351032141c25887791bce06b4733806303a20a2c1048207054e0654015821b071604dc0608ec2854f0d7c1ae83b48517379c729814d0cda06b4125823b04820844132826304361a4c2f3828a80c7379c729814d0cda06b412585ab0b62018c108826504c60a2c49e80d2851731642ef80cf051637346fe819500de21fc4398d4910490a2e03d8617032a0864761409f811e264a031c5ab1bce399c0d6824b0962141c10382350456027c6b18ec304ea0e24031408f923622fc145808e813f16c42d58de71cce06b412584b10a0e081c11a822b1d8609d40318dcd1bfa0d740ca40638c2e018c2a4809e8517246c19c88ee83a3021c7674195835a05d6624804d00560c5c14f8760823700d4235802281e3020c0ba408f9b5220243d487110ea62c52011c0230236023c0ca897f12522bfc0cc80f112750666331869b05de328c4a5855b119e306414587e6832b046c01181b1011e00d40cc816b09d62ab40ca82a703a2) (ReplayFast.packedGroup 6 0x4bc4ad40e19e0a00aa065c0cb01c105ce1478248802f005c0b94175802e05d2079c01701e5039e00b80e685db005c7a042e3802e2302044c01701110b4e00b83be85a3005c3e042cf802e1d82162c01710b90ac600b83cc8553005c42d42a7802e1af20b6c01702d90a5e00b83028517005c4e4427d802e1f22134c01707a104a600b812881bf005c06f4267802e306a132c0170fc1098600b8c9284b3005c14b4255802e1dba125c01706ed089600b875a8447005c112420f802e3a82106c0171be1082e00b87d2809b005c02640e1802e0382101c0171bbd07ce00b871483cb005c64241e1802e267a0edc0171891072e00b87bc8393005c62541b5802e154a015c0170055069e27a8f188347005c49741958ad200920bdc017131d05de125800c805b00b415b82b31695056601982e282ab043c64340d181a204b6097884681ab379c00640d1864620da049cef1001901ee132800c805302e41f0402589a63852011c01703f2383200fc04301ad005e570853d0a8a005c2fb85b50046152c2f4886310a6175c62d884e802f14f4011854b0bd204bc00f854d002e35bc36f886310a6167c2eb866b1805005e00f844d0a7a008c2a585e9025e1b7c011812f06ba005c01280d303d6214c1ec8a7c8047007c27e8ed1025e01ec2848361088a0d7c01184ab1a4e30ec5708c2f1442034436c81e30d8207ca011c0230052218400f8ed1104212a403d835f07ce17cc37587ab0e62355c30a88648053007c27e807b06ba30b2011c01f06ba0d8427e83f2803f2b8400f853d0a9617a40968022803f024c6768ae1003e035477f401f812633b429e807b0dea213c0498ced15c2214c00b8029004a007c43f8863188e20f2011c093102201ec00b854b005215441af853d09f633b461d85eb00461dc436c89d90a2630ba06ac53d0a9617a4049807b06ba005c1b080250f3637f461986f515ca09c406b823501a9024e570812f0a7a1b7c430854d0cd2005c014855110fe024c431881508762fe2097c023001904b603d854d0aa20d7c29e85351a4d024e0498ac682570e7452e40d784ce0032059c269001900d625082ff07bd00b65a282c11751003601a812b117a00b4485800d11da055c31f80b305ee2412006c035005a242c006812f120e0c9c4848cc1025622f407582f1122a128c0ac832f123206a43538de90c16245c0e483670f5e1c440bd806f0f5204b44888d4f091e11fc2f980d705e624342cd83bc825f00d43fd8035005a242c006890906562464075886b034e3cfa016c035025e23b40168d69120d00b60168919006a04bc47681d5184e0032016c12f11da04ac45e89d1122a00b448389050bb20bb448b81c91e1504be0068035036204bc4838561032a0784664412f806a00b448a81e102a904ae0068035025604bc4858cd3182a1582097c12b1232003401a832f06620cac48388ed176e2422095c1a3025624240bb89070cf21a9c01a81db19c6245c482866305de332448a84f11e5e15f40978423121e24346ae891082ef00b46558914825706d4476800d006a0ccc60a8906801b05dc00689170346072c48a84cd0166168c4dd84a50256243c48c86d31c95077e1838acc8397072c45e81a302ee0b120e5c1a3005a241c33c800d122e0bd40e588ed03923c1c48241cb82b20bd433c8e231916114c32687f10eaa072a0bbc1a3006a07840ed81d5122a22f401688ed1c86388c64589070fe21d5433c81770c9a072e66d8c1911b601bc2cd82b1041e3aba006c1a3039624540068d41123100360ef81a30da20d4c0d181cb122a00b448388e7001a068a0efc1a30396245401a833b1066076c6a08325078a24620e5c03503c21e620e4c035084610bc21a8911121e29a448641b599a600d20d6c4a317b106560d68914806b06540da889b10ae242c0ef89190d3600d40598677039213340e586d5122e26ec3bd890f0fce06243988d8e8397215c44d8035039213340ef89190cee02cc0e5890b06ca1924174835283bf06d4362891710ae242c369889b006a02cc0e484cd1376072e725890e83933b0448541b5836a068a0dec84b13f906d60ca8911113606d44e881d91232133434d81bd041a245a0dec1d90f3106d60ca8911113606d466484cd070a23b448c869b01661294280820d087a22f448b8d970daa3dcc48341b591360cec0ca81df006a0c920d6c8e71209067e03a8e79086e0e9a0cac915120a068c01688e7120d05ce12a885e8167244c01a88571216275444d40739e3a357c404865b0e22067c3a64035806a23b403981d309f2057c4c88beb10620efa039c1a300e6133401a81d911d901ce01a80730166274447640b3917a242c25584f905fa02cc2d1843904fe0d0412c86ad192902ce255890b05fa01d403984a5006a02cc4c486e50d8a26144c381730cb6352413e89828167245c25584f90d9e1b94059875e80e700d44768195122e01cc0d1c857121506661d4849c80e707640394195917a00d40ca89190cee0b3c17e82fb121607644c041958c32065403a85a3072a03f440d87f9145106562558a20806b215c4858195167a065442b890b123219dc0cc88bd0f72242445e84ab0602085c4828035116a08e417d8efa833319dc34d84ab09f2271c0ef8917099a168c48284a50cc61a3451087e913461754487419590ae242c0ca819903be))) (q (ReplayFast.packedGroup 6 0x77416c820d118e234c09f88cc85b3083446442a18c1a008c6db86c51d0e319c208840f09a2041c0d9823b00de0f041c182a1057b0c8c49142a185420c7c0bb894285430a84454897b085a12941b28d1d10090a8618f8177027e252211dc713047506ce083860d0046110436a8c67081e0f042688411070611ec6db8e870d8a254c4ae895111ae23d409f86030e2623144f08d19126104fe25286770d36140c27b843d100a1e4c39884cb0f3a06cc69841078c1a008c22086d518ce1b1408381dd03ae04fc11dc3cd1936083618f820d02ee253a106c31f05fa01cc1988f6d02ee252209fc95d11ea23143dc81771281041e306802308821b54633840f079e173427184d108220e3c246847b1b6e1b1408381d3027e05dc79c88a2827f05c460381771e4a04fa0b8c0c5000e040c1ec8a16827f07e41948453027e034c43880130cda268209fc0c5000e040c50d41078c1a008c22086d518ce103c2728411091e07340f140f79432042451d40c5818a0efa011c24f05ba03e413680ef0c1a07e40118453071e16a4302859909a211f41068520804705dc07c802305ba09b407780f70c1a08ec0fc853b025e1b1408382f709f6062434f8d2b0f42078c1768145057a0df41748f39165e2c5c4a08ca312b9041e29d812f0d8a0ca4058813f0d46084c33686590542004c069886d020e3ce44d9413f825e1b1419481e3005e148c0b885ff0c8604fc3368579020e17747ac4171825e18f41a7819b0cda004c1508171165d08ee097847d091a193c32a8d2708161344290851f041a18f41358f8708890836097852303c5008e127860d03f21134229867f03f21834226824f08a614ec0bb82dd01f209b407780f7004608342478389080a0b9c172865305d20c1411d83410ffa0de423d812f03c60b62083ca9516f62d2c5e4810717a10b66135812f0a4e18f422c423b825e01140208e7305b1083607b826d03f21834127844d08a6008c0bb812f05ba03e40778d270816134410685b3047615e40208039069e08e418282d983c619b479c8b2f1366050455d4023816207e4011820b157d08ee097826b0c7a17fc28f813f09660fe411b82e904760b645428b8d148619b4086882b1eb22e0a16cc33f0cda26cc2de88a50222284a11dcbd3179629844158a96841b183420584e309a2349c0fc844d049e114c0bb82dd01f209b407780f701623c3c705823d047615e410683df05ce196410587f50cd9083618282e9088e14ec09780b10a0e07e414e865305b2008c10687fd092600fc28e8459904e3ce44d985bd14f6043c595444d871e1132229c0df036a16bc320444d8b5235ea222cad1165d069e0d3860286fb030459742dd8c1a186436280f701de09b407c837d02ee097432186410daa096c34f824f03f232c410382330b5208d43a58023036a111414e82dc888b0ca422288d9096605740cb845308b205142268b7714b22d6c5e38f39113220d2226c329089911165438a49088a2e9a22cc009179e2d745bc8f390825114e5488a93141e29fc5408f390fd5113633683d5105625ac3308a5e888b20ac5d2437d8ae20df2220c411181a103a21fc0a700ca00aa1f3c04d06350f861ec8a3100110f7e23e8e0e87b328c450343d19206327447a43cd864623ba1e2c1e10d99041e08783d503da1cb437e8002809325744a9895900922552081c1090206282a062c10701890efe53a811114e502ee05d8c088017006c00543ab8c9e1ba21d4c68305cd0e9e1398724873318345a4439795f629e40808aa086ef098c47e80de863b137c733831c86a710bc211896883ab085c13c413b828a00aa08dc13b0055032e72285b4818b28c453a80ff150502f61618b2e80fb03140b4807d017a03ac0668121046a2e5205ec0c502d201f47be80cb017a256408d84350846254451a8954823701f47be80cb017a256440e895c817b02f403e8f7d064624a205ec0c502d2033412b869b01d607d41e980bd086a108c1cb8123039e1e0c3dd87ab0e62127435c832b11ba251c65c8936817b01f407583d3019a03f40d88ab51536048405e82350e6e2fbc1148cd116c1032e0fa80ca80fb07d403e80cb83aa0b4c06589c080fb031436c40478236011c314807c818b07d407582f706a60e5c06282d082f724c44ae88c5123e1cf44a040c583ea006401080c513ca05ec09084fd06ed0e5e021803d02410df62b5864086ef026463b43718b523c020d3c1a712b90d8643b82991ca205243748ed50ee602ca006cf510019027e04f800c86bf3114006417582ea00321aec9bf001904de09b800c802b005400642ed85da00320cdc19b00190046008800c86a71f2c0064351991e0032167c2cf00190d3e4c5800c869712fc00642a7854e00320b6c16d00190d263b5800c809f013c00643478f8a00321a0c80300190cde2d6800c866b136c00643339ec20032192cb6700190c5e437800c81bf037c006431596860032186ccd900190c1e761800c8607157c006430195c6003217fc5df0019081e103800c84b7096c006425f84be0032067c0cf0019097612e800c849f093c006425384a60032126c24d0019031e063800c85ef1794006426b84d60032179c5e700190826104800c84c7178c006425184c60032064c0c900190926128800c82d305a412442f1903e0032066c0cd00190a3e17e89aa8493) (q (ReplayFast.packedGroup 6 0x1a6c18f83fb01fa005400780bd0836251205ec3fb0b4e0cdc0f9800f083624d44d288f8801f03f45c683431766062c53687a7020a003c6ff8ab480bf007c63d84d31c8a015c07e833b03c60d24004801f00ae391419d80fd03c631ec05e86b100bd02f6269832b017a0d244a240bd88360cfc5c6409f803e2cd203bc7970f021e5c3c387930f120d942798f1f01fe153a02bc01f00ae03d40e283cc80af01dc02b8331003e1ac47bf8e950bfe041c17c8be680ef015c05e889680af19dc19885c70fce3a8c2cd82fd02ae1c3472f804f00de007c2ff85030c8a17cc35d8809101a0ec410688e319d20e0c1ac805707360684703884d00ee258a02cc3ff0202165a027c1570662171c02c403b842e059c57c80df041201ea017c4d31611007e00f84b301b61ac418f802f1e5a19840278323027a247414888ef06623c744808807139a1e3c792809b105a113a017c01f096613e429084f901b613dc00f84b303a600ec3a68e650cb60f3419883231db2174404f802e8077007c0bf8187028e074c221814301fa036c27b84b30012141c01d817b0332062462a819a8333141c00f84b301b613dc22181d3030e05fc01d817b028e13e40a180fd001234c4191880b11de1e346e4819b12420a4c6e88651124a25dc01180d683133a2464e417b8cb6174472b83ab1db2124c65b8c9c8077007c0a2803b028e074c0a184b301b60024739832311de00bc78e863d1baa202c75583bd0f1a05ea017c01f03a6050c07e80db001223bc78e880b0f1a066c63c802f07be05ee49283831e2d050e00f80bd896605bc1918107004e23bc29084d51a19007e64d86b10676007c46c832312360cbc11d84f90956066200fcc9b0d6202f419180d10a0e05ac18f891d02ee0d2406a870f0352137c35482990a3a0ddc145801f00f5036e00482bc80c71834220404f86ea0cf4716400981b6013c031800911460de4547889c81b7013c06d814300c6055c33b84fb1a1632f41a38940828713ec685804f0286180c74788f4828713ec685804f02863bac47a414388960c0a06dc04f062a13ec06d8009062a22a206dcd0b12b9013e18a8009009e0d44031816f102622a41cb82fd095205ec13380db1c52227206dc81306560cbc450889f04fa0a6406a404f862a013c18f8347129d013e18a8063009e075c05ec3cd066201ca031c0bd00c6050c06d831f068e230a06dc0db028702f40318009182203d6191889c81b7002444b40bd801213ec4e189c7112d018e00488c51822228a004c009144211fc03189e3017a0024510847f00c6036c42082f7038e1ddc62180f505d9017e18f805e817b0024740806280bf25244a788c305fa3db2004c0bd00c6036c53381b3001211c40bb805f0312050c003405f863e250c4a38939118500260d9806301b600240bb805f165d002603180fd036600541a882f702f6002412d8c4305a1017e0318a67017a03f46b9817b013a06cc17b800903a2017c060834f0b5e32220e8c0db14ce13ec28382370612191c320851d1a06138427287ed07e219fc16e857315b506ce07e8063002a0d440bd800904ce1c240e5417b85ee06ca05ec35105ee0024258806301fa16cc0e880150366308c015400980c60c5406d8a6701fa070c17b8351002a06cc00484b10b660744658802b0c0e09cc138831715f205d405e829d074d02f679c817a8013018c06d8a6701fa0bdc0d98d77002a0d440e081c301ea26a400484ab0a3a190c19a8ad90c8e09cc138817500f608cc336814d07f223640ec8221017a2952110cf39031107665698a1f02222b22004c06301b6299c07e82f7036635dc00a83510a0e30bc00482730c761024138823f09260c5c18482db074d002603180f508e2299c07e82f7036635dc2838641001216a46e941b3819e06ca004c06301ea0bdc32085af0b5203f400a835101b6299c0ba800900f609b4127823902520c220c4c8c500ea2542004c233045609dc127825b0252236479c8951118a01d40048c8d1419059e2a185370971050e4aa842112a104de1f480d681b70764748406380c603f40118db1025e0bdc0a1807b002a036c27d83c70682033c09b87e51a6a1834079834b028a08d41198daa828703f427d82a081b71b5430681e30311018e06d8063079a23d206dc6d50bfe050a031c0db01ba0c540b3806313e21c8c407849d04ad059e06d80dd062a257434d87b51282351c498884705ee05dc06a80d702ce0a6414d82ed0442082457c406380c60c8c48d40639e721de417b817701aa01ec14d820900c5036e06d82f51c1224da06dc31512ea13ec30c80db1196271c17ac9550646249206dc3391a6220341d888090e221ea433d869b02b6141417a8d531a8e336c1068c610cbe036c1c343df8136371a1ecc17700f50efe2cd8c98872f01c41e643159e221b92181c31518ee0c0a1bec2111cca19b21bcc6d50f8d0d3e10882af029a04d472a42e594f62cac0878b0285bb084416d8ad085b30e5c16c8a71021e2a7a16cc1090e81040e4d38afb1542041451340c5818a00241f081028543147c289852484772404493420d82ae12a47c68ce88207040c50b41b3840e09aa039c2fd1d4e24040398f2c820f22fc0ee889c804718340118411081e123c27281cd03660f34362860d00463a1c6338db70822103c2688107036608ec1e083830542) (ReplayFast.packedGroup 6 0x1992132c4af0ee60992147c3e9181d0a2e3d88b2081cb0524072815084fb16ec2bf827d0642091a13ec73f18ea1cd43a1870b05d60a0a134c62b160902ee01880ba80fb079c03e81ea84cf172c171407780ee25ec46987c31205095e25584f902ee0354729829b06c108ee5f2862917c108964ae8931067223d2095c12b14b62f0c1d08bcc825704ac52c83a3178904ae1cf812a8443369c6848c7684231244112420d89c20c720ddc3050dcd051e79c8940811f06ec25e808e8277051c09d420383ca1b320f9c2f905f623120efc2f905de24c20ecc16b0751074602b88a8839b073456782bf1681073615682ab1585071e0bb8143828601b20e2c20b075102de01580b5816a02da0d9c20b05cd06b60fa81f900f5066e27a8d28831f256c4a9841912a903ce07989ee8183030403641898c1a03e4208414f8b9616fc03d414b895613e472886530eb221da005c3230015021e043848108ee08cc11883bc810f053c097819b0312012c2218da70aee07d422384490ce2021c11f84850296063c4d989f3140a27e44fe862b0b6622ca043c4dd0892133c04382ed07ed053e097819b0312012c2218da70aee07d426e84470892133c62c835f05fe19c4101823f0136053c0c789b313e6280c4fc89fd0c5a22ca0cdc48108ee08ac11483bc8313111c2218e2f105e04bc0c482310335063e0c7800a831304bc23b8481077615ac22384430cde20bc0c4819b80e6063e0c789e9056a27e20c7c2b70586279a0c4c477090208cc1dd414386460a3208ac081026a041e157806c811b2b440364089845209e2040c21100d901d6213897280e7002c48f4071882e33f2036c00b001f04bc48f400b86762cbc036889d00e624ac13f800b11de003c03a8e8b00e101d600588ef001e006c48d89cd065a056c33c8dd705921d940ce834c80e7003c005807311dd01b6007800b11de01b4495807391be246c04089291e2a3ce2036c073001e03443088075063e247403680d5019a0a6c153830080db0c7c48e800f00ea01cc30a89250c1e17cc30c80d112461bbc490806d02ee068c04680c90c5e0c0203ac00b11de246c19680751252003c00d8143139a358418f891d02ee0c4c7b28e5311162ea203ac00b067623bc287863f0102246c745800e80e7003c00d800b11de35e448d8073010224a2039c00f003635e448d800b11de0cb4039891d02b6172438e87530e221ea407e8e95139a19e40a1810705aa358454c4073801e006c6bc88b70cfa017e0bb887c801f01d4007892b001623bc4968331067624a436c8f1d004e01cc405880f117e041c3ee8769096609fc1a28c2f1246175c27b843311ca3b62007c92d00ea24a402b800f12420024491842d001623bc0c4833108e6249401185ff124e20b402f4075925a002c47783311a8100d637589ff08d234e2005c18f00ea24ac00581891c75002e0cd89290016246c044865b00690226005891b033624a40d68089124e198401a4089822a034419d8089165d06b600589cd033624a403a892b1236034445f8d610f7636645e0892d0d5a2efc131826883370454005833b1d1e3dfc493866d11b21bec3308bc08313007c7984115913a3ce408a892d00ea24ac005891b03520d240bb869907321db450a8729124a004c3bb880d0f663b74494800f0012074c77a8076822b006c1a484c680eb06244948075117e002c48d8115125a0cbc0d6411580ea22fc0c489290016246c251811506ce1ebc38887a90f561d4400d8349123a0c9c6b08b14822b10bc21d84350846248c08a889c831306244928b6d113a09fc03a800b117e246c15c8f3d1259062603a88bf0016246c0c4889d08de24b40c7c01b06923ce20c4ccc11e7104564908a69124901d626386190016246c19d8f6b031e1c8414880d9113a2494494871f0f1624b2005c0751256062449684c719720364005889d04fe2bdc49284270bf2325c38187d7022a18c405c85d10601062661584c680173dc4005892d0ff6247403a892b03ae073c49488bf0946199c068849f0ab20712005c07500160cec7ba86de80eb01d446f892c80eb0624494800f0012007c02b892119ae03f445f8077103601d4530833f148506260b5833b0a1e066c0c48c1d123906260c48925033606cc44e80d10e76105c20e81c592460a5c49041b38a1e0cec07e842503d61c3c0d9419b8336350419583491239066e0c4892502d6134c27381c7039a073c06c889d084a066c6e787af0f52350419586b3123a1aa40e28927067a26f20e2c0d10552221a0d9c73b1239066e20087ab1b9d06260d0892d0312066c4944189803e335c0c441a1803618246bc419b986a2484470889d1cf21eac3988af71cf624720ccc4ef1e9d003e00f85ff001d062600f85ff00ed005e0fc801682f7108449941558c4a05520b3c4f505bd050e0ef8f7681ff04647c340f5806e21e206dc1f7087d02f60fd86530369027e3bc82ce80b3106c1b280590216041438d83dc80bf0dec5ef80b91e4e017a03bc09f00ed018e07c8062813f015c07e88d7072d01de00780570012027c03b80bd12be25ac03a83af124502f605e8323124102f633b82fd064626ac4934077919a23244638365093201dc402409f801e00244b0897112d2232c33b828e801f0c8c007809f1249017e6d380b2801f007c7228c7b09aa015c004805f03a6)))) (q (q (ReplayFast.packedGroup 6 0x3f40a14127824e0512091c123028904960928144813302640a24097812e0512066c0cd0289046608c81448117022c0a240ef81de0512075c0eb0289075e0eb814480ff01fc0a240e981d20512076c0ed028903260648144823b04740a241cf839e0512071c0e302890bae27b8d7e8573287418e410185d6028202ac10100a901c6277807080b313cc02c41a38ef2068a00bc01705710b8e26782e283cf0c8c0f3437d872a0dfa16ec3bd05b90dee1da82dc86f30edc16e437386e60b721b6c36d05b90dbe1b782dc86ef0eb416e409981320b721bac5ab05b90d9e2d882dc86c30ecc16e4085810a0b72048c09105b90d7e25682dc86b30e3416e435387160b721a8c0d10369032e00a80ca869f05dc18d434d8c320af204ac09502890d1e47380fe853b18ac30e8b7082bb09b4062c0c5024304840a240b7853a0d1c1598ac28167110c245826502ba02dc0594347853a2b4a1a2ca231162043453b42e389ba021c1f8428f8096013414741c187720b740e0834505c628fa1a2c39d074628f20e0c3b9068a0b720dfc1bf03810d165c28a41073e2e020e0c1c103950d0616a8431022d0cf668382dc83bb07740a2414f849e053a19dc74f05bd00b615482cb00590ce65158aa316050cde25a82dc82eb1de40ba4333960a2cb43168b30865f0f9c16f432d8866109c4b4432985720b7a0a7c14f00f61704193c54903ab21f416f414f829e094403d832703aa0bfc27f4327829e317475a82de86132c9c594861f15f509a65968269166d0b962d982dc825704ac18e41598d0a0562171cb7f07422e1216cc35312da10644b942d798723892168c27104ba1902150c26b0ada0a82158c12305b20512157c1e50141057e0af80e198be0382102c2c1040908861098220854b31bc16e42a184d63b9c12842979d560b72148c38905b90a362cd85a31d3e0b7213cc291052d094e25882dc844b31ec16e422384a60924111406384e2094202dc05b007e05d2011c32709ee0b5200ac02300c6005403d420f83a6176a097c12f041d01f6097807c83e704bc0f941e9825e08920efc12f03bd079e097828c831f04bc0c74049825e01220f1c12f0e01070e09789b4835f04bc19441a7825e30820a0c12f0281064e0978402830704bc0f44167825e079a0a1c12f03c5046e0978308822f04bc4ac40ff825e24c2079c12f1189037e097884881a704bc42240a1825e1b6a049c12f0db9023609788f480c7018c00a8f0e80c7008c3068063045609e2031c009002a008c06b860d03ea010c079802101de034a00ac12f002a13542698023034d005609780150c7a147c23d80630d6e0a8200ace0b002a138c272808d005f097404e4015825e0054049860504c600bc0ed8142805f181400a80930c72037c2058391091a11ec046825d025e081c0a1802f053e03ca017c65907ce00bc378866c811b0cb400ac6390142102c2688381022e029c12f800902360054290811901fe16244388ec90102023416b82a4802b00542ce811b01be11f4157411b8c72028420584e509c6137426880150702167408b825f04c63aac4dc811b08fa12ac259814d025e01b4336814306fa0a4c32c411b825e00242838521023203fc2c4811b0926070c0f1818302c603043998080823704bc2a186550392050a050c12f0d8a00541c0859d022e029c12f8eab137218e416e85d1001211ec247838f01be028426a8521023203fc0e0858903c606bc0cb8eb502560f44588822481433aac12082e901de123c23d80a701720b7436280090142301c73282e31052146c0c9811b003e0b444bd8bbb1632298a08dc6031112059a08bc639081e138c272825f013b04bc0d340158012027401c8e0b0c72045c27f8589002a27ba08bc117023a319a04ece0b065a097401e863904c60cbc004811b05621bd404e8d7707221042158c009103604bc10981e3176a36fc0e084e3034f0c640a1411b865a00f404986390012069c10984f9031606040c287130e9a155c6df8ed509ca0f3c08d41a7865a098c19785d100da0c8c049823101420b940e9812f0d8a08a40d3822505623bf2172c12f136619b41724167825e059c4eb432f865a304c31c825d01de0222196c02304a10cae33b866109ea0c9e34d8e771ad90516097800b114504ee0a284fd02760bb463840878886021c63b42c3864e2bb41618ab6864f0b0415f8aba863f04bc4ae4097812e0b7218ec3b905b90c5e5988b2d073a2c8a04dc09b05b90c5668482dc85d704bc175405f8d4e3c4c02f4303878e051e6df82dc80e704bc0a3832100e50c0609788d885fb04bc4aa42f983a6221426a85da85eb10e475c4147825e0ccc0a342ef81ae09442b885e885bb04bc16e807285d7007c36c41eb825e07aa173c12f0db10b8e32b865101190b860978955084e256a0e3c12f038d0b7e097814285bb04bc191895085b72e8c1568adc85ab04bc4a942d18d9e0b3c00f8966859f0024367801f12dd0b260b087cc857b04bc36f42679862099c3a742b983520c6215ac1310d3904a60948e88855f0e3c30942a985522b041568b3e85530afc4ef429d857e0ad45a341f1861e0b340f840a1825e0284367812f014237d4455420f83c21b6a105c20b05c107462d7820f040502860e888a280ab028402a8f7b19a10a662b380bc852f30ac729882285270a6c37d415782ae) (q (ReplayFast.packedGroup 6 0x296036806502ea079a034ca4d149e292c1ce831c806309040028a3b149a043c1c08a0c800b01a451b803114a209741208a3b000a05a40318a530c4a2932018ca3b000a05a430f862914a6018c5274005817608fc30c803100d228dc002825d14a2029450680030dfe1bb429486fd0e921bdc3d28a571476018c52985b90bf6040414340bb814a01a451b815d000900c60348a37000a097452880a5141a0f5c5264005814a283413582f7000a00c40608107017e0b2c3968a4b0dfa000c1ea8a4c800b02941358a2f147618645068a3314ae18f431c8a4f14a6157416b8005017500c60348a37014a09ac2e28a0d145e00c451d80e90e5a1bf42c1826d143103a60528a0d0062255c1028a4f14aa163414c40bf945e02fc08380f50596292a052c069146e096c12082390b1a093c074806c80d301a452a806b8cc601b2034c24302aa018c12081f513ba276c2ba8207047e164c05280d70b7e0d4405e864f0ca2291416f81c907ce06ac036806b00d20ab42498a1f08aa0542052c15500c609045278a3b070229443148285014a28620aaca4d14a628ec0be8155141905f651d824302fa07fc142c119144905f65298a4d0c4a0a12090c63d14ad03a651782c1017e0a6452a406380c628ec52682b502d218ac5288381145e03a41e980cd07da10e41ab8a4a81d328ec52682b502d218ac3528a5080c728ec0318a51056e2932031ca3b141a2934087812114ae292419f85bf149a18dc138806301d203bc0be86c105be063c0d1831900960d7215bc62b02d20ad631d8a5683ff286451b81ff14a5043654e8a6f021a2fe2158c0d505bd05c60b88120853b372c14e80250eae0fd415882df04b60c6214ec2b1056a161c2c58d27061e05a4119829d00da0b7c0ef82b706463ca40e182e718090ad60238537061e0ac4103806d068a0b8c0b4858f0b220d4c28384fb0442124c15a845d06fa0b74166823106150ad60bf82b486a70c3c0b4834300d90d160b4831706870af4331868b1802189c601433581ae011c199c27101890c5e12984ab06f90c3e2d48607008d07f621081fc853b2dbc14e8baf16d50c2e0f988388613051400042d9828a028a166c09b03d9092e682824a81230cdc257837c810b02440424181891e060416e42c381360de215dc01502d210cc05142b388320f0c1ed87cf0f0a0e0c3ec8ce505b90ac61ec82de8557094c1d3427d802a05a2134c0eb02450216042802a81f303e41d042638a3e273c12942598a42028c21c8252848f05841c442458b220e4a0fec43712e507b61a982dc837700241734109808a0962081c77501f5032e05183b1068a0444093408b88fe123c1bd405b858604d4573403781de048a000c001019605a40518b05066a0b940818aef00b62cdc17b81bb01162c8c2b1839f006e28b418582371105022e10a80c90115040e58280a3046a081c5168111073e049c59180cd0429016e2e881ad0002032c0b482e50b520cd458280a303fa01ec135805b16460e7c0f68a2d0e4e08dc3a28475161d016e05580a3008a0df410a8213019a04440848437145a2a9402d8afe8003032c000816905ee191a000c0cb02d2028c58283b904c606ec000812701160c5c04c400181462c140dd81690772098c3228b310702032457782450002026457982730205091610a831683770444084810f145a1a2455240cb84d20ccc1228619037627ac7ad85c3019506ee19980a307a62c143128b390b0e06ec13e8aef06ae2c8c1f68361048d09f611a8381048d032e1aa80cb0c32028c16c8541081606ec148424796ae049a122c5650ace0eb20ddc0cb0c32028c21c843508561c1c4b685650ad20e1c59b40cb8146084c292852709a213ec23d82530b46107c2158b3112d225ac20586610b0e2cec2b380ca81472bec02881c704a22bac0dd80a3163e07b4395875d15ea31a458942018bf604063588100814701440e380a303e301ec1f682508147071c028807b014615a402881c703e20944022821505c907c60e3805104a2316410983988147071c0288aeb164a2bec03d82510ade0fb40228215014608045968b290c7227aa0f7c35900ba0b72051c05115d60b0415f8b2b05962ae2028c1c715ea0aac028838114f20ac41de80a304e608d41188b1315e22c94586830f059a0912028cafb038e2bd45938051045208d41188af1164a0eec586827d00d901460e38af50b760aac0818a2704e62c4c578830f048e014439f81f10e6a2c340f7823316490aae57d8b2905560e04184804700da08cc11a822b161a0aec578834308250aae57d81c715ea29e41de80a3046a08c43978b25161a31d41a18743131906ee16082ab057e0acc5958b0715722c340dd8c0a877b22c4093408b824e02640458214877718ac40b43b986660ede3238168876b0b940b443098612272c580862b16650ece79482de876328245118127021e289a1a2c345024d0ebe0558e5c875b2cdc3568b3a8207040c0924047808e0eae320816887530c4c16f43a785220de21d1c29111d10e861e381ea873702640924399857a2cb21cbc2530a410e560758e7c870f17441c34391801205a21c6c1dd11010e2e17b816887130d642494387819a0fd212ac68304aa085c32981b286ff048409380eb02cd07ae148840c81fb03f478440fb81fa03ea0c1c0fd0305051607e81ea8287) (ReplayFast.packedGroup 6 0x14331810e809b01b403a836303e60134033859b064602fa033c5770096000c18b804d06fa026402a800d1b4e0024173801b019a0314336822103ae141c04381f505ba019c19a82a707d20a3c4cc80af156101561ba81ec809b01d40018221001a146c2bb804b062e015412d811d0232033410a88ad009a08ac13a404d83ea0b740f6835905be01340e44055800600342bb804b062e141c03a808700f2089c11882330236031402a867f0eea020c14d814a810703140fa80831b8a024417380e3038902460fa82d1065d020e24882de80ab01e403a811b044e021c02580030a0e15dc18b8221001a146c02a81f5058e0d440a4813505461a140d94079810e012c03a80030a0e15dc18b8221001a146c02a806d0cc607cc0eb832300f203cc04682c706a204f40a4813502620564771867901fd01e60fa82df00f2394c06a40798a86076c14d867f02da345a02ac549058e3a9464f824f01ad00362bb804b062e30bc2d2400380aa020c03a804b0aee07d4050800318aa3224006806d05be0c8c03c807d868e045a006c0a1044e046c0ec82df02ce00340654003857a186403681f3014207d4001811b04220b7a001c06d0cc600145d88b73021e0b7c19182890e8a0a5403e825d04b62ef454583d7000501f608b8261068d01e613082490446082a02ac577046208a411a806d00ea012c03c82d9013208541e980cd012206c403e830115122d645d58b6b0646000c02a81170dfa2aa44d8874901da1eac14482fd0f12188c339407d819a14e403e82688123059c051407980da01d40f9806f00da01d41b18091064603cc08b83410a62067c03c40918aee020c0258099042a0df427e82bd019a01b417b8cfb0646045c20e82fc810701b403a830901060f4c0668091046a08c40528bb317722a345ba862d0646000c3df8288814b07cc036409f8c8a047c0b4409180ea0c2404180cd0aee07d4093816700fa099c16f408380ea0c24036804b0aee085404c808305ca191c1c0837e810705a41908323022e0b54680842f0bde27ac5c68b6505022fda03cc36d0c0501d6085809f00da15dc0258091010e07d403a80790cc602941be80e709fa1c6409d808301e2191c02380a10a161b0c0838775059203341d2833881e3027c2bb804b014a0df40fa807900ea1c6409d808300da042c07384fd0122021c11980f100c20434050863b020e096c1f285cf03a1041e08380c50cfa1dd2086c06d0cc62fe45ce8bc114de0b7c08881df019a124408340a580da198c03c8075021602941728169057a2fe4601862b1739029604d809f00f20a7403a810b00da15dc0258091010e07d416e848706b20434323834b014204bc2fe8999024214ac05280d6821b0d0c0b4407980ea042c04f83d300da0e0417b807901cf05a415e866317f20c8c21a811680f305bc04d82bd0cc604345378a9d00f21a5c00140758cda014604f805105ee115c04f836d02d2042c0368ed51b960af462885a305b501462bb83110cda371462a8ed5013e0a7402884fd021615dc0258091010e01d46de80610eea0314066852b030602c60d482de80c3143426b8183019a0fda028c10b012a0144030850d030501d60fa8075019a031c176824b17ae060a03ac1f5188601d405840618216027c025808703ea0254028818d00c2039c0c14107853a041c1fb410b813e00240b4806d0cc6042c2d1800902d20e3421c857700960df4048808702720c4476a8dcb0e0e2b5c1568ba0827322040048169071a10e4283871917da05fc71887068217027c00484fb0a0e15dc0258091010e07d404d8315044a074c173801b021607941238139009a0b7a09cc38d09f6141c04386f909d214ac1e580fb01890486621813905d9042e27d82ff07920fdc12d860f1d05041e1e48350813f369c08384f9013e042c63981870bb5042e0438577009608540838507012231541238ed51b8a07d416f804d069d027e6d3810709f215dc0258215013601b4048808703ea027c17285a506ee0b9c2ed888d0cc6006c0ee81df000a043c1658ed5032e2b14132811102162a22087cbb102222dca04fcda7020e13e42bb804b042a026c036809103ea043c112823f0bb60b740ee8dab0cc600541658bb103be0b7c248809e821f369c2bb804b01220854083810f059613e404d806d010e07d433181690a0e01b416f832305aa175c2ed82dd03ba0d64219804d19422fca087c09b032206040cb40b5816a0cba083c06d064601b433185770096085404d809103ea045c16a88e705be03fc1828f250596124404f823f05ca05a415e842f17f1027e10e821f009a027a080c1e306460d1a028c5770096026c028821481ef185418f40f58646045a028c095013608d4028843903fa05a417b8f0e81d3393c16f401f90460b7a00ac6cf002a0304167801f083625d2060c2d508360bf205fc60316d2066a05dcb8f0d5a2e4a058c8590055029612d833280eb035c05880c480c7050c18a404383ca0b9a018c43b00e90016526803100c6294c51d862502d20484021807b000a03dc1368239008700c40318a5314a216e451d862502d2190c002810f141a03dc12d8a37008628cc2c081730e721d0c3b182010505010e2b58043014e1634052406982ea0b7a018c06914760014526810f141a03dc527862d0062011c02280a702d20904104823f06e2))) (q (q (ReplayFast.packedGroup 6 0xce02d83810ba200c41c8801f0be6003401783d300de00cc21c85a30af62f6c5a687db148e0daa019c0c7019e016c179801f009a18440188507001a094c12f804b00661b0c0f7806880b700c4026801f0c2a00cc361839109f6141c2f980cf0172003401781ad07e213741e0805b00de018c129817d011607bc005838305fa05b41fe87910e0a044c06c80dd03960232031c0310722007c2f9800d005e10e47ab85a3094a09fc17e83851b25016e01884fb07e213740068391003e013430a80330d86141c063802f0256070418e833f0872016c00380f30242083c081404d806606ec018404b89be138404e403380620e4427d800d005e0bd41124007801a00bc0e08007020a0ae2018c00d00620e2c1db80a1019a007a018c34d00622e34005806280630344012800d003e033c017827f00c60b4c5f781450c522fd41c0852304e604da00fc00d008e0fbc1c58381005e007c3be83031a4e10e423d80610a42005c29181f7003e0034023838b1a4e0e3c17f82f3013e019c05e401f801a011c1c5809f069a0034023838b013e013412f82f3018e033c017835b04ee09ec06d806501f611240b28777034a1bcc28e803303c202f200bc39109f600c4017400d801a00bc117801709f60e4400f8305041e12cc61780bd003612cc28381c7007e004413a815d0c2a1b0c081401f802e0e4427d802f003e00c60a18258803f003400b839109f608dc025837506ce089405e833b003e07e4018853502e605aa025c39109f600bc21c8073017a098c5c6827f01e5005e0178079028a0004050834d002e038c0254079801a0ba42cd802f060a01b4331868f0fe21ecc03c83b51cf203d203cc00d05d2166c1a6832301fe045c4e28063805e10ec21c833d022d016e434802e809b141c2858092802f0e44026802e801b00bc0068391002e01360308183076a10dc0f1402580c600ba00bc0d1001a016c1c880af00f2005c12d833b0141005e006839100b6005c03c838b00f6093c02640178ad6159c2b28569022a020401283f50082005a02dc00d0b0e03540d68151032a03c2026c0a1055e03f2018c0b10a1a03f4241867d02750036017800d0872071c02685870062016c28680b1065203e407484df0211016e026802f001a071c018843b00b6045c04981831105016e026802f001a10e40e380e9006202f41124031805e10e4285833b00360ac430a81fb01d2027401884e109ca03b4112825300b61b0c123814b05da0dbc1f9406383060002026c1c7009a0bcc2b5807a809b00bc0068439038e109c181885507a610ec03184fb044a02f400d83b3064e0132048c00304ba0fd2006c1c700da024405b800d03e201ec2b282ff019e0ea406886e7026a04a439980e4812300341c0800304b60d74012809c801b0034048808682fb094c1bd4169860a03fa00ec619003902d630c80b4815f02bc0b4407980f205a2021c619008505de30c870682eb1864150417384f20b7a0b8c61905dd01de03b816882db1864170405f85be017c0b4416b85260b7a0b0c25705bd057610682de82b306240b441558c32063a02bc05702d100ee01d816882a7178416f415186920b7a0a5c1a305bd052667c82de802f005c16f414199020b7a008c01105bd04f630c81c282770b1416f4139834205a209bcf6b05bd04ce30c82f08263235c0b4412f8c323aca090c6190325047e30c8f5a823b3c840b441198c321502088c6190fe5043e30c83e2821b1864769410b8c323b82084c6191899041e65782de81fb22dc16f40f183b60b7a076c1ab05bd039e367816881c718ec0b440d78c7205a206ac63702d10336305816881970c6c16f40bf85360b7a05ec61905cd024e30c809280bb2e643568b9c803b0074021805c816b03ec081801d008502ce0e380d6815f0bdc0064091800609741ae864b0139020e26784dd07e500be06680910006192c1ae802f010502961298378812303340434083819a003600683f480f30bdc321407580ba03f2031c96d060625ca030c1830145016e21c80630659013600d8202805700ac01fc30705bd00ae001803f00550116190806c807f011401f802d84a209b40b8402b80ea07dc0268003029e086c10c81b5088e01e4048805b049a097c0158047045e020c0988133005a14ac1f584790a0e1224243806113d900b60158135005a01b202dc04d03e209ec05380db1cba04641d480bd00b601b2048c003010f071c1284083810202f4154806c80f31aa416f407583ee0134001814f00ea085c10d8067034e076c1a44075843607dc0268003029e06d40338217043206bc0bb831303b60a7c084825080cf07941e2404d8ade15a4023404b82a60b7a00ac16106e602ca006c00304d50026135807b008a0eba002c31f05aa18cc17e400380ea001400180791caa0084110800d0a3615dc02583171ca201340a1806d03e6002403686631cba019c00a8bb10462229203cc0050006088403a804d0286003428d857700960c5c283808703ea115c4568c551b8a2f5c03c808305ca07bc05a802a8107019c0a14079842a00260048067803e0b9a002c66d00ea013400280030442050c6d38009029a15dc025837d001a088418b850700da021c0fa82e70036019c118811b05ba05ac6bc8359039606fc138852b026d019e33181f315aa0c8c0a0400580da08d411981f30cda) (ReplayFast.packedGroup 6 0xd9418e40338012002c01c86031ce6006401940398032002c00b80310012112c5b48b53002e00c42258b6905d201b415f8adf18d605a40a64033803a2ff402e801f0066018c1b48b54803301b43318018805f2da428b8e73022d006600c81c700ca09442df822704ed006601b8049005e009c00c8009003e2fb2017c03b0702097c004814f005e15bc18e8039013208b40108b5f169e2d8c559852d17b900ee1c0814f009500662b2807080130ba432d80090b361a3c3f4823300d202e401f803b003100fe01b802100620baa00cc009046601a403d80ab0172034432d82e90b361a3c3f48567019219b40368dc50032084c2ff81dd0026095408d40198646005c08b8031004a0baa004c009007619b403680470be60c8c00b803109ee00d404c831d06be0d8c16e807505220bf2006c09904dd0026004803b01650026004866d01a2010405c865b05d200dc005800d00da01cc01080310dc6006405380ab01520bac182818702be1fa439981010d1e032c033801b0001002605c865b05d200dc005800d004200c427b82eb0fd21eb4347801f0a2e045c283803f1bca0c7c336801b088639941b984f9001100fe12984a9093603cc301809b1e4a01b4732873300a2073201bc00b002d00260568072800f15bc01f8037028d001600380088003001c002800080eb0acc0004073800e3972038c177000101a6000800702e9008e003802280cf0a340004065800e05c4000406384760002030c001000e055202fc1990001016e2fa800080b304f400040578002001c09940538002001c097404f8dde0002026c9bb0001012e003811f0001012600080070231010e0008007022100fe0878000807b001c086800080770004003810a8073001c27f40378002001c70f403598b60002019c629000100c62eb8000805f001c2c28000805b18ac000402788560002012c42f000100862198000803f168c000401d869a000200bc00705a9004e05e8000801f18d4000c00f000e002c000834104fa0302007c00b0002003c00982fd04fa0a440ac80608027001c0078001002e0074005831f05aa007c030808d01ba05e42f9802b00263c5c1c1809b0149004e00e800b003e0234096831f002e1e344058a39002603fa00fc01705f2002c00e8021004a17cc00f4025800e0fec0244021800e002c08b82d51d76000200fc00700160b5408b84ef0786005c00783370f5a1e1409b81c7007e0364186822b0059003e000800b001e018409882fd000e002c16a800f022e000403080170062036409b400f800e000400b801d00160c7c09682d504fa0bf4010801f004a180c27c82131cca083c28c818702fe11cc0e3800f03d1009602c8f5e8043001c005827d05fa0b5400085ff171a016430140178016000416c801702c2180a00fc007000200ac00180d70011005e003800b05aa03cc667806c8027071c0b18305001f052401d400d800e00840098e5c80030074000800f003e005c47f800d004d005e0758016803f005c000800d00ae009c0758902802f001c007800d002e25bc4bf827d0426048c4ba897b0172105400f4017805e003c000805711fe000402b800d024a01bc04a804f119d003e0038001001e25bc00b8969004a00cc47c801f083a06dc04785f31a3224d2019c025005f0034083402581b203ac003800f12de000447c833103721eac01a401781de001c007896f10a200040068123024a00e4037809500fe232400b804f11f1005e53580e0801f00340078125014610a404c400f81de003c00b84ef000223ec4ba802501b206e43d58052804b000400f8429036e023c2f98d19126d003e006800e803f00341cd4017801a00ba000c00d00020234007c0eb020d00060078025022e007c000801d0362005a007c007001e009408b82d5001a028c2148095076a0a44152400f800e0b54012811709de000407f800d01e637bc3d787110c9a01bc00780ef0249003e0128117001a003a012c00700020034109860304fa0bf401280b905aa1054129852701ce01b4003831f093603fc33c82d503be364471480f305f207a2012c00d006e001c006812301b2049c03782d505fa0094109860307fe0262018c28b0a9d00be20b80a2800300341ca800d0002047409c8025822e003e00f80a28003003c00680a10001003e003831f011a0b54006827d04260bf4301802f04a6003c04c8c7d004900be1e18385027d007e003801e805b1eb43c287ab0f1216dc65d85f307060eac1bd85d106c601c200fc2d5082e0bf2006c06d003e0074006816702c20096003899700ee180c07981570119003615881510cae003200fc1dd039e002c068801d038e0c7c0468117135e03fc15880bf00750076066805f0cfa03f200bc31f011a045c04780fe801b03ac0a982b0800f003400b80070062000c04d831c800f001c006801d003e00b411e401f803a012c0178439004a005c4408185031602dc036401d804a005c2598c2f110213ec28380330096001c01781f5000602441ae83f50c96020c1f98325196a0bcc1e58043016a031401e801d003e022200bc033002e009200ec0250a0e012c00e8c2e804b00cc012834d0097001c0574033800e00c404880030c960ca2018c007010d007e122818d0a3a01d2003c0070006071c0f8400780620e4400f800d005e016c1c08033063a08f421c8273000d)) (q (ReplayFast.packedGroup 5 0x24000831f0032094c018800500061a0c1d18061001e0bec0364009891e000418f80050aaa000e000831f00063cf40028001063e000c0308009060200445d986bf02a1004601b8001063e0184002803100322eb40298043176215bc7398b68801f142c5d689f70086124c2b78565011500260028019000604b44334003801e000c2468001063e00240a082fc8013045c1c1848d006e000418f805f0f561e240048da2801f000c07f80110026018400e800e802700dc07f8003011a004400283830a0a0a44013801f01460774079830113ea1e7a008c03709ee00c433c8383011a056c282801105fa0a44252801f00d6004a008c037011a000418f8687033a001a001c0ff011a0064001806105fa0054259801d00020c7c00d8007002206740768016803b07740514017806e0f0c33c815b025a05ec3438d21133a021423287e70f5617cc16e802b0b36007434640158006003e01b8001063e0184002830100622eb401e801b038e0752003c01b038e0272001c08d003203fc01184ab09f2000c10981dd01e6101c38e87ff000e132400b806c800f000418f8f3b01b2356a001c0370032008c04684f7006203fc000831f0cf2056c09680210006129400f806b0d1a1f9c3f487ef18ca17b417587dd0d5e003c2648eee800700dc15d814300d600dc01084f9095600c4002809b052e029402a8367000e07845f98003062200540cb4023806e006427b80ff0cf2180c5b4804d04a6008c15d814300ce32641b182c2804719e4011806f012e3524079402385560a5c1b183be80271a343f387e90f3a17b426086ae80030004079801909661ac400981c701d2147a00ec03709ee196c0174017806e00c427b86630d5d000601b800d006e1ac400b8059006200041958602802f007400b816f00463cdc0a14023803a1ac40778013088100762f980370cee1ac40098031004617fc5b440178032028c01b8021004e018412980ef002d00660068036802f148426881ea801b002c08b8045004a001400e8bb3003a002c06f80d3001a0c7c299807d00d9003627b80250a2e1ebc3d487ad0bda1eac39884a100621a6c02d8aa70be100262f980fc800b00640048005003a002c00b80310071001600580050b36006400482e9002e00c427b806d0cc61a3c3f487850f1e17b435784c5001a180c24d8451057e08cc5a9400d9ce612ac27c8363000600a402b40058012006401d80330186000c03d8005008e02ec016800d006a2f5419f8016807700cc00c800300f60014023801f001900ce00c80090016005c01880330c0639cc00e803980d6300a019c0330462002c00b8031003200242258b6917c6) (ReplayFast.packedGroup 2 0x2c01b800d006e000c2f98001063e185417e804f000a001c26a83968007000418f83b300050016000831f00060ecc01b80050be6002402782fc8013000407b4005806e000418f80030d0600c400c8253001200140b181dd111a313c0108b69037a27ea002c03701e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24808 : (runProg 6 (evenMask 217) (s24808,get4 s24808 0) p24808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h62 h64 h78 h84 h87 h88 h90 h95 h104 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z905 u20 20) u22 22),Z6677,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z2020,(R Z7848 u64 64),Z2020,Z2020⟩,(R u87 Z2817 87)⟩,⟨⟨Z174,(R Z4454 u90 90),Z174,Z174⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R Z6974 u88 88) u95 95),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,(R u107 Z2232 107),(R u107 Z3042 107)⟩,⟨⟨Z356,(R (R Z5069 u14 14) u78 78),Z356,Z356⟩,⟨(R u84 Z1444 84),(R (R Z7340 u16 16) u88 88),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 (R u43 Z2393 43) 45),Z3388⟩,⟨⟨Z596,(R (R Z5209 u22 22) u90 90),Z596,Z596⟩,⟨Z1782,(R Z7668 u88 88),Z1782,Z1782⟩,(R u49 Z2588 49),Z3656⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4052 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z979 87),(R Z6758 u104 104),(R u87 Z979 87),(R u87 Z979 87)⟩,Z2056,Z2846⟩,⟨⟨(R u1 Z195 1),(R (R Z4757 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1301 u90 90),(R (R Z7062 u16 16) u104 104),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u60 (R u43 Z2248 43) 60),(R u45 Z3121 45)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z5118 u14 14) u78 78) u90 90),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u62 (R u30 Z1526 30) 62),(R Z7381 u16 16),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,(R Z2483 u104 104),Z3465⟩,⟨⟨(R u45 Z633 45),(R Z5484 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1853,(R Z7718 u104 104),Z1853,Z1853⟩,(R u60 Z2639 60),Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4146 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z6824 u88 88),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,(R u45 (R u43 Z2115 43) 45),(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R Z4909 u14 14) u78 78),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u30 Z1325 30),(R Z7194 u95 95),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u45 Z2307 45),Z3239⟩,⟨⟨Z475,(R (R Z5138 u14 14) u78 78),Z475,Z475⟩,⟨Z1630,(R Z7438 u104 104),Z1630,Z1630⟩,(R u113 Z2511 113),Z3525⟩,⟨⟨Z752,(R Z5632 u90 90),Z752,Z752⟩,⟨Z1890,(R Z7768 u64 64),Z1890,Z1890⟩,(R u113 Z2712 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4172 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R (R Z6862 u64 64) u95 95),Z1140,Z1140⟩,Z2206,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z328,(R Z4986 u90 90),Z328,Z328⟩,⟨(R Z1409 u95 95),(R Z7291 u64 64),(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u109 Z2324 109),Z3317⟩,⟨⟨(R u107 Z547 107),(R (R Z5158 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7556 u64 64) u104 104),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2531 49),Z3602⟩,⟨⟨Z823,(R Z6006 u104 104),Z823,Z823⟩,⟨Z1968,(R Z7826 u64 64),Z1968,Z1968⟩,Z2772,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z922 84),(R Z6715 u16 16),(R u84 Z922 84),(R u84 Z922 84)⟩,Z2041,Z2821⟩,⟨⟨Z178,Z4576,Z178,Z178⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z6995 u104 104),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,(R u107 Z2236 107),(R u60 Z3061 60)⟩,⟨⟨Z363,(R (R (R Z5091 u14 14) u22 22) u78 78),Z363,Z363⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z7351 u16 16),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u109 (R u107 Z2419 107) 109),Z3417⟩,⟨⟨Z605,(R Z5218 u22 22),Z605,Z605⟩,⟨(R u107 Z1815 107),(R (R Z7675 u88 88) u104 104),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2603 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1018 84),(R Z6774 u16 16),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2060,Z2853⟩,⟨⟨(R u65 Z225 65),(R (R Z4767 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1308 30),(R Z7131 u104 104),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u60 (R u43 Z2252 43) 60),(R u109 Z3150 109)⟩,⟨⟨Z406,(R (R (R Z5122 u14 14) u78 78) u90 90),Z406,Z406⟩,⟨Z1575,(R (R Z7385 u16 16) u104 104),Z1575,Z1575⟩,(R u49 Z2490 49),Z3491⟩,⟨⟨(R u109 Z660 109),(R Z5592 u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1862,(R Z7746 u95 95),Z1862,Z1862⟩,(R u84 Z2661 84),Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4151 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z6840 u95 95),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u109 (R u107 Z2141 107) 109),(R u49 Z2902 49)⟩,⟨⟨Z285,(R (R Z4913 u14 14) u78 78),Z285,Z285⟩,⟨Z1361,(R Z7228 u88 88),Z1361,Z1361⟩,(R u45 Z2311 45),(R Z3261 u95 95)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5142 u14 14) u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R (R Z1672 u88 88) u94 94) u95 95),Z7451,(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R (R Z1672 u88 88) u94 94) u95 95)⟩,(R u113 Z2515 113),Z3550⟩,⟨⟨(R Z774 u95 95),Z5653,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u109 Z1924 109),(R Z7801 u95 95),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2719 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4324 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1146 u94 94),(R Z6871 u104 104),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u43 Z2214 43),(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u87 Z332 87),Z5017,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1413,(R (R Z7299 u16 16) u95 95),Z1413,Z1413⟩,(R u109 Z2328 109),Z3322⟩,⟨⟨(R u107 Z556 107),(R (R Z5165 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1755,(R (R Z7644 u88 88) u95 95),Z1755,Z1755⟩,(R u113 Z2551 113),Z3619⟩,⟨⟨(R Z827 u78 78),Z6226,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1986,(R Z7833 u104 104),Z1986,Z1986⟩,(R Z2781 u126 126),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3902 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z6725 u104 104),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,(R Z2047 u104 104),(R u87 Z2831 87)⟩,⟨⟨Z182,Z4624,Z182,Z182⟩,⟨Z1275,(R Z7012 u95 95),Z1275,Z1275⟩,(R u107 Z2240 107),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z372,(R (R (R Z5095 u14 14) u22 22) u78 78),Z372,Z372⟩,⟨(R u30 Z1471 30),(R (R Z7370 u16 16) u95 95),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R Z2456 u64 64),Z3434⟩,⟨⟨Z612,Z5257,Z612,Z612⟩,⟨(R u107 Z1828 107),(R Z7679 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2613 113),Z3688⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1029 84),(R Z6787 u104 104),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2064,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z4827 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,(R Z7159 u104 104),Z1317,Z1317⟩,(R u107 Z2273 107),Z3211⟩,⟨⟨(R u65 Z434 65),(R (R Z5128 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1582,(R (R Z7391 u16 16) u64 64),Z1582,Z1582⟩,(R u49 Z2497 49),Z3498⟩,⟨⟨Z724,(R Z5604 u90 90),Z724,Z724⟩,⟨Z1877,(R Z7757 u104 104),Z1877,Z1877⟩,(R u84 Z2670 84),Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4158 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1076,Z6844,Z1076,Z1076⟩,Z2178,(R u113 Z2924 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z4917 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1383,Z7246,Z1383,Z1383⟩,(R u109 Z2315 109),Z3299⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5148 u14 14) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1676 u88 88) u95 95),(R (R Z7478 u64 64) u104 104),(R (R Z1676 u88 88) u95 95),(R (R Z1676 u88 88) u95 95)⟩,(R u113 Z2520 113),Z3572⟩,⟨⟨Z809,Z5697,Z809,Z809⟩,⟨Z1939,(R (R Z7806 u95 95) u104 104),Z1939,Z1939⟩,Z2734,Z3820⟩⟩,⟨⟨⟨Z146,(R Z4422 u90 90),Z146,Z146⟩,⟨(R u87 Z1190 87),(R Z6885 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2223 43),(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u87 Z340 87),(R (R Z5061 u14 14) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1419,(R (R Z7314 u16 16) u104 104),Z1419,Z1419⟩,(R u62 (R u45 Z2332 45) 62),Z3339⟩,⟨⟨Z573,(R (R Z5172 u14 14) u78 78),Z573,Z573⟩,⟨Z1771,(R Z7649 u88 88),Z1771,Z1771⟩,(R u113 Z2555 113),Z3635⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6289 u16 16) u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1990 u104 104),(R Z7837 u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R Z2786 u126 126),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4016,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 (R u84 Z968 84) 87),Z6738,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,Z2052,Z2840⟩,⟨⟨(R u84 Z186 84),Z4741,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1292,(R Z7025 u104 104),Z1292,Z1292⟩,(R u43 Z2244 43),Z3105⟩,⟨⟨Z381,(R (R (R Z5101 u14 14) u22 22) u78 78),Z381,Z381⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z7374 u16 16) u95 95),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R (R Z2460 u16 16) u64 64),Z3460⟩,⟨⟨Z616,(R (R Z5431 u22 22) u90 90),Z616,Z616⟩,⟨Z1841,(R (R Z7684 u64 64) u88 88),Z1841,Z1841⟩,Z2626,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4139 u14 14) u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z6812 u104 104),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,Z2068,Z2868⟩,⟨⟨Z247,Z4868,Z247,Z247⟩,⟨Z1321,(R (R Z7182 u16 16) u104 104),Z1321,Z1321⟩,(R u45 Z2299 45),(R Z3235 u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R Z5132 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1591,(R (R Z7396 u16 16) u64 64),Z1591,Z1591⟩,(R u113 Z2507 113),Z3506⟩,⟨⟨(R Z748 u16 16),(R Z5619 u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1886 u104 104),(R Z7762 u64 64),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u49 Z2682 49),Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4165 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1093,(R Z6856 u95 95),Z1093,Z1093⟩,Z2202,Z2942⟩,⟨⟨Z300,(R Z4979 u90 90),Z300,Z300⟩,⟨Z1389,(R (R Z7282 u64 64) u104 104),Z1389,Z1389⟩,(R u109 Z2320 109),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u43 Z522 43),(R (R Z5152 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7525 u104 104),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2524 49),Z3581⟩,⟨⟨Z813,Z5957,Z813,Z813⟩,⟨Z1962,(R (R Z7817 u64 64) u95 95),Z1962,Z1962⟩,(R Z2757 u22 22),Z3827⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4438 u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z6926 u16 16) u104 104),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u107 Z2227 107),(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u87 Z346 87),(R (R Z5065 u14 14) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u60 Z1426 60),(R (R Z7336 u16 16) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2356 109),Z3373⟩,⟨⟨Z589,(R (R Z5179 u14 14) u78 78),Z589,Z589⟩,⟨Z1778,(R (R (R Z7661 u88 88) u95 95) u104 104),Z1778,Z1778⟩,Z2575,Z3649⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6562,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1995 u104 104),(R (R Z7842 u64 64) u104 104),(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2795,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z906 u20 20) u22 22),Z6682,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z2021,(R Z7851 u64 64),Z2021,Z2021⟩,Z2818⟩,⟨⟨(R u84 Z175 84),(R Z4456 u90 90),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R Z6976 u88 88) u104 104),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,(R u107 Z2233 107),(R u107 Z3044 107)⟩,⟨⟨Z357,(R (R Z5072 u14 14) u78 78),Z357,Z357⟩,⟨Z1445,(R (R Z7341 u16 16) u88 88),Z1445,Z1445⟩,(R u45 (R u43 Z2394 43) 45),Z3392⟩,⟨⟨Z597,(R Z5210 u22 22),Z597,Z597⟩,⟨Z1784,(R Z7671 u88 88),Z1784,Z1784⟩,(R u49 Z2590 49),Z3671⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4064 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z980 87),(R (R Z6767 u16 16) u88 88),(R u87 Z980 87),(R u87 Z980 87)⟩,Z2057,Z2847⟩,⟨⟨(R u1 Z200 1),(R (R Z4758 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1302 u90 90),(R Z7066 u16 16),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u43 Z2249 43),(R u109 Z3143 109)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z5119 u14 14) u78 78) u90 90),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u62 (R u30 Z1532 30) 62),(R (R Z7382 u16 16) u64 64),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,Z2484,Z3467⟩,⟨⟨(R u45 Z634 45),(R Z5494 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1856,(R Z7726 u64 64),Z1856,Z1856⟩,(R u60 Z2645 60),Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4148 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,(R (R Z6828 u64 64) u88 88),Z1042,Z1042⟩,(R u109 (R u107 Z2129 107) 109),(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z276,(R (R Z4910 u14 14) u78 78),Z276,Z276⟩,⟨(R u30 Z1326 30),(R Z7196 u104 104),(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u45 Z2308 45),Z3242⟩,⟨⟨(R Z484 u14 14),(R (R Z5139 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u30 Z1636 30),Z7442,(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u113 Z2512 113),Z3545⟩,⟨⟨Z755,(R Z5638 u90 90),Z755,Z755⟩,⟨(R u45 Z1892 45),(R (R Z7797 u95 95) u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2713 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4176 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z6863 u104 104),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u43 Z2211 43),(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R u87 Z329 87),Z4992,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1410,(R Z7292 u64 64),Z1410,Z1410⟩,(R u109 Z2325 109),Z3318⟩,⟨⟨(R u107 Z548 107),(R (R Z5159 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1731,(R Z7621 u104 104),Z1731,Z1731⟩,(R u49 Z2532 49),Z3613⟩,⟨⟨(R Z824 u78 78),(R Z6007 u104 104),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1975,Z7828,Z1975,Z1975⟩,Z2773,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z928,(R Z6719 u88 88),Z928,Z928⟩,(R Z2043 u104 104),(R u87 Z2822 87)⟩,⟨⟨(R u84 Z179 84),Z4592,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1254,Z6999,Z1254,Z1254⟩,(R u107 Z2237 107),(R u60 Z3067 60)⟩,⟨⟨Z365,(R (R (R Z5092 u14 14) u22 22) u78 78),Z365,Z365⟩,⟨Z1466,(R (R Z7354 u16 16) u95 95),Z1466,Z1466⟩,(R u109 (R u107 Z2420 107) 109),Z3418⟩,⟨⟨Z608,(R Z5241 u90 90),Z608,Z608⟩,⟨(R u107 Z1818 107),(R (R Z7676 u88 88) u104 104),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2604 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4092,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1019 84),(R Z6777 u16 16),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2061,Z2856⟩,⟨⟨(R u65 Z226 65),Z4774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1312 30),Z7135,(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u107 Z2269 107),(R u109 Z3151 109)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5123 u14 14) u78 78) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1576,(R (R Z7386 u16 16) u104 104),Z1576,Z1576⟩,(R u49 Z2491 49),Z3493⟩,⟨⟨(R u109 Z663 109),(R Z5593 u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1863,(R Z7754 u104 104),Z1863,Z1863⟩,(R u84 Z2664 84),Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4152 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1070 87),Z6841,(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2155,(R u49 Z2908 49)⟩,⟨⟨Z286,(R (R Z4914 u14 14) u78 78),Z286,Z286⟩,⟨Z1362,Z7238,Z1362,Z1362⟩,(R u45 Z2312 45),(R Z3262 u95 95)⟩,⟨⟨(R Z507 u78 78),(R (R Z5143 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R Z1673 u88 88) u94 94) u95 95),(R Z7466 u95 95),(R (R (R Z1673 u88 88) u94 94) u95 95),(R (R (R Z1673 u88 88) u94 94) u95 95)⟩,(R u113 Z2516 113),Z3553⟩,⟨⟨(R Z775 u95 95),Z5662,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u109 Z1925 109),(R (R Z7802 u64 64) u95 95),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2720 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4336 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z6872 u104 104),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u43 Z2216 43),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u87 Z334 87),Z5042,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1414,(R (R Z7301 u16 16) u104 104),Z1414,Z1414⟩,Z2329,Z3326⟩,⟨⟨(R u107 Z557 107),(R (R Z5166 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1756,(R (R Z7646 u88 88) u104 104),Z1756,Z1756⟩,(R u113 Z2552 113),Z3620⟩,⟨⟨(R Z829 u78 78),(R (R Z6245 u16 16) u88 88),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1987,(R Z7834 u104 104),Z1987,Z1987⟩,(R Z2782 u126 126),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3978 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z958 u20 20) u23 23),Z6729,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,Z2048,(R u87 Z2832 87)⟩,⟨⟨(R u84 Z183 84),Z4628,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1276,(R Z7013 u95 95),Z1276,Z1276⟩,(R u107 Z2241 107),(R u60 Z3076 60)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5096 u14 14) u22 22) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R (R Z7371 u16 16) u95 95) u104 104),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,(R Z2457 u16 16),Z3436⟩,⟨⟨Z613,Z5258,Z613,Z613⟩,⟨Z1833,(R Z7680 u88 88),Z1833,Z1833⟩,(R u113 Z2614 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1030 84),Z6796,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2065,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z233 65),(R Z4828 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1318 30),(R Z7161 u104 104),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u107 Z2275 107),Z3229⟩,⟨⟨(R u65 Z437 65),(R (R Z5129 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1584,(R Z7392 u16 16),Z1584,Z1584⟩,(R u49 Z2499 49),Z3500⟩,⟨⟨Z736,(R Z5611 u90 90),Z736,Z736⟩,⟨Z1879,(R (R Z7758 u64 64) u104 104),Z1879,Z1879⟩,(R u84 Z2673 84),Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4160 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1077,Z6845,Z1077,Z1077⟩,Z2179,(R u113 Z2928 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z4920 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1384,(R Z7251 u104 104),Z1384,Z1384⟩,(R u109 Z2316 109),Z3300⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5149 u14 14) u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R Z1677 u88 88) u94 94),Z7484,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,(R u113 Z2521 113),Z3575⟩,⟨⟨Z810,Z5716,Z810,Z810⟩,⟨Z1943,(R (R (R Z7807 u64 64) u95 95) u104 104),Z1943,Z1943⟩,(R u62 Z2742 62),Z3823⟩⟩,⟨⟨⟨Z152,(R Z4424 u90 90),Z152,Z152⟩,⟨(R u87 Z1193 87),(R Z6889 u88 88),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u43 Z2224 43),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u87 Z342 87),(R (R Z5062 u14 14) u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u60 Z1420 60),(R (R Z7319 u16 16) u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2334 45),Z3341⟩,⟨⟨(R Z586 u16 16),(R (R Z5173 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1772,(R Z7650 u88 88),Z1772,Z1772⟩,(R u113 Z2556 113),Z3637⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6486 u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1991 u104 104),(R Z7838 u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2787,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R Z6740 u95 95),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,Z2053,Z2841⟩,⟨⟨(R u84 Z187 84),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1293,(R (R Z7026 u64 64) u104 104),Z1293,Z1293⟩,(R u60 (R u43 Z2245 43) 60),(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z384,(R (R (R Z5115 u14 14) u78 78) u90 90),Z384,Z384⟩,⟨(R Z1517 u94 94),(R (R Z7375 u16 16) u95 95),(R Z1517 u94 94),(R Z1517 u94 94)⟩,Z2477,Z3462⟩,⟨⟨Z617,(R (R Z5435 u22 22) u90 90),Z617,Z617⟩,⟨Z1847,(R (R Z7686 u64 64) u88 88),Z1847,Z1847⟩,Z2628,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4140 u14 14) u78 78) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z6819 u88 88),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,Z2069,Z2871⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4904 u14 14) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1322,(R Z7186 u16 16),Z1322,Z1322⟩,(R u45 Z2300 45),(R Z3236 u64 64)⟩,⟨⟨Z455,(R (R Z5133 u14 14) u78 78),Z455,Z455⟩,⟨Z1625,(R (R Z7397 u16 16) u64 64),Z1625,Z1625⟩,(R u113 Z2508 113),Z3517⟩,⟨⟨(R Z749 u16 16),(R Z5625 u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1887,Z7763,Z1887,Z1887⟩,(R u49 Z2688 49),Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4166 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,(R (R Z6857 u95 95) u104 104),Z1127,Z1127⟩,Z2203,Z2946⟩,⟨⟨Z305,(R Z4981 u90 90),Z305,Z305⟩,⟨Z1390,Z7285,Z1390,Z1390⟩,(R u109 Z2321 109),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u43 Z531 43),(R (R Z5153 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7539 u95 95),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2525 49),Z3582⟩,⟨⟨Z820,Z5990,Z820,Z820⟩,⟨Z1964,(R Z7818 u104 104),Z1964,Z1964⟩,Z2763,Z3828⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4440 u90 90),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R Z6930 u16 16),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,(R u107 Z2228 107),(R u43 Z3018 43)⟩,⟨⟨Z348,(R (R Z5066 u14 14) u78 78),Z348,Z348⟩,⟨(R u60 Z1429 60),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2357 109),Z3375⟩,⟨⟨(R Z590 u16 16),(R (R Z5182 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1779,(R (R Z7665 u88 88) u95 95),Z1779,Z1779⟩,(R u49 Z2576 49),Z3652⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6658 u104 104),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1996,Z7843,Z1996,Z1996⟩,(R Z2809 u23 23),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z907 u20 20),Z6694,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2035,(R Z7852 u64 64),Z2035,Z2035⟩,Z2819⟩,⟨⟨Z176,Z4480,Z176,Z176⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R Z6981 u64 64) u88 88),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,(R u107 Z2234 107),(R u107 Z3045 107)⟩,⟨⟨Z359,(R (R (R (R Z5089 u14 14) u22 22) u78 78) u90 90),Z359,Z359⟩,⟨(R u84 Z1447 84),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 (R u43 Z2395 43) 45),Z3399⟩,⟨⟨Z602,(R Z5214 u22 22),Z602,Z602⟩,⟨(R u43 Z1789 43),(R (R Z7673 u88 88) u104 104),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2591 49),Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4072 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R Z6769 u16 16),Z982,Z982⟩,Z2058,Z2850⟩,⟨⟨(R u1 Z206 1),(R (R Z4762 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1304 u90 90),(R (R Z7067 u16 16) u64 64),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u60 (R u43 Z2250 43) 60),(R u109 Z3145 109)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z5120 u14 14) u78 78) u90 90),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u30 (R (R Z1540 u14 14) u22 22) 30),(R (R Z7383 u16 16) u104 104),(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u30 (R (R Z1540 u14 14) u22 22) 30)⟩,(R Z2485 u104 104),Z3488⟩,⟨⟨(R u109 Z657 109),(R Z5588 u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1858,(R Z7741 u95 95),Z1858,Z1858⟩,(R Z2651 u20 20),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4149 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z6829,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R u109 (R u107 Z2139 107) 109),(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z277,(R (R Z4911 u14 14) u78 78),Z277,Z277⟩,⟨Z1327,Z7200,Z1327,Z1327⟩,(R u45 Z2309 45),Z3258⟩,⟨⟨Z489,(R (R Z5140 u14 14) u78 78),Z489,Z489⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7445 u95 95),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2513 113),Z3546⟩,⟨⟨Z772,(R Z5639 u90 90),Z772,Z772⟩,⟨(R u45 Z1898 45),(R Z7798 u95 95),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2714 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4188 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z6869 u104 104),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u43 Z2212 43),(R u60 Z2962 60)⟩,⟨⟨Z330,Z5013,Z330,Z330⟩,⟨(R Z1411 u95 95),(R (R Z7295 u16 16) u88 88),(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u109 Z2326 109),Z3319⟩,⟨⟨(R u107 Z551 107),(R (R Z5160 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1742,(R (R Z7622 u64 64) u104 104),Z1742,Z1742⟩,(R u113 Z2549 113),Z3614⟩,⟨⟨(R Z825 u78 78),(R Z6008 u104 104),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1976,(R Z7829 u64 64),Z1976,Z1976⟩,Z2776,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z934 u90 90),Z6721,(R Z934 u90 90),(R Z934 u90 90)⟩,(R Z2044 u104 104),(R u87 Z2823 87)⟩,⟨⟨Z180,Z4596,Z180,Z180⟩,⟨Z1255,(R Z7000 u64 64),Z1255,Z1255⟩,(R u107 Z2238 107),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z366,(R (R (R Z5093 u14 14) u22 22) u78 78),Z366,Z366⟩,⟨(R u30 Z1467 30),(R (R Z7356 u16 16) u104 104),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3432⟩,⟨⟨Z609,Z5247,Z609,Z609⟩,⟨(R u107 Z1819 107),(R (R (R Z7677 u64 64) u88 88) u104 104),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2605 113),Z3684⟩⟩,⟨⟨⟨Z35,Z4100,Z35,Z35⟩,⟨(R u84 Z1023 84),(R (R Z6778 u16 16) u64 64),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z2062,Z2859⟩,⟨⟨(R u65 Z227 65),(R (R Z4800 u22 22) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1313 30),(R Z7152 u104 104),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u107 Z2270 107),(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5126 u14 14) u78 78) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1578,(R (R (R Z7387 u16 16) u64 64) u104 104),Z1578,Z1578⟩,(R u49 Z2495 49),Z3495⟩,⟨⟨(R u109 Z664 109),(R Z5599 u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1866,(R Z7755 u104 104),Z1866,Z1866⟩,Z2666,Z3759⟩⟩,⟨⟨⟨Z88,(R (R Z4153 u14 14) u78 78),Z88,Z88⟩,⟨(R u87 Z1071 87),(R Z6842 u104 104),(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2175,Z2916⟩,⟨⟨Z289,(R (R Z4915 u14 14) u78 78),Z289,Z289⟩,⟨Z1365,(R Z7240 u95 95),Z1365,Z1365⟩,(R u109 Z2313 109),(R Z3263 u95 95)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5144 u14 14) u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z7474 u104 104),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,(R u113 Z2518 113),Z3555⟩,⟨⟨(R Z776 u95 95),Z5668,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u109 Z1930 109),(R (R Z7803 u95 95) u104 104),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2726 113),Z3817⟩⟩,⟨⟨⟨Z139,(R Z4338 u22 22),Z139,Z139⟩,⟨(R u87 Z1186 87),(R (R Z6873 u64 64) u104 104),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2221 43),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨Z335,(R (R (R Z5058 u14 14) u22 22) u78 78),Z335,Z335⟩,⟨Z1416,(R Z7305 u16 16),Z1416,Z1416⟩,(R u45 Z2330 45),Z3328⟩,⟨⟨(R u107 Z558 107),(R (R Z5167 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1768,(R Z7647 u88 88),Z1768,Z1768⟩,(R u113 Z2553 113),Z3632⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6262 u16 16) u95 95),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1988,(R Z7835 u104 104),Z1988,Z1988⟩,(R Z2784 u126 126),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3980 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z6732 u16 16),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,Z2050,(R u87 Z2833 87)⟩,⟨⟨(R u84 Z184 84),Z4720,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1278,(R Z7014 u95 95),Z1278,Z1278⟩,Z2242,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5097 u14 14) u22 22) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z7372 u16 16) u95 95),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R (R Z2458 u16 16) u64 64),Z3437⟩,⟨⟨Z614,Z5267,Z614,Z614⟩,⟨Z1837,(R (R Z7681 u64 64) u88 88),Z1837,Z1837⟩,(R u113 Z2616 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4137 u14 14) u78 78) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1031 84),(R Z6800 u104 104),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2066,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z237 65),(R Z4832 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1319 30),(R (R Z7162 u64 64) u104 104),(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u107 Z2277 107),(R Z3232 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5130 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1585,(R Z7393 u16 16),Z1585,Z1585⟩,(R u49 Z2505 49),Z3501⟩,⟨⟨(R Z746 u16 16),(R Z5613 u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1884 u104 104),Z7759,(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R Z2675 u124 124),Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4162 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1082 87),Z6846,(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2197,(R u113 Z2934 113)⟩,⟨⟨Z296,(R Z4960 u22 22),Z296,Z296⟩,⟨Z1385,Z7255,Z1385,Z1385⟩,(R u109 Z2317 109),Z3310⟩,⟨⟨Z512,(R (R Z5150 u14 14) u78 78),Z512,Z512⟩,⟨Z1678,(R Z7485 u64 64),Z1678,Z1678⟩,Z2522,Z3578⟩,⟨⟨Z811,Z5757,Z811,Z811⟩,⟨Z1956,(R Z7808 u95 95),Z1956,Z1956⟩,(R u62 Z2745 62),Z3825⟩⟩,⟨⟨⟨Z159,(R Z4434 u90 90),Z159,Z159⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R Z6895 u104 104),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,(R u43 Z2225 43),Z2999⟩,⟨⟨(R u87 Z343 87),(R (R Z5063 u14 14) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u60 Z1423 60),(R (R Z7326 u16 16) u104 104),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u62 (R u45 Z2335 45) 62),Z3352⟩,⟨⟨(R Z587 u16 16),(R (R Z5177 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1774,(R (R Z7651 u64 64) u88 88),Z1774,Z1774⟩,(R u113 Z2557 113),Z3639⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6545 u104 104),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1992 u104 104),(R (R Z7839 u64 64) u104 104),(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2789,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z970 84),(R Z6742 u104 104),(R u84 Z970 84),(R u84 Z970 84)⟩,Z2054,Z2843⟩,⟨⟨Z189,(R (R (R Z4755 u14 14) u78 78) u90 90),Z189,Z189⟩,⟨Z1296,(R Z7036 u64 64),Z1296,Z1296⟩,(R u43 Z2246 43),(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z390,(R (R (R Z5116 u14 14) u78 78) u90 90),Z390,Z390⟩,⟨(R Z1518 u95 95),(R (R (R Z7376 u16 16) u64 64) u95 95),(R Z1518 u95 95),(R Z1518 u95 95)⟩,Z2480,Z3463⟩,⟨⟨Z618,(R (R Z5437 u22 22) u90 90),Z618,Z618⟩,⟨Z1849,(R (R Z7687 u64 64) u88 88),Z1849,Z1849⟩,(R u60 Z2633 60),Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4142 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z6822 u88 88),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,(R u45 (R u43 Z2103 43) 45),Z2877⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4906 u14 14) u22 22) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1323,Z7191,Z1323,Z1323⟩,(R u45 Z2301 45),Z3237⟩,⟨⟨Z459,(R (R Z5134 u14 14) u78 78),Z459,Z459⟩,⟨(R u30 Z1626 30),Z7434,(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u113 Z2509 113),Z3519⟩,⟨⟨Z750,(R Z5626 u90 90),Z750,Z750⟩,⟨(R Z1888 u104 104),Z7764,(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u49 Z2694 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4167 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,(R Z6858 u95 95),Z1128,Z1128⟩,Z2204,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z309,(R Z4983 u90 90),Z309,Z309⟩,⟨(R Z1407 u95 95),(R Z7286 u64 64),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u109 Z2322 109),(R Z3315 u124 124)⟩,⟨⟨(R u107 Z542 107),(R (R Z5156 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7540 u95 95) u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2526 49),Z3598⟩,⟨⟨Z821,Z5992,Z821,Z821⟩,⟨Z1965,(R Z7821 u104 104),Z1965,Z1965⟩,Z2764,Z3829⟩⟩,⟨⟨⟨Z172,(R Z4445 u90 90),Z172,Z172⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R Z6931 u16 16) u64 64),(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,(R u107 Z2229 107),(R u107 Z3037 107)⟩,⟨⟨Z353,(R (R Z5067 u14 14) u78 78),Z353,Z353⟩,⟨(R u60 Z1432 60),(R (R Z7338 u16 16) u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2360 109),Z3378⟩,⟨⟨(R Z591 u16 16),(R (R Z5183 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1780,(R (R (R Z7666 u64 64) u88 88) u95 95),Z1780,Z1780⟩,(R u49 Z2578 49),Z3653⟩,⟨⟨Z883,(R Z6666 u104 104),Z883,Z883⟩,⟨Z2017,(R Z7845 u64 64),Z2017,Z2017⟩,Z2815,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z921 84),Z6713,(R u84 Z921 84),(R u84 Z921 84)⟩,Z2038,(R u87 Z2820 87)⟩,⟨⟨(R u84 Z177 84),Z4492,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z6993 u95 95),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,(R u107 Z2235 107),(R Z3047 u124 124)⟩,⟨⟨Z360,(R (R (R Z5090 u14 14) u22 22) u78 78),Z360,Z360⟩,⟨(R u84 Z1456 84),(R (R Z7347 u16 16) u104 104),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u109 (R u107 Z2409 107) 109),Z3412⟩,⟨⟨Z603,(R Z5215 u22 22),Z603,Z603⟩,⟨Z1807,(R (R Z7674 u88 88) u104 104),Z1807,Z1807⟩,(R u113 Z2602 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),(R (R Z6773 u16 16) u104 104),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2059,Z2852⟩,⟨⟨(R u65 Z221 65),(R (R Z4763 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1305 u90 90),(R (R Z7112 u88 88) u104 104),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u43 Z2251 43),(R u109 Z3147 109)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z5121 u14 14) u78 78) u90 90),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1573,(R (R Z7384 u16 16) u104 104),Z1573,Z1573⟩,(R Z2486 u104 104),Z3489⟩,⟨⟨(R u109 Z659 109),(R Z5590 u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1859,(R (R Z7742 u95 95) u104 104),Z1859,Z1859⟩,Z2660,Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4150 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z6833 u104 104),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u109 (R u107 Z2140 107) 109),(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z283,(R (R Z4912 u14 14) u78 78),Z283,Z283⟩,⟨Z1360,(R Z7227 u88 88),Z1360,Z1360⟩,(R u45 Z2310 45),(R Z3260 u95 95)⟩,⟨⟨Z500,(R (R Z5141 u14 14) u78 78),Z500,Z500⟩,⟨Z1670,(R Z7447 u104 104),Z1670,Z1670⟩,(R u113 Z2514 113),Z3547⟩,⟨⟨(R Z773 u95 95),(R Z5642 u90 90),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u109 Z1918 109),(R Z7800 u95 95),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2718 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4319 u22 22) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z6870 u104 104),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u43 Z2213 43),(R u62 Z2965 62)⟩,⟨⟨Z331,Z5015,Z331,Z331⟩,⟨(R Z1412 u95 95),(R Z7296 u16 16),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u109 Z2327 109),Z3320⟩,⟨⟨(R u107 Z554 107),(R (R Z5164 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1754,(R Z7633 u88 88),Z1754,Z1754⟩,(R u113 Z2550 113),Z3616⟩,⟨⟨(R Z826 u78 78),Z6194,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1979,(R Z7831 u64 64),Z1979,Z1979⟩,Z2779,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R Z6723 u95 95),Z936,Z936⟩,(R Z2046 u104 104),(R u87 Z2828 87)⟩,⟨⟨(R u84 Z181 84),Z4600,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1258,(R (R Z7010 u95 95) u104 104),Z1258,Z1258⟩,(R u107 Z2239 107),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z369,(R (R (R Z5094 u14 14) u22 22) u78 78),Z369,Z369⟩,⟨(R u30 Z1468 30),(R (R Z7361 u16 16) u64 64),(R u30 Z1468 30),(R u30 Z1468 30)⟩,Z2435,Z3433⟩,⟨⟨Z610,Z5248,Z610,Z610⟩,⟨(R u107 Z1827 107),(R Z7678 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2612 113),Z3686⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4124 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1024 84),Z6783,(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z2063,(R Z2861 u64 64)⟩,⟨⟨(R u65 Z231 65),(R Z4805 u22 22),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1314 30),(R Z7158 u104 104),(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u107 Z2272 107),(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R Z5127 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1579,(R Z7388 u16 16),Z1579,Z1579⟩,(R u49 Z2496 49),Z3496⟩,⟨⟨(R Z665 u78 78),(R Z5600 u90 90),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1867,(R Z7756 u104 104),Z1867,Z1867⟩,(R u84 Z2667 84),Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4156 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1072 87),Z6843,(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2176,(R u113 Z2921 113)⟩,⟨⟨Z292,(R (R Z4916 u14 14) u78 78),Z292,Z292⟩,⟨Z1371,(R Z7242 u104 104),Z1371,Z1371⟩,(R u109 Z2314 109),Z3298⟩,⟨⟨(R Z509 u90 90),(R (R Z5147 u14 14) u78 78),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u95 95),(R Z7477 u104 104),(R (R (R Z1675 u88 88) u94 94) u95 95),(R (R (R Z1675 u88 88) u94 94) u95 95)⟩,(R u113 Z2519 113),Z3557⟩,⟨⟨Z808,Z5671,Z808,Z808⟩,⟨(R u109 Z1931 109),(R (R Z7805 u95 95) u104 104),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2731,Z3818⟩⟩,⟨⟨⟨Z141,(R Z4352 u22 22),Z141,Z141⟩,⟨(R u87 Z1187 87),(R Z6883 u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2222 43),(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u87 Z336 87),(R (R (R Z5060 u14 14) u78 78) u90 90),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u60 Z1417 60),(R (R Z7306 u16 16) u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2331 45),Z3337⟩,⟨⟨Z565,(R (R Z5171 u14 14) u78 78),Z565,Z565⟩,⟨Z1770,(R Z7648 u88 88),Z1770,Z1770⟩,(R u113 Z2554 113),Z3633⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6264 u16 16) u95 95),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1989,(R (R Z7836 u64 64) u104 104),Z1989,Z1989⟩,(R Z2785 u126 126),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3992 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u84 Z967 84) 87),(R Z6736 u88 88),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,Z2051,Z2834⟩,⟨⟨Z185,(R (R Z4733 u14 14) u78 78),Z185,Z185⟩,⟨Z1279,(R (R Z7015 u64 64) u95 95),Z1279,Z1279⟩,(R u43 Z2243 43),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z380,(R (R (R Z5098 u14 14) u22 22) u78 78),Z380,Z380⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z7373 u16 16) u95 95),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R (R Z2459 u16 16) u64 64),Z3439⟩,⟨⟨Z615,Z5276,Z615,Z615⟩,⟨Z1840,(R Z7682 u88 88),Z1840,Z1840⟩,(R u113 Z2617 113),Z3712⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4138 u14 14) u78 78) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1035 84),Z6808,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z2067,Z2867⟩,⟨⟨(R u65 Z239 65),(R Z4834 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1320 30),(R Z7173 u16 16),(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u45 Z2297 45),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5131 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1588,(R (R Z7394 u16 16) u64 64),Z1588,Z1588⟩,(R u113 Z2506 113),Z3505⟩,⟨⟨(R Z747 u16 16),(R Z5617 u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1885 u104 104),Z7761,(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2681,Z3764⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4164 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1083 87),(R Z6847 u64 64),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2201,(R u113 Z2937 113)⟩,⟨⟨(R Z298 u78 78),(R Z4961 u22 22),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1388,(R Z7278 u104 104),Z1388,Z1388⟩,(R u109 Z2319 109),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u43 Z519 43),(R (R Z5151 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7488 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2523 49),Z3579⟩,⟨⟨Z812,Z5767,Z812,Z812⟩,⟨Z1959,(R (R Z7816 u64 64) u95 95),Z1959,Z1959⟩,(R u62 Z2748 62),Z3826⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4436 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R Z6920 u16 16) u88 88),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,(R u107 Z2226 107),(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u87 Z345 87),(R (R Z5064 u14 14) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1425,(R (R (R Z7335 u16 16) u88 88) u95 95),Z1425,Z1425⟩,(R u62 (R u45 Z2337 45) 62),Z3372⟩,⟨⟨(R Z588 u16 16),(R (R Z5178 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1775,(R (R Z7660 u88 88) u95 95),Z1775,Z1775⟩,(R u113 Z2558 113),Z3641⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6546 u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1993 u104 104),(R (R Z7841 u64 64) u104 104),(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z2792,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4050 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z971 84),Z6754,(R u84 Z971 84),(R u84 Z971 84)⟩,Z2055,Z2844⟩,⟨⟨Z194,(R (R Z4756 u14 14) u78 78),Z194,Z194⟩,⟨Z1299,(R (R Z7056 u16 16) u88 88),Z1299,Z1299⟩,(R u43 Z2247 43),(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5117 u14 14) u78 78) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R (R Z7377 u16 16) u104 104),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,(R Z2482 u104 104),Z3464⟩,⟨⟨(R u45 Z631 45),(R (R Z5439 u22 22) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1850,Z7695,Z1850,Z1850⟩,(R u60 Z2636 60),Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4144 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z6823 u88 88) u104 104),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,(R u45 (R u43 Z2114 43) 45),(R Z2888 u88 88)⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R (R Z4908 u14 14) u78 78) u90 90),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u30 Z1324 30),Z7192,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u45 Z2306 45),Z3238⟩,⟨⟨Z463,(R (R Z5137 u14 14) u78 78),Z463,Z463⟩,⟨(R u30 Z1627 30),(R Z7436 u95 95),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u113 Z2510 113),Z3521⟩,⟨⟨Z751,(R Z5628 u90 90),Z751,Z751⟩,⟨(R Z1889 u104 104),(R Z7765 u64 64),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u113 Z2708 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4168 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,(R Z6861 u95 95),Z1131,Z1131⟩,Z2205,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨(R Z321 u23 23),(R Z4985 u90 90),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1408 u95 95),Z7288,(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u109 Z2323 109),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u107 Z545 107),(R (R Z5157 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7555 u104 104),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2529 49),Z3601⟩,⟨⟨Z822,(R Z6005 u104 104),Z822,Z822⟩,⟨Z1967,(R (R Z7822 u64 64) u104 104),Z1967,Z1967⟩,Z2770,Z3830⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4448 u90 90),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1221,(R Z6951 u95 95),Z1221,Z1221⟩,(R u107 Z2230 107),(R u107 Z3041 107)⟩,⟨⟨Z354,(R (R Z5068 u14 14) u78 78),Z354,Z354⟩,⟨(R Z1434 u20 20),(R (R Z7339 u16 16) u88 88),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u45 (R u43 Z2383 43) 45),Z3380⟩,⟨⟨Z592,(R (R Z5186 u14 14) u78 78),Z592,Z592⟩,⟨Z1781,(R (R Z7667 u88 88) u104 104),Z1781,Z1781⟩,(R u49 Z2579 49),Z3654⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R Z6669 u64 64) u104 104),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z2018,(R Z7847 u64 64),Z2018,Z2018⟩,Z2816,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24808 ok24808)
