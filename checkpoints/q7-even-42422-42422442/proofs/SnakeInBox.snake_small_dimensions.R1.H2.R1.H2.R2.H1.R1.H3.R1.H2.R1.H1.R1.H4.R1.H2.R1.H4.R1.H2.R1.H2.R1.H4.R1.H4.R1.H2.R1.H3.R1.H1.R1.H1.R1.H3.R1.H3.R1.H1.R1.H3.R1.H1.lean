import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s13688 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 103365233573926) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 136352328261784) (lf 62129453998121) (lf 1245208)) (node (lf 43432789794827) (lf 13893165191) (lf 16175186156) (lf 1638472)) (node (lf 1279055281267048460) (lf 9003002017000365523092) (lf 17114816747) (lf 122604673695752)) (node (lf 1044936279962468516) (lf 1024093) (lf 3293511) (lf 90169885884436))) (node (node (node (lf 11074084997) (lf 1062952873400696880) (lf 11074084997) (lf 11074084997)) (lf 8389140541) (lf 7449976939) (lf 9371954879332323426328)) (node (lf 10738565256) (lf 5302231115) (lf 13724918087124272316500) (lf 123158724870216)) (node (lf 106113677910169) (lf 2023575) (lf 1139548160517701820) (lf 747672308155727880)) (node (lf 59927477723179) (lf 1843297) (lf 3440993) (lf 1098979474886524984))) (node (node (lf 7305658333200028598407) (lf 17114325151) (lf 132507057873069) (lf 109961766567966)) (node (lf 2080579607) (lf 1062970472097464460) (lf 8523800679) (lf 138555109113976)) (node (lf 1324114368224616454) (lf 15101272265) (lf 3293449) (lf 6125057699778824273932)) (node (lf 130304812884133) (lf 1925351) (lf 3482023) (lf 91270471270436))) (node (node (lf 1006739467) (lf 106115490054304) (lf 8523735119) (lf 138549740404776)) (node (lf 101715094462601) (lf 62128917192781) (lf 136905641238713) (lf 139653010145376)) (node (lf 31339370061861) (lf 1810587) (lf 3490079) (lf 93467883945996)) (node (lf 4362477609) (lf 16443547845) (lf 3539325) (lf 8707709969688055742500)))) (node (node (node (node (lf 1138823) (lf 846770192460939306) (lf 1138823) (lf 1138823)) (lf 12819341483) (lf 136905372803303) (lf 123155503644696)) (node (lf 10671480967) (lf 57729259986953) (lf 16577896691) (lf 1835104)) (node (lf 1279072875734794252) (lf 778263) (lf 2072701) (lf 1004406080392364044)) (node (lf 11611234443) (lf 14832804045) (lf 3359055) (lf 103364025614356))) (node (node (node (lf 13221601413) (lf 655408) (lf 13221601413) (lf 13221601413)) (lf 16980123837) (lf 15906726091) (lf 8264898036627138740254)) (node (lf 12013707411) (lf 1053955576194228362) (lf 139104933028069) (lf 116561923440716)) (node (lf 123708011454623) (lf 8120901717) (lf 14093884496544902529118) (lf 1044909887320358920)) (node (lf 59926672416805) (lf 1585320401457348688) (lf 3539297) (lf 12751994942))) (node (node (lf 9740061028098481635332) (lf 35738356260913) (lf 139104396091597) (lf 138549069316126)) (node (lf 10268893331) (lf 100949364644900102929432590) (lf 16712130791) (lf 139651399532616)) (node (lf 15436406918) (lf 14564270233) (lf 3408153) (lf 6936714439023520940044)) (node (lf 1062952877763674276) (lf 7315726437) (lf 3277175) (lf 8707628904894762926116))) (node (node (lf 11476787339) (lf 11953940565910847266820) (lf 132507192058063) (lf 9298239969427482083368)) (node (lf 6789122479188201341064) (lf 1745107) (lf 9187586568371679461560) (lf 8265060189303468556360)) (node (lf 57728185999397) (lf 1663131) (lf 3162407) (lf 1062926485121531916)) (node (lf 16308920467) (lf 7986864231) (lf 3506559) (lf 129753378816036)))) (node (node (node (node (lf 872488965) (lf 8707709972986590625834) (lf 872488965) (lf 872488965)) (lf 16845889707) (lf 136905372803273) (lf 139648178307096)) (node (lf 9597722761) (lf 99135754527527676485877768) (lf 2007157) (lf 2080894)) (node (lf 10551960982613777399822) (lf 103367511432038938879508502) (lf 14020088513050675216444) (lf 122608163455024)) (node (lf 26941055131685) (lf 794719) (lf 3424597) (lf 1098968479770247204))) (node (node (node (lf 1105927) (lf 103366441533496) (lf 1105927) (lf 1105927)) (lf 1564735) (lf 15772246187) (lf 105563719991326)) (node (lf 5704425477) (lf 100344827939109294114947140) (lf 1135043461982863588) (lf 123159530176596)) (node (lf 15101075617) (lf 6510288921) (lf 1148555360443678942) (lf 127552476479496)) (node (lf 33538124849165) (lf 1013431976714764448) (lf 3309923) (lf 15570567272))) (node (node (lf 13490004103) (lf 1441187619047702576) (lf 139104127393965) (lf 1376296)) (node (lf 10671546503) (lf 44535523156041) (lf 66528306077753) (lf 136353267253326)) (node (lf 22542605918217) (lf 680011) (lf 3440925) (lf 6272640659568023879692)) (node (lf 4228259883) (lf 6778560549) (lf 3449251) (lf 90165322580004))) (node (node (lf 5167489035) (lf 125908377182341) (lf 1974385) (lf 116559775957036)) (node (lf 7969822190145161576584) (lf 64327135043605) (lf 8389615723) (lf 8855446071655795523656)) (node (lf 57727649128457) (lf 6510321741) (lf 3375425) (lf 103363488743436)) (node (lf 66524816023593) (lf 15638257831) (lf 8264852997332330070040) (lf 846767993437683750)))) (node (node (node (node (lf 4630618117) (lf 1044936275599491120) (lf 4630618117) (lf 4630618117)) (lf 1126004373065121946) (lf 8855486620552901755048) (lf 123155503644696)) (node (lf 87970460827784) (lf 1044945627757707400) (lf 68727597867109) (lf 138551351017536)) (node (lf 8191210140627843104910) (lf 1728663) (lf 139104664527037) (lf 6125057697579801018376)) (node (lf 33538124898341) (lf 1843423) (lf 3391835) (lf 104464342564912))) (node (node (node (lf 11208302727) (lf 129754989428796) (lf 11208302727) (lf 11208302727)) (lf 8523341855) (lf 68727060930605) (lf 131951999451166)) (node (lf 116558434312338) (lf 130305886871749) (lf 1135043461982748884) (lf 138553498501216)) (node (lf 125355869667493) (lf 15101272277) (lf 3162371) (lf 738678309214519308)) (node (lf 103915460059301) (lf 1594336947366314084) (lf 3285391) (lf 6789149506826970382372))) (node (node (lf 11342651529) (lf 106115624304824) (lf 7584211023) (lf 131952670539816)) (node (lf 10330573011789929414664) (lf 62127843434569) (lf 13872496543863466033208) (lf 136353669906516)) (node (lf 57727649128487) (lf 1827037) (lf 3359007) (lf 6789167508031340363788)) (node (lf 7449485327) (lf 15638241445) (lf 3391869) (lf 8560118002699601379364))) (node (node (lf 11610988677) (lf 12027736546106405347334) (lf 13577312605488242360368) (lf 139649520484396)) (node (lf 10671579275) (lf 9003002018649834406084) (lf 16980599027) (lf 8855446074954330406990)) (node (lf 128104447402121) (lf 8389369941) (lf 3506497) (lf 828750302298963988)) (node (lf 136902151184553) (lf 1908841) (lf 92369177608216) (lf 11140464678))))) (node (node (node (node (node (lf 1106053) (lf 1044926379995037734) (lf 1106053) (lf 1106053)) (lf 136351858360472) (lf 66527500509225) (lf 105563317338136)) (node (lf 5301854223) (lf 1035941177416278150) (lf 16175186152) (lf 1671244)) (node (lf 1279072873453092876) (lf 729159) (lf 2089211) (lf 1044957718224109576)) (node (lf 1044928033423917192) (lf 15101305045) (lf 3424585) (lf 91269397528596))) (node (node (node (lf 13221568645) (lf 12616958000) (lf 13221568645) (lf 13221568645)) (lf 8389107757) (lf 7315742795) (lf 9298239960631389061144)) (node (lf 82814444134824463330082835) (lf 7181279307) (lf 139104933028083) (lf 131954818023496)) (node (lf 123705863954585) (lf 9076798002143725928598) (lf 9335178535360133824700) (lf 6789149491433807593480)) (node (lf 59926403964941) (lf 12986944728738600517712) (lf 3473761) (lf 12349341752))) (node (node (lf 1122313) (lf 139650863194270) (lf 139104127639725) (lf 112160789856286)) (node (lf 1677910023) (lf 1062970472097415308) (lf 13798732086666477846630) (lf 139654620758136)) (node (lf 11275657350) (lf 16711950553) (lf 3293453) (lf 6272631652368769122316)) (node (lf 130303739076749) (lf 1990887) (lf 3178869) (lf 765702099828031524))) (node (node (lf 5033271307) (lf 1613893) (lf 140203907735787) (lf 139649252048936)) (node (lf 88520954912905) (lf 62128917192777) (lf 1121531563521933528) (lf 138555109113976)) (node (lf 26940786647049) (lf 2056415) (lf 3522847) (lf 828739301008605196)) (node (lf 7583834161) (lf 16443547813) (lf 3359103) (lf 103365099356196)))) (node (node (node (node (lf 1204359) (lf 1062942977795948586) (lf 1204359) (lf 1204359)) (lf 12819341467) (lf 132506789404841) (lf 131951596797976)) (node (lf 13892706439) (lf 44535120437257) (lf 16443662515) (lf 1966192)) (node (lf 1302559) (lf 974919) (lf 68727732084797) (lf 122606552743972)) (node (lf 15772000427) (lf 16980353237) (lf 3457359) (lf 90170691289124))) (node (node (node (lf 11074183301) (lf 15570108464) (lf 11074183301) (lf 11074183301)) (lf 16980091053) (lf 15906726059) (lf 94568603549726)) (node (lf 7748434236364146507923) (lf 42336231399437) (lf 139104933028053) (lf 123158993305676)) (node (lf 12953329817) (lf 5973385241) (lf 14093884496544902398014) (lf 9127198728)) (node (lf 33538393350157) (lf 1585320401457315920) (lf 3162467) (lf 13154648132))) (node (node (lf 9740205152082650513412) (lf 35738356228145) (lf 139104396091565) (lf 139648580960286)) (node (lf 10671562903) (lf 999912930287337614) (lf 17114783987) (lf 136353133035596)) (node (lf 1384489) (lf 16711884953) (lf 3424537) (lf 8560027917512914272268)) (node (lf 1062944631225090188) (lf 7852597349) (lf 3375481) (lf 93469494558756))) (node (node (lf 11476885643) (lf 117111747322053) (lf 140203907735759) (lf 9298275998224501112872)) (node (lf 7969714099905612644488) (lf 1990867) (lf 1121531562716496056) (lf 8855355999663247949896)) (node (lf 57727112224777) (lf 2056347) (lf 3162419) (lf 9395634188)) (node (lf 16241811602) (lf 16040927463) (lf 6198817661073102192664) (lf 6789167522324991524902)))) (node (node (node (node (lf 1409359877) (lf 8781496949281563050026) (lf 1409359877) (lf 1409359877)) (lf 855787295240175770) (lf 136905372803241) (lf 109961363914776)) (node (lf 10805698701) (lf 99135754527527676485861384) (lf 68727597867123) (lf 116561118134336)) (node (lf 10551960982613777367054) (lf 1777863) (lf 14020088513050138345532) (lf 127558314950704)) (node (lf 33538393350187) (lf 778319) (lf 3490133) (lf 11007164452))) (node (node (node (lf 1006706695) (lf 107764488110136) (lf 1006706695) (lf 1006706695)) (lf 4362592287) (lf 1941613) (lf 112160789856286)) (node (lf 117108257235091) (lf 100344237589254090412032012) (lf 1135043461982863572) (lf 131955623329876)) (node (lf 1008911880453079192) (lf 8120901705) (lf 1148555360443547838) (lf 6051198665889813790732)) (node (lf 59927477723173) (lf 123709958095008) (lf 3178857) (lf 15973220462))) (node (node (lf 110511187370119) (lf 1441187619047669808) (lf 8855504637150434525356) (lf 105564391079976)) (node (lf 1253401) (lf 53331750412365) (lf 66528305946681) (lf 138552290541646)) (node (lf 57727112241189) (lf 1007691) (lf 3473693) (lf 747674507178983436)) (node (lf 4228259879) (lf 15906709733) (lf 3506553) (lf 1044925280483147812))) (node (node (lf 5167751181) (lf 1026937276964864197) (lf 62129856946281) (lf 123156845821996)) (node (lf 7969822190145161560200) (lf 102762974726248130400632900) (lf 8523833459) (lf 8265069198701746569292)) (node (lf 57728185999369) (lf 8389402717) (lf 3408193) (lf 129751768203276)) (node (lf 66524816023577) (lf 16040911015) (lf 8855148807692109463576) (lf 855775192826642470)))) (node (node (node (node (lf 4630814725) (lf 1062950674377408560) (lf 4630814725) (lf 4630814725)) (lf 1126003272882405530) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 9530605704) (lf 8560262138234951729288) (lf 68727597867093) (lf 139650862661696)) (node (lf 8191210140627843072142) (lf 2023647) (lf 1139548161054703836) (lf 738665108900970504)) (node (lf 24741897609229) (lf 1827023) (lf 3318163) (lf 10738073648))) (node (node (lf 11208351879) (lf 12953575583) (lf 68726792233005) (lf 136350046027806)) (node (lf 116558232961156) (lf 130306960629957) (lf 2023543) (lf 139653010145376)) (node (lf 1026915284316102788) (lf 14564368585) (lf 3293443) (lf 87970325856268)) (node (lf 130303739125925) (lf 1892581) (lf 3375473) (lf 6936723459416915230756))) (node (node (lf 13490135177) (lf 869299194305118368) (lf 69826438324303) (lf 136350717116456)) (node (lf 10330573028832560988180) (lf 62128917192783) (lf 13872496543862660726840) (lf 139652204838996)) (node (lf 31338833174537) (lf 1810643) (lf 3408159) (lf 6936741460621285212172)) (node (lf 7449403407) (lf 16443613413) (lf 3416479) (lf 8707691955289546227748))) (node (node (lf 13758734477) (lf 13893181639) (lf 13577312604388730732592) (lf 109962706092076)) (node (lf 1302683) (lf 8117540287063797563540) (lf 16980599019) (lf 9372081009808703979598)) (node (lf 128105521160357) (lf 761941) (lf 3522881) (lf 1044923084413141012)) (node (lf 136902151184537) (lf 66528037642343) (lf 8264898033328603856920) (lf 6936804525309719674918))))) (node (node (node (node (node (lf 1138821) (lf 127554489745446) (lf 1138821) (lf 1138821)) (lf 1116998273120665752) (lf 108807751488355205487820840) (lf 109961363914776)) (node (lf 10671480971) (lf 1646665) (lf 16175169768) (lf 1687630)) (node (lf 1279072875734843412) (lf 974937) (lf 2056435) (lf 1004392886252634124)) (node (lf 1044936279962468488) (lf 15101305037) (lf 3391821) (lf 765693303735009300))) (node (node (node (lf 10000375941) (lf 13153894448) (lf 10000375941) (lf 10000375941)) (lf 1423205656265465900) (lf 16040960235) (lf 92369580261406)) (node (lf 10134659219) (lf 13893214411) (lf 136905641320661) (lf 136352864600136)) (node (lf 12953329823) (lf 6510288981) (lf 1139544861982818492) (lf 8560036922513145774088)) (node (lf 33538393350181) (lf 12986944728738600517712) (lf 3490145) (lf 1098981673909780540))) (node (node (lf 40133852209159) (lf 1581121) (lf 139104396091621) (lf 116558836432926)) (node (lf 2080563219) (lf 100948774286038799349235726) (lf 16712130803) (lf 139654889193596)) (node (lf 15436415143) (lf 15101272217) (lf 3391763) (lf 738667307924226060)) (node (lf 130304812884109) (lf 1990891) (lf 3228021) (lf 6789167521225479897124))) (node (node (lf 9597722763) (lf 46734412161093) (lf 132507192090831) (lf 9298059825442386935848)) (node (lf 101715094446217) (lf 696403) (lf 1121531563521933496) (lf 139654889193596)) (node (lf 57727649128485) (lf 2056403) (lf 3195173) (lf 846753699786522636)) (node (lf 62126769446957) (lf 15369543845) (lf 3383707) (lf 1044925280483409956)))) (node (node (node (node (lf 1204363) (lf 11408900138) (lf 1204363) (lf 1204363)) (lf 12819259563) (lf 136905372803301) (lf 136349643374616)) (node (lf 13892837519) (lf 57729259970569) (lf 16846315699) (lf 2031736)) (node (lf 10551960965571011592206) (lf 581655) (lf 14020088513050675347548) (lf 1004406082002976804)) (node (lf 128654404575370) (lf 16980353229) (lf 3375445) (lf 90170691551268))) (node (node (node (lf 13221666949) (lf 15838576688) (lf 13221666949) (lf 13221666949)) (lf 139101174472877) (lf 16040943787) (lf 94568603549726)) (node (lf 1220629) (lf 59928820162629) (lf 136905641205973) (lf 138552156323916)) (node (lf 15100813465) (lf 6510288969) (lf 14093884496544365527102) (lf 8560117987306438590472)) (node (lf 59927477755949) (lf 123709958095064) (lf 3195235) (lf 130852622024784))) (node (node (lf 10268778631) (lf 35738222010417) (lf 132507057627309) (lf 9371954882630858309662)) (node (lf 10268893319) (lf 1071978770998050958) (lf 17114783975) (lf 138552156323916)) (node (lf 26940786663461) (lf 1007709) (lf 3375389) (lf 8707601870102859120652)) (node (lf 1062952877763674252) (lf 7852630117) (lf 3408249) (lf 828752495148138532))) (node (node (lf 13624500363) (lf 125908377215173) (lf 1144046262788374734) (lf 1409068)) (node (lf 7969822190145161576596) (lf 1728659) (lf 1121530463204868280) (lf 8265069196502723313736)) (node (lf 31339370061833) (lf 9224371956932425629850) (lf 3244349) (lf 8560136003903971360780)) (node (lf 1515577) (lf 16577798375) (lf 86871619387416) (lf 6936741474914936373286)))) (node (node (node (node (lf 2483101701) (lf 103365502009386) (lf 2483101701) (lf 2483101701)) (lf 1126004373065187498) (lf 132506789159081) (lf 112160387203096)) (node (lf 10805698697) (lf 1044953874296258756) (lf 66528306159701) (lf 123158187999296)) (node (lf 8191075032088930599054) (lf 2023641) (lf 14020088509751603462204) (lf 87970057682952)) (node (lf 26941055131661) (lf 1040479) (lf 3359063) (lf 828753601639153702))) (node (node (node (lf 2617319431) (lf 12348686392) (lf 2617319431) (lf 2617319431)) (lf 8523358271) (lf 68726792478797) (lf 116558836432926)) (node (lf 83572884127876) (lf 100344827939109294114947084) (lf 1117027414004498644) (lf 136353669906516)) (node (lf 10773348923201055662084) (lf 5973286937) (lf 1148555359906676926) (lf 666609713886167052)) (node (lf 59926403915789) (lf 123709958062240) (lf 3211625) (lf 16375873652))) (node (node (lf 10268778629) (lf 1441187618913452080) (lf 1957999) (lf 109962437656616)) (node (lf 31337759301641) (lf 62127843434573) (lf 13872496543863466164312) (lf 139651802185806)) (node (lf 31339370061863) (lf 1007643) (lf 3490077) (lf 6936723446222775697420)) (node (lf 7449485351) (lf 16443580645) (lf 3187075) (lf 1062939679261065252))) (node (node (lf 9887797121270128132100) (lf 1026932878649892996) (lf 13577312605488510992432) (lf 136350985551916)) (node (lf 253979) (lf 102762089264516544363790356) (lf 8523833451) (lf 8855365009061525962828)) (node (lf 128104447402149) (lf 794717) (lf 3440961) (lf 6789149494732342476814)) (node (lf 66524279021593) (lf 16577781927) (lf 9297870665461944008728) (lf 91264834207782)))) (node (node (node (node (lf 9463472261) (lf 12348489776) (lf 9463472261) (lf 9463472261)) (lf 1548349) (lf 9150666052579047833768) (lf 138548666662936)) (node (lf 10738581644) (lf 1044953874296258696) (lf 68727329300565) (lf 112163608428616)) (node (lf 8191210140077751713934) (lf 2023623) (lf 1139548161054703804) (lf 8560027915313891016712)) (node (lf 59926403964965) (lf 2089183) (lf 3375457) (lf 129753110380592))) (node (node (lf 11208417415) (lf 17114341567) (lf 110016824881924623630630956) (lf 138549069316126)) (node (lf 116558434312324) (lf 130305886822541) (lf 8523817079) (lf 136355548954736)) (node (lf 125355601207428) (lf 16711885013) (lf 3178761) (lf 1062937482385784844)) (node (lf 130303739125901) (lf 1925349) (lf 3408241) (lf 747687703466000420))) (node (node (lf 13490266249) (lf 106115624304800) (lf 8523735147) (lf 138549740404776)) (node (lf 10330573028832560988168) (lf 53331750395977) (lf 13872496542763149099064) (lf 136354475212896)) (node (lf 57728185999399) (lf 1810635) (lf 3440927) (lf 8707628891700623392780)) (node (lf 4362477613) (lf 15906676933) (lf 3441021) (lf 101166076067876))) (node (node (lf 918828891447050372) (lf 13490512007) (lf 132507192107241) (lf 123156845821996)) (node (lf 1269899) (lf 9003002018649834406036) (lf 2072827) (lf 9372081019704308629600)) (node (lf 128104447385737) (lf 8389369933) (lf 3547567) (lf 10738630676)) (node (lf 136901614182553) (lf 66528037642313) (lf 94568200896536) (lf 8560118003799113007142))))) (node (node (node (node (node (lf 1204357) (lf 828755793683021866) (lf 1204357) (lf 1204357)) (lf 12819341491) (lf 108807456308923179341512744) (lf 112160387203096)) (node (lf 13892706443) (lf 40136939708425) (lf 8255348851) (lf 1736788)) (node (lf 1279072875734843404) (lf 729111) (lf 2056427) (lf 122604942131212)) (node (lf 1044936279962452104) (lf 16980386013) (lf 3457357) (lf 9932505108))) (node (node (node (lf 11074117765) (lf 127550328799280) (lf 11074117765) (lf 11074117765)) (lf 12953559213) (lf 16846266603) (lf 92369580261406)) (node (lf 10403094675) (lf 13893197963) (lf 139104664576213) (lf 138551887888456)) (node (lf 15100813471) (lf 5973385289) (lf 2089087) (lf 828737101985349640)) (node (lf 26941055082509) (lf 1585320401457348696) (lf 3514795) (lf 12617777212))) (node (node (lf 40134926082057) (lf 35738356260921) (lf 132507057823917) (lf 123155906297886)) (node (lf 2080563207) (lf 100949364644900102929465358) (lf 17114800375) (lf 123158187999296)) (node (lf 126455112851590) (lf 16711885001) (lf 3375385) (lf 6789140486433576091660)) (node (lf 846771849111306380) (lf 133056612319460) (lf 3252619) (lf 6936741473815424745508))) (node (node (lf 11476770955) (lf 55531042086981) (lf 140203907735783) (lf 9371954888128416448552)) (node (lf 119309428007049) (lf 679955) (lf 1121531563521802424) (lf 7600977402648716738632)) (node (lf 31338833158153) (lf 2056395) (lf 3309861) (lf 1044912086343614476)) (node (lf 20536246323) (lf 7449944167) (lf 3408255) (lf 127554355527716)))) (node (node (node (node (lf 80273610948740) (lf 8707691958588081111082) (lf 80273610948740) (lf 80273610948740)) (lf 12819194011) (lf 132506789388457) (lf 138548666662936)) (node (lf 927828394254614662) (lf 99135754527527676485877828) (lf 9224480056519836713138) (lf 2064508)) (node (lf 10551960982613777399830) (lf 974871) (lf 14020088513050675347516) (lf 1044957720103157796)) (node (lf 1417261) (lf 1135030266232471756) (lf 3391829) (lf 1062939682751217700))) (node (node (node (lf 13221798021) (lf 16375513136) (lf 13221798021) (lf 13221798021)) (lf 138551351550124) (lf 16846250155) (lf 1294366)) (node (lf 5704458261) (lf 59928551661581) (lf 139104664461525) (lf 138552290541646)) (node (lf 123708011454617) (lf 8120967257) (lf 14093884494345342271550) (lf 101164197019656)) (node (lf 59926672416781) (lf 1013431976714764448) (lf 3260771) (lf 1099005863165591656))) (node (node (lf 11342520455) (lf 1441187619047702584) (lf 139104127590573) (lf 94569274638376)) (node (lf 10671546515) (lf 1071978770998018190) (lf 2039929) (lf 139651667968076)) (node (lf 31338833174565) (lf 761883) (lf 3391773) (lf 90169349013516)) (node (lf 1062952877763625100) (lf 7852564549) (lf 3424633) (lf 846766893926055972))) (node (node (lf 1155085) (lf 117111478853765) (lf 1144046262788341966) (lf 105564659515436)) (node (lf 7969822186296669536392) (lf 1744981) (lf 8523849851) (lf 8855365006862502707272)) (node (lf 57728186064937) (lf 6510321749) (lf 3309885) (lf 8707709956493916209164)) (node (lf 35737953443865) (lf 15638257863) (lf 86871619387416) (lf 828753594659766310)))) (node (node (node (node (lf 4630585349) (lf 129753781469226) (lf 4630585349) (lf 4630585349)) (lf 1126004373065187482) (lf 136904835670185) (lf 113259898847256)) (node (lf 10805682313) (lf 972888033719779464) (lf 68727329415253) (lf 136352327729216)) (node (lf 8191210140627843104918) (lf 1777815) (lf 139105067180221) (lf 10738532360)) (node (lf 59926672416811) (lf 778271) (lf 3359067) (lf 11141382182))) (node (node (node (lf 4764803079) (lf 107764756545596) (lf 4764803079) (lf 4764803079)) (lf 69823350956063) (lf 68727060930637) (lf 123155906297886)) (node (lf 954846693886673028) (lf 100344827939109294114897932) (lf 1135041812513980628) (lf 131956428636256)) (node (lf 94569275629700) (lf 8120901657) (lf 9408965512754617893054) (lf 6936642381429482881036)) (node (lf 59927477723149) (lf 843877) (lf 3178861) (lf 747687701318516772))) (node (node (lf 11342520453) (lf 106115691389089) (lf 8523751535) (lf 123156577386536)) (node (lf 10330428896601853558792) (lf 53331750412361) (lf 13872496543863466164280) (lf 123159530176596)) (node (lf 26940786663433) (lf 104576584825608356753915930) (lf 3522845) (lf 765688905688498188)) (node (lf 4228259855) (lf 15638241477) (lf 3219847) (lf 11006246948))) (node (node (lf 11610988683) (lf 1026937276964839556) (lf 13577312605488510795824) (lf 138550008840236)) (node (lf 10671579283) (lf 102762974726248130400632852) (lf 17114833147) (lf 8855446073854818779212)) (node (lf 128105521160359) (lf 6241820749) (lf 3473729) (lf 87970862727188)) (node (lf 106115288604825) (lf 15503777959) (lf 92369177608216) (lf 1044926379994775590)))) (node (node (node (node (lf 10000343173) (lf 1044938474622779440) (lf 10000343173) (lf 10000343173)) (lf 4362575917) (lf 9150666052578913616040) (lf 139648178307096)) (node (lf 10738581640) (lf 1044953874296242312) (lf 13724936103172250681444) (lf 116561655005256)) (node (lf 10805829785) (lf 1630359) (lf 1139548161054572732) (lf 90169080578056)) (node (lf 33538124898317) (lf 1826975) (lf 3408225) (lf 1310768))) (node (node (lf 13356032135) (lf 140200686117023) (lf 139104396091627) (lf 139648580960286)) (node (lf 1237015) (lf 1062962225558880396) (lf 8523800691) (lf 138554572243056)) (node (lf 125355869642884) (lf 14564368537) (lf 3211529) (lf 10738565132)) (node (lf 103915460010125) (lf 1990885) (lf 3457393) (lf 8560036937906308562980))) (node (node (lf 7379454317793297612932) (lf 106115624272032) (lf 69826438291535) (lf 123156577386536)) (node (lf 10330573028832560971784) (lf 62127843418185) (lf 136905775554793) (lf 138553498501216)) (node (lf 57727112241161) (lf 2056413) (lf 3473695) (lf 8781415867995595816972)) (node (lf 7583703085) (lf 15906676901) (lf 3506557) (lf 8560136017098110894116))) (node (node (lf 1171471) (lf 15503843527) (lf 132507124990184) (lf 1572928)) (node (lf 4093812749) (lf 9002984002601856041108) (lf 17114816755) (lf 1004392885984198664)) (node (lf 828755251310133384) (lf 761933) (lf 3178821) (lf 738671705970737172)) (node (lf 105565532782744) (lf 66528037642281) (lf 94568200896536) (lf 101166210285606))))))
set_option maxRecDepth 524288 in
private def p13688 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xebe1ce884085db0bac24740ab85da02aa1ccc399075d0c06174830085f70ba417d42ff85d20bfa165c39b05950ed61cc83b4859b0e6c16642cf87360b3a29bc39d0a6d14c61ce85308a6b0e7429a411b873e046a08ac39f0229045e1cf811682330e7c08c4533873a14ca433c4f710cd113e1cf844e918f0324075411d873e047241dc33107220374463883a85830a941604913868e1044271487b899a21ea488c3ed0835233607680f10166239a07cc39f01f1177e1cc88cc8b27164c2ef48978722225a487c0850112003a486c0cb107d0e9e1c883a692170e5c060810e921302b407644fb89f613e41e345838ba2160a2bec4451211155e2be8556921310fc1e345cb89b6172c2f1c5e5072a178c2954885873221ca229c86f09b50be64428307060a085217ac2e505e909ae17c826b04da114a1d6c3990759241e1bd80af110d21ae1cb886a8ab30e5c12985710aea17942e885590b9e043c18784da91c7109447142fd867a0bf229dc4c709cd0006000859b0a7524161ba80f50ac70e5c2b149038182036a2d3c34900b6028404f806500fa00a40128297063e03aa2c9c5a70b2516262f285889203049c06fc3870765035e06f830701ad0ec61c3839902460ec2452c4e3114a21e247fc355069a041217ec2e905f909ae174826a8b6f0ba42db48fd8b5215ec12a45bf8b8216fa438c31710e123ee1c684490a35236e264840909c5229e1c888a685fb12ac17e446d8656236a0b9c7f702e611b247cc39f023e217a453c8a711b123de057810490db0e5c43648f5897a13bc11a889291e7222c2b94215872a08522e6c5cd09b1224e1ca889291e3129c1e348d787220dcc27788d68aab15542d385de91df0dec05780c1110d085610a810e91bb0e7446e48ed86be0d8410b486b821e21ac12948eb87320ec61a283b091d3171c12848bb80fe22ea428c05b10a10ece1cc83b28b9b21342e648e780aa013400748e5897a179a2cac5cd09b10c462f285950621238e26584cd078d229e453825291c3124426c48df87320d041d6457b8afa15ea2c5c5c10b15237627b853291b702bc06d48d9865e0dd41d348d78a5622841d3483f873e090441f48d586660ff426d4891872a08e444843a3865a0b8c1d148d385d60db2461c2291185234621f84fb0a35233e1ec8138916b0e7c11d883e85fb0e2c17e489786ea225a2d2c5710af217942d385590b4a22d40874563912e03042d4810f0afa158a466c385075d232e1b5851e91930dd4198889701b6231e2d0854b8ba2152a462c4c9098a0f1a436c86d021d230e27e851e90d315c42bc85e50b4e15642d2810f069e0e9a2e3c8690bc517162e385c491830e7411f811706d614ca456c8ad0ab1140628084ff078d229617584ff091d15862b088a504a122fe174838905f922f617482fc84d709ac17c48bb80de026245cc2e905f122de2d385a48a93153c2a4486181ea0304430810e8a8f151c06d4879881a21e245ac307074d22ce0f182529163131c1ce84a3095213dc458487d815e0b9443e48b18a6222be2318467078d22161ca8884915b17942ce4885874e16742f285590bc622122ecc3950bb122561cc889481f303e40428114910f0cac1728886915720f4454c24f114f1694452c5a70af1228e1a3841109d522862ce889f8bca178a44ec4fd11370e3422485209133167441e489786620e9a44ac33d07060ec2449c52b0bc617942b8824e9123115c29645d986e621942f385d9060a176c2cf83a690ff0e6443f488f83c60942446c27b0539222e2ed85d88b2317442c8488986f60b9419282f7109e20f22f3c39509de219429585d90bb6179a443c2f701b6163e2c785db0a912216087830f0a55220e28184c711030e7411e853290ff0d0c439487d85ee16442e88551020921ee1f58530909321242ec4879898e0e7420483c70a02118c2984877894612a41e348758b4e15822a7c5db0a9d21ce1c383b090e30c84273486f8b4a169c2e9486d849e21ae2ac88698bca15c2433c39d098e14ca432c4ef0a21218e0f1879e90c304142ac85e50a99217e065883e90ab0e6442a485d867a139a00dc01b026916de1c4826b05f50fde033885687eb0fdc1fa8322807f0fdc01f453987e214e2245c3e1096111ce24581ea884311cc210456b84fa003a276c33b064500fe01f814689cb139418a84ec8a7300ec0a445258a72000215dc2bd04ed0ae615d82b906d910f62ea856a884310841f3843d077216dc2ea85aa8a3b14741af85248ad317542b44429805e0f9409e4427884e10a41b6485b87c6122c09f800703d52166215818c858700bc1f28274857f0b0c1ae82be8a87166c2a14857885a063242ac38306720eba422c5e50ab1107e1ee851a883b122c25a43bb883e0eec20e471d82b2053438e450787362112217c42f031914162838505078d214e227811d053f03e40074299853e0c4c14c4851869203c2427c59f109b176c2c7484b8a9e21262ed859e908f0a84159484386820e64421835d07590c2618783090a55211613d82ce908709ec1cc82ca9083140c29a446f87320e141d6446d8e421c9c0ae8728878311bc1e0846c8a8f15642f28546842b14ac079c5610b4e17a2074c0f3062e03a2109c21506d6084a227c0cf01ee0472221c443089e0f1a41fc0fb022d20f61c8832506de0e9a41dc3310745) (q (ReplayFast.packedGroup 6 0x1a0400984350d05004e340833b02161ad419782ef03da0dc422d868f074e16742cf85a1113e166c2a580db01ba010c227826d0d2212f427784d909b614a424c849307f20f9c0098407111a16cc022868484db02b41b8832f074e16842cd859f0b3a1a0419d82ef0a060ebc29984bb0996136426d84910932124c17f826d115e1a2c1fd801288b70dc40f6838b08b624d4348445b865e12f41d385a11186166c470410d8b9a116c341838906a21a240fb860102161ad401b832f03da0dd407a88970b3a167c2d088450a9e166c2a5810d01ba01fc021809b00de01ec083866d04461a3c4618935092224dc348445b86a21a240fb860102161ad401b832f06e20b741d3859d108a03d4482810d03ae20a2227c231120910d619d85b7015a16c21a8c13106a10f4648a855a81b70cdc06d435190aa173215bc8b9056e22f2054c8bd117202a415bc02d01690ad61af836104310ace22782a3023a0f441b4828105950a8e18f80d105960a9c007429f859e0b3418f8369023909e619d829c84d325b4487826884e323241d988dd05f622f427f8271096109a64b6811b0232034414f404f80ae013c00741c3804e070a01bc1f90d19004e009888b0b0a0dcc1c8843705c20acc01b82b104d215fc2cc84f101fe144a01bc35105420a8c1888597006e09e2159c2b5056e0a8c4a0826885130cc41d3404588b61662000c2dd06e60cc41c8883b01b6004c1448045051a0c441a882e705660ac421a80010b2d220628188808b9b07dc2e68600926704944b74065926601922e6c5cd12ba1a224b9c0fb02312576343895d03da02bc4b9862f024a1df24b9c0c1128525c6140808b059525be11d825c92db03dc067811688470dbc211496b819e22d2499c44b09091ad6060862e8b9b04c42e6461b91ba13dc265851f12661482246c48d03d517360fc85cd0d6a07dc0fc895d0b9a259430d4969862a230618b88c091930d841af823f11920ece11f8532870b0e141d945cd8d0e25740fc81f70b9a0efc4b2860f12cf126c3da45cd870e1a1c0fb81ed0b992596057877c8b9b0dec19488c3092224d43008691015e17324b1c0f5121525862cd84da92bf112c28e495d83ee02e24adc3bf0f69256621d851292af12f437249518896073a0ccc95112ae066440481b10ead255e0c881a7034a1d6a0ccc19903361d924a8c9510f9e1d140cf87c292a325443a181ab0f8d25560c881a9034a20424a9c199033a20824a8c19503261d224a7c3e3027d253622581c88a8f03042a3890a92970d341d343ed87de0fb419143d387aa0f4a4a4c199034a20320e1c3df038604fa4a3c0c10d2208fc317493f84ca0bd2432c59310c9173625e85cc90b312f4370442f842e10bc109484b837a2162038c68d09361a3a000c071000119c61ba852b1096248a05ec6710cde04c449f40b9817a001c05c4943815e16c249fc66f0bfa19cc49f8942928b0fc40a445cf8472173a49ac4f7045208f449a88c287a70f4c28e493f907a167c2a7837b015e030448285b1124608c40f6893e9287049431549418b3215fa49fc21d04b124f6011827687d70fac1ea83c6927710c4036818c9273009c09f4937897a136249ac52107b62374471853492670f6c25a493187b610941e3492f882e13aa412c16310391e1e41282f10f0d24b61ee8274925703d4087428385060c8a494c84b074d174e2e98927916e0e9a492c3530569248e07a810492431124242471d8696104c0fe84ea8bcb0dbc19282dd04ca1792211c71d05ed0d5e2118356923f131c275491d80b203a248dc4f71233131c29840ef86260c7c0774917819603c21a0c341076924562a7810291b3104c27245cd8b9a0bda466c02904e923261908116910f09042c5c5030a65157e2c5855e8b1f0c3c26c40d78b1e035a43ec3530a510e561aa839490f713bc25e852890af01a442b45b5897a0e522c0c8db09f6147a202c4bd11ad0a6622e84050b0216d2032c05d082a028404f82990052019403e43ad86860eb2439c239120921a606080f50219218607d811c8a1b13bc286484f909e0bca429c05d068e105c446471d909a167c1d345e585ea21342cf83a48bbb13bc1ca45db81f604522e0c347082e170414d44b98bba1442259c3e104e90efe25c83bf09651656195849b06f20bdc443884d061e16522ebc343076917561f981488ba300042cb45cf921621d42f485c988ae14ba19cc38306720eb21f2c02f07ca04fa2e0c31d09d1130e1a985128773130c1dc45b9867e2332135c2e904d516c61c888c88b5f0e4443445ad872e21822d5c37b10f916961c885a487a30e7c429401b87a2006a295c39111b10eae0ab871c82230e5c088439387220eaa162c39305890bde17282f685e70b9417943a987220ea21cac3950a5504361cb810c82270e5c089452d872a14b2294c3950a510b261c982c8858f0e4c16345818bae16022b2c5d70ac9161e2e085868b3717442e745458bb61512051c5db014516162ed858486af17941ab42798b3609e22a0c59b0a81130e2dc84c28b3317542cc45258baa1492261c5c909850ee62d783b88b3316ac1dc45978b620ee22c0c5ad07710d5e2cb83568a8b16641ab42798b0209e2051c54501450e8e1c883a2821f0e5c08743a587220e92297c3950a5d217e1ce887a90830e7c42f448f873a21ca20ec3e30839) (ReplayFast.packedGroup 6 0x19618380df00c91ade10087a280cb22cc30488b30d0207cc18382330182133c03286b701ea21aa35bc1e30d6d22ce45f8600840b03d408840658f46081420a892100c920ee11988b29053030441d47cb889a073a2aac23902210f6e1ee83db11710c1e183867e87330e041cc443b863a0c5420a87ca8733088c21d81070aaa144a137c26f0731170e02c80a08ac70dcc2b145b5818218722ccc94b0b690dfe2cc85c2820f0dfc0398106817f02fc41448bf846624121a2c345076915862b0810e911f08cc04181e30a6908562ce88bf04291c3e19788ac860f0c1c347467180f60282269c0ad0ce10cfe2d2888e860f08cc38783070936231c0f681f309a61a1c344833f0c01231e344832f115a16a42bd8221049d0c1e463830703da07c40f986870ca21a24300832906f220f42cf884d05ee02b448e48c7860e07b40f986890c020cbc19fc373115a0cfc2ce859f108a153c07a8221021e041405f8908860f1a241978221060d1c3e46388550e1d231e267885512b5230621481ca860f093c2ba83070b5d22fe1a783a6915b0dcc1d3488583e6240a427c30f12c1122e17d848b1179212e11981108b1f0df4289835305610c1e183858e907703d4414c233021d207e2678071099e256a40dc1f30c010dde132832906ee0bca139c3dd04e5137603f809884f709ec26e428f86660ddc13282f309a20a3a218c4310551163e2cd858e8d671acc35f480f83221f8a3efc2370dc11c16422889f0e09010614080408f97017414e476d804e1c4a29cc17f0a72061a3b3c89f0a5d1d4e1af82728e9f00ac09e43f580561c6201ec143028a00f41fa474b834a1fa2390c47107fe045a38dc3df02791c260c08709030d1c661ef813e8e270f8c09e471183da0962276c815101a06943e5439b873609ec276470f89361a1a220c441078d143624d843b0a191c3611e8258874b0b74132884f07491c2e1f184b08d67126c359470980720522135c33b04d5159e0f184bd08ae08d42b3455f91e60942162c55f05891c1e1a689248a1f10dc28747058b6a0d544854703908a227c08883550b690cde19b81f309b51c063ea86e910151bfe34c849b0d251bd603b8079001d02ce19f80b3118d02ae06480aa8ddf0334020427d84fa010226ec29d052e0f5c13b44d785ca0ddc2a2439989ae0c1426e4053819a014c075431387320c4c18b82cb06d30da408a46eb86ee24fa16bc43505ad0b6616d82d88dd306444a942e786ea248a051c2e701451b9e1a1853a8243032c090426d868a09b21d6c387075916ce277823705f114d62b081108243048445a4501899a132c28088af0a6913b617484ec8833016420c43ab86d6148206ec0dd0b660eac3df81630e491966187810e8cab08b4130420f841e0db230dc5c7101e06a440345c78322067440d45b789fa14822c3c5870b4516ce06e87290fa605443fb45ab867a0bea153c073005d021e04382a70595145619585aa8a1f143c1a68514891f0d14247449381ea124a2cbc34d06aa158a15dc02907ba0aea2bfc003000a023a27fc067109512be25784fe8acf094c2e3852e8a830f64013813a8a6f14dc3838709034a1c1229bc5370e1606ac3864537834e06c4388417987b205f4010813a828f05e40a345298a82159a257c4af0e06058c38744af82ca12ba27fc70b0e0205ac389414787e200e40a344af82e21bfa1f9c3f3028900ee01d8142893300e40a1449389de0be20a0c0350281116e07a83750205114e1a584ea88430d1409685de85af108437582d70de910d6170843485b30b5416c86e8886b0b6c17186e688430b4c16e86ee883f0cf41c584ab11710f261e48420880f00ec022430386060c341d288ad021d0fee3b287cf036a20821e5c1bb006d0d7e1ee83e10a39045e32c83fd0ca9037606e816502b205c438c40dd81ba05ac0a987208203040408b435186a20d7c41140dd81ba1c6a1d7c1b102a61d4a1afc7d703621daa1a8c3510fc6069c3b84351834a06ac3a741178452219c08b42ff85fe1f7c3b681a7103d0bfe17f8767034a1d2a17fc1b103561f4a080c38b020109c60a981590f9d09be346865107fe1a2a136c12f110909a61f18138822f097412c812b021b173410141018452237418a84f70a6a219c30d85210202238a084c001040504061c584af083e22e206ec15f0f6d036e19783ff08a60e9a01bc3df027100be080834f021100060fb80010c01004e1c58445095e146a000c0130002049431740018002149c1a88689066217340fc81ed005e02fc18786b5128e045c08d868d06c20dac0448269112e011402b85a10b36136426d849107f2060c01b802b060100be01784bb000207e4009862f047e0d4434485cd03da09a42d880ad118209c2022c149099a0fcc29b403780ae00a4050402f80020d443448331002617340fc81ed0d1a18bc11f88970b6209a42d080ad0006015c2cd84d909b612441fc8045022e0d841b588bd06020c540178036808b000c18b832105fe22f4017835f006f060c2ea853680030d443448331002617340fc81ed0d1a18bc3488125112e12f42ce859f0b42227c2c2859b0a96136426d8491079600dc18b80bf0b6202b445f82ff117a1a0c1c5868f09de235c249852904620f9c134800104de1a0201bc1251169004e01b810b06a21a242e681f703da052c30086b5021a))) (q (ReplayFast.packedGroup 6 0x12ac254893c8637132420484ea814f0e2c174841f09560bf4272885d07ae00b418d84c9098a029c1e384fb0ca51a8e092825e8ce304ac13045498a9211b22c0c7fd02ca1fba2a3c12d0bad0dae07a832b0a8d0d7e20f84ab07160d7c2c0411b82360464190836b0765196601b82690a3916661bd85988ca7109c28d45f787ae23322f4c021026d03c617887aa80b301640784015825a00522cac0af0b29012607a822106ea01220fec2370ab103c61a581fd01e1176e26388a484470e0411189588ad702bc17a456987160ba417e84ab083e146c01682b91259116e11b89048187116c44b40338066030c06c4565846214fe263858a8a6704c442a4529824a0982288c37b058512e62c883550971040e1bd80af0205105e20b840489bf0d0c09483b489bb03d42b244b18196047c2ed44af825a0d12250c239125507c629581f111f9117607a890b120608c43884405868e0a721f8c3e30e9d0de61bc849b11c90f6611c889101e624aa059c1ef008f02bc02380b2879b22a444b439583461f0a1bfc6ff0d2d0cce35986bc864f08dc07a84ef0442224c187886c8607137412842c5858a25543748808858b1f3c3f081970f8d040611e81008507013402d80e105050a6e08f890c820f088c083427d865e101213dc305124d035e11a84ef06e60cc406b83a711ae16742cf84c1097e227c445852d0a26144422e83cd06fe12820a8c1231219045626388868223131c29840f78ae214fc2d2889f060a0e52075c4570ab1035e25e81f3112503361c3844b009713f411585208037113415f4017802e006c02540c9847e040205dc0f7022902ce06b8326811f020c119811106060b12045c15102c61fe2044c3d509be12c2029c12b00b6014c06480cd0dea0282029c05300f214ca029c12b00b60d24075867100a609ec05d800b001a027c090808e803714a400d40538112022c02d812b016614cc37a8053015a01bc42a8689065e0cca044c05b025602cc29986f5069201e403b856b019a21440fb82e9011218ba045c34900b604ac05985330dea01e403b856b019a21440fb829b0ce204ac066885103ee0ba402d8349011600f40a283f1095e196a045c0cd00b609f404588550cb61b2c36e86d105a61e343cd81630e2902261cf8089007a1bba14dc429027a0f6414d453380b604ac05044038e36073409b43a3897a1a4219ac32f07fa0e8c43784d4852300840d8c3d90279045e390811708061a8a009c38b002623c428d411d8066004402540d1836214ca022c045080e034408e40d5866a0c3406a82908ac313bc11b80f504421584128830f0ad10b262c4889f0591178e1bc82210b31134e26484c5078e21dc26945d38696139a1fdc7cd0fb205643dc41b18ba606c40d281a70edd06c62e9876903620fea2e9c1b3036a06a43b245338ba614cc3a281b707f514ce0d685328ba71f543a681ab0fc1172e40d868c8b870e2c27b851a814f029c05a4313846a1722185c10904010b2616482c7061621f2165c08d0626049c1ae836105960c7c08a45318a0614c22d9c38b0956230a2d7c4c70e39151e05785468b5b0dd41d34599815e16b2089c237113e2114089410d821a0802189c1270625165e114889c85e70c941794327864e1baa029c34900a515961b985b2875f06941d742a3819e0a8a184c23908ae1592089c11102260d54184443b868e104427184e5087607fa2bac41309d515a62f185708acb16742acc845113e14b429783550cb114fe11b85710af216bc44f88b712960c22299c1af0e91141627785128a030dfc24f44db898e14ec271841303fd0d3e13f82ca851308e422b85970a5a17a445b887505120d3c48544d784721a42269c40d09c908562cb80c1065e12f438282148967067c406448f83ba094222dc7670b390f76228852286df212428942f386de0bca1e4c3c70a0a234a1dbc5210a3e111425a433b84fe0b3a199c3751252116a183c21d05cd0b0e05782f682ef13dc009817685570b8c1494015802a19fa142c2ab09ad09de45e830106760b0a0bbc5010a6505061ee827681bf180c0fa865280cb1e4c0a68796802b218c0a084b300ca0c1c1db821f002a037c284868900b203d419983750a5616742cf889f0b0a1a4433684bd046e170c17c852f117601bc03d84f3015a1a0c48e82dd0e0e07b41e4834c802b0164069848f0d1613dc10e817703da226c344879f04921c5c10e8333050a22ec00a80ff051a1cfc3d5835f11990ede0a084b3060e136c06f84d3076e08dc34844db89660504183848f09a608cc1db44d383da24742698688876f093c2bc88b70a561a220bbc0350f45050640d84cf0d6d04d60da879c8093169412840358f3e09343d340158f46052c3d884db02f605dc3c98797002a069401a80490a7a14fc2b48565026a0edc0a044db849e22cc26d44b38ab2194217dc2fb096622f22acc0f503e2019420183330ab1136e127886d109e15d21a6c4bd0b32136c1a685d28b3312f42e542c1871a01ec22882c08ab308cc0f08558817f07c40f985f680cb02fc1838065070e23aa05fc0bf0d1113761978598817f0194340852b0b3a21142cf854f01ea016c05f80ad08b601bc11984dd022102fe07a8349017e03aa2ccc5710af2227c45b8598917703d4295859d0b3e21142a781111176116a459c579069e249a435c2330f51) (q (ReplayFast.packedGroup 6 0x1d8202fc0cd00d20f4c12280bd0716129c09c805f081615f4290406982f2098403480a081fb055407e8147029e20740a687fe829f053c38b41558fba1f5c0b681550e3e051c3e0413b8c9e03f43ee87d702da1c7a07ec0fd0e5e058439540fd82ce2092066c00d016f19b4039c4ed00e6203c41140739292064c3eb406b858a01ac0398193035a1f22039c7d503421f0a035c2c512aa06cc380406982f6150202fc39302710036006822909260e2c10a400d834a04c40c580cd001a0ba41c580fc801b00341148259024a033411881310316165c12280bd0c6e1824355807307290036066843f031a0014222822909fa003403581a504ae085c239851f0716173409d8245017a13fc0c58131016e00240a1865f034e01a404d805f05fe04320d3c1a7075e0c2c39981ab0efd069e13887550fe2069c3dd430b875e03fc3a281590e8103f6249843f09fa08a427f80fd0cf90c061e184090969085606682450902215c1fb809b013a0c0410a418b8316180217fc43f088a09141af8411017a120c462834707960fdc17f41a5819a10fc27f818d00d2027209ac13505d9062e1148711031603340d2835f06f218b44828231061609621bcc43f019a13fc1c582e909fa03f60c6800501fa1c6429b41a58e2203340c5843f089209141bc844f031a00140068069016e027405e87190c6a18cc03981a4889f13fc0c54379819a062c2248245089e096412e81ed017a03d40608687091201cc341421581a202f20c5c4cd06f2062c2168480831708a4278810104c2049410a40cd889608b428e8933019a0404025818b0716128430082158a3a124410a86db09f2192a10ac51d092208542118644842b147424884f90472085436c84a3090913e606088ef057607b42c68259108a1552250c6e10c32191c24880c10942156c42682bb0dad13c624284e10219129e1c584f9094e147a266c38b092708a42db44898a92040a1cac96301ea156c2a781030d610e4e20584fa860305f4242419f833e1daa0eac8090f0a03fc3ab41a3834606560ca81930ee1068e0d181ab0ebe07543a841a3902607543f641978346065c180819507250c060cb881103561d720cbc1ad035e065c3ad42ed8c9e1e7c3cb806502b2233c3d8406580ca1e7a0afc5190a2e0bb42be40e381c6057a0cec34b063621dc26985d282bf12243e64135826a057c3c781a70e7904d63c581350e7506460c8819c836b0e2c180419d892606740da8394833b1d140ce875681c7186c3e281970fb5007e071801f0169128e2048876891b05d446744898b8e201a228c66907fa19921f8c3f102fa139210cc213091a0862220c4fd07bb0e341ee44318c5208e4333425b844e096a217c1e30d150d261a4888c86af13c41ab851286db09442b88579113e22dc21740fd831a24ec07e836c87af128c176402388a2008a1eac33d07aa12b427143d587ae0f5445c43eb8abe144a13dc24f112609ec2bc42eb85d60faa0c0c18107f6193a0a0c2eb1261008e01181408727064c3b741a38726068c3ab81a10ec9068e0db81a310110e4e3b4880b033e20820c8c191034e06bc0ca87c883230e4c3a681910eb90e4e0cb81a90e850dce11085e6842313342658440841f0844107436f87260dcc1b7419b8e3a066c3e681950f89066e0d3819b100d0926124881c86ef126c1bb40f7846e03da1a6c32f0699108e1928422874b0e04282411b847e046a1bec32b0ad50dc61b883a4857b131c2d842bb86561442044c489011101b6036843084f30df428640df80f61f2a05fc0bf01bd05ce01580b482df02bc308402980520aec15e82791259057e0d481af0e7105763c3882e82b7056c0ae87d102b21f920aec153029a209a0adc8030fea05943de415782ae056c0b9816f02da1c920adc1570e461fbc0b887fc82af056c0ae815702b21cb20aec15b0e4e057c40c415b82aa05740ad872887f7160429783fb02aa05743e945818dce16040b081690fed1b9e3dc87b702de1efa297c14d02a61bba150c23b011a25ca123c21f04a1020e041884a834b02bc39b8735034a1cca047c2a105a6023a079c24701e61172153c21f054d11b61908886884702bc211445d88c208d4297437984521472161c23506f10a46195837b0ab61574426854b05860a442364307860e1172285c50b11fd1556118892a848f020c2aa41f58b3e153c4a1824703e9141611085048d4704c41c241f586ea23da06dc1f501b5124e3f487730336205a223c8151046065c41c401b80f6006a1f6c12710a90d1e1a381f9125d0e9619283a486cb08fc3514059823e01621b1c34308dd0a4624881ed0dcd05f60be829086b708e4249432386ca0d8c191435986b20d6c1f643ab86c20eaa220c447088116c61a184e281b70dd406d830f0b611c763b1874703221d62217c8ad060a17721afc33d06bd0f16217818d078a07aa38bc1610ff11c560bf8945030d016606580588e2308a449946cb83c61b2a383c413090915a627e85688e0b07cc1f046ff83e619d2377c14f10311bae288856b0a030f3c28046e982522152368c1fd113115d61a185748d9723a4296459583e61652359c23706d5194e057840581721df21c1c1270bad0a561a188df0822228c1c184e5063a0a521f0c23306d50a5614a840507c224f2264c0f50a290a76208834b08a60c742728295053a) (ReplayFast.packedGroup 6 0x7d444b40218276008209fc1e305c211e209dc601075a01e6057824505de04cc2024035848a03d42cc890b06d6030410e8291026600d2010c13f02761924263822100f217cc2f881e30a7e14c4118845504a210dc2b98577111616fc287802108e901e6110837b015e14fc118807911fe1a2c0f1843707d504ee09f81490c3a03d41bd82210c120554082868b044208cc07a81e3111e14d4128861700fe15cc421813b05be184a0aac23300f3153c2b98078829304fc41480c102920a4436f41498aca178a09fc3250b5a16742d488450af6051c0a485f305c204fa0a4c3250b5a167c445884d0a9e0dec15d837d015e1924110850b02920ab428941498442142c01782af06dd051e4148233028e188c0f1809d04a1051e024860a827f0c942d6859f1116153c2fa85f3044210dc287813f0277222c2c284370276143a09fc50b06dd04ee178858e820f1154225847e81fb049c01240eb908a20a2073c4770b7616f42c4888b09860b1a071c12f0689038616a87ac81bf089c49940bf9116153c0838355044502f61138258816f0d741b3851e816b03d42e740a180b6106204fc22b0881026e11a836c80f70884036c1e106d9006e226806d003601ec10488c0812f087c2474079885e0942036c01b0852037a028c35109fe01ca027c46105b60b22024c23303c60122025c37506b500fe0f28246805308e4075402588da20fa010c49107f20af200fc05b06910076228866a802f01b4107400f88ae116437d4009838600fc04d80210805000e046800f002e00fc01281ed008e007400f8125009e026c10088530826060c046803705960524001897105020024159835d054a00a422582310b5619fc34480e700830884347403f8386013c04d4025802e023401b800f004a013c0c3847d00630b3c1408148804b013c0bf4017801e0074092804703fe009423e83f3002d0096046812503fe0b3c01f8025002f005c3284025811a0b3c01f80310081007e05a801f004a026a020c1ff017d00c6018871a806f11a419d4031806e0084020401787f6055c010871a801f0074023800f090a005c028808d013600c4013c027036100c6046804b006219b2028c125012e05f406881cf03fe033200bc04f011a026c242840f002e05d40208938802f023404d8485082600740928047001e00c400b846b059e0a0410087148063063c035893b07ee0b3200bc485081e104c046809b082a052c1fc801d024a011c165809f00f21bd403d805104ea00c400b85cb0cfd027e33786730cf217f433a82350dfe0d32028c01d024a011c028409d8442183a025c08d039e025c0708040803b023400e4047811a12c2007c08d001e0076050809f003a0272007c08d023e0154025822f031e003c0238651009e026c0e281bf00f61bd40188051030e10542fb8017906620d439787dd0516005a028c7070401011e0f6800f00aa012c117808d023e02dc1658651009e026c0df8079030e0acc20982310b961a3434c869504fa1a6a007c11f01c602f40074041811a026c03c86f505460102007c0e3011a052c070811f00aa07fc025822f001e03f41fd400f8296047c10e808d059605cc0e081bf0852026c15f8021001e0acc389897100a208c41ae827701ce1ac435086ab008e1822073c24f0af222dc1ba88ab07521a7c16e86a881c7015433f40e187e600fc16740bf81fa194205ec1ef0c01012e046822b0096063449d84650599012e115811f00aa02f404b8009001e009c115800900961c541008413028e060a004c971054a0022025c22b011a07fc05f846908ca0fcc09d804b08fa0374328404b83fe13f407184850096128c206887109a60f1c430820707ad02fe04680be817b08ac046811f00aa026c02784990bd202f405fc29f059e081c18e827f02be120205ec1ff08d2119405e804b0336193c07e8180817b21dc272847d0322033205bc08d08d6090414f40a1811a003c151836912e1015609282a0809702fc346403989fa02f4461400d801a04ac114813f0072028427f867103ee112c01b80b6807300e400682290ce207ec0fb804b027e111420d83ef078624442cb805501ca0384073835906460bec1db4039801a08a433881f7027e112c0aa8039025601f41764155807204fc225800d045219c40fb803706a100e609f844b001a08a433881f7006e13fc0398038827f04fc242415381ce0a0a09fc2290a3a003433881fb03ee012c1e9841b099a0c02066c0fd0c9d015e09581f71239012e2cb800d009607ec14e404b801a04ac02985a6801b015c006822d0896073403c851d0756253427e804b04360e2c20e87070e25015e114805681331114224841f118a00b4489892c80fb00ec24c809880af015c06680270e32253c28e40098006002403e40398c9e04fc0aa882b02a605ac3fc80390e5505560b28163029a1cc401c8804827f1f9c3eb817102b21c7c01c87c080bf013c0c14057801a015c0cc866c807300e40a3405780ae0f8c09f80210142017c02b83e3027e008432c800310b600341098257028e061202bc3e50a3a0fd402b414f89fa086a034c069104612cc3b540578cb2147402f81b50b9a015c0a380030e31051e2ea848280af147432c805f030a015c38c40bd86c2086a02fc0cd00be0f4c006813f091a24e4015819708fa068c0ea819f104501a60ca88150356)))) (q (q (ReplayFast.packedGroup 6 0xee08a8690806b0c4c345402f8ea6099441b400f8176000a003c0070d1900261b088ca800f00bc2a38007001218bc01d8689024e08dc41e859d108a24ac06280c7022601fc1bd80f505f213cc27a86d108aa003c284802f00b2087410f889d0cda1a0c03b803509221a141b885070d01016645581ed033a10fc240403b81de18ba01ac83d0b3e16141bd82d308be020408280b101fe17441338846805f00bc0f68009000e0dec01d83ad0d2200d42f682370c1203dc368883d0272094a01dc02f03da002400380350c2217b4193860e806b00bc0f68009000e00d435980090c5d00d60f683e10c7d00be004813b001e0024003803b005e00d402c84dd08b608dc04e405980b217d42f582210135016612283a1026601640f7862480b302bc17780b90ef100d6003800f001200ec017803506c60a5402c823700f618742b081e10bf101ee2f1836b03de198202cc0eb0bdd00be02c864b005e0d8c14a861f0cc61b3c05986c880770024003803b00f608d407684dd08b6027604e80e081db0bbc05c8009048a0e8409985ed0012055441e859f109a153c2ce889f001e104c0a5847106f602bc211837d11fe1dec31e83cf0a5a0f9c24b829880f709141d0813305de02e40b786110ef21ddc31f824b120901661d0812c8077002400780070076003c004837b046a00d446c8575092212ec1b9868e806b016432380350c31016611b86468077104c177803b068623642ba831b098a1c1c25b83df0e1100ee326802f8fbe193437e85e30c410026007802f00f60164258803b11f208c41d880ed03da04d4336821f001104d6225807709c21212076c059023e032c1a580ed122e0fc4048819d087e120409a842d039501ee1c1807a8137078404d407b805e001c47c823100b21a44347865100f61a22017c3830c02003c01784fd015e1a24444849111f601dc41e859f0a9e09140578889092210ec34185e5054e19ea037c0af0f1100be003868f0c021a44110837b015e0cac34488ad0b3e153c426888b005e0df41d2806f04c60abc21982bf0d0504f610f82210ced003e00783ad027a1a2a0a0c1d903f904f6003813d0d22115c34486d10c5d04f609e834b001e14240f18127046a115c344883d0b3a16a444f857b062614b412984c1097e13d40f680cb06f60414056811f01d904f630080070d22003c284837b06561a2441e859d0b3e227c4268140825b187c37081490c95049e003869082170dec28a84b90575041641e859f109a0c94444850105e903862cc860e8143219417b400f8142001c00782450dca0414096868b046a078c22b80e104861e62070c4210d9a1a2c09682cb078203843694105800e003c05086e506860dec345861d065608d422b81050c9203d42da85cf0ab20f6426084bf0b1a04f2082c68b0596049c1e086d30bbe038436640a1801e028411084ef00f21a2a050c007048a04140858243014204b443540a1800e1a2c050861e820b0d0c32582cb024e0f042ef868b0daa1b3c22c80e0814303d41cb8221000e0dec17280af065613242cc80c1020a124424b849d0a9a15442a985570a9616442df85e1120603641be835703da092c0f7804304c6198c2e086c9050e0a2c146831108f20fa41dc400f800e028411086e50dbe0c9441e859d0b3e227c4268147001e1924368815388ae1a2a007c4b1023e02341e087b3001e1afa0a3c37b0d1618740a0c23508ae172429684c1097e04f627a86ea827316740ec811281df1a44068c68909ba1a3a066c2ef0ca617b2050c68b0d1e1a4422b823509de1b2a03cc457046a1b2a03bc22b12bd001e003868c80d710041494027843e19b2010c88704820c84430400780f212bc003400991561a22003c02100f216bc29f823100ee07b41a584c7004e138c281891908d622c4035888707e6119c1ce80a1028203343898269038206ec00280070afe0022066c15301b901ae03588ab0cad0286010807900ee0d2c2d78027090901ae110865c804f140c48c853f07e61034270847d0bb6081c106851d004e04e403586770c9e08843f18823029a2002013c1c9004e073203bc5031232119c231846b0a7e16bc263839d05de114c23e840d0ba609140ce82eb0142006c1c78017019a082c1e482a9000a01dc09e81ca819b07243b681cc814308bc09c80a1019a0fdc06840a1839201ac0664079804201e430080a103da09141a184c7110e136c24886b5120d028629f823101420d8c26382950aea131c44380eb8c4e1904059864281430304148896280f301e417780b9048a042c09989650c0101e617780b9098e091444381330efa02bc2f64021804212bc34580210d120c941bd83a70b4616fc2d4857b0b3e21341a584c70536140c2c585310462115403c81e304a609440f6821d09ce13ac24884a907f2217c44482f3014204fc23a8479015a098c21982e301de148414b838d0d3901e6317804980921a3a01ac5e30dbd008608a802101d6219c1188079068611bc32180350c2901e60a380790bdd051e4338231006a1802075c02101d6051c1a1846f0c29051e01080eb0bda182419285ad0b3a16a4422857b028d03ae0758157068611bc3214157848a04cc07580af05de02e43bb81e30c710556110863c81d703040a480eb052220a2075c0f5015e0dec0aa810501d615320aac2210d71052606080f5120a) (q (ReplayFast.packedGroup 6 0x4e1d0821d0025009619580af01b1008616b86f10dee0b4437c4017886a005a00fc18f0319005e16c86ed05be1bca009c017003e004c01885330d11007e00b801301a6001c34a8339017201bc3494017802e08a400d4017802e007c0098689031e08bc34380af01a602e4098877c803f005c344818f0a6608ba009c0130d1100562f48137005603a2009c021002e0054009838704da08a435185330c0e1a1c46f802f0c09004e00980e301ea007c30784ef06c60e643034013804a09b42f68229002500960718533004a137c2f64025804a009c34383410c1e1834303860504f2164c1bb4027870a009609485ec802b005401385470049009e00b8025004e00d40c78007045e0dfc1df802d0f4900d642a802d824600d2010c6bb005a038c30840178cda005c01086890a66089c0184017802e0084003802d0d2a001c19c869304721662010c0210d1100de09886548043005c00a8601004219b200fc60f0c1a14cc343849b0472007a010c12f044e1e9a00ac0070c06151c00380150d2d005e00b802100361a24336822d0a6600c6069803a8043005c010868901a600dc01881310a660334343403b8d0e02e4037403181a604a444a8030806f00dc31d863d0c7e0e042998687015e01ea01bc12901a61ba4018c6530d0d00860188021000e0e0c3184031802e001c01a80310d2900d600386308063001c1f6868706fe042c34c402d800e1a6a013c007076218c2012c0070c05005e00b80070cde17fc090862a802f009400b86190242191a012c0170043001c363401f8702239200bc0170037001c33f4017844e004c2f7812f0f4d004e09487a6800f00b40038027007e16a42bd8013003607cc12a81dd0cda001e00f80350062001c00d80d3048a080400981f3005a092400d801303e6034c00b800700da10bc1228021004900d600983a30036007c0f9802d007e16842cd833707f21a4411a85670186041c3454031800e006c06982450402007c00981f30129007e020802d007e1674422801b003e20a4281800701a6091410085a90af6004c0f983cd04aa08c403c81d103ae074c328862f01f601143f587750ff6023c3ca401f8036004c0f9801f0442255c043803f0b42166c19b83f90dca159c11a868b01861154241401f8026006c0f9801f079a00c411a86e48063006c02e80d70d21007e00b801b002607cc37088f50dbd006e016803f0b3a227c009801b0d220e8c01a802d002600fc2ce809900361a4411b8703074603d4023807f0d2207f422a8237048a090c02c80f303b61a143f980370061006e01d8221005a00fc2ce884501321a3c27e821f0cda03d410e85a30b7e16a42bd85a10b06166c2cf884d00260dd419786010466020c08782050d0a0c34187807f05821a0c03b824d00361a2c170801f0922134409f847b08aa10cc28385230d020e2c1478686803f0cbc26a833507f2007c340407789b220ec24880770d1500ee016803f0b3a004c04c803b046e07f438181d9060500ee0168375013203d401d802d007e1674422809901ea16a42bd86910466020c04b8685003619b204cc0470c5d02561158830810f088400b86de808f1804043802d007e167444f8013097a117402386848127118434240878c020a6c348402d802e1a22012c133010d008627b822b004a008403b80fb005a090410b8093083a254203cc1e100f1023e0dc80950a71021e122881b0d6d005e0098339002e1a1c3828013048a005c00a8600802f005c480862e810302bc300407b8652126c05040178d1e005c110801306720b0c34340178026005c0438080802f020407a807b002e08cc2da810f0aba152c30e8013065202bc442408180f61b9407e864880f70204047807b002d023e0098087848a0052040c691002e017404081510c5d020607e85ee80f70174300407983e2004a036c8a7002501762ca801280930dec1be403f8a56004a003c4cf000d00761ff801c805b09040bb401b88d614c4108848080271a34003c0070026005e19c86868027006c00b802d09560cf446d838b11a20bf404c84fd0025005e00b801b000e1a1c344862f01ea0dd420f826309560e2c024823701ee0be41a9868b007e13f4336809f04561a0c29182e108660ea42c382b080931a44255838b067a131c433891b09ee170c1ea84e30a3e109442f820707ae0f1a01dc03b0d15006e02e80d1002e00b4024801b0d21017600b862e80b30504089401b848a0444235853f00b216bc31780f50d120dd402e8221027a1abc00d808f0d590176344837501ea14fc118833d0b4a093c0f6891f0a76129443c405982220cf426d84a5095a22ba024c0170d1218bc024868a807708cc19f402d800e1a1a00bc3830076001c343801700b201043448375005a032c08f8047108203e4118805d049e09ec2b8857909de227c45b86d3074e0c1422e405d83da16e2016c68906ea00b411a861d00da17e2016c33d046a187427785d900f21244345841304f607b4274831d097600b445085dc805b0e9c196861300ba105a00bc0d3000e00ec343833d05d20e7c07d868900f6087402084fd071612ac17e841f056e02a4291802d014a085c0a783db0572109c4968017118a0e6a03dc68700b2035c3474003810e000a02cc2fd09560e2c174839f01f613f402c851f0a3608ac213809904d501661cf80fb0ad1) (ReplayFast.packedGroup 5 0x1f400581bd006100260148019001a000402983bb09fa089c00488c3070e147405b83dd01ba03940268017006202ac0c488e6802f037410681c701221bd40f4815b002e110a011c0290066230c1c5813102560494080800103da00f40008227005200cc46188ed001604ac1c580b90a3a0ad40dd86870262008c00a8619015e1e040a68782802f0d3c00b40238076008c0ae403d8d0e005431485fb08620daa014c0290262175c014800101c6080a01dc72b01161f5a005c14502860f0c00581ea80531a240018689007a00ec014803f8d22012c31740298d8a00a431e403d8d1200ec0fd862f0d22012c371852b0b3a227c01e8690807708f411388830002097409582028073005432f4033844e0972013c2270e1a02f41188026805f045c32d86bd08021a9200ec01d06621802013c0f50ac6012c30f401d86ea00cc1d3401983f6008200ac015001a1a1c01780190256207c00e868d11061a4200ec04b0d1d006641e85a10a96167c2a7859d108a0c9404083070c010056343802f107a167400a8101004d005601c86870076007400c80ad00ae00e41df812b0d0e00bc41e85a10b06166c2ce889f007a00fc11e801503da01c41374015815a04ac074805b04b6005201fc9670d8900f629384bd0d1e135c2ee401d80721a3200cc0390d0e00bc00e81010d1a0e8c34580190c01007601c8687003a00ee0388888803b0204343401582560efc19280ad00ae03a400a8043007a0ccc178803b0d821a9c00e82aa807b0eec3d087910f5e045c0b4865a80770c9419982f109361a9432d82e300d500e64418687005e20f4019c59d004f009c348402f800618ba014c8730c39009e014868a804304ac32a4019805e20f42d0854b0b3e21342a7859d108a03d419280af0846030443481030092036c24a80d90066018408e80190a7a10f429281e70145000e00d81210005003e18a84cb0915000e00d8003047e14fc092896d0192140c1b288c90766046c4b48203021a132c0428407056e1c2c044805e8007006c0108601024a000c006800f0d22225c2ce889f01261a3c43d868c801f049445a8319062e08ec1cf825f0f521e7c0fc803d03a61e5a001c00f063e033c001400f811a03e4007402180361c44092837501f608ec06f805512d6046403f808500420874013807f112e16743458691009e1a12013c61d0bfe1a2c30f86170872077c22b802680430f1410c4017802e008201ac01304c100c61148038805f225c2d0854b0b06166c2cf884d0b3a0cc41c882e307fa235406a82e5015e0124188828701b1009e16d80e68027006c0098131004e0ed2016c77d01e21ed2013c3151101))) (q (ReplayFast.packedGroup 4 0x8c42678509031e091407a89630b3213e4005855b044a005c426856d0ade004402485c50a860f3c24f8487003215140318074803b002401380250dba00940048027045a24cc323801d004a0024080802710b21a2c37080b50c31009e0008036804b00241168101003a24cc00a85b3004a1b0c31d86bd05121832012c009004e08b4499832f004a18ba013c00902021a42012c0270b59007600480010041002611380010a52002200cc84d0a9e040c1428048802f03d41e88962801300240988689001204ac00080170c3a225c2ce884504b208c44b18648802f005c44180090256000400e802509de00a444b859d113e09641188018805304ac2f7402786121a2a00cc1530a59002e0058962802f000412c8261026204ac00b82310d12009c48280190c79009e000860f004e17b2012c01d0c95008e001803e803318ec13e863e802f08f400080bc801703042ae854b00490026130800180020024248802903da002c00b813110fd005e2d986870e22005430c88ef0c8d002e084800183f600a400680010256014c1dd802f0f6100260148101000207b4011823b04ae230c1c3838b0d0e0024005803d00ca10a405c802c801300a401188c307161a1c1c382270a3a095c27e83dd000200640298273001600e4004871b005600b2005c2270a3a) (q (ReplayFast.packedGroup 3 0x6ac00cc003107100563b981ad00061dc2007c42b001d004e00980728013208c004876a8027002c0e18068801f007c000400380261a2400d8019047a220c001862f000208a410e868f0d1a0054387859f0a9e02fc1738683015a0e24007858a8033000c31782290d1e1a441ba80f509de135c17c4001800219b200bc18f127100460c78718801b06cc3eb400b8016111c40681a11059002e2238193035a205a004c1b710590006000800b0d1100060008009001a1a3a000c001044e1c34011400b800204c401a4009801200740008021014e1a1c32a8125004e009430c864706f60e5c05782e5001208b4000801d04b2) (ReplayFast.packedGroup 2 0x3867f000a000c00280010012019c00f83bd002d002600581c3000b000400e80050012006400a4009801a1d2a002c01b001a20b2001c003000200240088005001e004a00cc1a90031002600180090001002e001800b000100360d6800c803b000c028401b8006208a00ac0030fc500260048015035e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13688 : (runProg 6 (evenMask 217) (s13688,get4 s13688 0) p13688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h64 h72 h78 h87 h88 h90 h91 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4421 u26 26) u27 27) u90 90) u91 91)
  have u81 := (R (R (R (R Z4422 u26 26) u27 27) u90 90) u91 91)
  have u33 := (R (R (R (R Z4423 u26 26) u27 27) u90 90) u91 91)
  have u97 := (R (R (R (R Z4424 u26 26) u27 27) u90 90) u91 91)
  have u14 := (R (R (R (R (R Z5115 u26 26) u27 27) u78 78) u90 90) u91 91)
  have good : Claims4 f s13688 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z7538 u64 64) u128 128),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R (R Z1462 u90 90) u91 91),Z2647,(R (R (R (R Z4979 u26 26) u27 27) u90 90) u91 91)⟩,⟨Z315,(R u107 Z1828 107),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R (R Z5589 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R (R u14 Z692 14) u16 16),Z2206,(R u109 Z3145 109),(R Z5984 u88 88)⟩,⟨(R Z1037 u88 88),(R u45 (R u14 Z2339 14) 45),Z3649,(R (R Z7201 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7656 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u14 Z1535 14),(R u49 Z2682 49),Z5050⟩,⟨(R (R (R u72 Z405 72) u88 88) u104 104),(R u45 Z1892 45),(R Z2970 u26 26),(R (R Z5620 u26 26) u90 90)⟩,⟨Z809,(R u107 Z2240 107),(R Z3208 u128 128),(R Z6794 u88 88)⟩,⟨Z1104,Z2435,Z3760,(R Z7360 u16 16)⟩⟩,⟨⟨Z139,(R u93 Z1614 93),Z2764,(R (R Z5249 u27 27) u91 91)⟩,⟨(R u43 Z519 43),(R Z1993 u104 104),(R u43 Z3016 43),(R (R Z5650 u26 26) u90 90)⟩,⟨(R (R Z960 u17 17) u27 27),(R u107 Z2273 107),Z3357,Z6932⟩,⟨Z1139,(R u113 Z2511 113),Z3830,(R (R Z7410 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1677 u88 88) u128 128),(R u23 Z2807 23),(R (R Z5361 u27 27) u91 91)⟩,⟨Z599,Z2063,Z3093,(R (R Z5701 u27 27) u91 91)⟩,⟨Z1000,(R u109 Z2317 109),Z3465,(R (R Z6970 u64 64) u128 128)⟩,⟨(R u23 Z1206 23),(R u113 Z2556 113),Z3879,Z7457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7569 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1494 93),Z2659,(R (R Z4986 u26 26) u90 90)⟩,⟨(R u72 Z331 72),Z1847,(R u113 Z2921 113),(R (R (R (R Z5593 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R (R u14 Z697 14) u16 16),(R u43 Z2221 43),Z3158,Z6068⟩,⟨(R u93 Z1076 93),(R u109 Z2360 109),Z3680,(R (R Z7264 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z7677 u64 64) u88 88) u104 104) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1549 93),(R u113 Z2713 113),Z5203⟩,⟨(R u65 Z440 65),(R Z1939 u97 97),Z2983,(R (R Z5626 u26 26) u90 90)⟩,⟨Z813,(R u43 Z2245 43),(R Z3232 u64 64),(R Z6824 u88 88)⟩,⟨Z1108,(R (R Z2459 u16 16) u64 64),Z3764,(R (R (R Z7376 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R Z162 u8 8),Z1627,Z2774,(R (R Z5256 u27 27) u91 91)⟩,⟨(R u107 Z542 107),Z2021,(R u107 Z3033 107),(R (R Z5679 u27 27) u91 91)⟩,⟨(R (R (R Z988 u81 81) u87 87) u91 91),(R u107 Z2277 107),Z3433,Z6937⟩,⟨(R Z1143 u88 88),(R u49 Z2523 49),Z3855,Z7419⟩⟩,⟨⟨(R u65 Z232 65),(R Z1755 u33 33),Z2819,Z5413⟩,⟨Z612,(R u109 (R u107 Z2129 107) 109),Z3102,Z5791⟩,⟨Z1004,(R u109 Z2326 109),Z3498,(R Z6978 u88 88)⟩,⟨(R u93 Z1299 93),(R u49 Z2586 49),Z3885,(R (R Z7485 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7601,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u93 Z1507 93),Z2671,(R (R Z4990 u26 26) u90 90)⟩,⟨(R u72 Z380 72),Z1862,Z2946,(R (R (R (R Z5597 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R Z748 u16 16),(R u43 Z2225 43),(R Z3181 u64 64),(R Z6460 u88 88)⟩,⟨Z1096,(R u45 (R u43 Z2383 43) 45),Z3710,(R Z7305 u16 16)⟩⟩,⟨⟨⟨Z88,(R (R Z7740 u64 64) u128 128),Z88,Z88⟩,Z1572,(R u113 Z2726 113),(R (R Z5237 u26 26) u90 90)⟩,⟨(R u14 Z477 14),Z1964,(R Z2994 u90 90),(R (R Z5638 u26 26) u90 90)⟩,⟨(R u72 Z823 72),(R u43 Z2249 43),(R Z3258 u128 128),(R (R Z6877 u64 64) u128 128)⟩,⟨Z1112,(R Z2484 u128 128),Z3773,(R (R (R Z7391 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z1649 u16 16) u64 64),Z2780,(R (R (R (R Z5340 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R u107 Z556 107),Z2050,Z3067,(R (R Z5690 u27 27) u91 91)⟩,⟨Z992,(R u45 Z2306 45),Z3454,Z6946⟩,⟨(R u23 Z1150 23),(R u49 Z2532 49),Z3861,(R (R Z7428 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z256 14),Z1777,Z2840,(R (R Z5437 u26 26) u90 90)⟩,⟨Z616,Z2175,(R u45 Z3113 45),Z5807⟩,⟨Z1008,(R u45 Z2331 45),Z3614,(R (R Z7008 u64 64) u128 128)⟩,⟨Z1431,(R u113 Z2605 113),Z4932,(R Z7503 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7647 u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1516 93),Z2677,(R (R Z4997 u27 27) u91 91)⟩,⟨(R (R u72 Z400 72) u88 88),(R Z1886 u104 104),Z2957,(R (R Z5615 u26 26) u90 90)⟩,⟨Z774,(R u107 Z2234 107),Z3202,Z6779⟩,⟨Z1100,(R u109 (R u107 Z2409 107) 109),Z3735,(R (R Z7335 u16 16) u88 88)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7793 u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 Z1592 23),Z2749,(R (R Z5243 u26 26) u90 90)⟩,⟨(R (R Z508 u78 78) u90 90),Z1975,(R Z2998 u90 90),(R (R Z5645 u26 26) u90 90)⟩,⟨(R (R Z931 u81 81) u90 90),(R u107 Z2269 107),Z3317,(R Z6917 u16 16)⟩,⟨Z1126,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3823,Z7401⟩⟩,⟨⟨(R u72 Z184 72),(R (R Z1673 u88 88) u128 128),(R u23 Z2797 23),(R (R Z5348 u26 26) u90 90)⟩,⟨(R Z587 u16 16),Z2055,(R Z3075 u64 64),(R (R Z5695 u27 27) u91 91)⟩,⟨Z996,(R u109 Z2313 109),Z3460,Z6961⟩,⟨(R u23 Z1158 23),(R u113 Z2552 113),Z3874,Z7448⟩⟩,⟨⟨(R u72 Z285 72),(R Z1807 u33 33),(R Z2865 u64 64),(R (R Z5442 u26 26) u90 90)⟩,⟨(R u109 Z659 109),Z2202,(R u109 Z3137 109),Z5843⟩,⟨Z1025,(R u45 Z2335 45),Z3618,(R Z7178 u16 16)⟩,⟨Z1457,Z2628,(R (R Z4940 u27 27) u91 91),(R (R (R Z7511 u64 64) u88 88) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7552 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1463 u90 90) u91 91),Z2648,(R (R Z4981 u26 26) u90 90)⟩,⟨(R u23 Z320 23),(R Z1833 u97 97),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R (R Z5590 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R (R u14 Z693 14) u16 16),(R u43 Z2212 43),(R u109 (R u93 Z3147 93) 109),Z6012⟩,⟨(R Z1038 u88 88),(R u109 Z2356 109),Z3654,(R (R Z7214 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z7659 u64 64) u88 88) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u14 Z1539 14),(R u49 Z2687 49),Z5052⟩,⟨Z429,(R u45 Z1898 45),Z2973,(R (R Z5621 u26 26) u90 90)⟩,⟨Z810,(R u107 Z2241 107),Z3209,Z6796⟩,⟨Z1105,(R Z2456 u64 64),Z3761,(R (R (R Z7361 u16 16) u64 64) u128 128)⟩⟩,⟨⟨Z141,(R (R Z1623 u87 87) u91 91),Z2769,(R (R Z5250 u27 27) u91 91)⟩,⟨(R u43 Z521 43),(R Z1995 u104 104),(R Z3021 u27 27),(R (R Z5651 u26 26) u90 90)⟩,⟨(R (R (R Z983 u81 81) u87 87) u91 91),(R u107 Z2274 107),Z3378,Z6933⟩,⟨Z1140,(R u113 Z2512 113),Z3842,(R Z7411 u88 88)⟩⟩,⟨⟨(R u1 Z201 1),Z1731,Z2815,(R (R Z5362 u27 27) u91 91)⟩,⟨Z602,Z2066,(R Z3099 u128 128),(R (R Z5705 u27 27) u91 91)⟩,⟨Z1001,(R u109 Z2320 109),Z3467,(R Z6972 u88 88)⟩,⟨(R u23 Z1210 23),(R u113 Z2557 113),Z3880,(R (R Z7460 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7574 u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1495 93),Z2661,(R (R Z4987 u26 26) u90 90)⟩,⟨(R u72 Z333 72),Z1850,(R u113 Z2928 113),(R (R (R (R Z5594 u26 26) u27 27) u90 90) u91 91)⟩,⟨Z724,(R u43 Z2222 43),Z3165,(R Z6304 u88 88)⟩,⟨(R u93 Z1077 93),(R u109 Z2361 109),Z3684,(R (R Z7295 u16 16) u88 88)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1554 93),(R u113 Z2714 113),(R (R Z5209 u26 26) u90 90)⟩,⟨Z455,Z1950,Z2984,(R (R Z5627 u26 26) u90 90)⟩,⟨(R u72 Z820 72),(R u43 Z2246 43),(R Z3234 u64 64),(R (R (R Z6828 u64 64) u88 88) u128 128)⟩,⟨Z1109,(R (R Z2460 u16 16) u64 64),Z3765,(R (R (R Z7382 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R Z164 u8 8),Z1630,Z2775,(R (R Z5257 u27 27) u91 91)⟩,⟨(R u107 Z545 107),(R Z2044 u104 104),(R u107 Z3037 107),(R (R Z5684 u27 27) u91 91)⟩,⟨Z989,(R u107 Z2278 107),Z3434,Z6941⟩,⟨(R Z1144 u88 88),(R u49 Z2524 49),Z3858,(R (R Z7422 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z1768,Z2821,Z5415⟩,⟨Z613,(R u109 (R u107 Z2140 107) 109),(R Z3103 u128 128),Z5792⟩,⟨Z1005,(R u109 Z2327 109),Z3553,(R (R (R Z6981 u64 64) u88 88) u128 128)⟩,⟨(R (R (R Z1304 u81 81) u90 90) u91 91),(R u113 Z2602 113),Z4921,Z7491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7602,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u93 Z1513 93),Z2672,(R (R Z4993 u27 27) u91 91)⟩,⟨(R u72 Z381 72),Z1863,Z2947,(R (R Z5611 u26 26) u90 90)⟩,⟨(R Z749 u16 16),(R u107 Z2228 107),(R Z3182 u64 64),(R Z6476 u88 88)⟩,⟨Z1097,(R u45 (R u43 Z2393 43) 45),Z3713,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7753 u64 64) u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z1580 23),Z2734,(R (R Z5239 u26 26) u90 90)⟩,⟨Z489,Z1965,(R Z2995 u90 90),(R (R Z5639 u26 26) u90 90)⟩,⟨(R Z826 u78 78),(R u43 Z2250 43),(R Z3260 u128 128),Z6902⟩,⟨Z1113,(R (R Z2485 u104 104) u128 128),Z3793,(R (R (R Z7396 u16 16) u64 64) u128 128)⟩⟩,⟨⟨Z176,(R (R Z1650 u16 16) u64 64),Z2783,(R (R Z5342 u26 26) u90 90)⟩,⟨Z565,Z2051,Z3068,(R (R Z5691 u27 27) u91 91)⟩,⟨Z993,(R u45 Z2309 45),Z3455,(R Z6947 u88 88)⟩,⟨(R u23 Z1153 23),(R u113 Z2549 113),Z3863,(R Z7429 u88 88)⟩⟩,⟨⟨(R u14 Z267 14),(R Z1778 u97 97),Z2841,(R (R Z5438 u26 26) u90 90)⟩,⟨Z617,Z2176,(R u45 Z3117 45),Z5818⟩,⟨Z1009,(R u45 Z2332 45),Z3615,(R (R Z7033 u64 64) u128 128)⟩,⟨Z1432,(R u113 Z2614 113),Z4933,(R Z7504 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7648 u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1517 93),Z2678,(R (R Z4999 u27 27) u91 91)⟩,⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z1887,Z2958,(R (R Z5616 u26 26) u90 90)⟩,⟨Z775,(R u107 Z2236 107),(R Z3205 u128 128),(R Z6781 u88 88)⟩,⟨Z1101,(R u109 (R u107 Z2419 107) 109),Z3756,(R (R (R Z7337 u16 16) u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z126 65),(R u93 Z1601 93),Z2754,(R (R Z5244 u26 26) u90 90)⟩,⟨(R (R Z510 u78 78) u90 90),Z1986,Z2999,(R (R Z5646 u26 26) u90 90)⟩,⟨(R Z932 u81 81),(R u107 Z2270 107),Z3325,(R (R Z6920 u16 16) u88 88)⟩,⟨Z1128,(R u113 Z2506 113),Z3826,Z7402⟩⟩,⟨⟨(R u72 Z185 72),(R Z1674 u128 128),Z2801,(R (R Z5349 u26 26) u90 90)⟩,⟨(R Z588 u16 16),Z2057,(R Z3077 u64 64),(R (R Z5697 u27 27) u91 91)⟩,⟨Z997,(R u109 Z2314 109),Z3462,Z6962⟩,⟨(R u23 Z1167 23),(R u113 Z2553 113),Z3875,Z7449⟩⟩,⟨⟨(R u72 Z289 72),(R u107 Z1815 107),(R Z2866 u64 64),(R (R Z5445 u27 27) u91 91)⟩,⟨(R u109 (R u93 Z660 93) 109),Z2203,(R u109 Z3139 109),Z5852⟩,⟨Z1030,(R u45 (R u14 Z2336 14) 45),Z3619,(R Z7183 u16 16)⟩,⟨Z1458,Z2633,Z4947,Z7522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7560 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1465 u90 90),Z2650,(R (R Z4982 u26 26) u90 90)⟩,⟨(R u72 Z328 72),Z1837,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R (R Z5591 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R (R u14 Z694 14) u16 16),(R u43 Z2213 43),(R u109 (R u93 Z3150 93) 109),Z6044⟩,⟨(R Z1040 u88 88),(R u109 Z2357 109),Z3672,(R Z7215 u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1541 u26 26) u29 29),(R u113 Z2708 113),(R (R Z5195 u26 26) u90 90)⟩,⟨(R u65 Z434 65),(R u109 Z1918 109),Z2975,(R (R Z5622 u26 26) u90 90)⟩,⟨(R u72 Z811 72),(R u43 Z2243 43),(R Z3210 u128 128),Z6801⟩,⟨Z1106,(R Z2457 u16 16),Z3762,(R Z7368 u16 16)⟩⟩,⟨⟨Z150,Z1625,Z2771,(R (R Z5252 u27 27) u91 91)⟩,⟨(R u43 Z525 43),Z2018,(R u107 Z3028 107),(R (R Z5652 u26 26) u90 90)⟩,⟨(R (R (R Z984 u81 81) u87 87) u91 91),(R u107 Z2275 107),Z3403,(R Z6934 u88 88)⟩,⟨Z1141,(R u113 Z2515 113),Z3845,Z7413⟩⟩,⟨⟨(R u65 Z221 65),Z1742,Z2816,Z5388⟩,⟨Z605,(R u45 (R u43 Z2103 43) 45),(R Z3100 u128 128),(R (R Z5707 u27 27) u91 91)⟩,⟨Z1002,(R u109 Z2323 109),Z3489,(R Z6973 u88 88)⟩,⟨Z1216,(R u113 Z2558 113),Z3881,(R Z7474 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1503 93),Z2665,(R (R Z4988 u26 26) u90 90)⟩,⟨(R u72 Z335 72),Z1853,(R u113 Z2937 113),(R (R (R (R Z5595 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R Z746 u16 16),(R u43 Z2223 43),(R Z3179 u64 64),Z6316⟩,⟨(R (R Z1091 u81 81) u87 87),(R u109 Z2363 109),Z3707,(R (R Z7301 u16 16) u104 104)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1560,(R u113 Z2720 113),(R (R Z5210 u27 27) u91 91)⟩,⟨Z459,Z1955,Z2986,(R (R Z5630 u26 26) u90 90)⟩,⟨(R u72 Z821 72),(R u43 Z2247 43),(R Z3235 u64 64),Z6843⟩,⟨Z1110,(R (R Z2482 u104 104) u128 128),Z3767,(R (R Z7385 u16 16) u104 104)⟩⟩,⟨⟨(R u72 Z172 72),Z1636,Z2776,Z5306⟩,⟨(R u107 Z547 107),(R Z2046 u104 104),(R u107 Z3042 107),(R (R Z5685 u27 27) u91 91)⟩,⟨Z990,(R u45 Z2300 45),Z3451,Z6942⟩,⟨(R Z1145 u88 88),(R u49 Z2527 49),Z3859,(R Z7424 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),Z1771,(R Z2837 u87 87),(R (R (R (R Z5431 u26 26) u27 27) u90 90) u91 91)⟩,⟨Z614,(R u109 (R u107 Z2141 107) 109),(R Z3104 u128 128),Z5797⟩,⟨Z1006,(R u109 Z2328 109),Z3601,Z7004⟩,⟨Z1413,(R u113 Z2603 113),(R (R Z4924 u26 26) u90 90),Z7492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7604 u64 64) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1514 93),Z2673,(R (R Z4994 u27 27) u91 91)⟩,⟨(R u72 Z384 72),(R Z1884 u104 104),Z2949,(R (R Z5612 u26 26) u90 90)⟩,⟨Z772,(R u107 Z2229 107),(R Z3184 u64 64),(R (R Z6773 u16 16) u104 104)⟩,⟨Z1098,(R u45 (R u43 Z2394 43) 45),Z3716,(R Z7310 u16 16)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u23 Z1581 23),Z2742,(R (R Z5241 u26 26) u90 90)⟩,⟨(R (R Z506 u78 78) u90 90),Z1967,(R Z2996 u90 90),(R (R Z5640 u26 26) u90 90)⟩,⟨(R Z906 u17 17),(R u43 Z2251 43),(R Z3261 u128 128),(R Z6905 u88 88)⟩,⟨Z1114,(R (R Z2486 u104 104) u128 128),Z3794,(R (R (R Z7397 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z1651 u16 16) u64 64),Z2787,(R (R Z5343 u26 26) u90 90)⟩,⟨Z573,Z2052,(R Z3073 u64 64),(R (R Z5692 u27 27) u91 91)⟩,⟨Z994,(R u45 Z2311 45),Z3456,Z6950⟩,⟨(R u23 Z1155 23),(R u113 Z2550 113),Z3866,(R Z7430 u88 88)⟩⟩,⟨⟨(R Z270 u8 8),(R Z1780 u97 97),(R Z2862 u64 64),(R (R Z5440 u26 26) u90 90)⟩,⟨(R u45 (R u14 Z622 14) 45),Z2177,(R u45 Z3119 45),Z5819⟩,⟨Z1019,(R u45 (R u14 Z2333 14) 45),Z3616,Z7085⟩,⟨Z1433,(R u113 Z2616 113),Z4935,(R (R Z7506 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1519,Z2679,(R (R Z5000 u27 27) u91 91)⟩,⟨(R (R (R u72 Z403 72) u88 88) u104 104),(R Z1888 u104 104),Z2963,(R (R Z5617 u26 26) u90 90)⟩,⟨Z776,(R u107 Z2238 107),(R Z3206 u128 128),Z6788⟩,⟨Z1102,(R u109 (R u107 Z2420 107) 109),Z3758,(R (R Z7339 u16 16) u88 88)⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1602 93),Z2756,(R (R Z5245 u26 26) u90 90)⟩,⟨(R (R Z511 u78 78) u90 90),Z1988,(R u43 Z3005 43),(R (R Z5647 u26 26) u90 90)⟩,⟨(R (R Z933 u81 81) u90 90),(R u107 Z2271 107),Z3351,(R Z6928 u16 16)⟩,⟨Z1131,(R u113 Z2507 113),Z3827,(R Z7405 u104 104)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z1675 u88 88) u128 128),(R u23 Z2802 23),(R (R Z5350 u26 26) u90 90)⟩,⟨(R Z590 u16 16),Z2060,(R Z3078 u64 64),(R (R Z5699 u27 27) u91 91)⟩,⟨Z998,(R u109 Z2315 109),Z3463,Z6967⟩,⟨(R u23 Z1203 23),(R u113 Z2554 113),Z3876,(R (R Z7452 u64 64) u128 128)⟩⟩,⟨⟨(R Z298 u78 78),(R u107 Z1819 107),Z2867,(R (R Z5449 u27 27) u91 91)⟩,⟨(R u109 (R u93 Z664 93) 109),Z2204,(R u109 (R u93 Z3141 93) 109),Z5868⟩,⟨Z1031,(R u45 Z2337 45),Z3620,(R (R (R Z7187 u16 16) u64 64) u128 128)⟩,⟨Z1459,Z2645,(R (R Z4953 u26 26) u90 90),Z7526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7568 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1493 93),Z2651,(R (R Z4983 u26 26) u90 90)⟩,⟨(R u72 Z330 72),Z1841,(R u49 Z2898 49),(R (R (R (R Z5592 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R (R u14 Z695 14) u16 16),(R u43 Z2214 43),(R u109 (R u93 Z3151 93) 109),(R Z6056 u88 88)⟩,⟨(R Z1041 u88 88),(R u109 Z2358 109),Z3675,(R (R (R Z7237 u64 64) u88 88) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7673 u88 88) u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1547 93),(R u113 Z2712 113),(R (R Z5196 u27 27) u91 91)⟩,⟨(R u65 Z437 65),(R u109 Z1931 109),Z2978,(R (R Z5623 u26 26) u90 90)⟩,⟨(R u72 Z812 72),(R u43 Z2244 43),Z3211,(R Z6819 u88 88)⟩,⟨Z1107,(R (R Z2458 u16 16) u64 64),Z3763,(R (R (R Z7369 u16 16) u64 64) u128 128)⟩⟩,⟨⟨Z161,Z1626,Z2773,(R (R Z5253 u27 27) u91 91)⟩,⟨(R u43 Z530 43),Z2020,(R u107 Z3031 107),(R (R Z5667 u27 27) u91 91)⟩,⟨(R (R Z986 u81 81) u91 91),(R u107 Z2276 107),Z3432,Z6936⟩,⟨(R Z1142 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3854,Z7414⟩⟩,⟨⟨(R u65 Z226 65),Z1748,Z2818,Z5411⟩,⟨Z611,(R u45 (R u43 Z2115 43) 45),(R Z3101 u128 128),Z5789⟩,⟨Z1003,(R u109 Z2325 109),Z3495,(R Z6977 u88 88)⟩,⟨(R (R (R (R Z1276 u17 17) u26 26) u27 27) u29 29),(R u49 Z2576 49),Z3882,(R (R Z7482 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z7593,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u93 Z1506 93),Z2667,(R (R Z4989 u26 26) u90 90)⟩,⟨(R Z352 u87 87),Z1858,Z2942,(R (R (R (R Z5596 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R Z747 u16 16),(R u43 Z2224 43),(R Z3180 u64 64),Z6332⟩,⟨Z1095,(R Z2381 u78 78),Z3708,(R Z7303 u16 16)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1571 u78 78) u90 90),(R u113 Z2725 113),(R (R (R (R Z5235 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R u14 Z472 14),Z1962,Z2989,(R (R Z5636 u26 26) u90 90)⟩,⟨Z822,(R u43 Z2248 43),(R Z3236 u64 64),(R (R Z6847 u64 64) u128 128)⟩,⟨Z1111,(R Z2483 u104 104),Z3771,(R Z7390 u16 16)⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z1648 u16 16) u64 64),Z2778,(R (R Z5314 u26 26) u90 90)⟩,⟨(R u107 Z551 107),(R Z2047 u104 104),Z3052,(R (R Z5686 u27 27) u91 91)⟩,⟨Z991,(R u45 Z2301 45),Z3452,(R (R Z6945 u64 64) u128 128)⟩,⟨(R Z1147 u88 88),(R u49 Z2530 49),Z3860,(R Z7425 u88 88)⟩⟩,⟨⟨Z247,Z1772,(R Z2838 u87 87),(R (R Z5433 u26 26) u90 90)⟩,⟨Z615,Z2155,(R u45 Z3108 45),Z5798⟩,⟨Z1007,(R u45 Z2330 45),Z3603,Z7005⟩,⟨Z1430,(R u113 Z2604 113),(R (R Z4925 u27 27) u91 91),(R Z7502 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7629 u64 64) u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1515 93),Z2674,(R (R Z4995 u27 27) u91 91)⟩,⟨(R u72 Z390 72),(R Z1885 u104 104),Z2952,(R (R Z5614 u26 26) u90 90)⟩,⟨Z773,(R u107 Z2230 107),Z3193,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨Z1099,(R u45 (R u43 Z2395 43) 45),Z3733,(R (R (R Z7319 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7781 u64 64) u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1582,Z2748,(R (R Z5242 u26 26) u90 90)⟩,⟨(R Z507 u78 78),Z1969,(R Z2997 u90 90),(R (R Z5643 u26 26) u90 90)⟩,⟨(R (R Z930 u81 81) u90 90),(R u43 Z2252 43),Z3263,Z6908⟩,⟨Z1115,(R u49 Z2490 49),Z3810,(R Z7399 u88 88)⟩⟩,⟨⟨(R u72 Z179 72),Z1657,(R u23 Z2796 23),(R (R Z5347 u26 26) u90 90)⟩,⟨(R Z586 u16 16),Z2054,(R Z3074 u64 64),(R (R Z5693 u27 27) u91 91)⟩,⟨Z995,(R u45 Z2312 45),Z3458,(R Z6959 u88 88)⟩,⟨(R u23 Z1156 23),(R u113 Z2551 113),Z3868,(R (R (R Z7433 u64 64) u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z276 72),(R Z1782 u97 97),(R Z2864 u64 64),(R (R Z5441 u26 26) u90 90)⟩,⟨(R u109 Z657 109),Z2178,(R u109 Z3134 109),Z5828⟩,⟨Z1024,(R u45 Z2334 45),Z3617,(R (R Z7176 u16 16) u88 88)⟩,⟨Z1456,(R u113 Z2617 113),(R (R Z4939 u26 26) u90 90),(R Z7507 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z7655 u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u14 Z1533 14),Z2680,(R (R Z5001 u27 27) u91 91)⟩,⟨(R (R (R u72 Z404 72) u88 88) u104 104),(R Z1889 u104 104),(R Z2968 u26 26),(R (R Z5619 u26 26) u90 90)⟩,⟨(R u72 Z808 72),(R u107 Z2239 107),(R Z3207 u128 128),(R (R Z6792 u64 64) u128 128)⟩,⟨Z1103,(R u109 (R u107 Z2421 107) 109),Z3759,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z130 65),Z1608,Z2762,(R (R Z5246 u26 26) u90 90)⟩,⟨Z512,(R Z1992 u104 104),(R u43 Z3011 43),(R (R Z5648 u26 26) u90 90)⟩,⟨(R (R Z934 u81 81) u90 90),(R u107 Z2272 107),Z3352,(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨Z1138,(R u113 Z2508 113),Z3829,Z7406⟩⟩,⟨⟨Z191,(R (R Z1676 u88 88) u128 128),Z2804,(R (R Z5358 u27 27) u91 91)⟩,⟨(R Z591 u16 16),Z2061,Z3080,(R (R Z5700 u27 27) u91 91)⟩,⟨Z999,(R u109 Z2316 109),Z3464,Z6968⟩,⟨(R u23 Z1205 23),(R u113 Z2555 113),Z3878,Z7456⟩⟩,⟨⟨Z300,(R u107 Z1827 107),(R (R Z2889 u88 88) u104 104),(R (R (R (R Z5588 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R u14 Z688 14),Z2205,(R u109 Z3143 109),Z5972⟩,⟨(R Z1036 u88 88),(R u45 (R u14 Z2338 14) 45),Z3632,(R Z7190 u88 88)⟩,⟨(R (R Z1460 u90 90) u91 91),Z2646,(R (R Z4954 u27 27) u91 91),(R (R Z7530 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13688 ok13688)
