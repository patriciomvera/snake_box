import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s9867 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 113643749955257345633878072) (lf 141841429446666) (lf 141841429446666)) (node (lf 52231030431771) (lf 3522881) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762757849154) (lf 981870486714007580) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 8523603999) (lf 135250735710228) (lf 8523603999) (lf 8523603999))) (node (node (lf 900803498022584452) (lf 1056889) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 1368103) (lf 3309923) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 963857187447717918) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547845) (lf 1044923634571608090) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394321764486) (lf 3449251) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 2007205) (lf 3539325) (lf 2007205) (lf 2007205)) (node (lf 999913480378695822) (lf 1080983764853276730) (lf 999913480378695822) (lf 999913480378695822)) (lf 8855486620552901755048)) (node (node (lf 50031738740763) (lf 3473689) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 702645108646051864) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 5973286937) (lf 725164211931660302) (lf 5973286937) (lf 5973286937)) (lf 2007157))) (node (node (node (lf 1351813) (lf 17047716058) (lf 1351813) (lf 1351813)) (node (lf 270353) (lf 3211591) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 1144000075715264540) (lf 13490512069) (lf 13490512069)) (node (lf 761945) (lf 882794047717539862) (lf 761945) (lf 761945))) (node (node (lf 1812045835) (lf 2105593) (lf 1812045835) (lf 1812045835)) (node (lf 15503532199) (lf 3211631) (lf 15503532199) (lf 15503532199)) (node (lf 112713566560397) (lf 1134993975837933598) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257863) (lf 882795697723179044) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023575) (lf 3539327) (lf 2023575) (lf 2023575)) (node (lf 1786068) (lf 725157614727577612) (lf 1786068) (lf 1786068)) (lf 68727060930667)) (node (node (lf 119857371906203) (lf 3391773) (lf 119857371906203) (lf 119857371906203)) (node (lf 614467) (lf 8043492068447412797464) (lf 614467) (lf 614467)) (node (lf 14698504347) (lf 891801246435426318) (lf 14698504347) (lf 14698504347)) (lf 139104664461525))) (node (node (node (lf 1171591) (lf 14020102025498824769596) (lf 1171591) (lf 1171591)) (node (lf 1319057) (lf 3244363) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 9298140883638609985564) (lf 1663051) (lf 1663051)) (node (lf 1810593) (lf 1157552657650221078) (lf 1810593) (lf 1810593))) (node (node (lf 5033385995) (lf 3195139) (lf 5033385995) (lf 5033385995)) (node (lf 15637749925) (lf 3449251) (lf 15637749925) (lf 15637749925)) (node (lf 990906280989720716) (lf 8043744273325080887326) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66528037642281) (lf 108862456561734) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 963857191877664902) (lf 3440913) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8120639513) (lf 981871586225709086) (lf 8120639513) (lf 8120639513)) (node (lf 16443416773) (lf 1157515273583230988) (lf 16443416773) (lf 16443416773)) (lf 8523751531)) (node (node (lf 33537051025421) (lf 3457321) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459212463857246274) (lf 7822131141761518780444) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 6241820701) (lf 1107974028549603342) (lf 6241820701) (lf 6241820701)) (lf 140204444672215))) (node (node (node (lf 10134610055) (lf 14093889002893308837950) (lf 10134610055) (lf 10134610055)) (node (lf 160531382312994) (lf 3490145) (lf 160531382312994) (lf 160531382312994)) (node (lf 13826097355) (lf 900806791725006878) (lf 13826097355) (lf 13826097355)) (node (lf 1884388) (lf 747686059164614682) (lf 1884388) (lf 1884388))) (node (node (lf 13758472325) (lf 3293443) (lf 13758472325) (lf 13758472325)) (node (lf 1368207) (lf 3219847) (lf 1368207) (lf 1368207)) (node (lf 5302181903) (lf 9371927861033094037534) (lf 5302181903) (lf 5302181903)) (lf 136905372803273)) (node (node (lf 32437673631771) (lf 3178773) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 711647909854298128) (lf 8389107741) (lf 8389107741)) (node (lf 14430036119) (lf 909815644810723340) (lf 14430036119) (lf 14430036119)) (lf 1974385)) (node (node (lf 34636696870935) (lf 3375425) (lf 34636696870935) (lf 34636696870935)) (node (lf 1026937276964839556) (lf 9297870667660967264284) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6376087639) (lf 107762944606228) (lf 6376087639) (lf 6376087639)) (lf 17114783975)))) (node (node (node (node (lf 1106053) (lf 1153058410315284696) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 3547567) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 1080949679992553500) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587355) (lf 725164212468531222) (lf 17114587355) (lf 17114587355))) (node (node (lf 900812294652559494) (lf 1056881) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 161630893957154) (lf 3178861) (lf 161630893957154) (lf 161630893957154)) (node (lf 42336231399437) (lf 981871586225635358) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547813) (lf 88521021685786) (lf 16443547813) (lf 16443547813))) (node (node (lf 82209907429036952849072140) (lf 3482023) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1999012) (lf 3359103) (lf 1999012) (lf 1999012)) (node (lf 5436416017) (lf 1117012562409111610) (lf 5436416017) (lf 5436416017)) (lf 893035)) (node (node (lf 10404368998033204142090) (lf 3490073) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2097312) (lf 7526974227183351070744) (lf 2097312) (lf 2097312)) (node (lf 8120901657) (lf 738678859104550926) (lf 8120901657) (lf 8120901657)) (lf 139104933028053))) (node (node (node (lf 1613957) (lf 2064602) (lf 1613957) (lf 1613957)) (node (lf 1319071) (lf 3342663) (lf 1319071) (lf 1319071)) (node (lf 15638012103) (lf 7896125283639350624284) (lf 15638012103) (lf 15638012103)) (node (lf 1056857) (lf 891801246972297238) (lf 1056857) (lf 1056857))) (node (node (lf 5033271307) (lf 2105585) (lf 5033271307) (lf 5033271307)) (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (node (lf 990906280989769924) (lf 1144001175226892318) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577781927) (lf 891820489163980868) (lf 16577781927) (lf 16577781927))) (node (node (lf 151738242007061) (lf 3244301) (lf 151738242007061) (lf 151738242007061)) (node (lf 16510140566) (lf 711654505380560924) (lf 16510140566) (lf 16510140566)) (node (lf 1786070) (lf 725162012774154252) (lf 1786070) (lf 1786070)) (lf 68727060930637)) (node (node (lf 15944730714125) (lf 3178789) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 981868287690752024) (lf 1613893) (lf 1613893)) (node (lf 6241869909) (lf 909815644944941070) (lf 6241869909) (lf 6241869909)) (lf 16980549861))) (node (node (node (lf 1237127) (lf 14020102025498287898684) (lf 1237127) (lf 1237127)) (node (lf 303139) (lf 3342667) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 9371927859933582409756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1777825) (lf 88520753250326) (lf 1777825) (lf 1777825))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 127554691580068) (lf 3473785) (lf 127554691580068) (lf 127554691580068)) (node (lf 1695823) (lf 8855419026968287068190) (lf 1695823) (lf 1695823)) (node (lf 62129453998121) (lf 1107994370789785670) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 84628054252200188107210772) (lf 3457297) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 172627486801979) (lf 5829873768000938803216) (lf 172627486801979) (lf 172627486801979)) (node (lf 1098999269854716100) (lf 747686058225090572) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 8523751503)) (node (node (lf 51129237069837) (lf 3506473) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111747322053) (lf 7895918118056491204636) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369885) (lf 88520752545812) (lf 8389369885) (lf 8389369885)) (lf 17114800375))) (node (node (node (lf 13355835527) (lf 140754603131102) (lf 13355835527) (lf 13355835527)) (node (lf 19596091426) (lf 3514795) (lf 19596091426) (lf 19596091426)) (node (lf 14631403723) (lf 918821190502924318) (lf 14631403723) (lf 14631403723)) (node (lf 16443580645) (lf 882794047985975322) (lf 16443580645) (lf 16443580645))) (node (node (lf 918820095555379332) (lf 3318163) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1360014) (lf 3391869) (lf 1360014) (lf 1360014)) (node (lf 113813078204559) (lf 981877083783774248) (lf 113813078204559) (lf 113813078204559)) (lf 136905372803241)) (node (node (lf 50029859676187) (lf 3326229) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 8043492064049366286352) (lf 8523341883) (lf 8523341883)) (node (lf 9076798002144061472918) (lf 1107974028415385612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7584194665)) (node (node (lf 52228882915351) (lf 3408193) (lf 52228882915351) (lf 52228882915351)) (node (lf 1630279) (lf 9371657643955939688476) (lf 1630279) (lf 1630279)) (node (lf 8523604059) (lf 108862456250388) (lf 8523604059) (lf 8523604059)) (lf 17114783959)))) (node (node (node (node (lf 1097860) (lf 1153058410180968664) (lf 1097860) (lf 1097860)) (node (lf 270365) (lf 3178821) (lf 270365) (lf 270365)) (node (lf 127007486189767) (lf 1116978477548388380) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114587343) (lf 738678859641421846) (lf 17114587343) (lf 17114587343))) (node (node (lf 900812294652559492) (lf 2105599) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 19730325538) (lf 3342701) (lf 19730325538) (lf 19730325538)) (node (lf 59928551710733) (lf 1080950779504181278) (lf 59928551710733) (lf 59928551710733)) (node (lf 15369543845) (lf 1107974029354909722) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090458612408334) (lf 3514795) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1368215) (lf 3383707) (lf 1368215) (lf 1368215)) (node (lf 7583965201) (lf 1135026961187029050) (lf 7583965201) (lf 7583965201)) (lf 7315742795)) (node (node (lf 10604478619) (lf 3522841) (lf 10604478619) (lf 10604478619)) (node (lf 565315) (lf 8043483061248158040088) (lf 565315) (lf 565315)) (node (lf 1794139) (lf 747686058359308302) (lf 1794139) (lf 1794139)) (lf 16980582645))) (node (node (node (lf 13221601413) (lf 2080986) (lf 13221601413) (lf 13221601413)) (node (lf 1319069) (lf 3162443) (lf 1319069) (lf 1319069)) (node (lf 15638012101) (lf 8855419025868775440412) (lf 15638012101) (lf 15638012101)) (node (lf 106390194915959185433296928) (lf 909815645481811990) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1812062219) (lf 3162371) (lf 1812062219) (lf 1812062219)) (node (lf 10920940896786848227366) (lf 3252619) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8117504253868195217548) (lf 8043681222930297585694) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15503777959) (lf 909834887673495620) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836387863) (lf 3211535) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825541145) (lf 711654507528044572) (lf 3825541145) (lf 3825541145)) (node (lf 1744981) (lf 725164211797442572) (lf 1744981) (lf 1744981)) (lf 1639378441600868458)) (node (node (lf 33537051025429) (lf 3326247) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459208065542299714) (lf 711654506924064796) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8389369947) (lf 88520216379406) (lf 8389369947) (lf 8389369947)) (lf 16443547861))) (node (node (node (lf 1368199) (lf 140754468896988) (lf 1368199) (lf 1368199)) (node (lf 319523) (lf 3375457) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 756691602709479454) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1712289) (lf 1098966829831716886) (lf 1712289) (lf 1712289))) (node (node (lf 42333143965709) (lf 3227907) (lf 42333143965709) (lf 42333143965709)) (node (lf 1351821) (lf 3506553) (lf 1351821) (lf 1351821)) (node (lf 43435743043599) (lf 9150566932148176764958) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108608430249) (lf 1107996569813041226) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10330573028833030774806) (lf 3490065) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124061) (lf 702640710599540752) (lf 4094124061) (lf 4094124061)) (node (lf 1761367) (lf 882794047046451212) (lf 1761367) (lf 1761367)) (lf 201219084517482)) (node (node (lf 85837127663781805736230924) (lf 3359035) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026932878649892996) (lf 8855148809891132719132) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14832853205) (lf 90170758299668) (lf 14832853205) (lf 14832853205)) (lf 16712130775))) (node (node (node (lf 13355901063) (lf 1056895) (lf 13355901063) (lf 13355901063)) (node (lf 1384613) (lf 3539297) (lf 1384613) (lf 1384613)) (node (lf 14631420107) (lf 927828389891883038) (lf 14631420107) (lf 14631420107)) (node (lf 15638241477) (lf 891801247240732698) (lf 15638241477) (lf 15638241477))) (node (node (lf 1216014782356905994) (lf 3326211) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 3288670225) (lf 3416479) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728646) (lf 981894675969933370) (lf 999913480378728646) (lf 999913480378728646)) (lf 132506789159081)) (node (node (lf 50029725442059) (lf 3211543) (lf 50029725442059) (lf 50029725442059)) (node (lf 8523341855) (lf 981863889644240912) (lf 8523341855) (lf 8523341855)) (node (lf 5973401625) (lf 88520215658510) (lf 5973401625) (lf 5973401625)) (lf 17181843664)) (node (node (lf 34636696870927) (lf 3440961) (lf 34636696870927) (lf 34636696870927)) (node (lf 1468216364308684866) (lf 8043537106642709839900) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 6376087583) (lf 111061479538708) (lf 6376087583) (lf 6376087583)) (lf 16577781975)))) (node (node (node (node (lf 1155205) (lf 2081020) (lf 1155205) (lf 1155205)) (node (lf 270361) (lf 3342661) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 1134992876326305820) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 747686058896179222) (lf 778329) (lf 778329))) (node (node (lf 1006739467) (lf 2105597) (lf 1006739467) (lf 1006739467)) (node (lf 1384615) (lf 3162479) (lf 1384615) (lf 1384615)) (node (lf 59928551661581) (lf 1116979577060016158) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 747687708901818404) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090458612408332) (lf 3547567) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 2023591) (lf 3506559) (lf 2023591) (lf 2023591)) (node (lf 1753300) (lf 1144034160575987770) (lf 1753300) (lf 1753300)) (lf 876619)) (node (node (lf 119857371906203) (lf 3244315) (lf 119857371906203) (lf 119857371906203)) (node (lf 581699) (lf 711652307900809240) (lf 581699) (lf 581699)) (node (lf 1794251) (lf 882794047180668942) (lf 1794251) (lf 1794251)) (lf 16712114389))) (node (node (node (lf 13221798021) (lf 2072701) (lf 13221798021) (lf 13221798021)) (node (lf 1319065) (lf 3195211) (lf 1319065) (lf 1319065)) (node (lf 8560262142083443769540) (lf 9150566931048665137180) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1826977) (lf 1044923634303172630) (lf 1826977) (lf 1826977))) (node (node (lf 5033287691) (lf 3187075) (lf 5033287691) (lf 5033287691)) (node (lf 10920940896786848227364) (lf 3424633) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 990906280989769868) (lf 8043735266125826129950) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1908841) (lf 909835987185123398) (lf 1908841) (lf 1908841))) (node (node (lf 152837887868951) (lf 3244303) (lf 152837887868951) (lf 152837887868951)) (node (lf 8120639529) (lf 86865915363358) (lf 8120639529) (lf 8120639529)) (node (lf 64327135043605) (lf 738678858970333196) (lf 64327135043605) (lf 64327135043605)) (lf 1639371844329750604)) (node (node (lf 51129237069845) (lf 3424553) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459212463588810818) (lf 7526983236581629083676) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 6241869853) (lf 1098966829294845966) (lf 6241869853) (lf 6241869853)) (lf 2023543))) (node (node (node (lf 1630343) (lf 2089087) (lf 1630343) (lf 1630343)) (node (lf 1351717) (lf 3408225) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 8043537107742221467678) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 194620672196642) (lf 738678859909857306) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 1207006483456303114) (lf 3252619) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 1343628) (lf 3187075) (lf 1343628) (lf 1343628)) (node (lf 5302214671) (lf 9298140884738121613342) (lf 5302214671) (lf 5302214671)) (node (lf 128108474212521) (lf 135250735710316) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10330573028833030774804) (lf 3522833) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107771) (lf 8043483056850111528976) (lf 8389107771) (lf 8389107771)) (node (lf 65426780905495) (lf 891801246301208588) (lf 65426780905495) (lf 65426780905495)) (lf 201218144944206)) (node (node (lf 17044242358287) (lf 3350935) (lf 17044242358287) (lf 17044242358287)) (node (lf 1026937276696404100) (lf 9150296715071022415900) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16980353243) (lf 91270269943828) (lf 16980353243) (lf 16980353243)) (lf 140204310323415))) (node (node (node (lf 756688309946728580) (lf 1056893) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 15369314469) (lf 3228003) (lf 15369314469) (lf 15369314469)) (node (lf 1679437) (lf 954849988058759198) (lf 1679437) (lf 1679437)) (node (lf 15638241445) (lf 909815645750247450) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892706439) (lf 3350935) (lf 13892706439) (lf 13892706439)) (node (lf 7583703057) (lf 3506557) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378728590) (lf 981901273039798330) (lf 999913480378728590) (lf 999913480378728590)) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 3424537) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 5829873772398985314328) (lf 516153) (lf 516153)) (node (lf 5973385241) (lf 725162012908371982) (lf 5973385241) (lf 5973385241)) (lf 140753663492304)) (node (node (lf 52228882915343) (lf 3506497) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468220762355195970) (lf 954848888547131420) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8523604055) (lf 10805411860) (lf 8523604055) (lf 8523604055)) (lf 113643749955258445950812216)))))
set_option maxRecDepth 524288 in
private def p9867 : Prog := (q (q (ReplayFast.packedGroup 6 0x244045805905b602f406a8083032a087406d80c101c201ac12a8047028a09d2053c08b0152016404882db0376020c0468191035a029c06f80d1066a0674199814501a60bec0f981ef03ea0cc40bf80ff058e091413b820983ca08520f9c0d3032608fc10440d3831e07cc10d40a78116023406980db05f6082c053818f0322085415680b3043607e415b40d381520164048808b05b6065406980bf04eb0774199424384220cda069c0a900b2020c0d680d504f209d405480d501a506f60ca81bd03bd08860a1805700d6011a0d6c08b04460884199819d066902a60468191041e0c4410a81e50151030605e81ad00ad02a60c8808d041e0c4410a81e101220b5c0dd8195061e03440b182af03be0c3405f814503d6066405482fd036207fc15980c104860ae605b82b18066011a054c09d015202ca157c191042a0834156c18f0586086a155c19503b902c6048808f0046008405882ba8553024404582d9017e0c92150c08b011a0c9c02d830481fb022c04680fc853b022c046808f05c2016c173429b808601ac029427780b205cc19b41bb8116023404782e900b20b920cec1950376077a07ec2770651024e0b3811d0126083204ac095051603f2031c19d00c50a660f38204852f00b40004095812a000211bc1c7005e08da00ac137002908de0748137046d097e12f8027005a0d3212fc34900520d8212dc02300420024059424d8032010209dc0b900220abc087c19301220654047801f0046002c087410b8122022c1e4401b8122022c00d813b0081000e0b3800302160dac016822a8217000c018802f00ca0d82001c25b031e0244045808d032a042c09e8041000600ec12f824c8217096c00d80b9021600ac018825784ae0a0e048808d000e00ea12dc09101160044020818f032a02e409e810b04be06540c8825a84bf00c4015825780ca0d32085c10b049b0d64014822b80ca0e7a085c091011e02d4003801f0042042c05941598116023c0ac41ad84be09f20d5c0d9042101560c9818f035606b40ad404581a2058c02a8257008907461158286830b0744108411783b6073a049c185043500f60b3814a802b045c126803c800b019400280b50556022c0468095002a0e641bb835300d60b2c049838700ee00441b2409380060f12002c093012a0e9c00a8005012601941cb8375012a0e9c045808d01720d8c062838500ee0b2c0358007069d0196045808d00c909fe0b3811a81c70f0c071427780b60c1a133c18101ba099a12dc3c10255092e1a280590621005e00b82bd016d06ce0b2814a810f06cc043422782660292103c0170009074614a8224832f07440cb40f5801e03d20bbc391071e038a090c121049500de0358037044e0a42086c20d040e05dc10a40f7821a03da0c1c20b0306081a125c11502ca05240a680f0847b0854105422f82a2051a089c22f01d903de00580f6820304d408983bf020108a605580868433069400780f88213042400b80208427057c14d4085843e084a03ac08500e90806114835081e3039407841ff8442080207fc21d043103be07280ee81db03940764099844207fa044c0e701fd021e0498098808f02240234057810e015a029c08700a5015604380548423087c108411381d2044a08ac0e90229045e0748116800309dc000422b84ee096a113c2ad0495065e1508196831b0a740c64225852e0632070c27f01c1000611e8000808b0224022410181ce04020c1c225030504a600681288087022402141dd8456077210ac2270429081611482048437089410d42038452080a137c2b104dd083e107820a850303840c68299050109e613c80e0849f038414182808147039c04a80a2804b00b401240fd81ce03f2052c0e7078e0292119c0e7046508d615c82a8804b01dc01e8001046a093a011c0250006008a14dc0850092033402b41e983d206620c1c183043508fe11381e50405084e06c8212814708fc05140cf819e02ba094c1290075095614d8254808702fc0a280428587066c161415982b20142184c1a103310bee19583130612018417d432b86720cac02d8346879b06b405d43cb81e604c219cc05f00b20ce2162c19f0587069c0cc42ab80120012138c2ab04e1097e158825e84fb09f40704263810e015c023825784be0ac412842538536098a03ac0d900e9090e1218252848f091c12b42bd800e001215dc007016d0abe0598009051106de04b80c2836b06dc0da8198852b0af415d4265848e0992136c0e9005e044a11fc26d047e03fa133c18d0432099c14a41df8456077a13dc27b01c1075e0ed81d68533091c14e424184820aba122c24505320632133c2c50585097615c825c833b0ab413340f7833a03da1a8c1bf04090d3e1a8834f01c5093612682b9051d09d6162827484d30af413442b783460662151c2b705450f260088040878f09b4080823f847e0a2a1ddc00b00090a16078822f850a08bc116c22d0001026e00083bb0135096615b8258878b004c00243c3844e089410343c1801a0012025c06b009509ae15b826a84930adc1244235855a08d211bc237022d0a4611a8000846f08dc14843bf853e0a3a1dec2b7050908ee0cb82a1047308ec11c8000877709ac15b822c877300c4092806b006d0a260088004846704041448233046308c4000429f85720a2211bc237053e065a052c0950149) (q (ReplayFast.packedGroup 6 0x32407d80c50116023c009805102aa017c003801906ca024c040401980ca006412f805880bf023c045801300a20554062828901460d9201fc08b011e00fc0aa801300a100fe044828b00be0314032808b011e0e64009805102aa006401f83608103063c0ca813d010102b61ce804b86f601ac1ab4041809609640434019803202440458227008102ae10a818280cf022c046806680b3039c02c4043832a064402180b5025d02a6048808f0026096a051c091011e007c01080ab020e028a02cc00100b1015e0008056814f039407483ac80f3041c03c40a181ce03a41d7407f80fe00d2034c0e5029e0282024c0e50122023c0248087020e09ac1148022800b001403440a5800a0a5a04dc0050135017e002805e814300141424099800a08ea04bc005046d02560028230810f00141164085800a0a42000c00500010096002802481070014119407f82ce01fa01bc005006d0206048808b049901fe0758195032204aa024c005009101f609e804080f7059401a4005800a038a03cc0e701290056017801480eb002c0844073838a0482034c0e500d101c60e1811680df070c0eb405d8246017202dc3bd01da0a8c135805a80bb0174025404f80ee013a036c259009501a6014800080c3059c08e404f82ae013a02fc0e7052d01760e880f080b7021c0e740598516022202bc28701dd014e0a3814b02ea054a024c0e5022500560e38014808f00bc0804045800e0f1200ec01d02b1010e0d280f4807f04e4052403982ae022201ac035011602340348039041a082c0c882150746076c15683a0807300d4045808d00d2083c10682170746070c0ea82a70546073201ac18f006a08340fc821a806b00d40c8823c806b00e40468043006a0184048808b00be0b4c15582f5028a088c04782df0106078401f82f902da035c10882bf048a057c0b182f103ce0bda01fc1eb033100e6021803500c20234045805f031e05e40bd82f305f607ec10d40358122022c0ca804505b200d40a281dd064900d60ca81dd0086022c046804505da00d417d805d059e00141928239032d00d6021829d006a0a840b180d10072022c046804505da01740b782cf000a063c0418195032200fc12282b5057e077410d832503de02640f0821501fa02140e4823a807f010c045804502f20c840c78191043607dc105819903d6085201ac03901160114021808d00ae00d4024817902f60c8406782fa8073022c022808d032a0644111821d043e0c9417d832903be0ab410a4035811601140468043053a064c0af815d02c20c7c1908319019e0bec01a829900a60aa4045832500ae024416c818f032a023c0d781bf062a0334023825104de02b405780a1012e074c18e80bb020600fc09e811b016e00e400f40358116024416c808d05da06540c88033006a0f2c18d4053832a014a02bc08b01220b640ca814502860c9418c80538372077a024c0430116023402282ed02de024416c829d010606541228225031a0afc1398269048e0994024832503be06740dc8315063202f406682208093010c045808d008a0bb40b7809105b20a740c9819103b202fc02981e1042a081410180fd035e069c04281cb0636012418f808b01220b641588195032202dc098819f013a03cc0e0404981160234176804900ea00cc05b8097013a0c5406680ae80a7022c04682ed032206ac1048328808b0834046804300b6065402281dd06050116021805b031e086c0f780d30542014c0fc804480a7010c14e816301a20244046805b05aa0514111817d0106064412282b50132078411e4045811a06440b6816b060e0bfc0f482148087015c0ca80a7011e015c17580590686058c06880a9011a0c0404882dd01160c8c04180bf028a0114021806d00e2098a022c08f05d6024416e808b064601f403c8044808701ec0a280bf05020384037807304aa094c021807700a501ee05f808100fe01ec070825504a60a6a02cc0a900ae023c175808d0602024416e808b0646064c041819101b20164066833b033a034c1a082fb028a060406082150406080412581ef067a05cc0b082668183023c175808d0602022c191808303c2079c0f2833f049605c40af81848153015c0ca8223014f07741a0405980ae029c06c8059011e0bac046830101220b7404583230326020c070827b04fa095412980c1052a09bc19e80d50676084c19f80a9040a06bc0dc80af0682025c0a282b881ab015c05380d900b2024416e819d01aa05141a040a781160c8c04680dd014d036604680570602022c191819101b2082412540d5811e0bac046830101220b7404583230326020c070827b04a60a54060833d040202a419f817102be0124140807b00a50306129825502c20882054c1e103c6092c0b9821080b3024416e80bd017e0cec0ce834080af02440458083011a06ec054805901aa0b6c02b8187031606240af815d02c2058c1978331065a0cd406080cf05f6036c06f824f017a02fc18b81bd0665037e0c9808b019a0c5c0f3820081b7064c04582c9058203fc0f7820303c2078c12140cf831e07c410d40c18116023406d80a781a60bea02bc08b0152016404882db037602340538317017a033406082fb05560ccc0a280d3066a06c402b804704a2090413781ff019e07840db4057819a02f4019806b00ae02dc130809704e2033a060c1bb019a) (ReplayFast.packedGroup 5 0xe7c0b281c7022900160728009000e022c046808f002200a4009802102460054002835d00d601a417782e306de013415b830b00aa003a002c1230012001414382930052022c046807705de01ac039837e804300a4004837d06d601ac005c07b001500560728029010e092400a835d06d60ee41b6401580520024045808d00ee0bbc035804906e90046009801105060d22008c283001201dc01a8165002a0d62007c1fd0195002e03b8063010900260088007001e0e540d08009023e054400580f88023001c008834b0012014c1c440118012047c1414009800e00bc1a58051000e00441af802f00460e340078395031e06540c880090716050409c80830232055411781308013002410340118172001c011838d00360e2c0048007070e02440478011021600dc0104009800e00241c2800b00920e22017c00700460e34048808d02520e24013c07f0505008e0e3800700260d7c011838b026a09b41498111005e03a4000402380f60444009802f000e0d7c1c981c7022a0a3c14682350046066409b81a900de05da011c0070726071c00783950336068c0d08177070a016c1c4400f800e0784007834b016a030a007c00700460d7c01f81e101860dcc013800f008a001c1c180290081003e003814f001e0e22013c00706e60e3402b8389029e01740134057800e0e34032802b00460d7c01f805702ca05240a6804080af001c1c68065070600ac1b981e1018600cc0ca8191072604bc09281c5043204540a6806d0519009e03283828047001c01381e1032602440c8808f004605340a980750716039c0328041800e01041b94023804e0244047802300ea03dc003838b000e05dc07381e10186086408f8001054a01c41c94023800e009c1c4800706e6053c07281e101860244047809d0046041c02b4053824e0e4a028c02b00520e340228382808301041c1404582d2019a007c00f051100fe00380e701d20e2c00d838c806f04cc03c402f800e0d7c017838c802f004c1e680130176064400b80c70155005e0cc81a3002d007e01a8167027d004e048808f0172004408580370026007c082825a803f00dc09d4013806e004405c81950322066400f810f002602cc13f80b5034a04c200fc199006e042c04880b90326023c03a801f001202cc0118103028e07b4029401f806e004404880b9011e007c04f80b2806f004401f82c5057600da01fc0070172032a01bc091011e00840da801e803b04cc0414019800e0e0c0ab83a48027063c048808b032a01f2003c007020e031400980b10151001e022801d00260eec0038357006a0eac0728065073a00a40b383af024600dc1bd4007807e))) (q (q (ReplayFast.packedGroup 4 0xa4c0c780150326001c0ad801d075e0ec40e281b30229007602780088023005c00a8009074a0e741cf83a306c2055c0e280468017005c00a8009001e002c1d2839d073e055c04181350021002e000800f002e028400a8009003a025414f8013001600161ad8371070201ac002400b8072041c021800100160544061401d801e005c05080130035002e00b80150326001c0c7800a8037005c1ce80ad000a0da200ac001002a08bc00d8199034a030a00dc001002a08bc0fc810c802b000400a80c3034a07f40cc4015800207f4184401180260d82007c01304bd002e0ad81468003002c0138191032a04c4000400b80f600540058355001e0024022839b00ee022c05a83a90022059c1684011801e01141cd802d0135003e04b83ac801700441d58009032206540008033025a01141cd801b06ce01dc045808d001e002c166400f832206540008033025a01141cd801b001e0d9a008c191032a0004019812d008a0e6c0148167007a055400e811c801f00b4008400184fe0004007801580260d9a008c00b0009003e004800100ca0e6c1d680a7002e009409a83aa801701ac1bc400580160022001c091011a00ea000c001031e065408c8013003d00060028257000a000c00081230455000e001802b00ce0e7a000c00501ca00041498065006a) (ReplayFast.packedGroup 2 0xc094800f002a005c1d980e7000900360048001011a02440018129001e005400b836906e2002e0ab8007810604cc0304003802e0004050800b001a000c08f80130022001c1b5836d0062071404c40078022005c0508015014a0a4c00383b507660edc09a81c504d9001e00b80a1002200b404a825d014a)) (q (ReplayFast.packedGroup 1 0x40468091000604a400780170012022c0068077000a002c008804b059900460018001011a0244094800f000a006c005c00b00110016000808d0122) (ReplayFast.packedGroup 0 0x38c0328015002e0004048808d000604a40078005073a006400340058026))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9867 : (runProg 5 (evenMask 217) (s9867,get4 s9867 0) p9867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h68 h69 h74 h85 h89 h105 h117 h118 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u73 := (R u105 (R u89 (R u65 Z452 65) 89) 105)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u93 := (R u125 (R u89 (R u85 Z1510 85) 89) 125)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u125 (R u113 (R u105 Z2936 105) 113) 125)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u86 := (R (R (R u85 (R (R Z1093 u69 69) u81 81) 85) u93 93) u117 117)
  have u87 := (R (R (R u85 (R (R Z1094 u69 69) u81 81) 85) u93 93) u117 117)
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u96 (R u87 (R u86 Z1229 86) 87) 96)
  have u90 := (R (R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93) u121 121)
  have u91 := (R (R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93) u121 121)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u96 (R u91 (R u90 Z1440 90) 91) 96)
  have u94 := (R u96 (R u90 (R u86 Z1556 86) 90) 96)
  have u95 := (R u96 (R u91 (R u87 Z1603 87) 91) 96)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s9867 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3078,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z740,Z3619,Z740,Z740⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z5143 u93 93),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2411 48),(R Z6226 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u68 Z189 68),(R u48 (R u32 Z3283 32) 48),(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z936,Z3773,Z936,Z936⟩,⟨Z1930,(R Z5262 u93 93),Z1930,Z1930⟩,⟨(R u113 Z2556 113),Z6326,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3333,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u90 (R u89 Z1342 89) 90),Z3879,(R u90 (R u89 Z1342 89) 90),(R u90 (R u89 Z1342 89) 90)⟩,⟨(R Z2028 u119 119),(R Z5743 u93 93),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z2677⟩,⟨⟨Z634,Z3436,Z634,Z634⟩,⟨(R u32 Z1642 32),(R Z4910 u93 93),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2260 48),Z6110,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z2946⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u125 (R (R Z3155 u93 93) u117 117) 125),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u48 (R u32 Z797 32) 48),Z3644,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u68 Z1848 68),(R Z5147 u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2461 48),Z6254,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u1 Z199 1),(R u112 (R u96 Z3309 96) 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u87 Z969 87),Z3820,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1957,(R Z5266 u93 93),Z1957,Z1957⟩,⟨(R u113 Z2604 113),Z6362,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z472,Z3372,Z472,Z472⟩,⟨(R u91 (R u89 Z1402 89) 91),Z3886,(R u91 (R u89 Z1402 89) 91),(R u91 (R u89 Z1402 89) 91)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z6030,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,Z2736⟩,⟨⟨(R (R Z668 u69 69) u93 93),Z3452,(R (R Z668 u69 69) u93 93),(R (R Z668 u69 69) u93 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4932,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u105 Z2339 105),Z6134,(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z2989⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3181 u61 61),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u112 (R u96 Z823 96) 112),Z3665,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1871,Z5185,Z1871,Z1871⟩,⟨(R u112 Z2480 112),Z6272,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3319,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u68 Z1031 68),Z3861,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z1976 u118 118),Z5298,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2646,(R Z6582 u118 118),Z2646,Z2646⟩⟩,⟨⟨(R Z560 u73 73),Z3394,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1432 32),Z4235,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2170 105),Z6048,(R u105 Z2170 105),(R u105 Z2170 105)⟩,(R u55 Z2789 55)⟩,⟨⟨Z679,Z3512,Z679,Z679⟩,⟨(R (R Z1737 u2 2) u50 50),Z5066,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2361 48),Z6162,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3031⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3234 u61 61),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z907 u2 2) u26 26) u50 50),Z3762,(R (R (R Z907 u2 2) u26 26) u50 50),(R (R (R Z907 u2 2) u26 26) u50 50)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z5258 u93 93),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z6298,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩⟩,⟨⟨(R u86 Z292 86),Z3325,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u87 (R u85 Z1186 85) 87),Z3868,(R u87 (R u85 Z1186 85) 87),(R u87 (R u85 Z1186 85) 87)⟩,⟨(R u55 Z1996 55),Z5306,(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z2671⟩,⟨⟨Z621,Z3412,Z621,Z621⟩,⟨(R u32 Z1535 32),(R Z4773 u93 93),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2230 105),Z6070,(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z2840⟩,⟨⟨Z736,Z3614,Z736,Z736⟩,⟨(R Z1763 u97 97),Z5071,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2402 48),(R Z6194 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u91 Z3043 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3101 u92 92),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z777,Z3620,Z777,Z777⟩,⟨Z1796,(R Z5144 u93 93),Z1796,Z1796⟩,⟨(R u112 Z2430 112),Z6234,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u68 Z192 68),(R u48 (R u32 Z3284 32) 48),(R u68 Z192 68),(R u68 Z192 68)⟩,⟨(R (R (R Z960 u3 3) u27 27) u51 51),Z3810,(R (R (R Z960 u3 3) u27 27) u51 51),(R (R (R Z960 u3 3) u27 27) u51 51)⟩,⟨Z1931,(R Z5263 u93 93),Z1931,Z1931⟩,⟨(R u113 Z2557 113),(R Z6330 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z377,Z3335,Z377,Z377⟩,⟨(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94),Z3880,(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94)⟩,⟨(R u48 Z2048 48),(R Z5744 u93 93),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u55 (R u49 Z2682 49) 55)⟩,⟨⟨(R Z640 u9 9),Z3437,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 (R (R (R (R Z1658 u88 88) u92 92) u94 94) u95 95) 96),Z4912,(R u96 (R (R (R (R Z1658 u88 88) u92 92) u94 94) u95 95) 96),(R u96 (R (R (R (R Z1658 u88 88) u92 92) u94 94) u95 95) 96)⟩,⟨(R u48 Z2261 48),Z6114,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z2984⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u125 (R (R (R Z3156 u93 93) u117 117) u121 121) 125),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u112 (R u96 Z813 96) 112),Z3651,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u68 Z1854 68),Z5159,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u48 Z2466 48),Z6258,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u1 Z201 1),(R u112 (R u96 Z3310 96) 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z989,Z3830,Z989,Z989⟩,⟨(R Z1971 u118 118),(R Z5267 u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2616 113),Z6534,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u26 26),Z3375,(R (R (R Z484 u2 2) u9 9) u26 26),(R (R (R Z484 u2 2) u9 9) u26 26)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u95 95),Z4121,(R (R (R u91 Z1411 91) u92 92) u95 95),(R (R (R u91 Z1411 91) u92 92) u95 95)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z6038,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,Z2748⟩,⟨⟨Z676,Z3488,Z676,Z676⟩,⟨Z1712,(R Z5007 u93 93),Z1712,Z1712⟩,⟨(R u48 Z2349 48),Z6138,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u90 Z2990 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3182 u61 61),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3670,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1894,Z5186,Z1894,Z1894⟩,⟨(R u112 Z2483 112),(R Z6274 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z247,Z3320,Z247,Z247⟩,⟨(R (R Z1037 u88 88) u92 92),Z3862,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1977,Z5303,Z1977,Z1977⟩,⟨Z2647,Z6594,Z2647,Z2647⟩⟩,⟨⟨Z588,Z3395,Z588,Z588⟩,⟨(R (R (R Z1488 u21 21) u25 25) u61 61),Z4751,(R (R (R Z1488 u21 21) u25 25) u61 61),(R (R (R Z1488 u21 21) u25 25) u61 61)⟩,⟨(R Z2188 u74 74),Z6050,(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u55 Z2795 55)⟩,⟨⟨Z680,Z3514,Z680,Z680⟩,⟨Z1749,Z5067,Z1749,Z1749⟩,⟨(R u48 Z2364 48),(R Z6170 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u91 Z3032 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3262 u95 95) u119 119),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R (R Z908 u2 2) u22 22) u26 26) u50 50),Z3763,(R (R (R (R Z908 u2 2) u22 22) u26 26) u50 50),(R (R (R (R Z908 u2 2) u22 22) u26 26) u50 50)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z5259 u93 93),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2550 113),Z6310,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3326,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R (R u87 Z1199 87) u88 88) u95 95) u119 119),Z3874,(R (R (R (R u87 Z1199 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1199 87) u88 88) u95 95) u119 119)⟩,⟨Z2016,(R Z5368 u93 93),Z2016,Z2016⟩,Z2672⟩,⟨⟨Z622,Z3420,Z622,Z622⟩,⟨(R u32 Z1576 32),Z4779,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2240,Z6094,Z2240,Z2240⟩,(R u55 Z2841 55)⟩,⟨⟨Z737,Z3615,Z737,Z737⟩,⟨Z1765,Z5072,Z1765,Z1765⟩,⟨(R u48 Z2404 48),(R Z6198 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u91 Z3044 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R Z3104 u92 92),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u48 (R u32 Z793 32) 48),Z3632,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1797,(R Z5145 u93 93),Z1797,Z1797⟩,⟨(R u112 Z2435 112),Z6238,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u68 Z193 68),(R u112 (R u96 Z3300 96) 112),(R u68 Z193 68),(R u68 Z193 68)⟩,⟨(R (R (R (R Z962 u3 3) u23 23) u27 27) u51 51),Z3817,(R (R (R (R Z962 u3 3) u23 23) u27 27) u51 51),(R (R (R (R Z962 u3 3) u23 23) u27 27) u51 51)⟩,⟨Z1934,(R Z5264 u93 93),Z1934,Z1934⟩,⟨(R u113 Z2558 113),Z6342,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z378 u4 4),Z3337,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u91 (R u89 Z1400 89) 91),Z3881,(R u91 (R u89 Z1400 89) 91),(R u91 (R u89 Z1400 89) 91)⟩,⟨(R u48 Z2050 48),(R Z5745 u93 93),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u49 Z2687 49)⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z3439,(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4916,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,(R u90 Z2985 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u125 (R (R (R Z3157 u93 93) u117 117) u121 121) 125),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z3661,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u68 Z1860 68),Z5183,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u48 Z2471 48),Z6262,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u1 Z205 1),Z3317,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1014 u4 4),Z3854,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1972,Z5272,Z1972,Z1972⟩,⟨(R u113 Z2617 113),Z6538,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z519,Z3384,Z519,Z519⟩,⟨(R u32 Z1430 32),Z4123,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2136,Z6042,Z2136,Z2136⟩,(R (R Z2756 u22 22) u50 50)⟩,⟨⟨Z677,Z3506,Z677,Z677⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z5062 u93 93),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2351 48),(R Z6150 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u90 Z2992 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3210 u94 94) u118 118),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3758,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1896,(R Z5197 u93 93),Z1896,Z1896⟩,⟨(R u112 Z2485 112),Z6282,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z262,Z3321,Z262,Z262⟩,⟨(R u86 (R u85 Z1127 85) 86),Z3863,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨Z1990,Z5304,Z1990,Z1990⟩,⟨Z2664,Z6622,Z2664,Z2664⟩⟩,⟨⟨(R Z590 u4 4),Z3397,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1522 32),(R Z4757 u93 93),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,(R u55 (R (R Z2809 u23 23) u51 51) 55)⟩,⟨⟨Z697,Z3589,Z697,Z697⟩,⟨(R Z1761 u97 97),Z5069,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2375 112),(R Z6178 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u91 Z3035 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u48 (R u32 Z3274 32) 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 (R u86 Z920 86) 90),Z3764,(R u90 (R u86 Z920 86) 90),(R u90 (R u86 Z920 86) 90)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z5260 u93 93),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2551 113),Z6314,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u23 23),Z3327,(R (R Z326 u3 3) u23 23),(R (R Z326 u3 3) u23 23)⟩,⟨(R u32 Z1218 32),Z3875,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2024 u119 119),(R Z5712 u93 93),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2673⟩,⟨⟨Z627,Z3424,Z627,Z627⟩,⟨(R u32 Z1582 32),(R Z4854 u93 93),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2249 48),(R Z6102 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R (R (R Z2890 u88 88) u118 118) u119 119)⟩,⟨⟨Z738,Z3616,Z738,Z738⟩,⟨(R (R Z1788 u3 3) u51 51),Z5083,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2405 48),(R Z6202 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,(R u91 Z3045 91)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u125 (R (R (R Z3153 u93 93) u117 117) u121 121) 125),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u48 (R u32 Z796 32) 48),Z3641,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,(R Z5146 u93 93),Z1818,Z1818⟩,⟨(R u48 Z2457 48),Z6242,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u1 Z195 1),(R u112 (R u96 Z3306 96) 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 (R u87 Z967 87) 91),Z3818,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1943,(R Z5265 u93 93),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6350,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z379 u4 4),Z3339,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u91 (R u89 Z1401 89) 91),Z3885,(R u91 (R u89 Z1401 89) 91),(R u91 (R u89 Z1401 89) 91)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R Z5746 u93 93),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,(R u55 (R u49 Z2693 49) 55)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3445,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4926 u93 93),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u125 (R u105 Z2338 105) 125),Z6130,(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,(R u90 Z2988 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3158,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z3663,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1865,Z5184,Z1865,Z1865⟩,⟨(R u112 Z2476 112),Z6270,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3318,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1015 u4 4),Z3860,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z1974 u118 118),Z5293,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2628,Z6570,Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u27 27),Z3385,(R (R (R Z538 u3 3) u9 9) u27 27),(R (R (R Z538 u3 3) u9 9) u27 27)⟩,⟨(R u32 Z1431 32),(R Z4211 u93 93),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2156,Z6046,Z2156,Z2156⟩,(R (R Z2757 u22 22) u50 50)⟩,⟨⟨Z678,Z3510,Z678,Z678⟩,⟨(R (R Z1736 u2 2) u50 50),Z5064,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2352 48),Z6158,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z2999⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3211,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z883,Z3759,Z883,Z883⟩,⟨Z1897,Z5203,Z1897,Z1897⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6294,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),Z3322,(R (R Z272 u2 2) u22 22),(R (R Z272 u2 2) u22 22)⟩,⟨(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118),Z3866,(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118)⟩,⟨(R u55 Z1993 55),Z5305,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2670,(R Z6682 u118 118),Z2670,Z2670⟩⟩,⟨⟨(R Z591 u4 4),Z3399,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1523 32),Z4763,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2209,Z6066,Z2209,Z2209⟩,(R u55 (R (R Z2810 u23 23) u51 51) 55)⟩,⟨⟨Z735,Z3613,Z735,Z735⟩,⟨(R Z1762 u97 97),Z5070,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2377 112),(R Z6182 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3042⟩⟩,⟨⟨⟨(R u68 Z188 68),(R u48 (R u32 Z3280 32) 48),(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R u86 Z922 86),Z3769,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1924,(R Z5261 u93 93),Z1924,Z1924⟩,⟨(R u113 Z2552 113),Z6318,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3328,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u32 Z1221 32),Z3878,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2027 u119 119),(R Z5733 u93 93),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2674⟩,⟨⟨Z628,Z3434,Z628,Z628⟩,⟨(R u32 Z1628 32),Z4904,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2255 48),Z6106,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R (R Z2892 u88 88) u118 118)⟩,⟨⟨Z739,Z3618,Z739,Z739⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z5141 u93 93),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2407 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3075⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9867 ok9867)
