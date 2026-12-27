import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s13504 : Store4 := (node (node (node (node (node (lf 90117) (lf 113263121064130) (lf 3342715) (lf 111055640870948)) (node (lf 117110136316053) (lf 5973401625) (lf 1144008874291871788) (lf 1098993765584617522)) (node (lf 59926403964965) (lf 68727597867093) (lf 1098953083654062088) (lf 59926403964965)) (node (lf 1515577) (lf 3211543) (lf 8707745986390446866446) (lf 1515577))) (node (node (lf 40134925950983) (lf 44535388872717) (lf 734172511369134104) (lf 1099008059235991588)) (node (lf 101165338640532) (lf 1794253) (lf 837769597188259894) (lf 9076861049233799479378)) (node (lf 104465417232526) (lf 139654554370230) (lf 76969169682444) (lf 104465417232526)) (node (lf 67624193450035) (lf 3260715) (lf 81370840088596) (lf 67624193450035))) (node (node (lf 24740957888517) (lf 7583965261) (lf 900809546141335580) (lf 1098993765584617510)) (node (lf 1302559) (lf 1925283) (lf 927853684363739212) (lf 1302559)) (node (lf 11879653521) (lf 14020102025499227619436) (lf 76972793610252) (lf 11879653521)) (node (lf 12685058205) (lf 3293509) (lf 1098959680723894292) (lf 12685058205))) (node (node (lf 82209907429036952849072140) (lf 12544308436063486509076) (lf 918826693899681832) (lf 1098989367538040874)) (node (lf 26940786663461) (lf 62129722466349) (lf 1135039058432458864) (lf 26940786663461)) (node (lf 33538661720085) (lf 1056881) (lf 1062926485121990668) (lf 33538661720085)) (node (lf 1548473) (lf 3514795) (lf 1062931982679621654) (lf 1548473)))) (node (node (node (lf 4630585349) (lf 13490503876) (lf 3441021) (lf 909834881834975268)) (node (lf 1237015) (lf 8120901657) (lf 1135002774548742190) (lf 1126034055449444402)) (node (lf 59926403915789) (lf 1675407238955171892) (lf 639588120282644492) (lf 59926403915789)) (node (lf 8120639513) (lf 3375389) (lf 81366679322644) (lf 8120639513))) (node (node (lf 110512261177481) (lf 13758980293) (lf 878304192119652376) (lf 7382319142)) (node (lf 12483543196) (lf 2072789) (lf 981884785264377910) (lf 12483543196)) (node (lf 7583703087) (lf 16712122552) (lf 945832893064970252) (lf 7583703087)) (node (lf 16845889723) (lf 3195187) (lf 882786895388819476) (lf 16845889723))) (node (node (lf 94568470151309) (lf 50033618231379) (lf 963859940924637212) (lf 111055640870954)) (node (lf 270367) (lf 860199) (lf 1080976071694614604) (lf 270367)) (node (lf 168229171789875) (lf 139105067245805) (lf 882782497342373900) (lf 168229171789875)) (node (lf 1564735) (lf 3457357) (lf 9002893894868871446548) (lf 1564735))) (node (node (lf 97316511015053) (lf 16443416773) (lf 1134999476013858856) (lf 1099008059235991594)) (node (lf 101166882300040) (lf 132507057627309) (lf 134148203511841) (lf 101166882300040)) (node (lf 134153036562613) (lf 3293443) (lf 666610813532012558) (lf 134153036562613)) (node (lf 1614019) (lf 3285391) (lf 7382286372) (lf 1614019)))) (node (node (node (lf 2483200005) (lf 1486237360156401674) (lf 3383707) (lf 1062958370958917668)) (node (lf 118209782161559) (lf 1558312547588464714) (lf 927840490224205876) (lf 8707809066472044118084)) (node (lf 129754989985965) (lf 138554908508340) (lf 666609714020384780) (lf 129754989985965)) (node (lf 16711622839) (lf 3522845) (lf 945837291111481364) (lf 16711622839))) (node (node (lf 2885787659) (lf 13758931085) (lf 1134996726496591896) (lf 134148203626534)) (node (lf 1279055281669775380) (lf 2072733) (lf 954865386523361338) (lf 1279055281669775380)) (node (lf 7583703057) (lf 69827377979451) (lf 882782497342275596) (lf 7583703057)) (node (lf 8389107765) (lf 3350935) (lf 1062930883167993876) (lf 8389107765))) (node (node (lf 1171471) (lf 119860996235458) (lf 1134996726765027356) (lf 7382384682)) (node (lf 29140078370853) (lf 7047028777) (lf 1135020366734786638) (lf 29140078370853)) (node (lf 64325255864371) (lf 16980549821) (lf 7453367388276404027404) (lf 64325255864371)) (node (lf 12819325103) (lf 3342675) (lf 1098959680724336660) (lf 12819325103))) (node (node (lf 96766755176584) (lf 1761367) (lf 900814494413422636) (lf 945863679390810162)) (node (lf 1342097980676988938) (lf 62129856700463) (lf 8707502788712033533960) (lf 1342097980676988938)) (node (lf 34638307680295) (lf 3449251) (lf 78072707842062) (lf 34638307680295)) (node (lf 1613893) (lf 3309941) (lf 108856349114404) (lf 1613893)))) (node (node (node (lf 2617368583) (lf 59928551710789) (lf 837759150552727568) (lf 1062964968028782628)) (node (lf 84628054252200188107194376) (lf 16846119115) (lf 1080962877555081268) (lf 8707809069770579001418)) (node (lf 34637770743847) (lf 140204444672215) (lf 9002677717688710758412) (lf 34637770743847)) (node (lf 12416524441) (lf 3260709) (lf 81367216209940) (lf 12416524441))) (node (node (lf 1155085) (lf 13893189774) (lf 783715955829489692) (lf 108858631045158)) (node (lf 1286293) (lf 6376054863) (lf 1144016570873266234) (lf 1286293)) (node (lf 16174686383) (lf 1144052860663447770) (lf 76969169731596) (lf 16174686383)) (node (lf 12685107381) (lf 3522881) (lf 909808493555761172) (lf 12685107381))) (node (node (lf 113810124972175) (lf 46734814781461) (lf 1134996726899245086) (lf 945863679390810154)) (node (lf 30239724216359) (lf 16846266603) (lf 1135023665269669972) (lf 30239724216359)) (node (lf 64324987412517) (lf 17114808510) (lf 7748542315054057996300) (lf 64324987412517)) (node (lf 96718788214909369626001440) (lf 3391835) (lf 82466190950422) (lf 96718788214909369626001440))) (node (node (lf 46732801155093) (lf 118211594469526) (lf 981879287706239020) (lf 1126007667169984562)) (node (lf 26941055131685) (lf 111225898279994892218925104) (lf 74773770321928) (lf 26941055131685)) (node (lf 65424633258007) (lf 3293455) (lf 1062927584633110542) (lf 65424633258007)) (node (lf 1459212463857246212) (lf 3449251) (lf 134148203560996) (lf 1459212463857246212))))) (node (node (node (node (lf 141837671120900) (lf 117661167575234) (lf 3375485) (lf 115454224252964)) (node (lf 98966516727957) (lf 5973385289) (lf 810743601377476654) (lf 1126015363751493682)) (node (lf 59926403964941) (lf 68727597867061) (lf 8707773004689676255240) (lf 59926403964941)) (node (lf 3825639465) (lf 3408153) (lf 882783599672721422) (lf 3825639465))) (node (node (lf 40134926016521) (lf 59928551661581) (lf 774708756306296856) (lf 1126029657402867748)) (node (lf 101165338640520) (lf 2072795) (lf 918834390481076278) (lf 9224471044914414518380)) (node (lf 12752126127) (lf 113643749955258445950812216) (lf 882782497342259212) (lf 12752126127)) (node (lf 67624193450027) (lf 3309867) (lf 1062930883167961108) (lf 67624193450027))) (node (node (lf 42333143932933) (lf 7583965257) (lf 918823944650850332) (lf 7382827046)) (node (lf 10551960982613844549646) (lf 15705063586) (lf 954875282128011340) (lf 10551960982613844549646)) (node (lf 16174686377) (lf 14020102025499227619388) (lf 1062926485121482764) (lf 16174686377)) (node (lf 16980091061) (lf 3244363) (lf 1125981278890770452) (lf 16980091061))) (node (node (lf 82209907429036952849072136) (lf 14295916741) (lf 927833893154439208) (lf 1062964968028782634)) (node (lf 31338833174565) (lf 68726792233005) (lf 1135043456478969976) (lf 31338833174565)) (node (lf 64325524299813) (lf 3162371) (lf 76973196771340) (lf 64325524299813)) (node (lf 1548465) (lf 3539297) (lf 3355754532) (lf 1548465)))) (node (node (node (lf 1409392645) (lf 13490487432) (lf 3473789) (lf 945863679390810148)) (node (lf 10256632915856673923078) (lf 1794139) (lf 819754099167117364) (lf 8707773037675025088580)) (node (lf 90673421238059478307651596) (lf 136905641074869) (lf 666609713080860684) (lf 90673421238059478307651596)) (node (lf 12416639157) (lf 3391773) (lf 81367216193556) (lf 12416639157))) (node (node (lf 110512261243017) (lf 15906480331) (lf 918823944382414872) (lf 107756703334438)) (node (lf 14631026844) (lf 1745053) (lf 1135007172595253302) (lf 14631026844)) (node (lf 3288703017) (lf 16712106168) (lf 1062926485121433612) (lf 3288703017)) (node (lf 137451705696443) (lf 3277107) (lf 909808493555695636) (lf 137451705696443))) (node (node (lf 112160656195725) (lf 185823237144659) (lf 981874339434151964) (lf 115454224252970)) (node (lf 270365) (lf 909383) (lf 1117004868713644108) (lf 270365)) (node (lf 168229171806259) (lf 16980599029) (lf 909804095509250060) (lf 168229171806259)) (node (lf 4228341807) (lf 3162451) (lf 8707773011286746021908) (lf 4228341807))) (node (node (lf 97316510998665) (lf 14295802005) (lf 783720904101576748) (lf 1126029657402867754)) (node (lf 12349472937) (lf 1135039063399416012) (lf 134149076582436) (lf 12349472937)) (node (lf 134152768102548) (lf 3318163) (lf 9002677718788222386190) (lf 134152768102548)) (node (lf 1630403) (lf 3457393) (lf 134148203528228) (lf 1630403)))) (node (node (node (lf 4630814725) (lf 1053962173263995074) (lf 734172510832263184) (lf 945866977925742628)) (node (lf 1253401) (lf 14698569931) (lf 954862087988478004) (lf 9003074065242245660740)) (node (lf 129754184654988) (lf 2023543) (lf 7231790286609372577804) (lf 129754184654988)) (node (lf 12416622761) (lf 3359007) (lf 1062930883167944724) (lf 12416622761))) (node (node (lf 5033271307) (lf 15906480269) (lf 734173611149213724) (lf 945863679390810150)) (node (lf 1279055281669775372) (lf 1135026967093543068) (lf 1080966176089964602) (lf 1279055281669775372)) (node (lf 11879702701) (lf 68727731871803) (lf 76972793577484) (lf 11879702701)) (node (lf 4094009373) (lf 3408193) (lf 1098959680723828756) (lf 4094009373))) (node (node (lf 25840603766799) (lf 1744981) (lf 1144003926019784732) (lf 134148203626538)) (node (lf 24741763391493) (lf 66528037642281) (lf 981901277938794580) (lf 24741763391493)) (node (lf 33538661834789) (lf 1139548161054703804) (lf 882782499758440460) (lf 33538661834789)) (node (lf 12819325087) (lf 3424597) (lf 9003074038853966594068) (lf 12819325087))) (node (node (lf 1220629) (lf 103367511432038939215052822) (lf 918828892922937388) (lf 1062957271447273522)) (node (lf 1342104577746755594) (lf 1974385) (lf 74769609555976) (lf 1342104577746755594)) (node (lf 65425170161715) (lf 3482023) (lf 1098956382188896270) (lf 65425170161715)) (node (lf 46734412161093) (lf 3252619) (lf 111055640805412) (lf 46734412161093)))) (node (node (node (lf 2617434119) (lf 42336231399437) (lf 918823943845543952) (lf 1098993765584617508)) (node (lf 84122774184073) (lf 1794251) (lf 1116991674574110772) (lf 9003074068540780544074)) (node (lf 25841409253391) (lf 140204444672183) (lf 8707538819708075819020) (lf 25841409253391)) (node (lf 16711622825) (lf 3309861) (lf 882786895388786708) (lf 16711622825))) (node (node (lf 24740957888523) (lf 5436465229) (lf 810737553593761820) (lf 108859033698342)) (node (lf 1286285) (lf 6376054815) (lf 918844286085726280) (lf 1286285)) (node (lf 11879686313) (lf 1144052860663447738) (lf 882782497342308364) (lf 11879686313)) (node (lf 12685107373) (lf 3547567) (lf 945837291111596052) (lf 12685107373))) (node (node (lf 113811198713999) (lf 64327135158293) (lf 774711505823563816) (lf 1062957271447273514)) (node (lf 3691323431) (lf 1941613) (lf 1135024764781297750) (lf 3691323431)) (node (lf 64324987412501) (lf 17114775742) (lf 8707773006888699510796) (lf 64324987412501)) (node (lf 1564861) (lf 3318163) (lf 1062931982679572502) (lf 1564861))) (node (node (lf 29139004465157) (lf 135254360342678) (lf 1080958479508570156) (lf 1062960569982206002)) (node (lf 26941055131661) (lf 1974448) (lf 1062924286098194440) (lf 26941055131661)) (node (lf 65425170161703) (lf 3408145) (lf 882783596854001678) (lf 65425170161703)) (node (lf 116561655931074) (lf 3506553) (lf 137447141097508) (lf 116561655931074))))) (node (node (node (node (lf 1589410) (lf 117661570228418) (lf 3391869) (lf 129749620244516)) (node (lf 116558702772373) (lf 8120901717) (lf 918829992434565166) (lf 1099008059235991602)) (node (lf 26941055082509) (lf 68727329169461) (lf 1062924286098735112) (lf 26941055082509)) (node (lf 3825639449) (lf 3424537) (lf 1062927584767868942) (lf 3825639449))) (node (node (lf 92919001391241) (lf 12249124497688531386380) (lf 810737553325326360) (lf 1126034055449444388)) (node (lf 101165338624136) (lf 1794205) (lf 954863187500105782) (lf 101165338624136)) (node (lf 1450033) (lf 113643749955257345633878072) (lf 891789696731217932) (lf 1450033)) (node (lf 67623924949035) (lf 3457325) (lf 1098959680723795988) (lf 67623924949035))) (node (node (lf 42334217805837) (lf 5436416017) (lf 927831143905607708) (lf 1099008059235991590)) (node (lf 10671546511) (lf 909417) (lf 963882481382768716) (lf 10671546511)) (node (lf 16174686353) (lf 14020102025499227553852) (lf 1098955282677317644) (lf 16174686353)) (node (lf 12684992669) (lf 3293515) (lf 7453367392674450538516) (lf 12684992669))) (node (node (lf 82209907429036952849055752) (lf 16443416787) (lf 954855490918711336) (lf 1098993765584617514)) (node (lf 22542605918217) (lf 1639371844329504812) (lf 1144052854756982908) (lf 22542605918217)) (node (lf 64324987297813) (lf 3227907) (lf 9003074034455920082956) (lf 64324987297813)) (node (lf 1515697) (lf 3178861) (lf 6979633188) (lf 1515697)))) (node (node (node (lf 2483134469) (lf 50033081294923) (lf 3506557) (lf 1062957271447273508)) (node (lf 100615985504407) (lf 52232909905995) (lf 900818892459933748) (lf 9002920942854914785348)) (node (lf 130304812884109) (lf 138555110105300) (lf 666609713215078412) (lf 130304812884109)) (node (lf 12416639145) (lf 3473693) (lf 882786895388770324) (lf 12416639145))) (node (node (lf 109962438246537) (lf 13758980237) (lf 954852741401444376) (lf 111055640870950)) (node (lf 14631256220) (lf 2072781) (lf 900822190994817082) (lf 14631256220)) (node (lf 7583703085) (lf 2056315) (lf 1098955282677268492) (lf 7583703085)) (node (lf 1548349) (lf 3309875) (lf 945837291111530516) (lf 1548349))) (node (node (lf 112161729937549) (lf 185823505580115) (lf 1080953531236483100) (lf 6979731498)) (node (lf 270361) (lf 909351) (lf 1135019267223158860) (lf 270361)) (node (lf 1482805) (lf 16980599021) (lf 1062926485121548300) (lf 1482805)) (node (lf 8523341855) (lf 3227987) (lf 9002920916466635718676) (lf 8523341855))) (node (node (lf 96766755192972) (lf 16443416725) (lf 810742501865848876) (lf 1126034055449444394)) (node (lf 11812544648) (lf 1135039063399415980) (lf 134148203626529) (lf 11812544648)) (node (lf 134153036538004) (lf 3326211) (lf 78068144439310) (lf 134153036538004)) (node (lf 1663171) (lf 3482023) (lf 3355787300) (lf 1663171)))) (node (node (node (lf 1006706695) (lf 1679437) (lf 774708755769425936) (lf 1062960569982205988)) (node (lf 84628054252200188107210772) (lf 16846119123) (lf 963869287243235380) (lf 9224434994127162933316)) (node (lf 129754989961356) (lf 66528440148023) (lf 7453151215494289850380) (lf 129754989961356)) (node (lf 12416622745) (lf 3178789) (lf 1098959680723779604) (lf 12416622745))) (node (node (lf 2885804043) (lf 1695823) (lf 756694358065217564) (lf 1062957271447273510)) (node (lf 10478020867438799912972) (lf 6376087639) (lf 1116994973108994106) (lf 10478020867438799912972)) (node (lf 11879702697) (lf 1702429936633724986) (lf 1062926485121449996) (lf 11879702697)) (node (lf 8389107757) (lf 3473729) (lf 1125981278890704916) (lf 8389107757))) (node (node (lf 43433863553039) (lf 48933972369477) (lf 810737553727979550) (lf 137447141163050)) (node (lf 1315079681179164676) (lf 62129453998121) (lf 1080980469741125716) (lf 1315079681179164676)) (node (lf 33538661834773) (lf 2089087) (lf 8707745985290935238668) (lf 33538661834773)) (node (lf 17114325179) (lf 3359063) (lf 1098959680724385812) (lf 17114325179))) (node (node (lf 29139004497941) (lf 135804116164759) (lf 927836092177694764) (lf 107759522054194)) (node (lf 1342104577880973322) (lf 111225898279995991998988336) (lf 1062924286098178056) (lf 1342104577880973322)) (node (lf 30239992635415) (lf 3514795) (lf 1062927584633077774) (lf 30239992635415)) (node (lf 1459212463857270853) (lf 3408249) (lf 115454224187428) (lf 1459212463857270853)))) (node (node (node (lf 4765048839) (lf 59928551710733) (lf 954852740864573456) (lf 1126015363751493668)) (node (lf 101715094462613) (lf 2056411) (lf 1135006073083625524) (lf 9224434997425697816650)) (node (lf 61026049810471) (lf 136905775308983) (lf 76968364376076) (lf 61026049810471)) (node (lf 16711622809) (lf 3162411) (lf 909808493555662868) (lf 16711622809))) (node (node (lf 24740957921293) (lf 5436465225) (lf 819744752848519196) (lf 1062960569982205990)) (node (lf 10537312397) (lf 8523603999) (lf 918844288233209928) (lf 10537312397)) (node (lf 11879686289) (lf 1135045110511911098) (lf 909804095509184524) (lf 11879686289)) (node (lf 16980091067) (lf 3178821) (lf 1062930883168059412) (lf 16980091067))) (node (node (lf 113261375783055) (lf 64327135043605) (lf 810740302842593320) (lf 1098986069003108394)) (node (lf 2751782919) (lf 68727060930637) (lf 1117012565295038554) (lf 2751782919)) (node (lf 31339638464533) (lf 1056893) (lf 9002920912068589207564) (lf 31339638464533)) (node (lf 1564857) (lf 3408225) (lf 1098960780235407382) (lf 1564857))) (node (node (lf 46732801187861) (lf 5973401685) (lf 1116987276527599660) (lf 111058056986674)) (node (lf 59926672416811) (lf 16175169712) (lf 1098953083654029320) (lf 59926672416811)) (node (lf 104465954168982) (lf 3457297) (lf 78072707956750) (lf 104465954168982)) (node (lf 116561924366530) (lf 3187075) (lf 107756703334436) (lf 116561924366530))))) (node (node (node (node (lf 872488965) (lf 1646665) (lf 3416479) (lf 134148203626532)) (node (lf 116560313417877) (lf 8120901705) (lf 954858789453594670) (lf 1126029657402867762)) (node (lf 59926672416805) (lf 1675405039931916340) (lf 8707502790911056789516) (lf 59926672416805)) (node (lf 8120639541) (lf 3490073) (lf 81366410887188) (lf 8120639541))) (node (node (lf 110511187435657) (lf 12249124497688531337228) (lf 837759151089598488) (lf 6979665958)) (node (lf 14698373279) (lf 1745101) (lf 963870386754863158) (lf 14698373279)) (node (lf 3288719405) (lf 136905708437688) (lf 909804095509135372) (lf 3288719405)) (node (lf 16845873339) (lf 3162419) (lf 81367216242708) (lf 16845873339))) (node (node (lf 112711552868493) (lf 7583965201) (lf 954852741669879836) (lf 107756703334442)) (node (lf 12819095703) (lf 860231) (lf 981896879892283468) (lf 12819095703)) (node (lf 168228903354419) (lf 14020102025498824900668) (lf 1125976880844193804) (lf 168228903354419)) (node (lf 16980091053) (lf 3440973) (lf 8707745989688981749780) (lf 16980091053))) (node (node (lf 79724190736521) (lf 14295916693) (lf 981877088682983464) (lf 7382827050)) (node (lf 57727112241189) (lf 1639378441399271468) (lf 1062926486531309580) (lf 57727112241189)) (node (lf 103366442524820) (lf 3260675) (lf 9224434963340837355532) (lf 103366442524820)) (node (lf 104466222612656) (lf 3244397) (lf 129749620146212) (lf 104466222612656)))) (node (node (node (lf 4630618117) (lf 1486230763086635018) (lf 3539325) (lf 1098986069003108388)) (node (lf 118208171548823) (lf 67626072694859) (lf 918833290969448500) (lf 9224281871739832057924)) (node (lf 103365905588364) (lf 138555110105268) (lf 666609713483513868) (lf 103365905588364)) (node (lf 12416639129) (lf 3490077) (lf 909808493555646484) (lf 12416639129))) (node (node (lf 1006739467) (lf 15906480325) (lf 981874339165716504) (lf 129749620244518)) (node (lf 1286173) (lf 1679517) (lf 918836589504331834) (lf 1286173)) (node (lf 7583703081) (lf 69827377979483) (lf 1125976880844144652) (lf 7583703081)) (node (lf 4094074909) (lf 3326259) (lf 81370840121364) (lf 4094074909))) (node (node (lf 112161730035853) (lf 117661972979906) (lf 1116982328255512604) (lf 129749620244522)) (node (lf 270353) (lf 581671) (lf 1144026466477916236) (lf 270353)) (node (lf 31339638579221) (lf 16980549869) (lf 1098955282677383180) (lf 31339638579221)) (node (lf 12819325111) (lf 3293523) (lf 8707809040083765051412) (lf 12819325111))) (node (node (lf 96766755192968) (lf 134704470204565) (lf 837764099630121004) (lf 909834881834975282)) (node (lf 12349415560) (lf 1135037413930401964) (lf 630578721601978376) (lf 12349415560)) (node (lf 31339772796967) (lf 3416479) (lf 1062927584633061390) (lf 31339772796967)) (node (lf 1728707) (lf 3277173) (lf 107756703268900) (lf 1728707)))) (node (node (node (lf 1543577607) (lf 44535388921925) (lf 810737552788455440) (lf 1098989367538040868)) (node (lf 84628054252200188107210760) (lf 1794259) (lf 981883685752750132) (lf 108859033976902)) (node (lf 26941189349415) (lf 69826975031351) (lf 8707529812508821061644) (lf 26941189349415)) (node (lf 16711622837) (lf 3227941) (lf 1125981278890655764) (lf 16711622837))) (node (node (lf 5033517067) (lf 13893189830) (lf 774708756574732316) (lf 1098986069003108390)) (node (lf 10537312397) (lf 6376087631) (lf 1135009371618508858) (lf 10537312397)) (node (lf 11879702673) (lf 140204713140411) (lf 76973196230668) (lf 11879702673)) (node (lf 8389107741) (lf 3506497) (lf 882786895388885012) (lf 8389107741))) (node (node (lf 81605370723245044522893318) (lf 64327135158341) (lf 918823944785068062) (lf 909834881834975274)) (node (lf 1315079681447600132) (lf 66527500509225) (lf 1117009266760155220) (lf 1315079681447600132)) (node (lf 29140480991253) (lf 140204511772862) (lf 9002893890470824935436) (lf 29140480991253)) (node (lf 17114325151) (lf 3359067) (lf 9224470996535902896148) (lf 17114325151))) (node (node (lf 46731190542357) (lf 135804116066455) (lf 954857689941966892) (lf 1098986069003108402)) (node (lf 1417261) (lf 111225898279995991730552880) (lf 74770146443272) (lf 1417261)) (node (lf 65424633258023) (lf 3547567) (lf 1125977980355788814) (lf 65424633258023)) (node (lf 1459212463588810756) (lf 3424633) (lf 129749620178980) (lf 1459212463588810756)))) (node (node (node (lf 1122313) (lf 59928820162629) (lf 1134996725959720976) (lf 7382827044)) (node (lf 101715094446217) (lf 1794261) (lf 1144013272338382900) (lf 9003074072938827055186)) (node (lf 61026049777679) (lf 136356019486902) (lf 76968632811532) (lf 61026049777679)) (node (lf 1531963) (lf 3244331) (lf 945837291111497748) (lf 1531963))) (node (node (lf 42333143965709) (lf 5436448841) (lf 837759151358033948) (lf 1098989367538040870)) (node (lf 12684861589) (lf 12987084340326780502048) (lf 1135017068199903304) (lf 12684861589)) (node (lf 16174686381) (lf 68727732084845) (lf 945832893065019404) (lf 16174686381)) (node (lf 12685058221) (lf 3227973) (lf 81371242840084) (lf 12685058221))) (node (node (lf 82208726765350394861289480) (lf 12544308436063486623764) (lf 837761900606865448) (lf 1062960569982205994)) (node (lf 1384489) (lf 68727060930605) (lf 1135026963804553306) (lf 1384489)) (node (lf 64325255864357) (lf 1056889) (lf 8707809035685718540300) (lf 64325255864357)) (node (lf 1564849) (lf 3440993) (lf 82466727837718) (lf 1564849))) (node (node (lf 10182981059645284720644) (lf 5973401673) (lf 1135001675037114412) (lf 1098989367538040882)) (node (lf 24741897609229) (lf 2007157) (lf 74770146476040) (lf 24741897609229)) (node (lf 135252682408119) (lf 3293461) (lf 1098956382189010958) (lf 135252682408119)) (node (lf 118211393167559) (lf 3219847) (lf 108856349179940) (lf 118211393167559))))))
set_option maxRecDepth 524288 in
private def p13504 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17a2202c10901ad047e08d811f0ca10f6e1ae83da801f0b1c367400b801e002a12ac21704a90fce00d83f2875f0a3c356840686b710141a34335875e0cd21a4c6c506210b661a4835b05b1052e00d814a86ef0a6c0f642c9827a15a215fc2c90c4d00d601a82be84ab09541bb42c5858a14ca353c26d06210d6e19c81d506b50afe00c82be8cfb1ac435943f382ea0fca0a5c175029517a612e85ac8bcb179416285e88c9b0f841dd42e58592193215fc369057d07e617281f88b7f0b342df46678c5a0b3433e45d5859a1752313c667059a189a2b1c2cd0ac5187e36886a70c3d18a631382c50c511b4616282c90bd11b3e16282c90c751a9e16685e487430e84353425f87a6097a005c00d00161632366c1650d090ede1db83448a9309642a4469f84b2095c2e9457f82b2055c2d943b788060edc148454984ae16ca017c02f06d110060ab85b0857f0e8c15f43cd879a15221cfc257073d0ebe1d784008ad7097434f42e585ca0efa026c13f028a01322b4c1bf02210e5e0ca808486db02f404242e781ae0b9c1b6839687970f2c2b581570afd0de606a837907310f2e0ac81650ad10e7e0ac801304960c241e58395073e035c17185488d8b0a7c15381ec8d6b0e541d386a6828f05640a346af82021abc362427f81ee013a02bc03500ad08f611e827e812b0d7c04a43db836e0f6a1bac1b50d6903be1ae837481db03bc0f280ec8d970a240c44553831e154a0ebc1d706ad1b260ce832a84ef07940f18166840709dc101430982b20c2412546c787c202ca1f7c3ef06490f9e15083e68d2f1a5c2ca82590c1d1a5e12b825b0b190fd616682cf05921a5a15fc03507e90ae60ba808a84ff09fc15c82be8d8b040400080f28d5f1abc06b40f5837e059a02bc05701e90b6616c834906790f8e0898472800300041f1814881870af40e680c2839706dc1a1411583960762089c11303c604520c4c1890645016e09b805b00d91b0e09c82ec8d83083c2a546bf827606ec0f346ad8d5a093235ec215009509d618e819083df09d40f746bb83360caa35ac04505c61aa605983e10689154e04680a08a63061c181832282db0a84153821280df013c025813d00dd05ae0b681e102d50186059806106e60e320a3c175028d0f16008853086f31a940a34211806e0f1410840b7816e021a172c36d05c9015e1bc80568a93004c0fc453182ca0352208c39f07390f36356824a8717004c1c543c380560664052436582ee051a107c21d04321522102c2570b4907d610e82190a61005e0fa83bf0786083c11a8017040909c609f82fc83eb07d41038203002f09c41e640098012005c1b24407843207e20a5c14b06cf1a941b3419183220c9a1ffc20901e50ff60fe82a10425000e00181f887d3099c10943cd84960f341e583c3073e083c1f481f486f30de41d143f9841e0bc41724003873e000a1fac11b01e10fce1b483ad028d06a60d381a903cd0fbe1fa840506850fb611881fc87d3081c11a820087cf0d2c19e43e38d52035a1efc0cb07f90f761ae86b4812b033404a43db81961aea1bac0cb06e90ece06583b287b30d8435f43bb86ba1af21d8c0cb0aa50c961af8324816b032c05a405f819e017a191c35f0645019606780648133033404c4097819a025a1a1c35d06850d1e1ae834686830d741a0434586ba0d1217ac36105e90e461dd839084870ec412143af87620eba1bfc3db06fd0f261f683c8874b0fb41d243d387f20f4a1ebc40707b10ede20883d686fb0fa41f7436d87e60f9a15fc3e3057d0d8e1ef82be84a30f7415f41d9876e0762001c3630005090e1b68002818703240614063819e018a097c243025d093e0d8837c80c3033c03041e983d20ffa0f7c1ef049d080e0f58202840307ac100421383de09420f6c1ed04250ee60a583a101e50dde0ec82bf06ee0ee21e7c1d907760ee21d5c14b01ea0e861d083aa86cf0d9c001437987b60de217cc037079d04be1b0812f05aa0be235fc12905e91af60db83448123024411fc18f0141089e0f9823f044d0df61ae8305068d02560c48289057e0df404a42f782320bda030c131048e018235dc55307c20d1a1bac1b706e90f86206838f87c20e3a1b7c0cb06dd1ad60db83430d6a0c8a058c0cb00e602c2059c0cb01651ae606580b087f7061c065828900ea02521c1c0cd07050e161fc8384870f0fec1f083868d6f02440514553836e02d21bec38507f20f7a1b9c37306f90dd61a3840d06ea0e3c058439388220e4a0fec1e903f90e0e04c838301690e2e0fc855301a90e0e1c5840707050fae1b983ea86df02641c1836f071602c235ac3f5080b101c202455387360f061ed83c085a30b440fb43fd856a0ff405a43ff853e0a840fe43f78592154a0fdc1e903f50dde1bb83e286e30dc41fb43fd857e0e2c20383dc87030ffc1c043f1827606fc08743d5837e05a21d0c3e907410f3e10783c5878a03ca1d9c1b706ba076405a83b3076b101c1c542f786c20bdc0ec83eb07da0ed21b5c41107a908160f5820486130f3c184836b07e10f961fe83e486cb0d9400146b3806a046c07a46b187460da6001836b06d10f0e1f983c28d5f0e541ce46ad873e0f2a355c3db079d1aa61d3839587fa0e52353c15902911a961f483aa842300dc10843c587460ef61ed83c4873f0ff41de420987e60e7a0ffc1ff0411) (ReplayFast.packedGroup 6 0x1134228835d0076111c0df830d032e059c0428081051601cc17f81130ad20fb402381df026604ec2098095087210d4067824700b6112406384410872104c160832903fe0c7418c844500ba10f419c805501b215da063c43508261134103802305aa00b427c812d01b210f2057c13f05d215a2040c081015e0abc150844a815f06fc01d830d032e059c03982ff00c607f403f80bd018e012c042844708860b6c06b80db088102060df803b061a065c0b3807305fe018c05780850102137c26c82a103d2133403f80c700960b6c06b84bf01b70a0c0f9822704c20f4c1e340d7804e082a03fc2c100fe044a040c0af00c606fc1ed83b105b60e3c0898569081a031c0ef81cb054207d2031c1bf058200e41f8811307b2043c16d81df024a079413b8133027e05a403982ff069e0bac15782a1045e08ac021806301de137a031c1bf00720fc41ec811305b6043c0ef8125026604fc0f2816905fe0d3c16082eb055e0a84117822b0086032c01d8277010a05b4186807301de136420f84e1048e0d8405580ad03560ce402d85e909b5016e15a824904fa097c1b140438896114421a84130872113404a82470682102c1b983eb05ea04bc1788441088a082c11c801f00a2018a01dc2c1054e0aa402d803b0072010c08981bf00ff0bac09f810e8077036c14f807f00b60aac15482a705821b1401d808105de0bac17f826d061603d40df813f03ba06040c981950316043c02580d7089611442108435089e10f404a8289068210241b883850d960c94189831505ae1124220827b0416022400f809681af0bfc0658221042e133426f84e306be0a2406b421785fe085a110c431042f06dc363834681b70aac15382db01b603360638112810305ac0408073053e0aac15482a705821b1401d82ef05d606fc1ea813f03ba065c087804b019a087c10b842f08620ec41c7840d07760cb419981ab084d087e26e84e307620e3c20683bb065a0ccc0d584b4842f032c1af8289042e133426f80d783120cb405580d7028e134210bc3b1071e10341dd81f5865a06260d580ac819b112c22884430842113c1ae80cd0512025405580d7088a051e02c823881af0adc11d8290812b0cb419981ab087d00ee15582a7018e044c04a803b086d031e02582c9009d025614f805b05560aa416086c5022600ec23f81b7018d01fe1f483a502d5016e134826b02d5010e01d82ab086e0a9c239803f082a036c14f847905820aa4177804f0086086c10686350cb611d402d846b0236160402c80aa80870b0436282a9054e0bbc06d803b08e605ec155843700860a7c23c8253029a18f433d868b0442035c1cd839906fe0f0435586a506fa07dc03f816b0d3601cc1338081028e1a642118307012a0ad4125407f85820aa415382ef0d8a036c33d863d055600ec21b847f036e094c0a682ff04da0c2c1a385cb08fa102403f828706ca0dc40c440db80760aa423f82a708e60b0417782dd08f6036c13b82fc82e7067c05640db855600ec21b82a908fe06dc1ae829f08f20a9c239804f05821b140a6807304da09ac13380810846036c0fa81730a4d07d60fa821907ed05ce2ae85510ab2152c1cf821f05020f7a06dc2c104460874021866f0c121a3432b86af067e067c19e868e80770aac153804f053e0aa416086c504a6053406d816b00e609ac133808102e604a410b81030076011408486290bea17cc2f78309859e005c2f84217842e14a429185270a3e147410c8037051b005c1678524842f06cc08086290a7a14fc29d85390a8a08641c5839f0856038c0728281070505ce0b5807305820bbc027814d02e6112c221842105c2156c29a85550abe14ac2a68543006e085c009828d051e0fcc04a8567015a113c0d3819702d10b860bd80ff05a7197c10d865a82f7183410d861482e705ac03982c105de013c0a681b302e6031c02284c7085605ec30c861504a30a3c32686b882f701140d980ff0c52196c331838b01c603941e6828106dd031e0a6855b0a6a1554295854d0a8602cc01b801307e60e3c28d840d0156031c05683bb03720cb40d541738366032c26684df086201142ad84e70aaa157c29585650a9a02cc10b828d06120ed4140825081b70aac14f80db037202b2095c0ff0cd5036e170830b04da0bfc16082a9054e0bbc15581670302064c0ca818b01b611442278435084210f41ae81b5068e04ac0668409081e0f3c1b886cb02f605cc31740db84da059c0c5819305c209dc18582ff05820aa415382ef0556013c14f81b301b60d1c206838f0166011426384cb07de1184169842881b7133423484ab008a036c29a42e184da09dc16082a9054e0bbc25d84cd05c20bf427044bb854e0aa4136827705820bbc17182df08530bf426443ef82ce07740c0819508560a241f7832d066606ac257412988a20b8c2214115825204521ebc69b02b2185202bc34f0621006600c811b00ad0b0e25d84bd05850d5e00c867c800f001c01740d5802603521a9c35305460e9218fc31f06ad0a46106825107ae0a42213c42708520012319c1c5021d0f6609e810e805f006401743a584ca084a096c18f0d6d042e09683a507d6042c08e83d88b3f0814319863704b6166a102c641040a167a320c25d04b21902358c25908ed1ab60e981aa8ca302f415946278356074c05545e9811e0c6413d453384ae)) (q (ReplayFast.packedGroup 6 0x18a400685ed0bea05241d483ad0702006c0ba85d9018a026c2b6800709e5006e31480c10126006c2ec808f011a129c25482490949006e00d808a801b18a405580c1001a0424031864f02920ea41d68381005e15e406285e10163006c15c406385820ce417f82ed028a04e40a182d90636018c01e80ef083d0146066804105420144056405380820a8406680230162014a063c3e1039502c6011805b08fe033421b81b7008200ec038830d032e0bfc160832d07ce072c0dc840d02ce0e3c058405382e611bc028c1b90c4d0106066805b004600ec16081fd05660bbc028804108e611fc21b846f00a600fc20a80c705ba030c23d40c7853a031c10d80cf0536197a067c0cf053619ea067c1a505361a72057c673043619ea029c02300b6010423f80cd086e06dc028846f007611cc16082ef009e0acc0fe807105fe014c19680a98d8e072a029c1b7015e036c14d80b3071e10341a181a50d81010602882c10046016c17780cd009e00ec15981fd0082114426684b7008a014c14d80a78102040429d82190a79020629182190a4d014e14e80ae80830144160802300b60bbc066804f00e20bfc0a681b5014e110c25780cf01020d1c0578053081e01040d280ff0c09010602080cb036a0d7431485f70c9e04140d083cf01c605bc1bc4081819e014405380cd088600ec02d807105fe008c02782c105de02040da835d061a0b7c26480c9095e035c07a84af01ae036422180cb0c52147c29c8107016602a41c781d703b20c6c0b784a2819300b420d80c3828a0bf2053c05b019a00ec159829d00e20bfc171814d0076016c0668023009e0b0417782b305160144040835503fa029c061843f008a153419a8148818702bc14d82e0810306d4160833b01020b8c1a3840d071e029c06184530972011405740c3836a0cc421f80450165029e0298567008a10fa040c4af099e0cc402980d70212040c2fd4053815e04ac31140518582008c02d82ef019a013c01d82b303fa06e406781ab052e0a6c05381c903aa073c0e8808100a21144223844308a610f4219843902520d740da82bd0192049c17085550a9a14d42ad855f02de0952028c0810372033c0d581d103aa077c02d803b019a0acc0538071061a065c0b380730046013c17f81b30d720e241c9812d025e139422c848901860144029806d083d04be17180ee825b133c22b848501860144029806d083502060dc80cf0356077c02d803b019a01c4186819702ce01cc160802305de0bfc239847f086e020407740cf80b600ec066829d0565033602d803b00e20c340cb81c10172059a038c16b01720b0401d816b010a06540b481b900b601c414e833c80e300ec0b58085032a05a40dc807103d202b2038c03b02d602140ca8169037201c415080ac814707641c786b880e3028c01d816b010a06540b481b9035a01cc02d80230566013c03880cd025a033c0228109020613342fc833f0bf5033e05a80d7071e1034067412d896e0b8c25740cf819e133406d80f58202069429040db8a76086414d853c81b3068c0d08538819f0cfc06740d78a5e04042a340cf868615140d2854e819b01c4160802300b60bbc01d816b010a06540b481e308e611fc040c2dd05fa11ea038c2c10046016c177804f014600ec0b58085032a05a40dc81e3010211cc23b846f015e00fc20a8071004e11c40f980c78d2a196c0d2867281030b04011805b05de013c01d82b3014605ac042819502d206e40d681e303b6031c25784b1008a15942aa854d0a6a020412b83270abe07bc0be851b02ea1282063c073015e00f4022841b099a01b4038802706ba0b0416180cb0d720e44054829700b2031410084c104f208f426240af8ace15340d285428147028c01d805b00460b0421b844b088e0a840f4804f05de110c094829705360b842b2855504ae157a051c03b02d602140ca816903720a2c0564081896e12d418084b080b700ec0e182b100b605ac1cb816880b70a8c158805b0156074c0564063886a10f406c843880b70a8c1a581c305620622015c02b01d9015610c8512808711dc02284c2805b00f401f8472804700b401182ad05620d3c066402d837e00ec0b583d503ca06541b6810e804706fc01d830d032e059c040828b0046194403f4023837e008c2b48233021d008e02180af007606fc186819702ce0abc0428215010201cc17f806301ee05340ef8125027a04cc09d80c704660fb411680cf01ae016c01680a30652080c011823700a9008e1d8838d071e0dcc20681cb065a0ccc0d5845f096612b4123802300c9035e20f83b1071e10340e5832d066606ac20c405b8076018c0df830d032e059c0398081015e010c09e81330276031c11980cf03be032c157821505160bfc07b805b07620e3c20681f50395016e01d83ed05fe053426c84e106c2091c02d84db03fe015624484e109a2017402a82f10ae2160c00982e6819f0fb406582ff07b61364270841f09120d84123805b09b6033c0ff84d100ba01541788584819f11a420f84e1097e00b401182d50a09031e09d8133027a032c17f811305b608bc1ed84d909c2107c2348361048e016c26d80c703fe12fc016802305aa13ba063c489083e1384268805d00aa0bc42844043815e0abc040828b05fe06fc06382db046608bc11583f107b2043c0ef81250266010a063c2af015e) (ReplayFast.packedGroup 6 0xb04196833d06720d140ea8085081501ae22684430482001c21d803f08a206c400082c100320bfc188830f068e0a7c0cd840b00d60cf419c81d5010b1afc0f3804f086e04d407f8439021614d2035c29f00bd00fe003803f087501361a8805e8003001c00082a30552021c004843b086a00840688437038e017a015c13f0221002615482ad03fa001c04382a30426013424984970012078c0f2806b06960d3401583370156127c0388077084a02842a9808f09161254190831704921a82038c5c70d3e173a035c2a300bf189c056404d800e00fe15480870546008401581bd0c4d00ae15180ac80430d2c1a680198032055c36640198b7a05642e9400d8b8605642eb4009854602b400382a90926021c1518213055a06f4313834b069a0444027846d01fe145c2b2825b0abd000600382c10002002436282a7053e00ac0cf800d093a10ec22e848f092e06dc06580e101c60394010803f0c4e02ac0dd80c105de013c23680ff0ab602cc106838d003212441b9805f0a0e016420b403f800e12741ae82c1065a0ce41a281d5081e0f3c08c812309050086003843b03c60132006c02b00120a7c15382c10002003407080e301ce034401082ef08fe10dc239835d0362032c038806b03c6189c1968345081a103c1c783cf0166046401f846b026e1052038c47908fe0b042408339065e1a1c0ab815901dd01ae0d881d505fa048c23d846b0482047417b4021837601fc025813d02220b0417d82ea801b11a421a81b10042003403481bb0c4e0cb4354406985820bbc027854c801b00e407f800d08b500ae01780088043055c0ac801a80130004003808700120084015849302b216fa031c1c9076500ae0108009000e021c01585bd00a216dc12b85bb00b70a5c1094051845e07f2015c0210012001c04383110002056424e843b08ba0d740db830101c2038c072849b0056122c13a81910636125424f827d0196001c35c836f071e10940ec8553039a1152015c0e301c2032c0db835d02e2028a010c009000e0c440b2849d00b610ea004c001000e0024010845d086a01f42324021800e021c07080e30042005424e807d09b10056065800706ba06dc1a38403081e0dac1e781c9023200ac00a815702e2124c2458077084a02440c78553047e0b3c24a817f08aa022415d827d062609ca00ac31105821a1409180150d8500ae241807d090d008607180e1000e0c4421d8451088e03440d8815706ba093c21b84ed081e0f3c0e481190872005609981228013001c04380010036001c18880e70ba10006003802108ba11a421a800108ca01f418280228003001c010845d08d206c421a82c10d8a0a9c2308001068e10341c7800902ae18c431682690c56086c0594009800e008422e801b00030a7c1538165000200540044021800e00840158165093a10ec02882ff000e016e249830100ee126c364842480a3001c153829f00a202b414f82a7000e10ec029c1bb009b02ac02686ac80a30b0402782ef08da03fc29a404d800e123c24e81b7065a069c1ba83bb08da103403f838f008300e4059402b80420b0401582a7053e01040ab862f05de0bac09f82fa8083001c24e843b036e0d1c206838f016600e407f801508d900ee0dd80ac805701cc00383110c8a18c40ab8493005605b4117859e8057001c18881fd05660a5c2cf40238622021c2d24021804200040048113004601fc0dd802b005f0a7c056402b85fe001c04381fd056616642cd829702b20814249402385fe001c153816d045e021c2cf859902b2124a004c0070582002407f846d08fe0564182862f08ee0a9c1774009800e0b0429a850d05de0a9c0434001800e00e4004862f0b4602dc00082a704fd002601c8007058208cc02782eb01ee043409f80010b3202dc041826b0d8a0a7c315862d015602b401b81d3033e03cc0f38209013a027c2ef800909ed00060038159093a10ec0db80b5071e10341dd81a500020e840794021858200ac0118233009e03dc0868021009a0baa010c007058200842d2831104d2094c362829f0b3616740568013006e067c07983a307820b442d04021800e0b04041808704da09ac12986c5053e18dc31f80ab015a004c01b81d3033e03cc0f383a3013e0f041b484fd004207da015c0070b46191413680868047001c160802b0b4a008c188402b800e0b040438023854e0a7c1778015815a00360dd807e800f0b0401d802300b601c417f830d032e033402082a100a601441f38339037207540b381e700e6001c30f800d0202005417682330286006c01582c50a6d00ae0738562802b187c029800d0202001c0668041058201c402883e70372016c01d830d032e059c0428073033e0bfc0a680150a6a15340a483a7072a00bc00d80d50aaa00ac0fd402f81ce158200ac023019a0104160807100a20f9c0dc805b00760c340cb82a1067207540f3861f001a014c080816700e6067c17f814d045a0124034814100d6006c069802f0c5e18f42ba84fb029200dc00a8366805f039428184f1006e0d5a00dc46901de10d2006c2bf0c51001e01d80cd00b601c4186819700820b0402883e70372059c04282a1067207540f3819f00a605b4011814d001a040c07f85e501560304049807300c618140a483a9075a0e0400380b10bb5001e062809b0ade001c27a400d810a024c0558073061a))) (q (q (ReplayFast.packedGroup 6 0xabc152807f03fa07b4014820f0cde088c2a54029899a130c23983050202194a010c007002a0c4400082db0b4e17040808021067e0c14006847702260fb42db80250b7200ec10c82a109850096160822d053207b2010c0070622170416d84d908fe044c1f685b704ae16ec0b68213099a0a4c10c85b8802b000416082530d8a0a9c14f8015004a169c2dc80210b6e098c01485bb067e0a3c26f4021806e040410c8021099a131c1df833307fd0096196829f05560a9c16086c5000209b41358267004a0cfc26684df00ae1924080847f007e02b202bc219051e19c2012c6770cfe1a0410c828f098d005616086c5002a009433f826d0b710096014829f04a60004160803b04da194c33b80250d1100ee16085a70b8616dc012c101004900a6134826b0b8100560b1815f002a01e2010c013080d0056000802105560a9c16086c504a609ac00a4025867a00dc009819f01e610442034015802a199a00fc04b003704f40884015802a18ac1668674802b00dc08080130432101c0fc8443077e0d8406586b904120e3c079811501e1000600382c1000218a400480150d8a0a9c15482ab053e007c039826d04d6099c041801b02b2193c32486470c960bac177813f004a0a3c32a80ad015606a40358199013e012c03784ff00b20394231820d08c1009616082ef05d604fc0af81590c52112c26f84c70606086c26e85390d760674086846703ce0384031401b80e6198432e8665003619b414784c7043600a200dc2c10cd20bbc175813f00e618a419e8339037601ac0ea809303ce027c28080e50035007e00a829f05560aa415382c10d8a00040048629000e007c17582ef027e00940ab81590afe16ac18782650b5a00ec03f803900520a3c2da80ad0352066c00d80e70b5d00a622583db09bd0096000802185ca18a200ac0010012005400f80210afe194c0b285a68043001c02b401f8802193a00ac0010012001c1608087017a02fc15782b100fe0c44177864f02b219a2004c007058200540048087017a02fc15782a5056201fc24781fd03da0bbc16985428013001c00a8493003e0024188834f06960ab41a885b106a607f433182590cb5007e00a805b000e0054249801900a2198c12d85b0803314cc32c825b0b51005600382c1054e0aa4155829f091e10ec056805308da0bbc02780450a85002633480090cca05b414b82130556001c21d82c105520a7c17780530159002633480070582002436282a705520aac14f866105de10ec24b828f00a60cf43364009800e124c02885490cb900061608001055e0ac400482eb05de04fc05d863280130004155800705620c4400480b90031002600082af054a0aac10981fd000e0ac4188849300120054038869f0ad5005605c800080131a44349825b0172171a000c0070002008400a80250012021c249801f0276044c08883ed03c206ec07480ad0542123c025809300521094246807703e6171a00fc007002a007c004c025004200240038015093a06dc00080df054e0a7c24b80ad033e014c236804f01fe085c034856500ca0e3c20683bb065a0cbc313849f03b60d62032c0b50d6a0f12012c015004200241608025054e0a7c1778053005e00960108009002a0004032813b004a02240874025800e124c188849d007208cc04986bb004901960038015003f124c010800906221274000846d003e1aec07f8025884a126c03b830107b5007e00380150002021c1e1848d033202940128417048a007c249802100120c4424e81b708da1aec07f80f909360194180835b06f501ae0dd810e802b0084004800100d6022c00380150106008400480010582021400c86c5054e0a7c1348091009e04ec04ac03b0221024604881570129005603580210012000400382c1002a025c188826d04d21b1415382eb012602562e385cb012a145a04bc06b0042002400080070582022c04280190d8a0a9c1358093012205641eb86930aca025607f821b07c5024e0cc804f009604ec01280e881170b04045401580020664035802100120b04039815702ca057403e80a5004a024c00c863105d60a9c26c841d09aa04c400a40938042002400382c1062209a436282a705d6012c048c54d01fe02bc1f1406b8002050c035819901d501ae000814301d600840358009086201d40c28007010600040c6819b0956138c1878289012217042d2817502ee0fec1c38322812301d40ac80798b7e1662035c0010286008400482c101d60bf40ee81e10336066403c80ef06060c1426b82a7053e0bbc035821e80f30b040b2807500fa10b415382ef044201ae01c807e807f06ec3134021800200fc0108079053e112c1538007087611440d8806b02860b0407580ed05fa07740c0818d0336066400f82ef012a10f4227830f0106108403f834506060a240258067081204841e58371070a10e42988097023605e4318407988a2050c003843b0622111c35d824f089e10240c38285070a03ac0768199003e108403c80988043000401f806b000e10ec15182a9010e008402f406b8286022201fc001058200fc035808b85d60bb41508233027600ec087406b800e10ec01f8001010a0a9c03581e30113078407540858622021c00c406b800e10ec01f845103621134000806b0106021c1368199053e112c0428627087e0ccc34381590d450216221824108a2) (ReplayFast.packedGroup 6 0x97418885f88043000400382ad05460aa415881fd0426124c043801500330d2c02640138002001c00983110926006415782a503fa084c00fc0b900290066003801309260c440008087003e006401081e9052a0052010c013003e00641968007010e10ec2498311093a000424b821305660054117823103f6044c236802300ee10940558001000e154c010848b0302067424d8301050a0f742f581770c0d008e2c981030a1500860008007014202940478027092a105c124803d0a510066003808709260c4424e80010032125c10982b30c4e02ac00a81db03c208bc01085970c4a096c30e4021800e021c21d849300020cbc24f8021084a01dc2ca833f0b2500860508553011e0cac18f40198002006200fc0070026021c2498311000202b400cc1e9052e005634b860b0c3609742c84013853e0aac008c0ad000e0aac21d82a7053e1274160801105b6014c1774011800e0aac21d82a7091e0004006846d009e0b8c022852a801b044c0dd801e8003001c00082db001a004c24e8011020211b40898015054e0aac247804b05ba04f417e8498802b000416d800d000e004c008810108da044c01c849d0622124c01283ed002a123c150816d055e011c2cf843b082e06dc05681bb022204cc09f84830932046c030401580020b6c006800700260044080846d093a0b7413884988027003400082db000e0b0415682a30552006c24781ed03fa044c2368109014d0046314800d002a000416d8007093a004c24782a102da0abc15380ad0622124c043819f00220c0400c849b04621aec089845d08da039c0848540802316cc33280110a92052432e83a704620e5420285448027001c006849d00020b6c16e82e3093209c4236400d802a00040038159001a00b401d80230042004c188802500ae1512009c0210076008c016800d002a055c0a981590002094c155826b04da099c32e80130cc9008601d8023005a003400a815702a6056400080070afe0c44134826504a60aac2d485ad0027004c10c83af099a0084221403b805a003400a815700020b6c00382ad05520ac400d808700ae143a016c00d002a055c00382c1005a0ab415182a9056207b404385aa805b003400a815702b2001c1608023005a1b140f68311054a021c2bf402d800e16ac35386608047003400a8007055e0a9c04383110afd003600a815702b2001c00682ad055e0a9c043802306221752010c0c70d7100360008101002a055c0ac82db000e008400d802d007607f418880250b92086401f828b0422069414e800c807f000416d801b01760aca01dc00105b600fc010402f855600ba016c00105b6008401f800105b6008400d801502ae056400382c1062200941bb85cc804b001c05b40218002040400a815702b20b6c00382c102260f8c012847f05ba11ec01d802103fa0c4402a82230d1a00b42e44055800e0b042ae8519005b07b4152808680430b6c1f182c10d8a00b40f88223004209b42ae402d85b6044c155843705821b1402a802d0186105202ac55d0aa209bc28a403b80020b6c089810107c600540ab802508fe054c0ac800700ae086401d829f055611e421b80b5071e10340e5832d034a0cbc237848103aa0d6201dc1fd0622155a012c001000e0b0415182a9056207b40fe80870042015c02a40218a2a088c2e2401580020b6c00382c1002a009401082ad05460aa4158801b03da021c08986490b7204040144025802a000416d8007004a0ab415782a700ba0c442498087020211b4089822d046219bc2dc825d0cfd009600a800105b6001c16080250546006c0f681130c9204042364025800e123c00a800105b6127416e82e3093211b409f8113022207840e281bb0876012c056829f03d20c442498087007601642dc85b70b820094149833f04ae1a0a02cc00105b6001c2368113002201dc21280a500ce009c24681f30c5600d42bd403b8c8e194c12e85a6802b000416d8007002a016402e848f00760874236853905c6006c24e405d800e05b415682af054e192c1888493010e194c12d85a680b3005400082db000e00dc080846d022600ec10a82a102da0ab415782a7008e08c405683110926021c0cf81bb0b3e03cc17c811107460e7411a8133077a0f9402e848307f2047c2be403b85b6044c003848f0036086424e82dd093204fc08881c5037602b414f81e90622124c04385b70cee096c19f8671052a19e200ac00105b600ec00a80570a7204041f1820f03fa09a4135854f02ca144202bc2db021208741f140158076000416d801b002a00fe14f82ab009e012c09e809480370ac4027804b038e006a00ac03b03fa000400380150622059433b82190986096403e868108860a94109403b80020b6c003821502da0ab415782a7002a0c440b0801102ca1a043298631020200d401481130072011c118867704b207e420e8061088d00a623b807d086d008600a816500020b6c0038021054e05b418886810ca619fc0808229045a19dc08986b0804300540b2800105b6001c01080290096013c09e8111037600ec01783108077059416083770cfd00a600382c105560a9418881ed0cfd008600a816500020b6c00382c100420c4413483490c9219bc2a5810104460f8a010c00105b60b04329867f0a9e040436283e303fa088c33b40158002001c16080150622008404380bd017e)) (q (ReplayFast.packedGroup 6 0x202004c2c100060aa41538007001a0bbc155804f0d8a00240008443086e04a4302852b02f609a4135862102b6164a005c2c100060aa41538007001a0bbc155804f0d8a000400a800b0be617dc10e83e305be0324264400b80160054160800305520a9c003800d05de1b141298009000200c400885e70c0a1854310815b0b2609ac133817b0c1a186416780170c210046003800d0582000c36282a700120004081801908e609ac10e801080170054160800305520a9c003800d05de0004134800b0bda0064302400b80060054134826505820aa41538007001a0bbc36282530002002c31485f30bea17dc2f78033043a0c22005c00304da0054134800b05fe00240d882c105520a9c003800d05de0aac02786c5000200c400c817b068e0f8c20780fb0b260b0400182a9054e001c00682ef0002179c065800903620d74155829f029e01d421580ab079e0b0400182a9054e001c00682ef033e00040a585db011a05c42514019800e003416080030d8a0a9c000810308e6088c10e8608802b0b0400182a9054e001c00682ef0556013c36282530002147c28e85270a5600dc0098523010200542968265051a14a200ac00100060a9c1558007001a013c28f82c105520bbc29586c5002602041f180fd0a4e00dc290851d033e00240ad8151076604640b883aa8027000c15382ab000e0034027800104d209ac01240118c02163c0ad8616801b0b0400186c505560aa4153829f001200340dd862705b601fc1968039009602ac0088147002611142288443041a0adc0d883b68027004400182a9054e00240d780b3071a0e3c1e4840d07761334268820d04760892008c00305560aa414f800909be112c0d886a8800f00bc001c001000e000c15682a3056207f41098087002200540098477038e017c1a6801b0225004e00182ad000207f400382b1010e0a8c1098011002a130c22380f7008a013c012401180060a8c15880188007002400080070622004c04380030b2a0074008802900b600541f680510225004600e8003000e004c043831100020b0407b80110c420bbc028816d0029004600480070026021c18880010006165400e807d0022040c094852d02da0fb400a401d8012000400383110006181c00980870b2a055400884d9088e007c00e862102060b8c29684c3054205b411684d30c36185c14780a8803b007c07b801d0012001c0098087062200040018595088e01ec30385eb00220b0417782a1046614b40568031007a067c20e814b0156051403680c50bb9007e00e8009000e004c04383110002000c2ca84d90c0e055423b801f0c420d1c02882e9081a183c15984c3071e0084296821b0536185a010c041088d007e23b801d05e600240038013010e0c4400080030b2a111c03a842d00f617ac00882db022600ac01a83ed03c215cc30780a503f2019c35e401d8012001c0098087062200040018595088e01ec26c860702aa17ac00884d5003a11dc00f82db05ba044c01a84c30072011c030841c803f000400383110006136426a801d08ee181c00980870b2a00240a7815509d613a42f58011058218841a382eb0456103c15082330c2e00dc056819f00d60ee40928171079d007616080f705be0bb43104003800e0c44000805b0026021c00183ed002a002426c830309ae0084056801f003a189a00fc0090002016c0038013010e0c4400183ed002a13640d88447007202cc1c7840d00420acc0568233003e004419681a7068a008c26a802b01860122011c03905be11dc0238111083a04cc030811b090d0086000805b000e004c043831100060fb400a802109620a84261801100120a7414d8023004e056c0d28596804f180430282190bf9008e004800100b6001c00980870622000c1f6801509b206c4223803901660e3c206829b004212c4145801f0606135c00882db07761aec0d284650c0618042c5824d006e01ec1e880dd0485008602d800300260a840278007010e007c000831107da005400484d90606135c22380cb03620d7401c801103761aec2328183053a02cc0d5838f039207440ec8117090d007e00480010bc6056c2c34003800e004c0438021062200240008003054207a400a84d9088e010c181807f09ae00760f0832a800700440038013010e00840188311001200041598215003e009c26c84470362008c16d822b045e002c001859104a2163a001c0090002056c30186010bc617f4001801d002e17fa011c0070026021c01080110012000408984770046040c0ad8604804f00240008305002a1144117807d0226008c23f401f89be0c142694013800e0c440048001055e07f400985fd0c1e056c05c858c80270a9410982af03fa001c18880010026007c05c80150986086c05d80258a5a008600480010a16056c290401f85820a9415781ed000e0c4400480010c02185c30a815b05d60bbc2c7813f004a18ca009c2a504260b0415781ed03fa001c18880090002004c30086170c26056c12b858f09860094111808080270a9410982af03fa001c18880010432007c2614011800e0c4400480010bda17e40ad85890172021a004c001000e0b0401080130012004415782a50556123c0fe81ed0bde08642f940118042004c003800100220c4424980870bf2162412d80270bea0ff42f7401180420a7c00840278042004c000800704a6) (q (ReplayFast.packedGroup 1 0x160f583f48007000c31d82c70c85000e00782cb0c71000600282c10002000c15382a905561b14003800d009e0bbc004800b099a11fc022852b0026) (ReplayFast.packedGroup 0 0x400281eb0005)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13504 : (runProg 5 (evenMask 217) (s13504,get4 s13504 0) p13504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h69 h73 h77 h82 h83 h85 h89 h110 h114 h116 h119 h121
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s13504 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z1814 u67 67) u115 115),Z3872,(R (R Z7514 u82 82) u89 89)⟩,⟨Z501,(R u48 Z2249 48),Z4366,(R Z7715 u89 89)⟩,⟨Z1102,Z2958,(R Z6826 u85 85),Z1102⟩,⟨Z1413,Z3424,Z7132,Z1413⟩⟩,⟨⟨Z151,Z1937,Z4050,(R Z7558 u82 82)⟩,⟨(R (R Z614 u80 80) u108 108),(R u112 (R u110 Z2376 110) 112),Z4470,Z7825⟩,⟨(R (R Z1195 u83 83) u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z6948 u82 82) u89 89),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1479,Z3522,(R (R Z7221 u83 83) u116 116),Z1479⟩⟩,⟨⟨Z264,(R u48 Z2044 48),Z4150,(R Z7615 u83 83)⟩,⟨Z724,(R u113 Z2517 113),Z4590,Z724⟩,⟨(R u96 Z1244 96),(R Z3179 u46 46),(R (R Z6976 u85 85) u116 116),(R u96 Z1244 96)⟩,⟨(R u96 Z1557 96),Z3639,(R Z7245 u89 89),(R u96 Z1557 96)⟩⟩,⟨⟨Z377,(R Z2162 u46 46),Z4278,(R Z7664 u85 85)⟩,⟨Z990,Z2750,Z4714,Z990⟩,⟨Z1324,(R u48 (R u32 Z3284 32) 48),(R Z7022 u116 116),Z1324⟩,⟨(R u96 Z1648 96),Z3763,(R Z7338 u85 85),(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1865 u104 104) u108 108) u116 116),Z3876,(R Z7523 u82 82)⟩,⟨Z512,(R u48 Z2261 48),Z4414,(R Z7731 u89 89)⟩,⟨Z1114,(R (R Z2971 u50 50) u57 57),(R Z6897 u119 119),Z1114⟩,⟨(R u32 Z1432 32),Z3451,(R (R Z7203 u82 82) u85 85),(R u32 Z1432 32)⟩⟩,⟨⟨Z186,(R u110 Z1955 110),Z4080,(R (R (R Z7574 u83 83) u85 85) u119 119)⟩,⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R u112 (R u110 Z2386 110) 112),Z4494,(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u32 Z1210 32),(R (R (R Z3103 u108 108) u116 116) u128 128),(R Z6952 u82 82),(R u32 Z1210 32)⟩,⟨(R u77 Z1508 77),Z3555,(R Z7228 u85 85),(R u77 Z1508 77)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z2084,Z4166,(R (R Z7635 u85 85) u89 89)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u51 (R u49 Z2579 49) 51),Z4606,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z3189,(R Z6982 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1572,Z3675,Z7254,Z1572⟩⟩,⟨⟨Z382,(R u110 Z2179 110),Z4306,(R Z7679 u85 85)⟩,⟨(R (R Z1036 u82 82) u83 83),Z2776,(R Z6389 u82 82),(R (R Z1036 u82 82) u83 83)⟩,⟨(R (R Z1355 u82 82) u89 89),Z3325,(R Z7042 u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3823,(R (R (R Z7497 u82 82) u83 83) u119 119),(R u113 (R u65 Z1695 65) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1896 u33 33) u53 53),Z3881,(R Z7534 u82 82)⟩,⟨Z548,(R (R Z2319 u13 13) u46 46),Z4438,Z7749⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z2997 u114 114) u121 121),(R Z6906 u89 89),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u96 Z1446 96),Z3458,(R Z7208 u82 82),(R u96 Z1446 96)⟩⟩,⟨⟨(R u1 Z200 1),(R u110 Z1968 110),Z4114,(R (R Z7585 u83 83) u89 89)⟩,⟨(R (R Z694 u13 13) u46 46),(R u112 (R u110 Z2390 110) 112),Z4526,(R (R Z694 u13 13) u46 46)⟩,⟨(R u32 Z1221 32),Z3109,(R Z6961 u83 83),(R u32 Z1221 32)⟩,⟨(R u32 Z1532 32),Z3613,(R Z7233 u85 85),(R u32 Z1532 32)⟩⟩,⟨⟨Z300,(R (R Z2134 u73 73) u121 121),Z4182,(R (R (R Z7639 u85 85) u89 89) u119 119)⟩,⟨Z894,(R u51 Z2638 51),Z4642,Z894⟩,⟨Z1311,(R u110 Z3203 110),Z6993,Z1311⟩,⟨(R u96 Z1600 96),Z3706,(R Z7280 u116 116),(R u96 Z1600 96)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z2189,Z4330,(R Z7690 u89 89)⟩,⟨(R (R Z1065 u17 17) u53 53),Z2797,Z6743,(R (R Z1065 u17 17) u53 53)⟩,⟨Z1371,Z3333,(R (R Z7091 u82 82) u119 119),Z1371⟩,⟨Z1712,Z3848,(R (R Z7503 u82 82) u85 85),Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1930,Z4006,(R Z7547 u82 82)⟩,⟨Z591,(R u110 Z2329 110),Z4454,Z7798⟩,⟨Z1159,Z3031,Z6914,Z1159⟩,⟨(R u96 Z1456 96),Z3493,(R (R Z7216 u83 83) u89 89),(R u96 Z1456 96)⟩⟩,⟨⟨Z247,(R (R (R Z2027 u104 104) u111 111) u119 119),Z4134,(R (R Z7599 u83 83) u116 116)⟩,⟨(R u110 (R u77 Z704 77) 110),(R u48 Z2406 48),Z4550,(R u110 (R u77 Z704 77) 110)⟩,⟨(R u96 Z1236 96),(R Z3152 u121 121),(R (R Z6971 u85 85) u89 89),(R u96 Z1236 96)⟩,⟨(R u96 Z1546 96),Z3619,(R Z7240 u89 89),(R u96 Z1546 96)⟩⟩,⟨⟨Z335,Z2145,Z4246,(R Z7645 u85 85)⟩,⟨Z941,(R u113 Z2712 113),Z4666,Z941⟩,⟨Z1316,(R (R (R Z3261 u111 111) u119 119) u128 128),Z7009,Z1316⟩,⟨(R u32 Z1642 32),Z3735,(R (R Z7308 u82 82) u85 85),(R u32 Z1642 32)⟩⟩,⟨⟨Z475,(R (R Z2237 u108 108) u111 111),Z4350,(R Z7696 u89 89)⟩,⟨Z1096,Z2866,(R (R Z6812 u83 83) u116 116),Z1096⟩,⟨Z1376,Z3388,(R Z7113 u85 85),Z1376⟩,⟨(R (R Z1737 u33 33) u50 50),Z3861,(R (R Z7509 u82 82) u85 85),(R (R Z1737 u33 33) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R Z1815 u67 67) u115 115),Z3873,(R (R Z7515 u82 82) u89 89)⟩,⟨(R (R Z506 u66 66) u73 73),(R u48 Z2253 48),Z4370,(R Z7717 u89 89)⟩,⟨Z1105,Z2959,Z6858,Z1105⟩,⟨(R u32 Z1424 32),Z3433,(R Z7133 u119 119),(R u32 Z1424 32)⟩⟩,⟨⟨Z160,Z1943,Z4062,(R Z7560 u82 82)⟩,⟨(R (R Z616 u80 80) u108 108),(R u112 (R u110 Z2377 110) 112),Z4478,Z7847⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z3075,(R Z6949 u82 82),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1481,Z3524,(R Z7222 u83 83),Z1481⟩⟩,⟨⟨Z265,(R u48 Z2047 48),Z4154,(R (R (R Z7619 u83 83) u116 116) u119 119)⟩,⟨(R Z748 u13 13),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z4594,(R Z748 u13 13)⟩,⟨(R u96 Z1245 96),(R Z3181 u46 46),(R Z6977 u85 85),(R u96 Z1245 96)⟩,⟨(R u96 Z1558 96),Z3665,(R Z7247 u89 89),(R u96 Z1558 96)⟩⟩,⟨⟨Z378,(R u110 Z2167 110),Z4282,(R Z7668 u85 85)⟩,⟨Z991,Z2754,Z4722,Z991⟩,⟨Z1325,Z3317,(R (R Z7023 u116 116) u119 119),Z1325⟩,⟨(R u96 Z1649 96),Z3764,(R (R (R Z7490 u82 82) u83 83) u89 89),(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1870 u104 104) u108 108) u116 116),Z3877,(R Z7524 u82 82)⟩,⟨(R Z533 u9 9),Z2295,Z4422,Z7743⟩,⟨Z1119,Z2988,(R Z6903 u82 82),Z1119⟩,⟨(R u96 Z1440 96),Z3452,(R (R Z7204 u82 82) u89 89),(R u96 Z1440 96)⟩⟩,⟨⟨Z187,(R u110 Z1958 110),Z4086,(R (R Z7578 u83 83) u89 89)⟩,⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R u112 (R u110 Z2387 110) 112),Z4506,(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u32 Z1212 32),(R (R (R Z3104 u108 108) u116 116) u128 128),(R Z6954 u82 82),(R u32 Z1212 32)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3559,(R Z7230 u85 85),(R (R Z1514 u85 85) u89 89)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z2107 u9 9) u33 33) u57 57),Z4170,(R (R Z7636 u85 85) u89 89)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u51 (R u49 Z2587 49) 51),Z4610,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u110 Z3190 110),(R Z6984 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u32 Z1574 32),Z3697,Z7267,(R u32 Z1574 32)⟩⟩,⟨⟨Z391,(R u110 Z2180 110),Z4314,(R Z7681 u85 85)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R Z2781 u114 114),(R Z6391 u82 82),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R (R Z1357 u82 82) u89 89),Z3326,Z7050,(R (R Z1357 u82 82) u89 89)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3829,(R (R Z7498 u82 82) u83 83),(R u113 (R u65 Z1701 65) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1922 u69 69),Z3978,(R Z7539 u82 82)⟩,⟨Z565,(R u110 Z2326 110),Z4442,Z7760⟩,⟨(R (R Z1144 u82 82) u85 85),Z2999,Z6907,(R (R Z1144 u82 82) u85 85)⟩,⟨(R u96 Z1450 96),Z3460,(R Z7210 u82 82),(R u96 Z1450 96)⟩⟩,⟨⟨(R u1 Z201 1),(R u110 Z1970 110),Z4122,(R Z7590 u83 83)⟩,⟨(R (R Z695 u13 13) u46 46),(R u110 Z2399 110),Z4538,(R (R Z695 u13 13) u46 46)⟩,⟨(R u96 Z1229 96),Z3115,(R (R Z6965 u83 83) u116 116),(R u96 Z1229 96)⟩,⟨(R u32 Z1533 32),Z3615,(R Z7235 u85 85),(R u32 Z1533 32)⟩⟩,⟨⟨Z308,Z2136,Z4186,(R (R Z7640 u85 85) u89 89)⟩,⟨Z895,Z2646,Z4654,Z895⟩,⟨Z1312,(R Z3206 u128 128),(R Z6995 u116 116),Z1312⟩,⟨(R u96 Z1601 96),Z3710,Z7284,(R u96 Z1601 96)⟩⟩,⟨⟨Z459,Z2214,Z4334,(R Z7692 u89 89)⟩,⟨(R (R Z1067 u17 17) u53 53),Z2840,(R (R Z6794 u82 82) u85 85),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1373,Z3335,(R Z7092 u82 82),Z1373⟩,⟨Z1723,Z3854,(R (R Z7504 u82 82) u85 85),Z1723⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1931,Z4014,(R Z7549 u82 82)⟩,⟨Z593,(R u110 (R u77 Z2330 77) 110),Z4458,Z7809⟩,⟨Z1160,Z3032,Z6927,Z1160⟩,⟨(R u96 Z1457 96),Z3495,(R Z7217 u83 83),(R u96 Z1457 96)⟩⟩,⟨⟨Z255,(R u48 Z2032 48),Z4138,(R (R Z7601 u83 83) u119 119)⟩,⟨(R u110 (R u77 Z706 77) 110),(R u48 Z2408 48),Z4554,(R u110 (R u77 Z706 77) 110)⟩,⟨(R u96 Z1238 96),(R Z3153 u121 121),(R Z6972 u85 85),(R u96 Z1238 96)⟩,⟨(R u96 Z1547 96),Z3620,(R Z7241 u89 89),(R u96 Z1547 96)⟩⟩,⟨⟨Z336,Z2146,Z4254,(R Z7647 u85 85)⟩,⟨(R u51 Z945 51),Z2734,Z4686,(R u51 Z945 51)⟩,⟨Z1317,(R (R (R Z3262 u111 111) u119 119) u128 128),Z7011,Z1317⟩,⟨(R u96 Z1643 96),Z3756,(R Z7315 u82 82),(R u96 Z1643 96)⟩⟩,⟨⟨Z476,(R (R Z2238 u108 108) u111 111),Z4354,(R Z7707 u89 89)⟩,⟨Z1098,(R (R (R (R Z2891 u104 104) u116 116) u119 119) u128 128),(R Z6813 u83 83),Z1098⟩,⟨Z1378,Z3393,(R Z7118 u89 89),Z1378⟩,⟨(R (R Z1762 u66 66) u114 114),Z3863,(R (R Z7511 u82 82) u85 85),(R (R Z1762 u66 66) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R Z1817 u67 67) u115 115),Z3874,(R (R Z7517 u82 82) u89 89)⟩,⟨(R (R Z507 u66 66) u73 73),(R u48 Z2254 48),Z4386,(R Z7724 u89 89)⟩,⟨Z1107,Z2965,(R Z6869 u116 116),Z1107⟩,⟨(R u32 Z1425 32),Z3434,(R Z7163 u119 119),(R u32 Z1425 32)⟩⟩,⟨⟨Z184,(R Z1948 u46 46),Z4070,(R Z7565 u82 82)⟩,⟨(R (R Z617 u80 80) u108 108),(R u112 (R u110 Z2378 110) 112),Z4486,(R (R Z617 u80 80) u108 108)⟩,⟨Z1201,Z3078,(R Z6950 u82 82),Z1201⟩,⟨Z1484,Z3531,(R Z7224 u83 83),Z1484⟩⟩,⟨⟨Z267,(R u48 Z2048 48),Z4158,(R Z7624 u83 83)⟩,⟨(R u77 Z761 77),(R u51 (R u49 Z2576 49) 51),Z4598,(R u77 Z761 77)⟩,⟨(R u96 Z1247 96),(R Z3182 u46 46),(R Z6979 u85 85),(R u96 Z1247 96)⟩,⟨(R u96 Z1559 96),Z3668,Z7249,(R u96 Z1559 96)⟩⟩,⟨⟨Z379,(R u110 Z2168 110),Z4286,(R Z7670 u85 85)⟩,⟨Z992,(R (R Z2757 u50 50) u53 53),Z4730,Z992⟩,⟨Z1327,Z3321,Z7028,Z1327⟩,⟨(R u96 Z1652 96),Z3810,(R (R (R Z7495 u82 82) u83 83) u116 116),(R u96 Z1652 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1873,Z3878,(R Z7526 u82 82)⟩,⟨Z544,Z2306,Z4430,Z7745⟩,⟨Z1141,(R (R Z2993 u114 114) u121 121),(R Z6904 u83 83),Z1141⟩,⟨(R u96 Z1444 96),Z3455,(R Z7205 u82 82),(R u96 Z1444 96)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u110 Z1959 110),Z4094,(R (R Z7580 u83 83) u89 89)⟩,⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R u112 (R u110 Z2388 110) 112),Z4514,(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u32 Z1216 32),Z3105,(R Z6956 u82 82),(R u32 Z1216 32)⟩,⟨Z1519,Z3560,(R Z7231 u85 85),Z1519⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z2108 u9 9) u33 33) u57 57),Z4174,(R (R (R Z7637 u85 85) u89 89) u116 116)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u51 (R u49 Z2588 49) 51),Z4614,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1307,(R u110 Z3192 110),(R Z6987 u89 89),Z1307⟩,⟨(R u32 Z1582 32),Z3701,Z7269,(R u32 Z1582 32)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u110 Z2181 110),Z4318,(R Z7686 u85 85)⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R Z2782 u114 114),(R Z6521 u89 89),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R (R Z1358 u82 82) u89 89),Z3327,(R (R Z7083 u82 82) u85 85),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3830,(R (R (R Z7501 u82 82) u85 85) u89 89),(R u113 (R u65 Z1704 65) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1924,Z3990,(R Z7541 u82 82)⟩,⟨Z588,(R u110 Z2327 110),Z4446,Z7762⟩,⟨(R (R Z1146 u82 82) u85 85),Z3009,Z6909,(R (R Z1146 u82 82) u85 85)⟩,⟨(R u96 Z1451 96),Z3488,(R Z7212 u82 82),(R u96 Z1451 96)⟩⟩,⟨⟨(R u1 Z206 1),Z1977,Z4126,(R Z7592 u83 83)⟩,⟨(R Z697 u46 46),(R u48 Z2402 48),Z4542,(R Z697 u46 46)⟩,⟨(R u96 Z1232 96),(R (R Z3131 u53 53) u57 57),(R Z6966 u83 83),(R u96 Z1232 96)⟩,⟨(R u32 Z1534 32),Z3617,(R Z7237 u85 85),(R u32 Z1534 32)⟩⟩,⟨⟨Z310,Z2138,Z4202,(R (R Z7642 u85 85) u89 89)⟩,⟨(R (R Z907 u17 17) u50 50),Z2647,Z4658,(R (R Z907 u17 17) u50 50)⟩,⟨Z1313,Z3211,Z6996,Z1313⟩,⟨(R u96 Z1602 96),Z3716,(R Z7287 u119 119),(R u96 Z1602 96)⟩⟩,⟨⟨Z471,Z2231,Z4338,(R (R Z7693 u89 89) u119 119)⟩,⟨(R (R Z1068 u17 17) u53 53),Z2864,(R Z6801 u82 82),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1374,Z3337,(R Z7102 u83 83),Z1374⟩,⟨(R (R Z1733 u33 33) u50 50),Z3859,(R (R Z7505 u82 82) u85 85),(R (R Z1733 u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1934,Z4022,(R Z7551 u82 82)⟩,⟨Z594,(R u110 (R u77 Z2331 77) 110),Z4462,Z7811⟩,⟨Z1161,Z3035,(R (R Z6946 u82 82) u83 83),Z1161⟩,⟨(R u96 Z1458 96),Z3517,(R Z7219 u83 83),(R u96 Z1458 96)⟩⟩,⟨⟨Z261,(R u48 Z2035 48),Z4142,(R Z7607 u83 83)⟩,⟨(R u110 Z715 110),(R u48 Z2411 48),Z4556,(R u110 Z715 110)⟩,⟨(R u96 Z1241 96),(R Z3156 u121 121),(R Z6974 u85 85),(R u96 Z1241 96)⟩,⟨(R u96 Z1549 96),Z3632,(R Z7243 u89 89),(R u96 Z1549 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z2156,Z4262,(R Z7649 u85 85)⟩,⟨(R u51 Z946 51),Z2748,Z4698,(R u51 Z946 51)⟩,⟨Z1321,(R u48 (R u32 Z3280 32) 48),Z7013,Z1321⟩,⟨(R u96 Z1644 96),Z3759,(R Z7317 u82 82),(R u96 Z1644 96)⟩⟩,⟨⟨Z478,(R u48 Z2243 48),Z4358,(R (R Z7708 u89 89) u119 119)⟩,⟨Z1099,(R (R (R Z2892 u104 104) u116 116) u128 128),(R Z6815 u83 83),Z1099⟩,⟨(R (R Z1407 u83 83) u89 89),Z3395,(R (R Z7124 u89 89) u119 119),(R (R Z1407 u83 83) u89 89)⟩,⟨(R (R Z1763 u66 66) u114 114),Z3866,(R (R Z7512 u82 82) u89 89),(R (R Z1763 u66 66) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1818,Z3875,(R (R Z7519 u82 82) u89 89)⟩,⟨(R (R Z510 u66 66) u73 73),(R u48 Z2259 48),Z4394,(R Z7726 u89 89)⟩,⟨Z1108,(R (R Z2970 u50 50) u57 57),Z6896,Z1108⟩,⟨(R u32 Z1426 32),Z3437,(R (R Z7202 u82 82) u83 83),(R u32 Z1426 32)⟩⟩,⟨⟨Z185,(R Z1950 u46 46),Z4078,(R (R (R Z7572 u83 83) u85 85) u116 116)⟩,⟨(R u77 Z660 77),(R u112 (R u110 Z2385 110) 112),Z4490,(R u77 Z660 77)⟩,⟨(R u32 Z1203 32),(R (R Z3101 u108 108) u128 128),(R Z6951 u82 82),(R u32 Z1203 32)⟩,⟨(R u77 Z1502 77),Z3553,(R (R Z7227 u85 85) u89 89),(R u77 Z1502 77)⟩⟩,⟨⟨Z289,(R u48 Z2050 48),Z4162,(R (R Z7633 u85 85) u89 89)⟩,⟨(R u77 Z762 77),(R u51 (R u49 Z2578 49) 51),Z4602,(R u77 Z762 77)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z3184 u46 46),(R Z6981 u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1560 96),Z3674,Z7252,(R u96 Z1560 96)⟩⟩,⟨⟨Z380,(R u110 Z2169 110),Z4294,(R (R (R Z7674 u85 85) u116 116) u119 119)⟩,⟨Z993,(R (R Z2759 u50 50) u53 53),Z6083,Z993⟩,⟨(R (R Z1354 u82 82) u89 89),Z3323,Z7030,(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3813,(R (R Z7496 u82 82) u83 83),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1894 u33 33) u53 53),Z3879,(R Z7528 u82 82)⟩,⟨Z545,Z2312,Z4434,Z7747⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z2994 u114 114) u121 121),(R Z6905 u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u96 Z1445 96),Z3456,(R Z7207 u82 82),(R u96 Z1445 96)⟩⟩,⟨⟨(R u1 Z195 1),(R u110 Z1967 110),Z4102,(R (R Z7583 u83 83) u89 89)⟩,⟨Z671,(R u112 (R u110 Z2389 110) 112),Z4518,Z671⟩,⟨(R u32 Z1219 32),Z3108,(R Z6958 u82 82),(R u32 Z1219 32)⟩,⟨(R u32 Z1531 32),Z3561,(R (R Z7232 u85 85) u116 116),(R u32 Z1531 32)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z2133 u73 73) u121 121),Z4178,(R (R Z7638 u85 85) u89 89)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u51 (R u49 Z2591 49) 51),Z4618,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1310,(R u110 Z3201 110),(R Z6989 u89 89),Z1310⟩,⟨(R u96 Z1599 96),Z3704,Z7273,(R u96 Z1599 96)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z2182,Z4326,(R Z7689 u89 89)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R Z2785 u114 114),(R Z6725 u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z1362,Z3331,(R Z7090 u82 82),Z1362⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3847,(R (R Z7502 u82 82) u85 85),(R u113 (R u65 Z1705 65) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1925,Z3998,(R Z7543 u82 82)⟩,⟨Z590,(R u110 (R u77 Z2328 77) 110),Z4450,(R (R Z7783 u116 116) u119 119)⟩,⟨Z1149,Z3018,Z6912,Z1149⟩,⟨(R u96 Z1452 96),Z3491,(R Z7214 u82 82),(R u96 Z1452 96)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z2024 u104 104) u111 111) u119 119),Z4130,(R Z7594 u83 83)⟩,⟨(R u77 Z702 77),(R u48 Z2403 48),Z4546,(R u77 Z702 77)⟩,⟨(R u96 Z1235 96),Z3135,(R (R Z6967 u83 83) u119 119),(R u96 Z1235 96)⟩,⟨(R u32 Z1535 32),Z3618,(R Z7238 u89 89),(R u32 Z1535 32)⟩⟩,⟨⟨Z326,Z2144,Z4218,(R Z7644 u85 85)⟩,⟨(R (R Z908 u17 17) u50 50),Z2648,Z4662,(R (R Z908 u17 17) u50 50)⟩,⟨Z1315,(R (R Z3260 u111 111) u128 128),Z6998,Z1315⟩,⟨(R u96 Z1608 96),Z3733,Z7291,(R u96 Z1608 96)⟩⟩,⟨⟨Z472,Z2235,Z4342,(R Z7694 u89 89)⟩,⟨Z1095,Z2865,(R (R Z6807 u83 83) u89 89),Z1095⟩,⟨Z1375,Z3339,(R Z7106 u83 83),Z1375⟩,⟨(R (R Z1736 u33 33) u50 50),Z3860,(R (R Z7507 u82 82) u85 85),(R (R Z1736 u33 33) u50 50)⟩⟩⟩,⟨⟨⟨Z141,Z1936,Z4042,(R (R (R Z7553 u82 82) u116 116) u119 119)⟩,⟨Z605,(R u112 (R u110 Z2375 110) 112),Z4466,Z7824⟩,⟨Z1167,(R (R Z3049 u115 115) u121 121),(R (R Z6947 u82 82) u85 85),Z1167⟩,⟨Z1466,Z3521,(R Z7220 u83 83),Z1466⟩⟩,⟨⟨Z262,(R u48 Z2041 48),Z4146,(R Z7609 u83 83)⟩,⟨(R u110 Z716 110),(R u48 (R Z2471 u46 46) 48),Z4582,(R u110 Z716 110)⟩,⟨(R u96 Z1242 96),Z3163,(R Z6975 u85 85),(R u96 Z1242 96)⟩,⟨(R u96 Z1556 96),Z3635,(R (R Z7244 u89 89) u119 119),(R u96 Z1556 96)⟩⟩,⟨⟨Z374,(R Z2159 u46 46),Z4270,(R Z7662 u85 85)⟩,⟨Z989,Z2749,Z4702,Z989⟩,⟨Z1322,(R u48 (R u32 Z3283 32) 48),Z7017,Z1322⟩,⟨(R u96 Z1645 96),Z3760,(R (R Z7321 u83 83) u89 89),(R u96 Z1645 96)⟩⟩,⟨⟨(R Z483 u9 9),(R u48 Z2247 48),Z4362,(R Z7709 u89 89)⟩,⟨Z1101,Z2946,(R (R Z6818 u85 85) u89 89),Z1101⟩,⟨(R (R Z1408 u83 83) u89 89),Z3418,(R Z7125 u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z1796,Z3868,(R (R Z7513 u82 82) u89 89),Z1796⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13504 ok13504)
