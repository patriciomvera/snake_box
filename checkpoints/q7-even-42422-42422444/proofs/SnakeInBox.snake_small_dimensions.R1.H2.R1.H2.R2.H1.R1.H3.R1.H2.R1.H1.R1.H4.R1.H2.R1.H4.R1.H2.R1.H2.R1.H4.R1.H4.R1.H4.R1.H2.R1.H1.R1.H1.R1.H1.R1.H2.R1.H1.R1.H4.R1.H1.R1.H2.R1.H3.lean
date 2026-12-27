import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s36239 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3359031) (lf 286731) (lf 286731)) (node (lf 11342766217) (lf 7379535378184181071888) (lf 11342766217) (lf 11342766217)) (node (lf 14564270279) (lf 108862456250388) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930637) (lf 9224110705267177717774) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 774704907479523460) (lf 3309923) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702701) (lf 8043555121041219354652) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846528083) (lf 1157540566243360838) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664461525) (lf 945864778902454292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1252047979033116695) (lf 927820693310300176) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825655849) (lf 9371783745845017919518) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 909817293809418248) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663316666) (lf 891803990382395418) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 105014031999119) (lf 1135007169977434147) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325087) (lf 88519813054472) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 7748371178268217606156) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 1126010968658100262) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 6198817661073102192664) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 141300801388566) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 1098989369283215374) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961593097067841052682) (lf 3228021) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12550856851) (lf 7600896313666168111132) (lf 12550856851) (lf 12550856851)) (node (lf 64327135158293) (lf 137452510781562) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684415537855774774) (lf 1126029657402867732) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 31337759285257) (lf 878304192388087836) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 7379535391378320605224) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195859) (lf 1107996568135319560) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067245805) (lf 135253487173658) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 303139) (lf 963886874261880867) (lf 303139) (lf 303139)) (node (lf 96718788214909369626001440) (lf 88520081489932) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 1098989369148997644) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326231) (lf 9002956972751445442630) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92918464454789) (lf 3490125) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304007577765) (lf 7379535382582227583000) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300615) (lf 13557047322) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132188794928) (lf 891795194289242132) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82208726765350394861289480) (lf 3162491) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416622757) (lf 8043735265026314502172) (lf 12416622757) (lf 12416622757)) (node (lf 48934106488855) (lf 9224002615577585745928) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440393785) (lf 9002749780780306956310) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 50029859676187) (lf 963857187447529502) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124085) (lf 9298113875234985246772) (lf 4094124085) (lf 4094124085)) (node (lf 6241869901) (lf 909805199449767948) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 9002758795676143108132) (lf 1056895) (lf 1056895))) (node (node (lf 1026919682362613892) (lf 5756068777307456864272) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9445588753034933305504) (lf 88520215707662) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 876579) (lf 111060204027918) (lf 876579) (lf 876579)) (node (lf 3490077) (lf 9076897078030818508882) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42332338626571) (lf 3359067) (lf 42332338626571) (lf 42332338626571)) (node (lf 1433767) (lf 7526983236581629083676) (lf 1433767) (lf 1433767)) (node (lf 5436465169) (lf 1062939682818326564) (lf 5436465169) (lf 5436465169)) (node (lf 1990867) (lf 747687700647411732) (lf 1990867) (lf 1990867))) (node (node (lf 46731190542357) (lf 3441023) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503480342) (lf 6862999530218191224862) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122609976631447) (lf 1098953083653881864) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243630683) (lf 1098989369820086294) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 85837127663781805736280076) (lf 927837185984806947) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 8855419052257054507084) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 909809597496344588) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 9224317882944665042980) (lf 3326211) (lf 3326211))) (node (node (lf 31338833174565) (lf 6198817656675055681552) (lf 31338833174565) (lf 31338833174565)) (node (lf 179226167328839) (lf 945833995731091470) (lf 179226167328839) (lf 179226167328839)) (node (lf 16712081609) (lf 738668406630465550) (lf 16712081609) (lf 16712081609)) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 7822320286348798918672) (lf 12416524453) (lf 12416524453)) (node (lf 120410416455883) (lf 134148203487252) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788193594314408012) (lf 8707610878401625505806) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 918828892453707908) (lf 3178861) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879686313) (lf 7379481341585722294300) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 1107994370789785670) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513108) (lf 1126008766681628692) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 118209782145159) (lf 1080943082922598416) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639449) (lf 8043699237328807100446) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 9224110701968642834440) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084845) (lf 1098969576328445978) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 999903581619609750) (lf 981886979388424227) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325175) (lf 111061480046600) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 7305658327697637818380) (lf 17114587351) (lf 17114587351)) (node (lf 3408145) (lf 9224317884044176670758) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (node (lf 11068532865974057410596) (lf 8043492068447412797464) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 130306960629901) (lf 1062938032812687382) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399170220) (lf 9002956941965119864846) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 113811198713999) (lf 3211639) (lf 113811198713999) (lf 113811198713999)) (node (lf 102266796671122) (lf 8855274910680699322396) (lf 102266796671122) (lf 102266796671122)) (node (lf 102762974726248130400632852) (lf 1157560358258262098) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672215) (lf 747680004065935382) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107210760) (lf 963856087935901724) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 7527172396562072010796) (lf 1531963) (lf 1531963)) (node (lf 12765696389844770185242) (lf 9076743914961557405704) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 9445872513899808129212) (lf 1108000964973576218) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773132750418941878306) (lf 1135023662652096547) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564833) (lf 747686058225090572) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 9002956940865608237068) (lf 2105567) (lf 2105567)) (node (lf 3473689) (lf 9224471024023693590598) (lf 3473689) (lf 3473689)))) (node (node (node (lf 6198790635083801870468) (lf 3490127) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1433647) (lf 8043681219631762702360) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 129753177489434) (lf 14027448463) (lf 14027448463)) (node (lf 1974481) (lf 1098960780235292692) (lf 1974481) (lf 1974481))) (node (node (lf 82209907429036952849055752) (lf 3277179) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16443154597) (lf 9298140883638609985564) (lf 16443154597) (lf 16443154597)) (node (lf 65426781003799) (lf 909805199181332488) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130805) (lf 7748380190965030502422) (lf 16712130805) (lf 16712130805))) (node (node (lf 50029859659787) (lf 1144001175226703902) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094074925) (lf 8043735279319965663286) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 9076437672385918910476) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 7748524313849688014884) (lf 2105599) (lf 2105599))) (node (node (lf 10846928735012546469922) (lf 7822104113566684741648) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5704884297) (lf 747686058359308302) (lf 5704884297) (lf 5704884297)) (node (lf 1990851) (lf 1107963581577723918) (lf 1990851) (lf 1990851)) (lf 3178789))) (node (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745419407) (lf 8043492070646436053020) (lf 11745419407) (lf 11745419407)) (node (lf 5436416017) (lf 1157533967026012198) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 1062939679260966932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1243039678521868309) (lf 107212852977692) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 101717107859607) (lf 6863008537417445982238) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 7748308125674411048968) (lf 135804653068487) (lf 135804653068487)) (node (lf 13946306041455445885018) (lf 9002956946363166375958) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 990895282853224588) (lf 1135002771930857507) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341815) (lf 9298122900026426048596) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 738667307118837772) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 9224471005331995918372) (lf 3482023) (lf 3482023))) (node (node (lf 89462576903014139050622984) (lf 7600770206279531741200) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7896134315035445444742) (lf 1062927586042937358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136355549839560) (lf 945833992576516110) (lf 136355549839560) (lf 136355549839560)) (lf 3522857)))) (node (node (node (node (lf 106662426886276) (lf 3375425) (lf 106662426886276) (lf 106662426886276)) (node (lf 6789194545579406164104) (lf 9298059812248247402512) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 88520752578582) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 909835985910022158) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 25840603766799) (lf 3375473) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686377) (lf 7822230220953321111580) (lf 16174686377) (lf 16174686377)) (node (lf 8929188018558074372242) (lf 115462278226002) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 135253487173652) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 711652306357305368) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639513) (lf 8043744273325080887326) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 9002758780282980319240) (lf 16711885013) (lf 16711885013)) (node (lf 68727732019261) (lf 945864778902454298) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270367) (lf 954875276826345507) (lf 270367) (lf 270367)) (node (lf 516157) (lf 1098953083653988360) (lf 516157) (lf 516157)) (node (lf 17114587295) (lf 9002758782482003574796) (lf 17114587295) (lf 17114587295)) (node (lf 3522833) (lf 9224471006431507546150) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3260743) (lf 1122313) (lf 1122313)) (node (lf 11879686285) (lf 7822176175558769311768) (lf 11879686285) (lf 11879686285)) (node (lf 8707854109071898132620) (lf 1157562553255018518) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16174932143) (lf 9076861011850404134926) (lf 16174932143) (lf 16174932143))) (node (node (lf 927837190414786694) (lf 3342711) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 133053390700690) (lf 7527172387765978988572) (lf 133053390700690) (lf 133053390700690)) (node (lf 120960776315090) (lf 5239505895649074839560) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204310192311) (lf 1098960780235325462) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119309428007063) (lf 1116978477548199964) (lf 119309428007063) (lf 119309428007063)) (node (lf 1414197357364871227) (lf 9297996778346138517550) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 138003407855819) (lf 9224434961141814099976) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243728959) (lf 1126029657402867738) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 99517413531813) (lf 1135024762163740707) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548449) (lf 141300801306636) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 9076861010750892507148) (lf 2105565) (lf 2105565)) (node (lf 3195163) (lf 1099008065007419500) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7379454317793767399558) (lf 3277139) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1360121175547961358) (lf 8043699234030272217112) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14966972619) (lf 137449758998554) (lf 14966972619) (lf 14966972619)) (node (lf 16846332147) (lf 91262015455252) (lf 16846332147) (lf 16846332147))) (node (node (lf 6493974569610265067656) (lf 3391869) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1499191) (lf 7379454321087469649950) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 9076437670186895654920) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812229816) (lf 9224119716864478986262) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404368998033204142090) (lf 981877083783626787) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8389107757) (lf 8043708259921224646714) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 891789696731086860) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 945866983428735012) (lf 3162371) (lf 3162371))) (node (node (lf 100617059377319) (lf 6420169578360718196752) (lf 100617059377319) (lf 100617059377319)) (node (lf 21743960136) (lf 891801246435426318) (lf 21743960136) (lf 21743960136)) (node (lf 1876133) (lf 6124994650483552600078) (lf 1876133) (lf 1876133)) (lf 3309861))) (node (node (node (lf 9887797112474236461066) (lf 3473761) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288719377) (lf 9371657643955939688476) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 1157540564095877158) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 891803990382395412) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 30238650343447) (lf 702640709056036880) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282290327) (lf 7527109338470707314718) (lf 12282290327) (lf 12282290327)) (node (lf 8191327264458147414166) (lf 891787497707880456) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204713140467) (lf 747687700647411738) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 34636696870935) (lf 981883680853491747) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309039) (lf 88520216551438) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 945832893064888332) (lf 6376087583) (lf 6376087583)) (node (lf 3211529) (lf 8707755006783841157158) (lf 3211529) (lf 3211529))) (node (node (lf 10920724719606218129416) (lf 7822176171160722800656) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1646665) (lf 1125988427059118094) (lf 1646665) (lf 1646665)) (node (lf 136355549610152) (lf 1125977980355690510) (lf 136355549610152) (lf 136355549610152)) (lf 3522861)))) (node (node (node (node (lf 90169349832837) (lf 3506497) (lf 90169349832837) (lf 90169349832837)) (node (lf 1425580) (lf 6198808653873847435288) (lf 1425580) (lf 1425580)) (node (lf 6241755149) (lf 1157516373765963798) (lf 6241755149) (lf 6241755149)) (node (lf 132507057627309) (lf 9076689875064563744782) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43432789794827) (lf 3506545) (lf 43432789794827) (lf 43432789794827)) (node (lf 16308953269) (lf 7379517370382741323804) (lf 16308953269) (lf 16308953269)) (node (lf 5973385299) (lf 134153975898228) (lf 5973385299) (lf 5973385299)) (node (lf 69826975031351) (lf 1108000964973576212) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13745439023113) (lf 981891931351760920) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 9371927861033094037534) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 8707754990291166740488) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419772) (lf 1126008766681628698) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319071) (lf 1135019264605519907) (lf 1319071) (lf 1319071)) (node (lf 499761) (lf 1125988426656464904) (lf 499761) (lf 499761)) (node (lf 761945) (lf 8707754992490189996044) (lf 761945) (lf 761945)) (node (lf 3326229) (lf 1098989373041311814) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218149) (lf 7379508360984463310872) (lf 15906218149) (lf 15906218149)) (node (lf 52232104501263) (lf 108862456250394) (lf 52232104501263) (lf 52232104501263)) (node (lf 16107815086) (lf 9224480000436622770190) (lf 16107815086) (lf 16107815086))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 9150485866255372320796) (lf 64324987297813) (lf 64324987297813)) (node (lf 134155184308437) (lf 7748263089678137262088) (lf 134155184308437) (lf 134155184308437)) (node (lf 1144050661371592886) (lf 7305649325995941199894) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7969822190145161576584) (lf 878304192522305566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845873339) (lf 8043618184630142189620) (lf 16845873339) (lf 16845873339)) (node (lf 1126021967399051466) (lf 5534662810227242549260) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 14093889002893308837950) (lf 7305658340891777351716) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 125906229502117) (lf 1135026961187029027) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105529) (lf 1107974028415385612) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 78067070566414) (lf 1777825) (lf 1777825)) (node (lf 3375389) (lf 1126035160329830518) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1812062219) (lf 3539285) (lf 1812062219) (lf 1812062219)) (node (lf 1450159) (lf 6420178592157042720796) (lf 1450159) (lf 1450159)) (node (lf 14966972559) (lf 1157516374705487908) (lf 14966972559) (lf 14966972559)) (node (lf 16577880275) (lf 129749620047892) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237139) (lf 3506557) (lf 1237139) (lf 1237139)) (node (lf 65424633159703) (lf 9371720695450234617886) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 891787497707831304) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979451) (lf 9002902903167637831702) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15944730714125) (lf 1080958476085461027) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 1098955282677137420) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 1126010968523882532) (lf 3227907) (lf 3227907))) (node (node (lf 100066833784966) (lf 7600761199080276983824) (lf 100066833784966) (lf 100066833784966)) (node (lf 1468220762757857351) (lf 111061480095758) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16712081637) (lf 8707538820807587446798) (lf 16712081637) (lf 16712081637)) (lf 3227943))) (node (node (node (lf 95118293082253) (lf 3162467) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703085) (lf 8043537106642709839900) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 1125991177113255974) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 1098969576328445972) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252030385236410391) (lf 774698303698001936) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 135801968320663) (lf 8043618172535514284062) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1098953083653931016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578857147) (lf 1062939679260966938) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 52231030431771) (lf 963870381587218467) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341871) (lf 725156514947497992) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 1125976880844062732) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 945866983562952742) (lf 3178765) (lf 3178765))) (node (node (lf 11342766245) (lf 7379508356586416799760) (lf 11342766245) (lf 11342766245)) (node (lf 5436416009) (lf 90170758299668) (lf 5436416009) (lf 5436416009)) (node (lf 62129722712141) (lf 7748371179367729233934) (lf 62129722712141) (lf 62129722712141)) (lf 3457327))))) (node (node (node (node (node (lf 17314365450) (lf 3408183) (lf 17314365450) (lf 17314365450)) (node (lf 97318121808009) (lf 8043618164838932889616) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 13557309460) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930605) (lf 7305658328797149446158) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918820095555379332) (lf 3342691) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702697) (lf 9297933718055750565916) (lf 11879702697) (lf 11879702697)) (node (lf 185823237144659) (lf 1062958374515998790) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664461493) (lf 1062958370958917652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782161559) (lf 954842291477176336) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 7600959365160463040542) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 7748371176069194350600) (lf 5973286937) (lf 5973286937)) (node (lf 1135045111048782010) (lf 111061814788122) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 122606218043535) (lf 1144014369366392867) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 738678858701897736) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 8707601870102859120652) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 8707809049979369701414) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723173) (lf 6862900447727854010392) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629963) (lf 945844442500841494) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399366860) (lf 1107996568537972750) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 9961593105863934074890) (lf 3277173) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16308986039) (lf 7822257242551085383708) (lf 16308986039) (lf 16308986039)) (node (lf 7852466261) (lf 137452510519418) (lf 7852466261) (lf 7852466261)) (node (lf 140204444672243) (lf 1126034055449444372) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 48929945329673) (lf 900805692213190684) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622825) (lf 8043618178033072422952) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905947) (lf 1126010966644834312) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445872513900345131228) (lf 137452510461978) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 981901273039798307) (lf 319523) (lf 319523)) (node (lf 1564861) (lf 738678858970333196) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1107996568403755020) (lf 1827037) (lf 1827037)) (node (lf 3375385) (lf 9224317901636362715206) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110510650499205) (lf 3539277) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884133) (lf 8043618169236979400728) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448523) (lf 17248632858) (lf 14027448523) (lf 14027448523)) (node (lf 1657395039200477232) (lf 111060740915220) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 82209907356971112272592904) (lf 3187075) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443187381) (lf 8043744272225569259548) (lf 16443187381) (lf 16443187381)) (node (lf 65426915254295) (lf 639585915219591176) (lf 65426915254295) (lf 65426915254295)) (node (lf 113643749955258445950812216) (lf 9076536757075279380502) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50029725442059) (lf 981871586225446942) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094124077) (lf 8043618185729653817398) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 7748272099076415275020) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 9076545771971115532324) (lf 1056893) (lf 1056893))) (node (node (lf 1026919682631049348) (lf 5829855753602429288464) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630403) (lf 141296773840910) (lf 1630403) (lf 1630403)) (node (lf 23757406242) (lf 945833992576466958) (lf 23757406242) (lf 23757406242)) (node (lf 3522845) (lf 9224471030620763357266) (lf 3522845) (lf 3522845)))) (node (node (node (lf 42333143932939) (lf 3391835) (lf 42333143932939) (lf 42333143932939)) (node (lf 12819226767) (lf 7600770212876601507868) (lf 12819226767) (lf 12819226767)) (node (lf 5436448841) (lf 1098968479837356068) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 891802890870751252) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 3473791) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639143) (lf 7379508364282998194206) (lf 12416639143) (lf 12416639143)) (node (lf 135804116164807) (lf 1125974681820758024) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243630651) (lf 1107996569074843670) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 85837127663781805736230924) (lf 954870335063883822) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12684992669) (lf 9298140910026889052236) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 7748308127873434304524) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 9003074047650059616292) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 6641539514444890226704) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393167559) (lf 1157540562485264398) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081577) (lf 747675606019424270) (lf 16712081577) (lf 16712081577)) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 7896107262643771342864) (lf 11342749833) (lf 11342749833)) (node (lf 113263389532354) (lf 134151224066068) (lf 113263389532354) (lf 113263389532354)) (node (lf 13429788193594314407980) (lf 9002758783581515202574) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 8043564128240474112028) (lf 11879686289) (lf 11879686289)) (node (lf 120410819158163) (lf 1157560357452955718) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513076) (lf 115462277578772) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6715326495144419672198) (lf 1116971880478433296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120639541) (lf 8043708244528061857822) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 909818393321062408) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084829) (lf 1107976775717404698) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 999903581619609742) (lf 981891933633462330) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819226783) (lf 945844441561317384) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 909818393589497868) (lf 14967038111) (lf 14967038111)) (node (lf 3440913) (lf 9003074048749571244070) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865974057410572) (lf 6641584554839210524696) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1062970472298815690) (lf 1098966829831716886) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135037413527748780) (lf 9076743918260092289038) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 113811198828687) (lf 3252619) (lf 113811198828687) (lf 113811198828687)) (node (lf 133053390700724) (lf 9150422815860589019164) (lf 133053390700724) (lf 133053390700724)) (node (lf 134704738771155) (lf 1099008062255956076) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672183) (lf 111060740947990) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107194376) (lf 981870486713819164) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67624059232283) (lf 8043699245025388494892) (lf 67624059232283) (lf 67624059232283)) (node (lf 121510733439179) (lf 9224317867551502254088) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872510601273245884) (lf 1126015363751493658) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1315075283132653602) (lf 1144030862041055267) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 2105535) (lf 747674512614801420) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 9076743917160580661260) (lf 1826977) (lf 1826977)) (node (lf 3490073) (lf 1062964974337228882) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379382255801213173892) (lf 3162451) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142112670088899641358) (lf 8855337958876459368472) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609439695047) (lf 134151224066074) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974449) (lf 1107967979624251412) (lf 1974449) (lf 1974449))) (node (node (lf 79724190736521) (lf 3309947) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 9371927859933582409756) (lf 134702591025317) (lf 134702591025317)) (node (lf 65427317907527) (lf 7748272096877392019464) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130745) (lf 8707610882799672016918) (lf 16712130745) (lf 16712130745))) (node (node (lf 50031738740763) (lf 918826688060915747) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 8043744286519220420662) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 675616911396077580) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 8707755005684329529380) (lf 2105597) (lf 2105597))) (node (node (lf 1324083581899038754) (lf 8043465042451602014224) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 178126521466952) (lf 747675612126429198) (lf 178126521466952) (lf 178126521466952)) (node (lf 16242213058) (lf 1125977980355641358) (lf 16242213058) (lf 16242213058)) (lf 3195173))) (node (node (node (lf 42334217707533) (lf 3375457) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 8855148809891132719132) (lf 1450033) (lf 1450033)) (node (lf 7583965201) (lf 111061815795750) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 1098968476816801812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243039680132481045) (lf 107212987195422) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 135802102669479) (lf 7896026205547059920926) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 8707538817509052563464) (lf 122609976533143) (lf 122609976533143)) (node (lf 13946306041455445884986) (lf 9224317875248083648534) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 990895282853224588) (lf 918833285130780707) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341807) (lf 9372081016405773746266) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 747674506507796492) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 9224480012531250675748) (lf 3514795) (lf 3514795))) (node (node (lf 10920724719606218145828) (lf 7895918111459421437968) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 927851487757353094) (lf 1098966829294845966) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136355549839528) (lf 1062927584632979470) (lf 136355549839528) (lf 136355549839528)) (lf 3375405)))) (node (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 12550791341) (lf 8043708236831480463376) (lf 12550791341) (lf 12550791341)) (node (lf 7315529805) (lf 141297310711830) (lf 7315529805) (lf 7315529805)) (node (lf 132507057823917) (lf 7748524301755060109326) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43432789811215) (lf 3408241) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686353) (lf 8043591149838238384156) (lf 16174686353) (lf 16174686353)) (node (lf 8929206032956583854226) (lf 141301338685522) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827109511255) (lf 137452510461972) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7896026205551489900678) (lf 954846689523687448) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 8855419026968287068190) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 9224119709167897591816) (lf 14564368537) (lf 14564368537)) (node (lf 68727329366109) (lf 1062958370958917658) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270365) (lf 981896874993221667) (lf 270365) (lf 270365)) (node (lf 516153) (lf 1098966828892192776) (lf 516153) (lf 516153)) (node (lf 778333) (lf 9224119711366920847372) (lf 778333) (lf 778333)) (node (lf 3178773) (lf 9224480013630762303526) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3293511) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906250925) (lf 8043537104443686584344) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472097464460) (lf 90170758299674) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114456239) (lf 9224434964440348983310) (lf 17114456239) (lf 17114456239))) (node (node (lf 927837191354318991) (lf 3375481) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1482805) (lf 7822320292945868685340) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716114) (lf 6124949611188743929864) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050661371822294) (lf 1107967979624284182) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 828750302635278472) (lf 1134992876326117404) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11585104751533025091610) (lf 9371783754641110941742) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224371956933029675210) (lf 9076897037348888281096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093889002893577470014) (lf 1108019656671526938) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 95119098552453) (lf 1144031961552699427) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105533) (lf 945844441829752844) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 9224434963340837355532) (lf 1810593) (lf 1810593)) (node (lf 3244315) (lf 1108015264262176876) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7379454317793767399556) (lf 3293523) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1360121175480778766) (lf 8043735262827291246616) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 13893197967) (lf 747687700647411745) (lf 13893197967) (lf 13893197967)) (node (lf 16443662547) (lf 108856348983316) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424767508519) (lf 8043537107742221467678) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 9224011622776840503304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 909835986446893078) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426366930954) (lf 918828887084204067) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107741) (lf 8043735281518988918842) (lf 8389107741) (lf 8389107741)) (node (lf 14832853205) (lf 111060069810188) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 1062960573740580900) (lf 3187075) (lf 3187075))) (node (node (lf 819750800968704134) (lf 6641530507245635469328) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 21743960140) (lf 891790800202547214) (lf 21743960140) (lf 21743960140)) (node (lf 16443613413) (lf 7305586271203111387150) (lf 16443613413) (lf 16443613413)) (lf 3326245))) (node (node (node (lf 9887797121270329483274) (lf 3490145) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7583703087) (lf 6641584557038233780252) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 1062940782329954342) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 111061814788116) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 47830836387863) (lf 878287698908119056) (lf 47830836387863) (lf 47830836387863)) (node (lf 16577388711) (lf 7600896314765679738910) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002144061571222) (lf 111059801423880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067229371) (lf 891802890870751258) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 52228882915351) (lf 1135006070465789987) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309023) (lf 10805583892) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 1062926485121351692) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 9002902911963730853926) (lf 3293449) (lf 3293449))) (node (node (lf 97318121824421) (lf 8043537100045640073232) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436416071) (lf 1157562552718147598) (lf 5436416071) (lf 5436416071)) (node (lf 8255283307) (lf 6125057700878335901710) (lf 8255283307) (lf 8255283307)) (lf 3359023)))) (node (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 1523884) (lf 6862891440528599253016) (lf 1523884) (lf 1523884)) (node (lf 7315496973) (lf 891801246972297238) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590605) (lf 9224263827654508593166) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43433863536651) (lf 3539313) (lf 43433863536651) (lf 43433863536651)) (node (lf 12550840467) (lf 8043600157037493141532) (lf 12550840467) (lf 12550840467)) (node (lf 6241820755) (lf 141303620386932) (lf 6241820755) (lf 6241820755)) (node (lf 1684415537923154006) (lf 1126015363751493652) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 31337759301653) (lf 1134990677302861848) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622761) (lf 7379508369780556333096) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 945866981549686792) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 115462277578778) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319069) (lf 1144026463994478627) (lf 1319069) (lf 1319069)) (node (lf 466993) (lf 725157614727577612) (lf 466993) (lf 466993)) (node (lf 761937) (lf 9224263826554996965388) (lf 761937) (lf 761937)) (node (lf 3211543) (lf 1107996572296069190) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1188972293469110281) (lf 3375437) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12684992653) (lf 7822230218754297856024) (lf 12684992653) (lf 12684992653)) (node (lf 12322848423588720590862) (lf 141300532297754) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139654084542638) (lf 82465117093908) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 26939175854093) (lf 3473785) (lf 26939175854093) (lf 26939175854093)) (node (lf 11363464596172608667668) (lf 7822338307344378200092) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1761367) (lf 8707493781512778776584) (lf 1761367) (lf 1761367)) (node (lf 1144050111280234678) (lf 909817294748942358) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 972878685320454280) (lf 918821190502735902) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564859) (lf 7822320306140008218676) (lf 1564859) (lf 1564859)) (node (lf 1126020867820241098) (lf 6051171644292049518604) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17114816759) (lf 909818395200110628) (lf 17114816759) (lf 17114816759))) (node (node (lf 810742502202318980) (lf 1144034160575987747) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1450145) (lf 1125988426924900364) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 738668406630416398) (lf 2105553) (lf 2105553)) (node (lf 3391773) (lf 9003074072938827055186) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1197971795471335435) (lf 3359063) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 11879702695) (lf 6641539521041959993372) (lf 11879702695) (lf 11879702695)) (node (lf 8191291231262545068174) (lf 891802896977936420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023667) (lf 134148203429908) (lf 2023667) (lf 2023667))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 11437260579666835849238) (lf 6862972508620426952734) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 135804250415303) (lf 111059801374728) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732002907) (lf 9224263832052555104278) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 51129237069845) (lf 1116987273641295907) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091067) (lf 9298140900131284402234) (lf 16980091067) (lf 16980091067)) (node (lf 14832804045) (lf 1125976880844013580) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 8707809048879858073636) (lf 3260675) (lf 3260675))) (node (node (lf 100067236438150) (lf 7822122127965194256400) (lf 100067236438150) (lf 100067236438150)) (node (lf 1468220762757857351) (lf 111060204920846) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16175112393) (lf 9002686725987477143566) (lf 16175112393) (lf 16175112393)) (lf 3260711))) (node (node (node (lf 112711552868493) (lf 3195235) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670225) (lf 6862963500321660567580) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 1157562554328760358) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 1107976775717404692) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252047977422454807) (lf 783705503086960656) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 9076653869361651826838) (lf 8855274911780210950174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1107960283042889736) (lf 1777753) (lf 1777753)) (node (lf 140204578660539) (lf 1098968476816801818) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 34636696838159) (lf 981884780365135907) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341855) (lf 725157614459142152) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 6125057699778824273932) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 1062960573874798630) (lf 3244301) (lf 3244301))) (node (node (lf 11879653543) (lf 7822230214356251344912) (lf 11879653543) (lf 11879653543)) (node (lf 5973286921) (lf 141298250317844) (lf 5973286921) (lf 5973286921)) (node (lf 68726792478797) (lf 8707601871202370748430) (lf 68726792478797) (lf 68726792478797)) (lf 3506479))))) (node (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 11879653541) (lf 7527172381168909221904) (lf 11879653541) (lf 11879653541)) (node (lf 14027399305) (lf 115459526115348) (lf 14027399305) (lf 14027399305)) (node (lf 62129722466349) (lf 909818393723715598) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891648401540) (lf 3457387) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702673) (lf 6715398554930970476572) (lf 11879702673) (lf 11879702673)) (node (lf 185823505580115) (lf 1157554859894734918) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664330421) (lf 1098987168514752532) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 963849490866135056) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639543) (lf 8043681222930297585694) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 8707601867903835865096) (lf 8120901657) (lf 8120901657)) (node (lf 1144052310303523002) (lf 945847186716147738) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 855771900802154638) (lf 954865381221548067) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819292335) (lf 747686057956655112) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 9076536751577721241612) (lf 14967070879) (lf 14967070879)) (node (lf 3326223) (lf 9002956955159259398182) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 7379409281792660979736) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 945838393777602582) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399366828) (lf 1126010967047487502) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9961593105864873598986) (lf 3309941) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16308953235) (lf 7896044218846057807900) (lf 16308953235) (lf 16308953235)) (node (lf 7852499029) (lf 141304023040122) (lf 7852499029) (lf 7852499029)) (node (lf 136905775538391) (lf 1126035154961088532) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 84626873552489231146975240) (lf 918820090991108124) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16711622809) (lf 7822320299542938452008) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195803) (lf 8707809033486695284744) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513900345131196) (lf 1062964968028782618) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 981901280086278228) (lf 1351717) (lf 1351717)) (node (lf 1564857) (lf 1157515273583230988) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 1126010966913269772) (lf 1827033) (lf 1827033)) (node (lf 3408153) (lf 9003074066341757288518) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001325701) (lf 3359055) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 7822320290746845429784) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 115459526115354) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188794928) (lf 945838390622994452) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849072140) (lf 3219847) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058213) (lf 8855419025868775440412) (lf 12685058213) (lf 12685058213)) (node (lf 65426781003847) (lf 6124958618387998687240) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259286072) (lf 9224110709665224228886) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 50031738724379) (lf 981891931754414110) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 7896134305132256542774) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 8707502790911056789516) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 9224119724561060380708) (lf 1056889) (lf 1056889))) (node (node (lf 1368103) (lf 6862873421732043227152) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 738678859104550926) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1062927584632930318) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 9224480037820018114642) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42334217674763) (lf 3473755) (lf 42334217674763) (lf 42334217674763)) (node (lf 1564847) (lf 7822131141761518780444) (lf 1564847) (lf 1564847)) (node (lf 7583965261) (lf 1125990077601628196) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 111061680554004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 3506559) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639127) (lf 7822230222052832739358) (lf 12416639127) (lf 12416639127)) (node (lf 118211661586583) (lf 6051207670890045292552) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243499579) (lf 1126010967584358422) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 103364831715468) (lf 963865983540641827) (lf 103364831715468) (lf 103364831715468)) (node (lf 16980091053) (lf 8043744303011894837332) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 8707538819708075819020) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 9076861023945032040484) (lf 3416479) (lf 3416479))) (node (node (lf 31338833174537) (lf 6862900443329807499280) (lf 31338833174537) (lf 31338833174537)) (node (lf 118211393151111) (lf 1062927584633036814) (lf 118211393151111) (lf 118211393151111)) (node (lf 16174882985) (lf 891790796242763790) (lf 16174882985) (lf 16174882985)) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 11879653513) (lf 8043681215233716191248) (lf 11879653513) (lf 11879653513)) (node (lf 119860459299010) (lf 134149076582420) (lf 119860459299010) (lf 119860459299010)) (node (lf 13429734148749316948012) (lf 9076545759876487626766) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 17043571204107) (lf 3309933) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174686381) (lf 6862999529118679597084) (lf 16174686381) (lf 16174686381)) (node (lf 120410953375891) (lf 1126008769299300422) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150688575524852891828) (lf 129755928952852) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7895918115861830975622) (lf 1134986279256350736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 7896161313535881281566) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 7748380183268449107976) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084797) (lf 1125991174495322138) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8191210140627843072142) (lf 954873077803057187) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 1062924286098153480) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 7748380185467472363532) (lf 17114587343) (lf 17114587343)) (node (lf 3457297) (lf 9224434977634488516646) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 6862945483724127797272) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280989769868) (lf 1157560354231730198) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114734799) (lf 9224317870850037137422) (lf 17114734799) (lf 17114734799))) (node (node (lf 783713206245908614) (lf 3277175) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 133053122248850) (lf 9297996768450533867548) (lf 133053122248850) (lf 133053122248850)) (node (lf 134705007206611) (lf 1126029660020228204) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775308983) (lf 945838390623027222) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 101715094462601) (lf 981891931620196380) (lf 101715094462601) (lf 101715094462601)) (node (lf 67624193450011) (lf 7379508373079091216430) (lf 67624193450011) (lf 67624193450011)) (node (lf 122610245066955) (lf 9003074032256896827400) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 1099008059235991578) (lf 2089087) (lf 2089087))) (node (node (lf 1315079681179164706) (lf 981902372551442467) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1548473) (lf 891801246301208588) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 9224317869750525509644) (lf 1810649) (lf 1810649)) (node (lf 3522841) (lf 1098993771356258386) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7379454313395251101828) (lf 3195219) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1360121175547961382) (lf 9371846792941266337816) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 13893198023) (lf 135250735710234) (lf 13893198023) (lf 13893198023)) (node (lf 16174948529) (lf 1125982378402168852) (lf 16174948529) (lf 16174948529))) (node (node (lf 97316510998665) (lf 3342715) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702859460773) (lf 9372080982320913285148) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641372183) (lf 8707502788712033533960) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 9002758787979561713686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738707979) (lf 954855485616750627) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107765) (lf 8043681238323460374586) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 76967558938636) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 9002902910864219226148) (lf 2105593) (lf 2105593))) (node (node (lf 1324087979945549858) (lf 5829873768000938803216) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 178126521466952) (lf 1157516373229092878) (lf 178126521466952) (lf 178126521466952)) (node (lf 1941733) (lf 675618011176157198) (lf 1941733) (lf 1941733)) (lf 3227941))) (node (node (node (lf 42334217805837) (lf 3408225) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719405) (lf 9150296715071022415900) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 141300801519654) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768852) (lf 1107975676205760532) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1243039680132513813) (lf 119859854393379) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819292327) (lf 8043600158137004769310) (lf 12819292327) (lf 12819292327)) (node (lf 135804116066455) (lf 738665108095582216) (lf 135804116066455) (lf 135804116066455)) (node (lf 13946297033705294348346) (lf 9003074039953478221846) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1302559) (lf 954862082686615587) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 88519813898248) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 891789696731136012) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 909835987520634918) (lf 3547567) (lf 3547567))) (node (node (lf 10920688686960707141640) (lf 8043492064049366286352) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 963880284776317062) (lf 1107974028549603342) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131956697792680) (lf 1098956382188814350) (lf 131956697792680) (lf 131956697792680)) (lf 3391789)))) (node (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 12483674284) (lf 8043744265628499492880) (lf 12483674284) (lf 12483674284)) (node (lf 5436448781) (lf 738678859641421846) (lf 5436448781) (lf 5436448781)) (node (lf 139104396091597) (lf 8707754993589701623822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43433863553039) (lf 3457393) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550856885) (lf 9297969746852769595420) (lf 12550856885) (lf 12550856885)) (node (lf 8929206034056095482002) (lf 129755929387116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827109511223) (lf 1062964968028782612) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7896026205551422750854) (lf 963853888912646168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639145) (lf 9150566932148176764958) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 909835985507368968) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366077) (lf 1098987168514752538) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270361) (lf 1080976068271767587) (lf 270361) (lf 270361)) (node (lf 516145) (lf 1098953084527083528) (lf 516145) (lf 516145)) (node (lf 778329) (lf 909835985775804428) (lf 778329) (lf 778329)) (node (lf 3277077) (lf 945866985710436422) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992677) (lf 7379472332187444281368) (lf 12684992677) (lf 12684992677)) (node (lf 1062970472298815628) (lf 91270269943834) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 17047617742) (lf 9076897040647423164430) (lf 17047617742) (lf 17047617742))) (node (node (lf 927837191354310790) (lf 3408249) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 33538661720085) (lf 7896107269240841109532) (lf 33538661720085) (lf 33538661720085)) (node (lf 134154915848402) (lf 7305541231908302716936) (lf 134154915848402) (lf 134154915848402)) (node (lf 1144050661371822262) (lf 1125982378402201622) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 972865490711134344) (lf 783713199668355102) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1548475) (lf 7600959373956556062766) (lf 1548475) (lf 1548475)) (node (lf 999920078253867210) (lf 9224470989938833129480) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 115457138711704186634616894) (lf 1126034055449444378) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905692598437) (lf 1080983764853276707) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515697) (lf 1157540562351046668) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 9224470992137856385036) (lf 1777873) (lf 1777873)) (node (lf 3277083) (lf 1126029662771691628) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1006739467) (lf 3342675) (lf 1006739467) (lf 1006739467)) (node (lf 11879702695) (lf 6198817663272125448220) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 747687708901818404) (lf 14966972615) (lf 14966972615)) (node (lf 2007283) (lf 13556203540) (lf 2007283) (lf 2007283))) (node (node (lf 7674638256168252850312) (lf 3441021) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638307581975) (lf 6862963501421172195358) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 74768535683080) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979499) (lf 7748524306153106620438) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 10404369013426501148682) (lf 954857684640038947) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685107381) (lf 8043744288718243676218) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 945832893064839180) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 1098989370759610404) (lf 3195139) (lf 3195139))) (node (node (lf 100067236446375) (lf 6862891436130552741904) (lf 100067236446375) (lf 100067236446375)) (node (lf 1630279) (lf 1157533965415399438) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 909809597630562318) (lf 15906676901) (lf 15906676901)) (lf 3162407))) (node (node (node (lf 9887797121271134789642) (lf 3514795) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3288703017) (lf 6862945485923151052828) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 1098969579348983846) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576213) (lf 945847186716147732) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832447000599) (lf 711647908310794256) (lf 47832447000599) (lf 47832447000599)) (node (lf 16577388695) (lf 7822257243650597011486) (lf 16577388695) (lf 16577388695)) (node (lf 9076770979996205891734) (lf 945830694041632776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067032763) (lf 111061680554010) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870927) (lf 954863182198259747) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341879) (lf 134151224172660) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 1098955282677186572) (lf 8523604055) (lf 8523604055)) (node (lf 3358987) (lf 9076689888258703278118) (lf 3358987) (lf 3358987))) (node (node (lf 101716168335525) (lf 7379472327789397770256) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973286983) (lf 88520752545812) (lf 5973286983) (lf 5973286983)) (node (lf 199019792793707) (lf 7305649321597894688782) (lf 199019792793707) (lf 199019792793707)) (lf 3408175)))) (node (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 1523886) (lf 7379400274593406222360) (lf 1523886) (lf 1523886)) (node (lf 12249124504285802504204) (lf 1157533965952270358) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127590573) (lf 945866981952339982) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863667727) (lf 3178869) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308986037) (lf 7379535384781250838556) (lf 16308986037) (lf 16308986037)) (node (lf 7852433491) (lf 135253487526006) (lf 7852433491) (lf 7852433491)) (node (lf 1684415537923153974) (lf 1099008059235991572) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 48929945346069) (lf 711654505380560924) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 7822230227550390878248) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978131) (lf 1062960571861532680) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672121417788) (lf 129755928952858) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319065) (lf 954876376337989667) (lf 1319065) (lf 1319065)) (node (lf 1056825) (lf 88520081440780) (lf 1056825) (lf 1056825)) (node (lf 1056857) (lf 945866981818122252) (lf 1056857) (lf 1056857)) (node (lf 3277079) (lf 1126010970805583942) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188989886728896521) (lf 3391821) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 15906349229) (lf 9297969744653746339864) (lf 15906349229) (lf 15906349229)) (node (lf 1504253957957607438) (lf 13556260890) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 17047339182) (lf 738672804676943892) (lf 17047339182) (lf 17047339182))) (node (node (lf 44531361882121) (lf 3506553) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716799950966136868) (lf 8043699236229295472668) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48934106587159) (lf 9002641686692668473352) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 7748371183765775745046) (lf 2039929) (lf 2039929))) (node (node (lf 17044376608779) (lf 927828389891694622) (lf 17044376608779) (lf 17044376608779)) (node (lf 16845889723) (lf 7822338320538517733428) (lf 16845889723) (lf 16845889723)) (node (lf 1126021967331868874) (lf 6124958620587021942796) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114783967) (lf 7748380198661611896868) (lf 17114783967) (lf 17114783967))) (node (node (lf 1026919682631073957) (lf 1135039055815114787) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105521) (lf 88520215658510) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 747675606019375118) (lf 1712289) (lf 1712289)) (node (lf 3440925) (lf 9076861049233799479378) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 6862900449926877265948) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 111061681578020) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 135247849275412) (lf 16846315731) (lf 16846315731))) (node (node (lf 1728659) (lf 3359103) (lf 1728659) (lf 1728659)) (node (lf 11437512784544570728486) (lf 7379481342685233922078) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 122609976631495) (lf 945830694041583624) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732002875) (lf 945866982489210902) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 33537051025421) (lf 1135001672419213347) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058221) (lf 9371927876426256826426) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 675616911664529420) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 9002956954059747770404) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 8043483056850111528976) (lf 1384489) (lf 1384489)) (node (lf 179225630408775) (lf 141300801323022) (lf 179225630408775) (lf 179225630408775)) (node (lf 16175112361) (lf 9076473702282449567758) (lf 16175112361) (lf 16175112361)) (lf 3309863))) (node (node (node (lf 112711552835717) (lf 3228003) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703081) (lf 7379472334386467536924) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 111063963279430) (lf 16174948497) (lf 16174948497)) (node (lf 136905641205941) (lf 1125991174495322132) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1252047979033067543) (lf 900799095143424016) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1515577) (lf 9150422816960100646942) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 1125974681820807176) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663513306) (lf 1107975676205760538) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 86441664369572614550798350) (lf 981891933365026870) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325111) (lf 88519813005320) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 7305649320498383061004) (lf 8523603999) (lf 8523603999)) (node (lf 3293453) (lf 1098989370893828134) (lf 3293453) (lf 3293453))) (node (node (lf 101716168335497) (lf 7379517363785671557136) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101460473106039095304) (lf 91270269943828) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 68726792478765) (lf 9002749776382260445198) (lf 68726792478765) (lf 68726792478765)) (lf 3375413))))) (node (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 7600959357463881646096) (lf 101716168319113) (lf 101716168319113)) (node (lf 972891882211819656) (lf 129753177489428) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68726792233005) (lf 7748380186566983991310) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828892453732493) (lf 3539307) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686383) (lf 6862972507520915324956) (lf 16174686383) (lf 16174686383)) (node (lf 185823505596499) (lf 1098987171535028294) (lf 185823505596499) (lf 185823505596499)) (node (lf 134705544077493) (lf 1107994367903711252) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782210711) (lf 981863889644052496) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 7822338308443889827870) (lf 3825639465) (lf 3825639465)) (node (lf 14564384981) (lf 9076536749378697986056) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 1062940778772611098) (lf 2072701) (lf 2072701))) (node (node (lf 999887088878010510) (lf 963872580610506787) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12819292319) (lf 891801246032773128) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 9224110704167666089996) (lf 14967038159) (lf 14967038159)) (node (lf 3375377) (lf 9076743931454231822374) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 11068316686594672459788) (lf 7822131139562495524888) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130305886871693) (lf 1157540563022135318) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994217999302828) (lf 8707809036785230168078) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 96217938927759) (lf 3342709) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308986003) (lf 8043618171436002656284) (lf 16308986003) (lf 16308986003)) (node (lf 7852433429) (lf 1098993768604794962) (lf 7852433429) (lf 7852433429)) (node (lf 136905775538359) (lf 738672804676976662) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 84628054252200188107210772) (lf 954848888546943004) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9150418326558640242840) (lf 8043618180232095678508) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 67626072694811) (lf 9002956938666584981512) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345000124) (lf 1098993765584617498) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078370853) (lf 1117009263874179107) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564849) (lf 747674506507853836) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 8707809035685718540300) (lf 1827025) (lf 1827025)) (node (lf 3424537) (lf 9224434995226674561094) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001391241) (lf 3457359) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709976289488437388) (lf 7896107267041817853976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 141301337702426) (lf 14027448519) (lf 14027448519)) (node (lf 1974509) (lf 1062931982679457812) (lf 1974509) (lf 1974509))) (node (node (lf 82209907429036952849072136) (lf 3244411) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443220149) (lf 9150566931048665137180) (lf 16443220149) (lf 16443220149)) (node (lf 47834326425623) (lf 7305550239107557474312) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710125068344) (lf 909818394260586518) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 32437673615371) (lf 1116979577059827742) (lf 32437673615371) (lf 32437673615371)) (node (lf 8389107771) (lf 7896161326730020814902) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 9002650696090946486284) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 909835987386417188) (lf 1056881) (lf 1056881))) (node (node (lf 30239724216359) (lf 7379382255796850196496) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 747675606019481614) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1098956382188765198) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 9076897092324469669996) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957921293) (lf 3539291) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433743) (lf 7895918118056491204636) (lf 1433743) (lf 1433743)) (node (lf 5436448785) (lf 891803996489564198) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 945846087204503572) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1243022086335823893) (lf 3539327) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16577405111) (lf 8043591150937750011934) (lf 16577405111) (lf 16577405111)) (node (lf 135804116164759) (lf 909809597227909128) (lf 135804116164759) (lf 135804116164759)) (node (lf 67627146502203) (lf 8707809041183276679190) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 120958896832669) (lf 981880382318559267) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091037) (lf 8855401042256591503444) (lf 16980091037) (lf 16980091037)) (node (lf 9298154428528259072156) (lf 9002686724887965515788) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3449251) (lf 9076897052742051069988) (lf 3449251) (lf 3449251))) (node (node (lf 26940786647049) (lf 7379409277394614468624) (lf 26940786647049) (lf 26940786647049)) (node (lf 963883583378350274) (lf 1062938032275816462) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16711753897) (lf 111060204077070) (lf 16711753897) (lf 16711753897)) (lf 3506473)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 12416524425) (lf 9150485859658302554128) (lf 12416524425) (lf 12416524425)) (node (lf 119860593516738) (lf 137449758998548) (lf 119860593516738) (lf 119860593516738)) (node (lf 13429788191944845393964) (lf 9224119712466432475150) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 25839664226315) (lf 3285391) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879653521) (lf 7379508363183486566428) (lf 11879653521) (lf 11879653521)) (node (lf 133605092909203) (lf 1157562556476244038) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298262528114529304756) (lf 134153975529492) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7896026205551489900690) (lf 702645107102547992) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8120639529) (lf 8043735266125826129950) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 8707610875103090622472) (lf 14564368585) (lf 14564368585)) (node (lf 68727732019293) (lf 111063962533914) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1318945) (lf 981894675969933347) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 1062938031873163272) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 8707610877302113878028) (lf 14966972575) (lf 14966972575)) (node (lf 3490065) (lf 9076897053841562697766) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686309) (lf 7379454317788934766616) (lf 11879686309) (lf 11879686309)) (node (lf 1062963875027697804) (lf 1125988427595989014) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114734767) (lf 9003074035555431710734) (lf 17114734767) (lf 17114734767))) (node (node (lf 927828394321764486) (lf 3309943) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133053390684306) (lf 9371783744745506291740) (lf 133053390684306) (lf 133053390684306)) (node (lf 1098999269854716114) (lf 1157562559697469558) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310421687) (lf 1062931982679490582) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 119307280507017) (lf 1080949679992365084) (lf 119307280507017) (lf 119307280507017)) (node (lf 1414164371881811994) (lf 8043618181331607306286) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 138003676356811) (lf 9076861008551869251592) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243728991) (lf 1108015258624950298) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1315079681447600162) (lf 1117010363385823267) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1548465) (lf 111061480079372) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 9003074034455920082956) (lf 1810641) (lf 1810641)) (node (lf 3162395) (lf 1126015369120530514) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7379454317793297612932) (lf 3227987) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1360113478899384334) (lf 7822338305145354944536) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 113813078204559) (lf 141303753916442) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 90162369609748) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559497) (lf 3375485) (lf 114910844559497) (lf 114910844559497)) (node (lf 1098981675520925860) (lf 6862945487022662680606) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65427317907479) (lf 9002650693891923230728) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712114361) (lf 9076545764274534137878) (lf 16712114361) (lf 16712114361))) (node (node (lf 10404224882845128286218) (lf 954870334661230632) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094009373) (lf 8043699252721969889338) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 747674506507747340) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 9224263839749136498724) (lf 2105585) (lf 2105585))) (node (node (lf 1324087980348203042) (lf 6198808649475800924176) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 21743894600) (lf 891790796242821134) (lf 21743894600) (lf 21743894600)) (node (lf 2007269) (lf 6051207674188580175886) (lf 2007269) (lf 2007269)) (lf 3260709))) (node (node (node (lf 9887652997286160605194) (lf 3440993) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288719401) (lf 9297870667660967264284) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 945847192018108454) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768820) (lf 1125990074983677972) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1237015) (lf 684626310546522128) (lf 1237015) (lf 1237015)) (node (lf 12819292311) (lf 7379535385880762466334) (lf 12819292311) (lf 12819292311)) (node (lf 9076798002144061571270) (lf 747672307484540936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946306040904549089338) (lf 9224470997635414523926) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 17044242358287) (lf 963869282075574307) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 88520082333708) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 111060069859340) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 7748524314949199642662) (lf 3178761) (lf 3178761))) (node (node (lf 10920724719606218145800) (lf 7379454313390888255504) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 963883583311200390) (lf 1157560353694859278) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136354744303784) (lf 1107963581577773070) (lf 136354744303784) (lf 136354744303784)) (lf 3457325)))) (node (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (node (lf 12483674284) (lf 5829873772398985314328) (lf 12483674284) (lf 12483674284)) (node (lf 7315628109) (lf 747686058896179222) (lf 7315628109) (lf 7315628109)) (node (lf 139104396091565) (lf 9002902898769591320590) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 25840603750411) (lf 3482023) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282405011) (lf 6863008536317934354460) (lf 12282405011) (lf 12282405011)) (node (lf 1744981) (lf 141303083516012) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 1098993765584617492) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1253401) (lf 981868287690563608) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 9298140884738121613342) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 7748524298456525225992) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658419804) (lf 1107994367903711258) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270353) (lf 1117004865827602467) (lf 270353) (lf 270353)) (node (lf 499769) (lf 1107974028146950152) (lf 499769) (lf 499769)) (node (lf 778321) (lf 7748524300655548481548) (lf 778321) (lf 778321)) (node (lf 3293461) (lf 1062960576022282310) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611185293) (lf 7379481339386699038744) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 141298384551962) (lf 1695823) (lf 1695823)) (node (lf 17047617710) (lf 9224470993237368012814) (lf 17047617710) (lf 17047617710))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 64325524299813) (lf 8043681221830785957916) (lf 64325524299813) (lf 64325524299813)) (node (lf 134155184283858) (lf 909804099669688328) (lf 134155184283858) (lf 134155184283858)) (node (lf 1117028513516011702) (lf 6125057705276382412822) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 972878685320454294) (lf 819741997224189982) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16845873339) (lf 7822239241346715402292) (lf 16845873339) (lf 16845873339)) (node (lf 1126021967399051474) (lf 639588114242846732) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 14093889002893577273406) (lf 1126035154961088538) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 99517145063557) (lf 1117012562409111587) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515681) (lf 1098966829160628236) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 675618010907705358) (lf 2105561) (lf 2105561)) (node (lf 3293467) (lf 1126034060818202740) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1812045835) (lf 3391829) (lf 1812045835) (lf 1812045835)) (node (lf 11879702671) (lf 6346391615862070296604) (lf 11879702671) (lf 11879702671)) (node (lf 13893165199) (lf 747687706754334756) (lf 13893165199) (lf 13893165199)) (node (lf 16846348531) (lf 115454224056340) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65425170161703) (lf 8043555122140730982430) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415315) (lf 747672307484491784) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979483) (lf 8707754997987748134934) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1286173) (lf 981879282806915107) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 8855419042361449857082) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 1062926485121302540) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 1107996570014367780) (lf 3219847) (lf 3219847))) (node (node (lf 95668787273862) (lf 7379400270195359711248) (lf 95668787273862) (lf 95668787273862)) (node (lf 47834058006599) (lf 111060204134414) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 7748308128972945932302) (lf 16443547813) (lf 16443547813)) (lf 3211559))) (node (node (node (lf 95117487743109) (lf 3539297) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 7379454319987958022172) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 1107976778603741222) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576181) (lf 1062940778772611092) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447049751) (lf 756683904920084496) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 7896044219945569435678) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1062924286098096136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578857179) (lf 945846087204503578) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 52228882915343) (lf 954870335600754742) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 137449759055994) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 1107962482066145292) (lf 6376054815) (lf 6376054815)) (node (lf 3490059) (lf 9224263840848648126502) (lf 3490059) (lf 3490059))) (node (node (lf 92919941079177) (lf 7379481334988652527632) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528713) (lf 10804740116) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 909817294212071438) (lf 1941613) (lf 1941613)) (lf 3440943)))) (node (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 8043483061248158040088) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 111061480161302) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 1062960572264185870) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961448981879765196810) (lf 3195253) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16308936851) (lf 7527109337371195686940) (lf 16308936851) (lf 16308936851)) (node (lf 5704933397) (lf 137452510461985) (lf 5704933397) (lf 5704933397)) (node (lf 1684412239320891446) (lf 1108015258624950292) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 31337759301641) (lf 878288799225069596) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622837) (lf 7379517376979811090472) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978075) (lf 1098989368880562184) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792886373586534460) (lf 134153975529498) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319057) (lf 981897974504865827) (lf 1319057) (lf 1319057)) (node (lf 1056817) (lf 725162012774154252) (lf 1056817) (lf 1056817)) (node (lf 1056849) (lf 1062960572129968140) (lf 1056849) (lf 1056849)) (node (lf 3293463) (lf 8707809067571555745862) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1188989886728962057) (lf 3457357) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 15906218125) (lf 7379517368183718068248) (lf 15906218125) (lf 15906218125)) (node (lf 12322848423588720590862) (lf 13557309466) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974385) (lf 747680004065902612) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398537) (lf 3539321) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363716799950966136852) (lf 8043708243428550230044) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 65426915254343) (lf 9076428662987640897544) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393817) (lf 8707601875600417259542) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 32437673631771) (lf 954849988058570782) (lf 32437673631771) (lf 32437673631771)) (node (lf 2056379) (lf 7896161325630509187124) (lf 2056379) (lf 2056379)) (node (lf 6241869909) (lf 7305550241306580729868) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 8707610890496253411364) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026915284316102788) (lf 1144050653250650147) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105505) (lf 725162012908371982) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 891790796242714638) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473693) (lf 9224435001823744327762) (lf 3473693) (lf 3473693)))) (node (node (node (lf 15944059559947) (lf 3539287) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745419407) (lf 7379409283991684235292) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 945846092506480676) (lf 5436465229) (lf 5436465229)) (node (lf 2056435) (lf 137447140966420) (lf 2056435) (lf 2056435))) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544570728470) (lf 8043564129339985739806) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804653068499) (lf 1062924286098046984) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727731871803) (lf 1062960572801056790) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 51129237069837) (lf 918829986595848227) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058205) (lf 9372080998813587701818) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 6051207673089068548108) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 9076743930354720194596) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663461) (lf 9371648630159615164432) (lf 26940786663461) (lf 26940786663461)) (node (lf 179226167279687) (lf 945844441963970574) (lf 179226167279687) (lf 179226167279687)) (node (lf 15369576617) (lf 9224047654872394416142) (lf 15369576617) (lf 15369576617)) (lf 3326247))) (node (node (node (lf 112711552966797) (lf 3260771) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703057) (lf 7822194192156302082076) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 945864784204152902) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 111063962533908) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10256777044239291973655) (lf 918813493921341456) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 3825655861) (lf 9297996769550045495326) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 6125057697579801018376) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663513274) (lf 1125990074983677978) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 86441664369572614550765582) (lf 1116992771199516707) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325103) (lf 725162012505718792) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 909817294077853708) (lf 14967070935) (lf 14967070935)) (node (lf 3326221) (lf 1107996570148585510) (lf 3326221) (lf 3326221))) (node (node (lf 12416524455) (lf 7896026197850478526480) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 141298384551956) (lf 14027399367) (lf 14027399367)) (node (lf 59930564993069) (lf 9076536752677232869390) (lf 59930564993069) (lf 59930564993069)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p36239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fba575cb6107720eac17d85b70b5213c45758c1318e231ea575cc3b183a43540b78aea9827409c6098c30a1b3149c24349ff95d6024c4ff405380b2014a86bc3bf0b760ef406a801301a522b644788ac835f06840d748c9911e2322613c527162127ae04a809d13d5304e16c8c272036304a86acc6905b23072618cc7b05b230c2022c01d21120114086507380ee091a3e4c1af0b8641cc3e447ff83421ffa649cc930a4e310a837c80f0be6220a813d0111f9131c6638901b186d322e05b80ae990310dc81c4b63834641ba5b0cb611902322a5b0cb6316c1320664084c918392d8e26284d1184d2d8665484c718591f5e3eb81cc9107220c2e14b2b8346409a503c093012a2b7a3c1cb6316c2180c595475995ba281a029c16f014a000c3ac878280a3014c0028050a1a7064c070830d02551a0601a827700ce427a33ac6750d02172a868c28b01a5433e23e829301a943361b38728966b11b459a50cb88e615542df46438e8e190a864c6850aba1c9a863c74b063e19ec368416b833605aa862c115021e007418e813aa1870d4c38e50c18a12161c23785bea17f008c05650bd832e01a42a78162a177064c1a7806702c540560019015029d1e3618885050b421e340935089803a4222807d00f039942e612f821ca16f0c3c0f850b591321e3e43a878ea16709fc23580c4a163004c00850af843e022284ec64f16bb173c2e54aaf8aa24274557871e959713940864aaf91b21f0643a87c094e32d745658aaf029629c2856c44d20712d768568b0102822d72463c3c3089a102a207c3c3089e103a322c8c70c8942b60a2813f163142ae19f8536a153122425850a7832a154406f909c8fcb225c3f25097832a425a852c3a1025220543d3c8b90f4d428e40a83a0853f0a7c0e150a188ae18ea84fc19502560324404c7a711721e2a3b6c76d1011200646f88008f5721d43d5509d86a6058a83dc66720f5426e2d080c50ed221c284cc5a10f1b1e9c45c886e8ed31da43c647c591be1f1284bc12b0f76058a454c8c5115142562eb868a9fa7175c0e047ff87a6209c0d647918eda1e423b2c6550b950f661ec8fd30b850af63b287ff0579059e1df85b10766059a43cc8790b851eee3dd88d30f4922563b48894a1270ee41d982cea123004c1234839912e20e2847c0151fad42360d282ce8fd31db43f4508b841606fa844c0d90021421e016908584c2076a841c3df21030f4483fcfe5105541f613f846b0c8941ee1a6871ea0f30d4c2a886c70e3e22d4468c8d311a1209e3e887d390d2209a3b1c7d30ec60f4a83bc6610b9541d60d882ce8f5b1db43d6481f8b86207c839c8c310f121462ea86248eb7000c428888f0eb541c63ea876f91861dba837c7d7039d403e3ef900f07bd41b627283eea0d700ac1f75069857206ba833c28903620842541d067068e0d0c541506794f60d4455643ef87860fba832c473080d418e1d585a90315417e2d0905f0e6941862d0903120bf2374435505d86be416e0cd8166a0b3066c1ac837d0781415e1c281d120ad2fee5fd8bf907812cd6204845a9027204c1d04b03855e198432a84b295bb2c0c04a809315b92c0e58180911669414e82983a0a0af0bec45bc65b055d21ce3b688768ecf1d9c45b47ed91a61fb215dc369057505a60cd856300fe05a242bc8d310ad1dae3b588730b4141562d2845a908321d442050539022237646f88dca0a31ec43cdc8c50f350aee1a082ff07420aec3ff88d31025413e0aa8ba5909e1ece45587b297472e945d183c0a09b195c2e5504b8b9a172a824c35d05120f02099c19d026506160cc818497ff2ff45ff83c0a08f15843955045833206745105001a0021e6a821c64b0c71145e32f85ca8273067428b8138a08306641c08184a07f029481e882e8fb302943ec903d91561e0a81dc249206540e61e2840ea06f1cec35d480b91be202a81ac0dd1ccd40ce19f821c87cf0f0c1f347398e8215e439c50318e821ce2817c8d30f7540b63a38643118f0e8444a8897102d211645588c69077211441d502b846e0202814c65b0b95216e46f885a908b237c422488991862222813c7d7039521ee43d85c2a04b03746aa502389c61ada810c7db0f3b223c3ce501f8b7616c400e8011203b004c21a501b8a4e401a80cd01916ba2d7e36d8b5ea0331b8436a8b5a9ff31d2c3a48ff8906721a44195017803602ba80ac7590f651d8e3b18828a0271d8c3ef50118fbe0f84807c76310691d5e3ab882d07c140360b78155014a1ec43c0c8c50f01402e3ad8002a01305b408a5007898a40161f08487200720b4800c8c510993ffe02b8ffd87a61d4e40f87530ea31d440014ffb8ec61f4a7fcc65f067e1bfa7fbcfe510953f6602b8fd89fb7000c7ed81ae8f5f015c0ac815301da1ebc3c9c8c30f253fd602b815902a53fce00e801090a721a4429487f8b86121443f8ff1911e21423ebc5c30fae231443d4fef82b203b27f6c87f0b853fae46187c88ef3230c3bc475991561d627f4c0cb003602c27f3c75900053f96461881e9fc70374158475f8b8622043aec75f0eba000a7f0c0d91fbf008c0084fdd80063f6e3e488c30ea13f660ac80749faf006c0084fd587c220b43ab87558eaa000a7e9c87b1fa32314416487d90fa170a7e7c6b305ea13c27e6c8c50fad3f2e3a7874904c218da7e4c1a3039d) (ReplayFast.packedGroup 6 0x44be17181ff03b144b601681daa2570e2c0c551298a1e141c1f3512787e217b2892c4c507c1448e08b804ea243143409d511f91a2204a88ec4c90905446e16c81cca23312ec88bc497092144562e885caa227163c0c55111886e0f82887c4370c7944360c480b4a1cf0d7414083c09aab35542538da8976b1c1437f855721cd2ece5da8bb30781311e6238c450781442e24e8672a21306fc0ee81caa20f16cc2de819b033e10ac0415105893a39e2881c513026d1f6e45687daa2030b440e6507b899241ea87fc4c507bd43f60fc81d6a0a7414c39b50fb85920ab2165c2cb1fa543e628d8484a1ef120c1f890f589760fb2879c02d004e37ca878c02d004e381a877c497092543b638286fd06b61caa875c53f07a543a6009804ea1cf0d8439550e586321b42871c44707fe0faa870c0dd055d437e1e790dd904e06aa25fc3f5097e0f7a86dc4bb07bd32be16c8fc90d42092465750d5841e1b42869c88910f143467f5906ea19f197424a50cd9fca0f3a864c753079d430e0ff82e903b107ee12d81fb03ad42ce2508482a0fb19445ae507b85b204023bfc77f105141e6188881aa0df078c0d5506d85b23f22834c7c707410b4e16b82d31035419e423886aa0cb142c36850638a36121a82ec1e31655415e4618736915722ac2e1504987be411e8018482a07f046407e879d201540ae383860ea03f0b2c0fa8fd2a01f11dc06a4fcf8de2172a45ac8b511a21c6a735c3f707bd32be396863c9953127c7354c8f893e0f4a642c1dd035531ee25d843707dd31c642987d084d309a40eb4c6986ca1caa62cc49f1145313e05c8fe70ef601ca557c2b3043e070a46fc8a90d3d234e44a8640918b127424148c38ed6239245cc63f0c6922ae42984829147120c44ecff707a51a6e396869a912f197c06c82b0911f190444a886a91171a84243872d0a361c12340c4690d011e360ca878c910f064c55748858e8641e2440c31520ad21d628090d290d31d0c86148498e8a41ea40ec31b20911b1e3a286c68d8b1d143624161832605820b1c19302c51cd63a087348e6f1d0439b47338e821cca060c1970181030e0cb80c28d871d1436147198e861c620d5c1a1035506b60d081ac835306840d440c9832e0322062c197018904ae0ca812a824f06540934125832a0492094c19502511c6e3a1871a8e3f1d0c38f47178e861c5a38ec7430e3919063a386408fe320743f847c3903a1f0a3b0c8750ec1203e43a88488f8f21d43e34003901e000a3d0c80f0f411e6640787988eff203c3bf47b790d21eda3cfc8690f3d1e5e43487968efb21a43be477390d21dca436c89710d9211e44b8846907f225c41f47f9912e1fe23f7c8970fdd217645c885c906f22e441b480591722012431c8d310c520f6469883c901b234c406405b91be016a430c8df10c121de44788a28f6b223c3da4795911e1e52438c8ab11151dee455877a8ee323143b8486f918622722fac8870be921b644285f48b8722042e145a190ee1682435c8710b41206643785a0902f21b42d0477790d616821d0c81907411dd640b83a080b71dd402d47618eee016a001c761000505f60c8817c818f065c06341cd834607320e4c1a30391072e0d181ca82ff06440bf4b358b022cd261dc74b219130de3a590cc9863067c8684c2d832e42ca613c74720f930760d09068983300ac8364c138a1e41925f9c31b20cd2fbe00b902a8e9b1d2c82340d7833e035a068c19f01a103560cf80d481a7067c069416583360592205c3c5081506360cc818c831306640c44491878e12421f6c3c307d90fa61e183e887d70f0c1f54493878e124a24ac3c7092904ee0ce813a826b067409a4137833a04da206c3c508191cae3a5872a8da31d3436841878332061a0c5c19903151cfe3a4873e8e531d2c39447278e961c9a392c74b0e491c8e3a5872297c7067c86748738ab241720b4c36302d107be0f78815874220543f1c8b90fc5206e1d085a110e6206a408c81107412f561d0881d10352f3622b802707dd2f0e06580848fe7237c3f94b618346403a575c329043e086a416c155105a23143d847df84be009405a47d9847e086a3c2c07d002116de12f802503b50ee61e285ca839f0f1c2e540458e921d3c31a863704ce092421b8fcb0e9a011433083b90d6a1acc16882f50976073c5e68c69183230dc1f0805902de40fa1dec80f0f09073e0d1902717aa30ec60e805902de1f640e743b9808a19842dd87490e9e18d42d4863704ce116c1e280dd0b6216dc2e585cf15d63f2c2e884b9092212ec1dc83b3059e17341de84370fbe2f346348c3718b201640d08fd4877b0ef41dc8b61203e08423e4c1a10f911f7e3a4874f0c6e068c31a8ff9049210dc3a582af055a084c1688629039e409c3ef8c8f20de32121e5cfe507952bae2dd87490e9e18d42d4863704ce116c1e280450cc2172c06e8fcb0b6e0ee41d983ab09ee0bec24882ad0d0e174416743bf89a20f82022c74d0e9216dc2d480450cb63f3c35a40458b761d243a786350b5218dc133845b078a16c47fc8537081a0efc8318249086e3f2c3a685b7077a0ee42778bc315d603645b080450422174420385e8808b03640224b618e9e1d342dd85b70be217ac2e6901f080d2bae2db85a909de16c429b8b6115d632a46578c2d189e05bc6134bc397aa2f0c5f18bf32036)) (q (ReplayFast.packedGroup 6 0x3f5a8fcc19f0332066c0ce81a323f230d45fe8ba902b2243c478891d23f6305c08c816f170a006c5e451fb801a00140119089179202e45c251f9833e066c0128029003e47b45df8bf518222e7c5bf91f782b202e447851ed833e06748f68bf717022f045d08119017223ba8f6c19b033a47b45cd8b7b177a056408c890ea3db06640cd816f123a47b45bc815916f947b60cc819d02de24448f68119173947ce0cc819d0342068c62a8bf9186647cc0128029003e2f1460a8b8323eb05bc08c8910a3e747cc0d08c33034631540cc801123de46e44758bc502de30528f9c1a118662fe40d18c55076e06640cd83b107760ea40ce800523de2f148dc8c1502de2474488815902322e8c0098b82a37306640ce91b8a3e307dc02451ef833e06648f551ed833e06640b780b911e9479e8f383d2a3d7097c05648ff80ce23fa8f4c41107a5479e7fb8484a3cb0fc402851e3898e4012868c1e3039643443ea51e1833206747e88fcd07c2073407a80f71441477e3308490a3bb1894313836123b7158439351d984c208728ebc58b030d475608083e10f4220d28e9c50723a3161c2df46b38e761aca8e7c65f055d47361c08585031141ce1459072a3970b2415551c98196004c5e18083238f0d8c82d51c581ae470e1428218a3834394353904aa37f1ab487251bd8a0e122427951a786ba0d5c87084f2a32f036c2738659092145e63f6822aa2db16241c486b10e7d45ae10e821906ae0a2c123516786ca18843944a7d8a320c9409d49f594fa01a403689f494fb29f403589d6a29b0a4c06b50e78a3204da86bc5df0b952c763948a73a0fa1caa3ddc7bb024d28ae5158b1d01c229ca865c5d10379044e33b85ca821f043c0058112a183171c2f550a18a621032849c26122ad41de10c837f0435417e3238638a0b315542ad84929ff30224041828b01a910a62e684291f97191c3134ca5884a102a63dc7810f36029463d8100808b01148734c9b808a432a64bc04521812076022881c9927011482c45bf808a16fa1e0c0450781320611982188ea71d4c1e84c6d8a363202621c41102cf10dc205404582ce01125a0c329043918263058609043e469a54acbb1162d28f65a08a3d01c22a52610c14115592cce02a875c96632cc459986d7165d2f7600b808895af19cc2428ad590a6229252bcc710909209e1e888270359059e8b38166903f10dc1ee47d7843e08623c2c57d06f6417a3c1c49d11451d3e2be837b103510c621883d28e97237439b4749957a2c2409f8b4e8b770a9c2e545b194ae2b5c0a28ad48b53032c02544318342207a1d9c1a30fad0eae7ee906e82cf3f2c1d5826702cd0eae02281670e9e1d248504167808a0f0c63683b320ee1e0c3c280d9008a00ac2d88ff90b5214cc65283c322f2325c3a583ab0316310c649843102ce2ec438485bb19352ec65ad813f15911e167fc8ca522f2325c2f98329192616ec64d87090dda21148a645bb808a0f0c1d98764886345e464b874f0e9616ec2d88b13162e18043018b0915ae1e1421847838b623fe42d48533194a01141e18bdd22f2325c1d9874b075606346108c43192605bc58b87090eca326a1d9cfcb22d631b43a4874f03461d2c2e283b30dfe32948bc8c970be618dc124888320263f2416885cf0ba2424c15543b39ff245ac3a787490c6e0ecc1338bdc876745ac2dd85b122f210ac64b874f0e9218dc045878308362ec41d9874f0e9218dc10990d723791e0e2dd87490e9e18d48b585a90116116c2d89179085618dc10991bf22d632948bc8c970e921d3c31a85c70b8a16c42d485390f06324c8b69197092946fe8b58fcb18da068c3a787490c6e084c2dd86350b52022c22d85b122f210ac6528c97049210dc2e280070a72310c3c18053192630848ddc4e509290ece2d883b3042646ea8dec16701111e0e3a7874b0f0546ee82d8086a3730bc40854bc380262f0a8dbc767103146d624e83d0a36700b40ec51b18fa60f428d7c3d3235b104404451ab890a212c7f88fe51fda46a62ff83d2a1bb43741e851a78822469610d840d0652146c37651a3849208628d0cfc902da092405a505182de01640aa9051020146661f091991055467e7f581aea33b007c008500d80b240328cdcaf715d203d451151999fca0f4a580c6d71601465e1f28010891b004424683eea32b1c5440d519389760f6a8c8c49707a10f6634983d8a31f00b41f6518d846e005c0df518b86f61cda8c4c6910e69461e32b84f2a30b0f5c241517d802a45f28c1c3c30b95460632e85caa2ff12ec24350d3a1a6183a8bec1f7037d45ee15c81aca2f345ac3a7874b0b7616c42e68625228a188a8bbc437204d45d62e985caa2e70b448b8c2b3055945be01090b0a2db037464951538342454a8b5d167008945068a08640a2d3411c1f05063a0c640e28b3c74f0e92113431a51659ff606ba8b1c1dd043e06aa8b0c411079d457e25d88c4a2bb2324377515b80b21d728acc49d0901455e11f8218a2ab037424a5153903e0f428a8c5d50b95453e4688816a29b068c43e4c4f80aa313a8a5c1ab22931f2c8a3cfcd0399451611f842ca2870ab47e69100a2832254471513f83ee44ea89ec427081544ee00f81d6a27341fc1ee513787ba4336866882aa26b065c43588190ed21e9c063839b025544ce2a98538a263087420580ab2255) (ReplayFast.packedGroup 6 0x67456880f1145d2c7e58f8b9c964b00140cf819925352c7e0cf819d167601445bc8ba90b720edc2d983a900324a7458f8b250ba24a8417d85ef0d9241c2950cb2514922cec0cf819d00a200640038005033204348548a45094e039494fcbb7059228e2854c5b90b6642a2524c19d03322894524814117412c9659d819f033a01445bc8ba900324a7400380050b7206642d980e101be04645cf810d09764a7c0198b2516c212c42728baca53f16e40cf85b3141227e416484b8963f067c0ce8b1f147e00cc4fe529d800e00142dc81990b660674168810b173e0b6408c8bb90cb60ab4164907189722edc2538a4496772ea40048007000a0edc0cc83b1033a2e7459d82d102162e7c16c8bb90cb60ab40db909d059d2cee0ee8005033e06640ce8b3b138e2894838929b849202440568b9aa0e30edc1d883bb075241c45bc8015174607243ee87d50fa63fac1e880e5035941c601f907103912cee0ee8007000a16e41db8199076216cc1dd83a9033a038406f8827174600540db8b79167604642588b9f021a12ec2728b61175946c601883b7033e066c1dd819d13ae28740198a77252e092494c82d103a208445d481b703922e7454787dd01c646c294cc19d033628740cc8a5f000e00140858a9901e22e7a94bc19b0332297c0cf89d7000a02b4544809117354a56003800502324802949c19f0336018403189d6a523109c31486f508190cde32f83370dfd49962389264a51f0c6c18981d8848b005c12281c2a51b100c01083ea88f70124027847b18614a2e6dd816f1c9d4a2613f846b0c8520262e485c70d121a341b0831b078113e618885050252202406344f589f2169427a418d8b220632943c87b11521a82942c01d022947de06e866123ee0ac482083810316138494251f78cc203741c391f703164a162c28494a507149c2425281858e0f0293fc50f0a0e0fb214fc5c5053d49f6206844108963fe48d3c5590a6d090e2798661234d09061218241078149ee2418ff79fee0f4261dc361187549e6227840aa4ef0a041e0527588a6102a939c76f00790bde01482f703b549c62638482a4df129c1e880eb24db1e6441451378aca416a4b0c1f7002a007c2e890fd038245f449ec1d9070a24d61898044920308dc10d48fd871e16440c548fb8aae1ca247bc3f7226d23be05c88ef11fa00e447b48f591f624f449a88f491f7258447d809d12012586048893512c149ae10d821d046a08bc934c25d078148c611b9230a4cf08e42ea8626a46348c410c5265850a02a406952638c9e172a930c49d23cd497e36c86e51371497611b82390869496e2c186fb0e7d49661c68383043926064d886971301495e38087050ca21caa92ac40b24a740e4928c3eb07de483e2bf920ea49f0c540de524d84721754315523b8b1644aa49ac095012624d2918c2650436463600b8237231a48c491d81c2a49718cc3805249a29e1c6a923c6470c494916002923d843608640df81c3246a0d5491e52438c62086291dc3552475490683b83c0a47f086c10c923d86fe48ee14183c0a473158c0b5523790420f4291ac1c3063606fa919c015040e0702918c237002e463418d81c29213162c0c548f991f224343018908a45f00b41f55229802a07dc914522d8e1248ae4ae893300ce2432914c1bf06ba0702913c4ed0221489601683ee937b08d410d499584c24872219c355043510be21985af085d25664ac899512a6180c4cc495992b21814300895c92b3256430389bca4470d6404049bf900a428a4d7c3f7079d25fe4bf89af0d3226fa910c119007d480e12f8025240642e290fc531219d487610e83570431486e12a9219851a086290bc261043148561b1821aa427484c5f148158342068c019830d102a07a2909c2012275484629585bea41f142464d520d84c2075a905c45507dd0ce619c821aa41311341f75207847e1f64043920586b2416a8fcc02d23f1480e0eb821906fa47f618a91f0a3f3075c18a821d06fa47ce8f9821ca3ef0e1c083858b03190ba613091f723b20e040c682190052076c0eb82e923e147de2c785910c79085612e8214a3eb097410e51f3a3e208623f5c7f30fd547c61448357078147b625383d0925f07e42f74929925e019c4ac4923890a24763cc8854922308bc10c490f804a47aa474c5b90b56067c0cc819b033a06840d188e9000e002c06e80d9122230d45fe8c55182e2fbc5d48159121e247408c80f302de2e144948bc9009613c41f180ae922316e40cc819b0b6606740d091ef124647c48f68bf918662f140b7891d12220384258893ea3e330544788b7e924747bc0cf819b0342248c60a8c1117ea2efc5f791f7173d248e8f78199033a06848f68bf9186647d45e248f1833e067400f91f091d3067c0cd81a323e62fbc8fc91fd124648044789203170a47ec00a88e90021480e0cf819d237247c45bf5201975246e45cf48f1833e066c0d180b911e247ec8dc8bf502b230428fdcc3502b22ff2491d1f30336067c5f791f923fa16e40cc85bd033a068c9008c3517fa2ea460b8bc923f6056408680af0062243c478803512460f8c2035201a3de47fe8dc8bbea3fb066c0cf8bef033206740d191ed186a2ff45d48159121e247408c816f23f547b60cd819f17de06748f791ed23e300548f851fb8336068c61a8bfd17922e140ac801511d2))) (q (q (ReplayFast.packedGroup 6 0x67c0cc819b187e015c5d7808117de087c10980b3086e1a1a3ddc6590b951a1e1db83bb042231ac5c48c7d183e317416a81e323c21f2a342c00106671c2486942d598d62e248378c5c83cf067c0cc819b015a02cc0028409010506de24f8bde823b0edc1d883bb0752127c5d9408f8b72067c0cc819b0b6606740028007036e005c04789d7138e279c08e80e101be28244fc84b90cfe1a143438663141e2844188850506a615440f390a9141a05040b087bd0ece1b1a0f3c19f0332279c0ce89c70336275c0868a0b01e63054838817b83ba17ba08ec19f011e06744e3819b13ae06dc0098017000e00141db83b107760ea45be8b7317f60ccc3e290a902f628242a585010f762fdc0cf819913ce06744e3819b13ae063c09e811d05aa0c340f3834b024e27be3d390a28f770e441c987bb02c51f160cf819913ce066c4eb8a0d02822fda0bdc005076e06dc1d883a90776005c5fd801316fa023c3e281e317fe079c0cf819913ce06744e3811f000e0ccc5b9819b13ae063c8548a090a9627bc16a834b02c61f041d0817b148127be0cd8199033e023c4f38a3513ad1f160cf819913ce06744e380f113fa0ec41db83bb07522fec4f7811d0422074405689f7012e2ef2199c19f0332279c0ce89c7021a282c0798bf4811f001400381b7002e004c0478333146e2df401983b70332066c1dd819d14be29dc10887c503a2042c54c80f117e91f160cd819914be067c05687c5151128de0db8013011e2df4199803307620edc00b83bb07522fec0028199146e2b44108811d033e066451c8a41a3d62ef251cc05917ed28de1d883b707760ea45fd811d146b04f45fb411d91d2067c0cd875121923fac208811d03550cce0db808f033a066c50e8199144a0ccc09e813f1482001451a88e9033e084c0438411219128d60ce8199144a067c0568a370f8b02445de47b9833e16cc3a9c427240d0cce0478bf682fb0d4c38d408f833a06640478a25033628740db8753027a005c619819d0332023c512819b143a06dc3a9813d00262e040ce8199011e28940cd8a1d036e1d4c09e808d000a067c5e0817d06660f444108771007e078c8f58c34866700140cf8199033a023c512819b143a06dc3a9813d011a2f0405680af0a960ccc0b0834f042628d2199c19d0f7e1da46168631149505f60ce8199144a066c50e800714820db41a28a39092e152c253849f02c2312c62287b90ca6477c3e2880b056205f4199857d0da645b45264a398b7216cc0ce8a4507a220a43cc80eb05662c0a3a9c017001206740cd8a1d11d228e4072875294730edc1d8819d147228fe1678a018caa2d7216ac8e90ea23fac0cf819b219206bc208811d843e021a047c005000e06dc00b8013140206640ce8a3f0066047407083d110423f3416a8b7f02160b44571808f14923f245c242d5836e001400380170026280451f803305aa2e145718a49833e06645248b1a85ab04740028007036e005c0098a0101be03841e888291ff606bc1a788211f9a28fc13d8033061a2b8c04782d5149301645c042d596da063c060878f07420b547e4408f833e0664124808f015a2dea08ec005000e06dc00b8013147e09ec019830d14020edc0cc819b0752297c5248a8f16fe2c7c079811d05f62b8c55a86910d5a023455c80c10d8a1d9c3c54a8f949216e40cc819b0b66067408684bb16420a5454780e315660f44258882109ca3f441ef8b86964306640cd8a5f153a2e040a38ae2963f066c0cc8a5f033e2b8c0468b1ba3d62dea571c8e9033e066c0018751219220a47f5841107a2021c071821f035d29260cd819914be06740858a9901e22dfa51fca0111d20edc0cc819b077606748388b3b14be29dc1088a3f03a2042c54c80f10ea202342db8bbe948f19541564a3f8336066452f819f015a2a240488b7b023247fa500c3b7033e06640cd83bb033a2e0c08c8033182a042c5008a5f14ee08440e880ad145e2a22500c19d03322e0c08c8c15021600cc1db819f0776037c5008b1b15c608440e880ad165a28be0488bc4940306740cc810b076e0eec8dc829504222c84568813f186506de1db819f0332066c1d883bb075228fc50089e714be29245688b9d01be41c457181b71745280651f88e9076e067c0cd83b107760ea45ce8a01148e275c8d88ba114922de40a38015237a1d42500cb9d147e067c0cd8b1f13ae280451780df13fa0a544fc4b1f973a28fc1db83b107760ea45928a4917722ea458f929923620b445bc81c9002a1f548decb3b17452ee651f8a49173a0edc0cf83b107760ea40ce8bb916f223c40288ba320e24a5c0e89298977307145ce9295147d2cee7f28feb07a2038c0d64a49833e06740ee803300a22de251fc19d033628fc50e4a47827e2e8251fcb1f145e067451f8a49038a001c00285ab237248041798bb9148e46f459d4a47833a291c1f684d117592cee0cf819d163e28bc51f89c7033228945928a3703a201445228b9d094e039494f8018945f2c7c00282d1145e07740ec4a2f800a001c0ce819905a2042c5cf8a2f163e2cec0fb81b716f22e7408c803f14721dc4072923696770014003819d03320b440858b9f163e23a41db819f07620eec1d48ba3173a41c44e38a25149203dc52390a9148a03940d687d10eba023459d8b9aa0e3038406f8826967700148f74a2f8332) (ReplayFast.packedGroup 6 0x4fc2bd857702e6277455f8ac305be09c431986b1150944d60cf819913da4a241388b130c5e2b7a818c19f033240c409f89ed25121184589862d161540c60cf819b13ba4a242308ac50c5a2afa655c5b307621b4c39481990336320c4968ac90e161c3c84e8caa990704fc2a88b16945306640cd819d145204fc50f4b318e8a0c4428291b70d890f660cf8199031e066c0ce8af914062d6c5538a4316b21d0c2a883110a0a1b1445d88bd112a4a245ab862d16a215ec230876a818716cc1d886d30e52067c0cc818f033606745388741240e480457c8a0316b62a9c521857d0aa20f6413f827b04e22d5c5918b310bc617943188b59169a2d44282803508d2024c43591350ed2056406143d983362a9c2d983b10da61ca45ad855106a6066457c857d06f60674521819f14061d040c7928b07422f5447388bf20624a4c5ab83d916b217845a684690a06206a1ecc19b154e16cc1d886d30e522d6c2a886d503322be42be819d1486067c501874111d2063c349850516aa1dac363846908c21c245a683d916a20f8c6415293831e2f5444d819f2512280a945c19915f215f40ce8a43033e280c3a0818f061a0c445918b590bc62d5c23585e70c862d3444c85030ed548de06387690ee941a6078830320d205fa903c19903361b9436c8a94a40306640cd86d71843308457f51ff84b60f028fec31305f547ae5fd883507b9478607283d2a38f0a0412351bd8ab2416a672c00b07d60fbc1f884bb24f532a69458e3c8bbf17142e791d308fe002c8de898d01b2068c49f85df23c1263624e8ca88bbf17142e791d3086e11fc00591bd01b224fc2ef82a108fe173c8de8985131a113477a498d829604fc10d89a3124e15648e345df800211fc2e791bd12ea07640ed85df040207fc12483ed131a04cc25d8913090603c44268ce50f0216dc01a80a31b9d478675b8ef102de3cec2278df2a3a703642c7818907460e941c38381059e0aaa8ded27f09691d6e3ad8484a3630cd410d50e98afe13c2867c7b302a104ee18e8513027542a62ac816aa10341f439f505d820e413e2c58188a02f034c87480d4a0070a2c06b4fd380b2000a5fdc1a300052ee61f6846f07dd2dce0d08c1d0572170c2fec5fd0ce52d1632791749683195c38243dba1020f6a596d0d90a4e413a592c40d164311b481c4b1f8ca21c843814b1b893e0f444128ff115652c0e2c8873e95c70b2432a868e95a3098c12b83c0959717549224ab986fa070c8fe8fd2956b11b432e90590cba433c8e984929567127c2424a998f2a1f3a547c0131fad27fe328917493e30b0c155448d800e020a02fc05f0b6616ac246847f0a691d5e3ab884c917308940d5405f93e222e41ea89ff081216e40cf819b0b7a28340418013080e017c1ea83f716f601645054a3187c2400c24049f188a627fa45cc9ff13e228c4547844d11712a3e0cf8199121d28c64f889ff0812067c0cd8083000a47bc4ff8a31151311345e84a3193fe01642268c3893e327fc22689ff081212345448c6708fe16e41db819f033616f42d983bb033a017404180170026084462d8c0109622e1c20381e3093e023c4f8803514612a265d68057187129de1648fd2949b09245a04a4b890a292624f8bf680bf017c0474a45893a3fdc8ac49ff878a28044ff4a418b9e28e61e28764946f12ec0864a118216043c01584ee941f008c0574a0d941a2e6c02c8ba0941b015c02a8bc093ff102c208848d0a3627fc605849f23cd27fe246851b24c122e65d6805517a105ee1f8817a8f9b16f42d985cb0b9a10d2343c19f0332405a246c48d0d0e1f345d080550d0a2f0202fc19f03364a4c502805f15611f36246868700b2015c5cd8685833e06641338453016518fe0cf8199004e113c057448d8d0e0f142dc85ab076e067c0cc819b07521ee4507848d0026020c04084110812087c31f853101ba4224008801f004228443e68bc1189231446088c350be61a14625909d189a13dc17d84d105b227fc5a247cd8d0e067c0cd848d078a004c31f8a0f0cc214c4040821f010610443dc805917ce2fc42f9868516ba2faa31fca0f0c7d1236507848d0c7d183e38484a7057219ca246c60f141e1a1c3dc819f03362fbc2d583a90a62123402c8bc517ce2dec5f885f3089a102c20887cd09c61cfc31e824904c241745e447cd833e066c1f783e7000a00b41f880811792087c506448d8d0e14c430787b9189212342268c35033e066c5f78c510be62e0461983c50b560ea420584110f9a087c04080050cc20fbc1f585cb09c61cfc2ed86348f9b16ac1d48a0d20de0fc43e683e710e2138c306873f11711236343860f118e485c01683c5081201f4246460f941e183c31fcbdf00b23112307ca0f142216e4343819f033616f420387b917de01742988a3700b22f145f38b7b17e20fdc2f9808f01060204208821f079e437c41181dd10e21834307863f0e1217b42e78bea946f14c42dc819f033616f4203805d186631246288a0b0be6023c04180810822087c1e790df10460774438860d0c1e18fc38485ed146b173c6254a1197a2016461c4a0f8d0e099c0f34a0d83c6437a505cc3907ee2e02343c68717b2016461f4a0987ee023a343c19f03321a1c4fec267015927e65bf81e31829271e0cc819d01b62b2a343c005004a006c01380230d0e1f16133821c8d0f)) (q (ReplayFast.packedGroup 6 0x9fc40d83a102b6057c3c787ab185a05bc093417984fe05e2361c27f0a0a0c441a9878502f305e40bb817307421e3c3d586c28f0b0d4c2a8846b04fe1414188881b0b4205d40b88791185a05643c6433194e6030c4c5819d1486066c553819f1406066457c80bf0b720edc0c783b10b664074198830d06060c245918b431672178c3558b5714e211ac2be8b150e561b442f38bb10d222d342a885030f092c560ce8a4303362a9c0cc8af9031e198c33f867b16a62ec42a58501249129ce061898b03322be405f819b076216cc3a18b7714e62ec2198c0c3217a4074198819d1486066c553819f1406066457c80bf031e0ec42d983bb0742204c851878f0f56420446887e3169a4244591803310ea2d4c58a872b176217842a8886903e22d5c0d2846b0c060324593805d048d424606190bd203a0cc484850bd9316066457c819b06f60dcc53886ab168540760cd80c3154e066457c83b10b660d2c1a98b39203a2ec2848c19d1486066c553819f1406063c1d090810bce2d32840c7ab0f1e140c5524b158cc619e45d885510e350cc60cf8a0304f609fc59185e316ad030e05f819f0332063c0cd8a29018604fc1a2894513da0cc42ca859d0b32140427f85030a0a2c3c5888b05162a1f944598a7110162dc45ea827b04fe2b4c2f28b1296e3066418685e715a5202e2dc83b70332239c46d87350d221b443318679101522ce2dc85ab076e0ea4354885fa1021b423f2c199128a066c1b4836f15da1ea63558a7086630664061813f033e27b44a28345145202fc1db818f03360ec41988ad3006609ec186885f14e22dc4589874708d621741b48aed0d562c543d4909f0192037c3c58ae70ece1f8c36390b70cc642323d4c30d04f600cc0cc819b07620eec02e806702b216c409582470f5206943f290b690bb0c3413d8033074221743c788b296e3067c0cc89ed031e18b43178b0b01662b7c2308a0706d62dc491b485f94520c340cf8199027e27b413d8033068a063c3a0836f10ba2f541d0815911ce1e3c06485970e6d0cc60cc80c3027e067c4f68945145202fc0c7819b076216cc42f833107260c0c188830915da2c5457385e3162611ac3558a7119561a443568b110aea1cd4472876b1906407633d872a9957066409f819f13da0d142dc90c721ca320c58b86630e36235c44a92888d5716e42d583a90d5642048724331818604fc0cc8945017e066c198836b06de2b7c5388b550c6632ac399c5ab07521ccc39f4cab8e7640e46504b55876216cc564c4d30e550cc6061813f10be067c0cc89ed017e063c0cd83b10b660cc4138827f15be2c4c2f286310c5e2c145858a7124ae11a42bc87290e6e320c461480b8e362c5a198c0c3027e063c42f83451022202c1984ac781c242f4864433181860d1405f8330954b00d423489ef825622ce0ac80c890bf06643a387451626178c58a485d806609ec4f7812a8187066c0618ac9033616cc1d887290e561944496870509a716ac1d4909d2101030e0cc819b14d20db4514834701862b1c188850509a61c1c399c65f0e051c4e32b870289a7066c0cc80bf0b560ea465684d30e7e29c40cc819b14d215f43a1819f13ba063c3998ac504fe11ac5ea881b117e1c4c36347338332066c534857d0e86067c4ee818f0e6e238447288e70ece2f5436382710e262a2c3b5863108c22afa269c7430336067c4ee80bf0332063c34886c5116622fc46e8bd504e209fc5458ac50c5e1ccc53840c38e0e28a4061870109a5147e33f8ac089a702fc656819b033e27740cc8a6909a62b1430086030e922a0428f8b99006a00cc55b85e714f1147e0cf85bd0b66067428f885b0bce4074024485b833e0ec41dd819d00a2012c10590908a3f006c00e8bf102de30ba269c19b033e27740ce85e30bc229e416fc05100662e62061c7070b7216ac1db83a901861cfc36886510e05030e3838199033629a451480bf033a1a8c35586a91536043c0788703185d02fe2d5819903360ec42d983a9033a1b4c39480c30e7e0b7c35186ab0d52043c05f84d31452216c09f8bb1125a2b0c54d80f70a3d216e0cc819d021e16cc1d886d30e52251458b8aed162203d428fcc290e120aac615867d0b95134e0cc819d021e16cc1d886d30e522be45ad8b55168603dc61487090d9230aa05fc6d30b560ea439f86910b660ec43948199031e067428f85270a4a2cc450d8c210e8602fc0a08cab23362bdc27f881910ba134a05fc74303320674087819f031e066c52e89d5152e2a94078830306e613fc2698c2910be216c38887ad10221ddc05f8128966306640cd91b685bf030c2d983b10da61ca40cc819b05be2cc48dbc14b028a1b7c5374b318da616ac1d4873f0d22067c0cd9031166232ac0a089d508d61184554862d15412cc65988a1aa26b067c0cc89e504fe2bea818c19903362bf40a08aaa984306640cd8c209957067c0cc89e508d6118457d862d15e5286e0cc819b033a286c0a08a229663149428f818f16611b0e6168159024d0f660cf818f033606745538ac9158e277450f8ac506560cb43a183110a0a09fc2358bd5117e226c36187090c810b7e36985ab0752030c39f86910b660ec4394819903360f64195832d19560b7c542cac7027e2c5216fca290d22067c0c7819b0e8a0c4428286c5116622ec45f8801112a2f548188b31226a) (q (ReplayFast.packedGroup 6 0x103405f8a730db9186e30d8fce94e740e410e821b0c42492a51ac5cd0c8e412c3b386f10c4527be39d8b40911f08e416746dda3b230d436e8c3e90bf08e410d46dd911e31442d583a90e7e02fc81c821d0436103421b8249047218842268c331872217c47090190dba1b8c5b548e18dce1b845af488f987e02fc1e2821b081a187c814485f91d2067c0ce887b16563f440ee81e307ba47945c047678c8e18da399c65909c6125238dc45320711c5613f86408e2709fc235888e8dbf141483c4683884e1032321c5bd0b660f1421543338b7216f450582df880e023a0e4c5cf0d9217a20bcc2612275044e2e786c90bd502fe05f8c3f081a104410d821f043a40e41e280bf189223a4319871518a2044c2e58a3502bf17cc19941138be623a432a83331895030e06186df0db22c62061cb0115f102fe0cf8199033602fc061815f029605144e6817914d609fc2358113039229c41b786428393044c0cd80c302be052c0cf8199028a27340bc8a6b08d61d1c48f818f076216cc0be928911321dac2a1853f14de1ccc532417d8336066448f819d142e13fc2828a67116629b2089c19b0186057c0a2814b0332247c1d885b302fa0d1c1a08a6f14b61cac341811282fb057c061814b028a06640cd856f14e215b4531863314b20dac0ce8a17123e15ac53388b314da0c440cf89cd02f229ac235827f031e40b20bcc0c302be05140a58199033605e42b7856d14e218b453141798186057c0a58145039205f40cc819b123e05e453783470a861d0c0cf89cd033a285c05f85b9076e063c3b588d90fce1c6c33182df14be00d43b38a6d0bc61b44028871317311d9e3318199033616e42d986650972299216fc6630332066c48f817914de067c4e6819d142e0edc1d885e10bca29b452a8667006609ec85b908d14b507260cc819d0336285c281850514be1784536417d82be0664061814b028a066c48f817914de0d1c3a1819f139a067450b80bf031e165c230846914c6297c31686310bc229c452c8a6d06de09c4188905282bf030c05f819f0332063c0cd83b10b66286c0af893914ba2794470817d20620c440e4859708d6118457d8af30c5a18c458e8a7115b630841bc827106a6414a0e4c0c3143605f48188505062223840cc819b02be29742a2819f13ca02fc0c782df14e215bc3b585a111ca1e443d681c90e6e0e5455284d315de00cc2f28ace85bf23840618a1b02fa40c428281990336057c52e8545031e0b7c2d08791033e27943b38af3039218bc56d8271012a217c06247678c5a0722269c7ad0f2227ba16fc0c30332057c2b68af30c6608720e4c15f226a066457d80c3143605f481885050622066c52e8545033e279449c80bf02f24a24610889911260d4c3c788d109a621a433186670c02180c5708af105be16c20bec8e10332057c49c80c303361d9c0e4817d0ad615bc57b88b314e123860cc815f1272066c1d885b30e821d0c5388ac915fd07260cc815f0186286c2818aef10be178489a819915f61d9c0cf89e50bce2b3c01980c90f1e072242fc199033e27940cd8a5d0b7a16cc02e8069086a2bc23b3c199033e2794198c46b08d22bec2f08aee82fb030c0cc819b02be29742a2819f13ca286c0c7876b102e168446c902f0f221eb40be8afb0bc617845678aef04f60c34552417d818606640cd815f14ba050c2a2819f13ca286c05f83b10b7a16cc13f817d0cc61cac61088690c02180c57885b105be2b84853805d08690b7e0cc819f13ca0edc1d882df00ba032401982cf03622b3a16fc5bd0b6610d20bec199033e27940cd8a5d11d20ec42d9817d15fe1cac33c867b15ea2b84184834b154a2b1a0afc19f0336030c0a089d505be2aa4235827f03320cc4538815f0ae202fc321c73711c622543214715876216cc92b42df8332066c1988a710e82057c0cf80c3028227544908571143602fc0ce81790e6e308438088e111ca239c2a18cad0ece1c5481885e30bc20b7c53a4715833e066c4ea818f06221414363876b0e2a11845ea8aa104e218c4543433182be067c0cd80c3028227544908571017e16e41db8199031e0cc4554862f0c5a05e45438aa1016629cc6108271012211845f38bf10e861cec83e8bed0da22fac81886bf0d824652198c19b018605044908a1b017e16e42d583b703320ea40ce833120621aac4598a97021e03c4617873b10bd0cc60cf819b02822754235827f0e8e15c450d818f0a0a0cc4539c19b12420ec42d985430a7e2ab455187338cea1caa198c76b03932264321415f833e066c061814113aa24840a48a1b017e23a40cc839506f605d40b8837706e629c45438a970c5e1aac554903108d613e4019875d14ea1f745aa81d1039231e439d8732818706640cd80c315f2057c5ab83310f1b0dec1bb8a710c5e2cba198c19b01862a9c0cc8af91316057c5ab817917620d4c2a8819d14860cc45ac8505062229cc0cf8a03017e063c3c68a710afa1cdc47288e70ed62f542308271116b2d443188b2e8f1b067c501819915f2063c317862d165e2d44138857b08c2206a3c2c57d2315134e45a86c682f30ec42d98b1c82bf06740618a4306622d64282831114e6262c0cd8aa7033e280c0cc8af9031e0ec42d986c317621ca4395865102be056c1a58b390d06172a0afc98b03322be40cd837b09a629c20adc17908d6) (ReplayFast.packedGroup 6 0x210420e454b833e066461389ec89ff11ac033822b0fda224c320439d833e066436e8127027e27b405f819b0e8e1d0c5628b170c2a185c584808700d22dba116c19f03321b74093813f13da09c413f8adf158a18bc0cf81990dba049c09f89ed04fe2b1405f819b04ee16c430c8b0900d2185c54a870101861f645dd415d83321b74093813f128a0d14514818f03360ec42d9815d0b2a166427f85010a0a140c5888b0f150a2c144598b7114e22f5440586d3240e19e4393415d83321b74093813f128a28a405f85f703360574181831106122bb45428ae70d5629c40b18a951906481c43488d9045a15d458886ad15ee32ac562422d833e066436e8127027e27b40c7876b08d62bdc56241638b720ec42d990c70cf62d04393415d833e066436e8127027e27b41a28a29017e17dc0c7819b0eea2f5440983a10fde225446d902f2102057442e8163045a206c641854f0e9218543228ac4845b1b74093813f0332067c4f68345017e17dc2c98641158a08b454a871d018618b43178a07161508b60cf81990dba049c09f89ed068a28a405f85f70336185c2d88067045a41c485d4163831e049c1a2881302ba1dd444a8769033e066436e813f13da02fc2fb819b018a019c03485b10e92186438a8ac482bb067c0cc86dd024e04fc4f68345017e17dc0cd846708d61d2456286190b62019c8bc4127817e262c093815b8ba61d92093c19d1486152c54285050e8a0e740ae819f1406066457c898b0dba063c0cd83b10b66049c5ab86c304fe11ac0ad8b5b06f605d40b8872714e213e43788033006a2c8c86b8b4c824f066457c86dd03361e342a58a850e8a0e74093815d033e280c05f85f7031e066c0b18bd50f7e236c5938067176e021c30a8a950aa21c7a0b1c19d1486152c54285050e8a049c0ae819f1406066457c86dd017e17dc0c7819b04ee09c45938b2f02c618643178a95169e29c42a8871f08ce15f48a7454b873a049c0ae819f1406067452186dd017e17dc0c790bd0a962dd43228b570bc61784591805100662e4a2a5c6dd217a0e74093815d033e280c0ce8a4303322be44c580bf0bee063c0cd85d3163e296c538874115ee2d5c13f815b17aa166428088db16a61c7c33c8b5a873b049c0ae819f14060674521819915f2262c36e80bf0bee063c0cd839d06060c441848a97150a2ce43558a710afa152c33d867f152a2d4c2a8850101c21c7c44388d900ce01a43b58b270e9211ac30c8b568a9706745218311150a0c0c54b898b017e16e48e04127833a290c4c580bf0b72198c093830306222a5c8e08a84824f16cc331819d148616e409380e11169049e0cf8a03111e2c9c13b815d033a290c36e818f024e16742cc850521762a143e090bd0741049e1d885b30cc619945ad8727033e280c4478b2700ce09dc0ce8a43131616e43408b4d024e166c2a5909f16a600cc59184af0cba435a093c19f14060674521888f164e1a045a6806704ee05740cc8af90dba063c85d90970f7a1f0401987a71646049c2f38171150a1d141d046658cee199454248d38b7216cc25c4677833e280c4478b2704ee19dc5ab874302ba067452186dd031e42f42f185e116462d3418690810741199633185b90b66199445ac4b916a5223e331819f14060edc1d88163152a1efc13d827f16462d5c2f18a850cce41d459c47bf82c62a540cf8a0303322be405f867716ae18645a7846700d21efc3b480c50122024c45a47bf833e280c05f8163152a19dc5ab8619169e01a40ce8a43076e0ec43df90a7111e2ce233bc5510e8605740cf8a03033a290c0cc8af913161b7405f85f7031e066c361846b150a42f46138899113622543c78bd515fe0c0c5918a970bce1aac5a68a710a0615f4435416382ba067c501819d148602fc30b862116ae2d3c034854f0cee1efc0b188d301be2ce2469c0bf076e0ec44474677833e280c235827f017e17dc469415d8dba066457c813d033e280c0ce8a43131602fc1d885b307320d3c0ae834b06a62c9c5ad861716ae2c5401980350cee2c8c5a686630e4e197c86b4b15833e280c23580bf0bee03243c788990c8119de5938b39033e280c0ce8a43131623a4019803516462d343ae81b10fa206a486b867718c52c4e38f8467229d191613f846b0c892c060cd819f13ba2a9c36e80bf04ee09fc54086171589296e2d583a924c61cfa42cc6152401215e2338069107b205c38bc83d083902f60cc819b0dba02fc58f8a5b0952050449c8ae914e215bc3a0819f13ca151450d8663031e19e433d8af515c214040708309017912a636e8a5b143602fc58f86630bee067c0cc818f033624844ea8a5d15d215c453887410e2e19e433d8aa3151a14fc280830901c602f66078527180612a4341885910ae2e743d68817017a04aa38bc199033629741bd8571184248042a18b010e2d296e05f8b1f0cc61b742fb8199033605140a5891f15d229c4372856f06de296c53783470e322c063a588ce94b706640ce819b142e19e433d8a6514b6038c6074ac58332066c562813f16252bfe019830d019205745ea4af78c8e02fa574c5ab07522d1439f4a858dba2a145ac4a958dba06640cd8a9495930dbc39a4ac78472085a556cfef0f261d42542c19903362a1254bc6dd0332066c5a18ae902822a5a552c86f0ce529ce0cc819d000a001c08646dd987e))))) (q (q (q (ReplayFast.packedGroup 6 0x66c50d89d514ba2aa454e81490ae21d1c2358c270a0622643b585410a7e3ff2116c0c10dba02fc2fb88e9033e06640c7819b033a05340a589cd142e29ac52f874708d6309c2818895000620a40b9886b0a8243aa0b9c0c10dba06640cd856f0ad629c44598a6682c706640cd9031029629b20aec0c10b720edc25486d0828f066c0a385e31555051e06086dd0332066c0a585e314d9030636e819f0336030455389dd028e09ec13f8a79158a08b405f80c1028e1b740cd8aa7033e277413f8ac502c62c0454a82771502186455e854d08ce184c1cd839f033229a40ce8a1f125a17dc0c7850502ba04a4078817315361dac46c884915260a642e5415d8182051c5808a950336067c4ee8277150202fc36e8aa704fe2b1430c8abd0a9a119c1cc839f033229a42fb818f0f4a1e9c46888190e3a15ec0ae8abe872705bc0bb90990251058e0cd819f13ba09ec53c819d143e00d42f28ab6828f06640cd80c114d2067450f819f13ba2a9c49686dd076e0ec41ce839302de02440498a8b157e18cc1d0839706860d045408a9302c62a142828147025200cc01a8a79156e06c4167865521ad051e0cd80c107260664534819f13ba02445458093157e18cc55386dd14e2051c0bb836d0e961e8a1d0c19903361b74060839d072629a40cf89dd01222a2c0498abf0c6629c43a0814702ee05bc553836d033a287c2dc83b7031e0e8427c8a8507b2204485188dd0f4e1cd409486910a021b4433c8ac089f3141418890a48743051c0cd80c1033229a40cf89dd07261b740bb839d154e0db40ce8a1f125a063c019803514f22adc2f38a850e8a0c4440888dd07421cdc27c8a70828f066c060819914d21b741ce8aa7028e24b405f88e9076216cc27f4393873a066c0608aa70dba06645348147125a02fc47483b10b660e4c27fc6d30e4e174c52d8a710dc61d7a1c9c19b01822a9c36e819914d2051c0ce8a1f033e27744748393006200cc53c875d0fa213fc1a18341150206ac5498bf3036242e45e244ff833a066c0608a1f073a067c4ee8393006629e401a8ab70bce2a141888745154e0664534836d125a063c40888dd074210ec27cc6f121ad10ee32f87048743066c0608aa7033229a41b6892d0dba02fc1d885b30e4e174c52d8a710afa1cda1c9c39d0726066c0608aa7033229a41b6819f13ba02fc2dc83b7031e031c3c7843b09f22a1436883d9218e2c7c5498b7706820e8227cc19b033e03044ee8393018e1e3c1ce8aa7033229a41b6819d143e02fc2dc85ab031e1d1418884f9074203bc07880f306860d0454d8ac315022a4c279861d0532073a21dc19b033e03044ee8393018e1e1c46e878f154e0664534836d033a287c36e869108762a1427c80f101e605cc54d8ac30e6a1ac4538443b873a066c0608aa7033229a41b6892d017e063c1ec843b07420d0c1a08a81152618740b186a30b9510ee0cd80c1154e24b436e80bf03321d1c3a08b77158a29c437886110b950f660ce819b0182287c496830306122a6c54986ab02c50e761c9819b01822a9c36e819914d2051c1b6819f13ba2a541ce85930a9a0f6421d8a7109fe152406387870a3e23748c44549833a066c50f819f13ba23a401a90c88a3f0e741ec819b01822a9c54a83470e860664534836d033a287c05f85f70b720edc0c787890f1e23441d087190622198c3688a8489ff03040cd819914d2067c4ee8093157e024454586dd087629c41ce83d907262a9c05f85f70c621e148a08ac48877066c0cc80c114d2067c4ee843b157e13fc0488633151513fe060819b08762afc54a839d0a922b040cc86dd0a9a1d242c98aa7068e1d0c1c98a6906da067450f819f13ba24b40c7906915361aac54283110eea0e843b487c7018e05fc018803501e62adc56183e3182510ee0cd80c1152a0e742a48ac103321b742a687490b262a9c1a38743072629a41b6819d143e067c4ee892d031e024c8348a9b0d562a1418887750ed2211c0638031006a2adc60983d508750f6654a819903360304534819f13ba2a9c49686dd017e16ac1d486d30db21c2c0ae8a71157e1cfc0498b4517d6099c059439d833603045538a95068e1d0c1c9819914d20db40ce8a1f033e277449686dd031e0e7436c8a7102ba2afc049857b20d21b7c54d86ab1509057636985ab075206640cd86dd152a030455386d914e21cfc348892d017e05741ec86a320950e760cd80c1154e0d1c3a18393033229a41b6819d143e24b436e80bf0bee16e41db818f0e3a233c46c88db11ba2f54181831106122a6c5428a930d5629c42be87350ed61a44280851f0da10e4e0cd80c1154e0664534836d033a287c0cf89dd0dba02fc2fb818f0b3e166c233846b08c21d245628abf0c32185454a8a8302ba1c7446d8bd5061a0c4453c822d8bc62a120aec6dd0332066c36c81278c5a29c2060c6dd017e17dc474819f0332049c514813f13da08b41ce815d07260cb41b587e5150a141427f8a95190621a446a88d711b61e9c3b4854b0256134c094815908c2014c060454b8dba049c09f8199033e27b4514822d073a05741c980bf0bee0cb427f8c83152a21a446c9081160a235c44a803315a617946138ac489ff1b74093813f045a0e740ae819903360dbc538836b15be067c4f68345017e17dc3178ac508d613fc2d88621161201a42a7854b1132) (ReplayFast.packedGroup 6 0x67c4e68745017e17dc0c783470e3a2f5446c827f04ee1dac53585b108ce18645304127817a1b7406080c3028a06640ce819b0296285c1888505033e27343a280bf0bee063c372856f06de049c5378543068e1c7446c88db0ed62f54233846b04ee298453586190b61049e061836f018215bc37280bd0dba05140cc819d0336052c50b8311033e27343a280bf031e049c2a08a610c2a188453585b104fe0d0c8294127817e1b7406080c3028a052c092836f0ade1b9405e8199033a066c50b85050e8a063c82b41258336067c0cc89cd08ce11ac530861514d5030e05e874501821b7405f85f7033e06640c7819b1436141418880c30cc6174c58f8125028215144f2893914b629c42b78127006a11a40ae81470ed60e6413b88d90e3e16c430b8c20824f03040cc819b0dba02fc06185d3163e04940a0893914b629c42b7819f13ca151405e8a1b0a0a1d142fb818f10ae030436e8125028206640cd80bf0186174c58f893914b629c42b785450cc602f450d83110a0a1d142fb8af1024e051c30a88851841051e0cc819f13ca063c57d913508d60532093c19915de067c4f285050e8a00cc0a38ace824b1b740608a1b11d2067c0cc819b13aa29740a48125006a049c2a090c8824f030436e8199033629740cf89d5143602fc06185d3163e248452d8a7106f615c433180bd062214143a2818f024e058c45e88bf0ed62f54233846b153e2aa430c86151505058e18885050d8d049e0cd819f13aa1b740608a1b024a00d454e803314ea09fc2f28aa8824b06640cd86dd017e030c2e98b1f1242296c53880c114ba15c40cf89d50cc602f450d83110a0a1d142fb818f024a049c5548163073209dc53d86190c2e2a7c5898c2082c7066c0c78a1b033e27540cc8a5d0ae2049c554837b02fa119c0b98859153d049e13f846b02f904960cd86dd017e03042a1854118422a7c064c6210435030e36e80c10192030c0a0819b0a7e234c55140c9833e066c06086dd018605044ea80c9155215c405e8a1b0a0a1d1409280be8193067c0cd80c10dba030c0a089d50ae202f450d83110a0a1d1405f8199031e07c40938a7502c616843b5879111b2069c53d827701922a7c30a817118422a0c36b881b14e20ddc3178a86834f07c40cd85f7076e0ec430b8c21109241d454640c9833e066c4ea827700d6032401a85e5153905c60f885f70336186430a8a830e3a30820b1c0c10dba030c0a0819b033e275405e8a1b06221d1405f819908ce118454f8aa10c3229ec316827714e20dec0b18172824f02fc36e80c1028207c40cf819b13aa15c405e8a1b062214143a28199031e069c2338461153e2a8430a8c2102e21b5c09341718282066c0cf89d5031e286c2b881f1034e119c54f861518421864541803304f617dc0b9871d02e223543d3812883e3066c2a185411842185454f41a7806609ec0bec3930b421e440634173833e066c4ea85f7031e166c2338a9f0c3218545418c2117aa236c38e40c38332067c4f286dd017e066c061913504ee09c42d88adb0c322bc4233862f02e5030e0608199033629742a2819f13ca02f436e8a1b06221d1405f85f7031e030c538816302e6119c235846115e22bec57986190c2a18c42d88c2115b60d3c38e8379223d05ce36e80c10332066c53881630ade29742a280bd143614143a280bf0bee063c1d885b30ed623644348c2108761c9a0b1c3b10b661b4c3939200828f06640cf89e5031e17940a3415d806a11a40a6c4d30b41030e0608199033629742a2819f13ca02f436e8a1b0a0a1d1405f85f7031e030c32381478e262bea092c5f7031e1c4a061c6dd018202fc0cc85970bee030c320864715f5030e0cc856d15e614940cd8a5d0a8a24e42fb83b10b66224c468886918421c9c30d8633146902f606086dd017e17dc0cf8199031e066c0ce8125028215140a289e5144624e457e80bd0bce178c577833115f644d42818747184e2264840876b060615bc3d48a96817b030436e8125028206640a28afd12720674511819f13ca151405f85f703362b3c01980c30cc6174c58f8a5b017a29c4610920106a61c7c46a87a710ea2bd433f8ae101be303a061c6dd018204940a2819d03320504511819f13ca00cc13d8afd127202fc2dc83b703361b4419881470192017403380690b622bc431087cd18421a8c35386a50cae030c8cd810f185d051e0cc819f13ca16e40ce8a23006616cc3c587a710ea12e457a412581821b7405f85f7033e066c0b184a9028e053450d89d5024a057423584691552178454e415d833e066c4ea8a75006609ec0ae80c6824b067c0cd89d514ea00cc13d830d033229741db85f7031e0ec40b781750c8e2aa43a38c270c8a226444d87ab0fd204940f881a5056a0b3c546415d833e066c4ea8a75006609ec0cc8a5d0ae216e40c785b3033a1e3c3c888990c822aa42f08051153a2db428185a10a7e12e4551414d8182057434886dd017e06640cd814b123e05cc52a814d0c8e29aa0a6c199033a066c36e80c10296285c0cf89cd006609ec186814d017e17dc474818f0e8e11ac61388911132226c46e878f0fd203240f8900b1fce1e543bd81a702fa29c43728ac8834f1eac186876b0256150429f8fef034e01d20a3c6dd0182058c05f85f70332066c0a385e70532052c48f822c853323a40cf8199031e)) (q (ReplayFast.packedGroup 6 0x173406046758cea3872060c6450f2203047148beb0b8a197433a40c18c8a03046fb47bfa21e0f82060c65d01821efa3f2c7c10bf617f61e98829104a3fec43b85fd035d17ee2ff85fb035e199433947c183423fb4441843110ee3fec3398607035d1efe70f81a10f4638947f688770f7b183c6e040c1867203023c8c7910f730ce432e80c08f5317fc2fd81af2216199643b87ce81831cec2e385c5067e199406086fe8ccb40cc19f82650cca0aaa3d3c33f0fb11e467108df70b9a12743d1815d0342170c3e983d11fda3fc48c287908f4738942f98e1e8f2306842e1883307c2131c6ea478d9c3617cc70a47359c36385438487348f17372c3c4c5f31b891e1e71685f31c4d1dae2e286350bb21ad23b4c6bd0d6d1d3e31685f08e97129c6dd4749894e36f239bc73b0dbd1cd633988a51142229c3e98871108a3fec1e986090c0a06ba36ec6830db91cae28d87d30e3f47a420646dd8b8a1b74206471d8e5a1aea38cc3f703c6209a19cc23b06711c5621b8713849218f2380c4250b7d1bce56a86708de3129c6e146e581ba370c2538e288dc70ebc1ab83590187171c206840b0186021a36fc53121421a0c36ec42521d91b5e226913c8d8f169429b46c3881640e4208851b23cd1ab66fa86111bf91a9e42a92828cff21fc21886798a361ab2322c5c50cba19140d186150cfe1a9c33c8bc517be03743dc8be70be617143af86c300be43ba361c75f0862017c356c411081919e62e2865d0c2a1a9c33c833b066a0f0417382ad000e03746e18e291bf21acc2f986ad1c4d1ace25382b91fda220c21887951ff61044358c0ed183a055c85746a79c5a2fc433a46a588220fc4864467f8c2a068c23f867f0d561a9433b8de50a4e21fc2f985cd1c291a9635586150346057435386a48d57127424f8dc68d4f185423f867f02ba1a9c2d985ab0b722efc5e08537095e13c4263852716c91a9e30a815d0cf20cd435385f30d561ab6213913d22ae1a0c11f8631028e18a2355cdeb1b8a376429384c7200a310c62c46a7915621fc26385271b991a966ef8e37098e1a0624e861a8cff113481c8ca50cfe16ac29b467f889a19742e2867924aa0cec19a800b07820b9c15646798cba171410e821b0556099411d86648c2b171439d833f0dfe086c3ec86148cef38dc3088e1a8c8b05742e28dd117921914703867581ba0e64156833b066a199617383c08cbb08c432bc25904311916705849d0c22380c30ec4c70c37120c426884b1fa23f9430bc3d318860f8230ac7050aae31a2308c44d0bcf40e4205851b08224982064c26d019117963a0874e8bc70654834429980520a622f0c197102916c62eb8ab88b530dfc8c6459f83421d722ced0032389166e8fc912c8b3309544884597802616a2134c02504d116562eb8ae28b2719848aa429f800e0a7a2b8c2391595152e06d91ba8a93480c2db454381b246e2174c19905d114fe2e8892e8a7b195c81b453b8cae1aca292c6552395147e130863c8a0b154443441638052058a0aec0d902b914061c3905c89ff00ac4e342458baa09121c7c38f160506361c7818c89f323c44b044d38a1646fa254c47d229910ee06e91de87b30c9487343a18706496a1cfc56122cd0e763308fe2873700a486143998cc243821cbc565186d0e5624e90ff098a411a1c9c51b097612520f9c1d903b607d40f9926887230cd416282aa86df0c8409b436b88e2034a198c3d3082210346fb431186ca0c262ae8728859b191c2f542b58bae0b340de429985e20a6494781f085330bc406c81f105620d54167422d866a2b420f8c0d90559069e2a3841c831f14f42d1853a82fb128443f417384b6076a0b8c4d107bd058e17c81da82bb196c17a82ac829b195434641478aae1c9a093c35b0de61c9a092c1950612204a064c2510fd608aa061c47101aa034c00980110112008459a40c1876216cc05fd04b0e5502f60cc819b017e17dc36e80c1018605140a5812714e2049405e85930b2e15b453180c914de0d1c38e88d7112a066c0cf8199139a18b438a8a6a819306640cd86dd024e29c406080c30296051405f891f01921bc42e5861d043503261d885b3019104960cc819b028a052c48f83b10b661b4c59880c995d21c9a05ec19903361b740938a71017a03040618145033a052c50b8505033e27343a280bf0bee063c0a3839106d629640a680c914de1c7446c876b08d618bc53540c9817e02f43a286dd0182030c0a2814b033206740cd8a170a0a051c1c8812714e2053409287f1072a067c4e685f7031e0324530816302ba16c20b1c06b045505360cc819b123e0ec42d985430a8214fc5378a6114ca186c33a8726828f06640cd86dd017a03040618145033a052c50b8505033e27343a280bf0bee051c44d814d0b620d0c13b81250b36150c2a08a6f14c218543208a6a824b236c2fb8199031e066c2d0871d024a29ba0a6c19b033e06644e6818f029a1684233846b14c21864535414d8332066c0b14147817a1b7406080c3028a06640ce819b0296285c188819f139a1d1405f818f029a16c40a381638a861504537862114c1051e36e819b03320304061814b031e02f43a28145033e27340ce8a17062205342d88505017e17dc0a38a6f02bb185c3898a6a829b0d0c13b8bd4828f02f436e80c1018605140cc819d0336052c50b83110a0a) (q (ReplayFast.packedGroup 6 0x13246e9867f0192121428d840d20721a0c212878d117a43b2064c84d10963f347f58fe507a6036436a8cc703c641bc0e681cb035a0d242ff80c88cd3226c5f68e19089a329481c83e70c8b10042ed85bf0b0618d2308c7230c2219a43228e17089a1b5c81c840b1c5e14c42088e370be610c2322c47f0c8a1ddc22686d7183240e4205841107a620847e688a9195e37642f986be8eef2f4406e80c3081a40e43418ab50f191b8e2e280dd0926030e29585310f1a109c32e87d9047e1b8c82d80c28c8b226c0d085c3110610c43e98ffb08220f44206840b08c614ac296844d17a216fc27d87771ba6212466381e30c891dde80981a105b241b494381cd06f2078c0ef88368cd3226c5f68e351c32113436b8ca5207238c429685310b7e19a471c46118f1618447098bdf089a40e4205841124a24a341e9802b199620846eb81e31f9a446a308c6110eee385a308c88f112a226430886d51166331c2e68e150f1a22d481c86dd117b18cc81948b58342146c240884b1fd646ac83748b3889a00ac81c83eb0a360fc452248a798b20ae43d446118c22374a44cc48310963f941e984110816113406c8dd2912b0b64241884d10961e6c7e68fe520f603f483681cd07a60f441bb850303c6077c231883784a20ff441b87f6911f06847f684311fe21044240851b08191e2e70c8e2b0eef113481c840b0a36104444e84808e47226c7068bc91c06113436b8ca52072102c208925107a600ac4128dd11fe21c8c25d84c907ce381c200852d0b7d1c8e28d8e091c162f242408e070a5a14c42df8e0f0cd31c8c26a91290e122da216bc81500b60b5c3a486690eed1ba62bf84f68cd31aac24b85c5112a19a471486e90976134424880db1bb51ba671481a10dd21734714888f1c5d1ba67f685c3110622b4419901307c20f7c21b83f7199e21246578dda8cd31aac44a8497094e19a425d84d10b8a2262334c5cd092e1aac44a84a70dd22ef444d85c51b861e2c4158831106a3fac45690130cd236dc06d8491092615fc26c92109137110c210840a8cd30b6434f906d0cd209243eb81ae8f170f8421b90390a621e2a374c1a10b8a170c41986e90976134444ccdc30922036c6db46e9977a171437483e1086e329481c840b0842370c29685bf1b6e036c26c8490912b38d42538dc89127146c802488587c215b621b906285af17342b640c985ae03222bdd13907a115b60d0856d1c6a38bc710857b1c5222142e1888f8be6132c71b48858fa6185c1e884d107ee376c667884981b61b522bdc8471c4115b6424856d01fe12fe25f87a31c3a132e19f8398897f387c3e082b91b8103fe2bd84bf01fe389c26584d11bb2036c36a8ccd07ee078c1e890dd1042087c7e6883d84321b7e12481ca8997185c3ee88a5115e132c6ec80db0daa33341fb90828dab171c360c0131fe5132e5f28be90b8a0b64836869f0d4207341bc86c10e5a077c36f8e330daa094433987f3056e204207fc0ff0976134441e87d307a6132c15c85fa907b17cc3e888a516e636dc6e180db243e372a07fc5f30c2e1f443ee88a5115e2dcc07f84cb10423f441f084372072370c3d5c5311b951afe6eb85311bbd132e2f985c707a60f4420883f7110a375c8508dde81ff0b64836869f0d42073412483790d7e1b0439681e303be094431e87fb0ff210dc3d588e3077e04ac3c288310f3a03fa25fc1a11fda170c218887710661f4c30b84bf07a2134426583f707e6223c3e0867317d22f942a6883c911f171c15c88879b6e22166618871802642222bdce311c5615ec2f98e39214210441e98829104a1f4c42c8dc88af721c43e0456d90d2388c70f856d0f461b4c2e28bdb17ae15ec6ea80d9067e0aba2bdc4c505b2120c426884b1fa21e6c4548fe5097e43fc1f0907b0d420f4c1f9857b0f0a105c461456d898a06847f685c308623fc44198481097e43fc1f0854107e615b421e8bdb17ae419a434c84710d121d61e98821104a3f447f883e118da1202434ce31108221a43e983d30bf621c615c8dc890d31f444528b731b9121760f1906f0396215e10f91a29093383470588490b9a3822424ce051092381c42b85f31c1e428420883d3105220943e98dbd10b33fec43b8b7290af1f0415c8dbc90933814423c4c50c3521060d0867e902b016c6f98dfd102a1d2c6fa81a30d5a1b5c6fb46ad9bee37ec6fa844d081640e420886ad07a637e43e985310b8617cc70048158b9a37cc6ff8dfb102a37e43a58df7034619b440c47158a62428455a90388dd30b640d185c311064a1c41990130e5a0f8438a906c8cdb171425d84d11b9e036c90f84951c02146c2f987091fda21dc464866d0d261ba240cc6170b8617cc7008531214240e420884372331185e41987d30c2d205624e84c50c3637da02dc5cd00b51d263a48e0a9017154c2df47efa2020ab23f5c8831ff619168bd8dbe8183008420183ec80b703043228df700b61dde7108675894e370202dc65d0b8a2f647088e1f00b619d225ec02b07d912de1f88403104e078c664405b88fe388402d84b5896e16b425a405b82ba37046ea8bd717b6068415c805b105220943cc80031fe203b424281431bcd016e15c81a107a20f4c1f88463082e1fa44258485090615ac25d84bd0eee0f9c22a875100b605240c38ae48fd30ae47f5886f0f233074303910a8183) (ReplayFast.packedGroup 6 0x222446481af0c0a181c30440ff80b60acc38c847f0fca2f9c666801301fe0acc2e288c30c2a087c1ae81af059e1f44173861709761ada30ac5c50432086c14a86b70d6a162426b86330d56102a2fecbc91c16382438a86e91c1d13ee27d85cd1bf513ee6f981a31bfa171440c866d1bfe13ec43c85f30e6e380227dcfe510de0f4c33984110e124284700411b87fa173408d42f78f821ea42fe42d7870a011208dc05b023637dc70e8e211c220acc70f87c105ae370471184c5114d0b5e15985c50dd2389419f82978e762ed208dc05b0566046c14b82d71c1638a470b87190c3a333c36a8dda85af016c14b82b305ae381c7138e130dd238b430a80fe85af0acc14b861b10d20acc14b861b02360b5c27d82f68c37385430d8dbe89f7171c30e871909f6186c44344fb89f61b54666461b8f160f4c41488250fa6216217bce090dd2185470742d7852e0acc17b833f05ae389c3748e2c85af068433f861b0f190a5e6f98df91bea37ec0d182d70c3617cc2628e010c2a37fa08dc0d9023621cc42582971c52385c9388dda852f22fc06c811b052e0a6c00580070b8a230c35b88c71b8621a46df48c78566086c10f835d046206bc16787d106360c743cb87d301da0f4c1e8889b02ae10441f890170105230e15986bd063e19c416788a506be0d743e991ae917f036408d887310960a6c25d84f509060bdc7144873800e0acc7f58fe5035e0f4c10f8411081a21cc04442f78566086c10f81af0fa21f3c4298877090619cc30a8e270e1238b208dcdf91bea18746e7405b80b60bdc08d48bd906a0f7a45dc3f721911c06713849d1c5d1b96005899504c219740ed821d06fa0f02355c4210e010bde1fe86ab0916171437282f6916b330c2538cce8de30df437848b38b8a22d2378c37f22590e6e37a88b2853318a4044835b226d046e14c811b00b6171406e8399055a0b8c37882ed11d20e6a45ac4d524fe1242459c35b0e4d226681c8b2523a122562d185a50971223e00f81d8907320a41e847e98b0a061a14cc05b0532046a3a5c317026d1ba62f987c0898712443f4849485330a642e280dd07320ab4171883906fa16e41cd4299853216e42e280dd05ef0e6415682e306fa0e6a14cc5c505320bdc37484c28de3171414c874b0de220e621d85930fd3154c25c46f181ba171c01680110026171415682d107320df4171839b0b6616f4378474b89aa10048c746f18976137426a84b90b7e124c5df8b7b177a017c81f46c5843e4592261c0dd0b26124c28384b90b4613da1cdc33523fe0cd410c823107810bde06e874a8237016c378811b073638a46e184c321260bda1cdc39b005a2fac3918e2087371bc425a839a8bf709842cd439b8b8a0a642fd839b1ba917ee2e685c5053200b420b8829104a1f4c7fd8ff110ee17ec15c8b730906376436284c91c6117ee5de8722899f18c4314439b8b9a17146e082b9073620a441287991fe203ac24181190976132436280c119a10e6e15c802d07a60f441f8918f0976120c4258793073603ac00982012245105e1e98411118d0e6e3c982b901d61fa408c8ccc8237016c378811b1c52370c26185cd05ef0ae471385fb07a620a47fd88388237016c08d8e171c4218746ed802917d60e6c13081fb05ee48741e0411b80b61bc408d8e110b8a173420b82991ba9105e6e081a1098e105c267411b80b61bc40d085cd023636fc198878d108f0984819483f8fa6214c3dcc3d30cf2121208dc05b0de218742e684b50342171414c8db70236376419884c50be637743dc8dde9073307441bc21f242d1fae3f583d2902b171435b86b50a1a162427847eb904a3fc4938478b8822103428d848515ae212c303919e8eef3f943f483d28d8b0bcc1558b37208203dc57244fb9c2a131c6ec411b8572173462c8483167e104442584f5081a1e4c7f2886f0fd21a4487480ed01d60f443388e151bb213ec2a7811b07e61b1420e883f11751d2e17982ac8de337dc3788bc5038a43cc391c44d24a90cc62e187d306611bc66fc8df50c3a373c3788dff02c709840b146f1908e37d2198c33102f91b8e6fe849d1bf11afe0d088831ff61afa36bc74b1bf91afe0f1906f10ae2caa33ac0dd055919a621d85930a5a102489485be8c230fdc1e8454b898a22aa267c8ab098e3842261c2b90f82173471344bf8fa206b225bc5c30fa621fc198c51b0e3d0b5e2e1887f0fa6146c19840c38aa6156c206405b8186388406186750186388402d881501860b5c70884bf096d111e2e28dd917ce306406d802b09ca152c223845507da12442a984010b7d12fe2e6847f097d12de2618e231c0a388470e84bb0992375401583ed1b820ae425b44c39c4238742e681a11156370420bc8a71c3d030e16b85c51136030c24b80c9089a329481c840b091619141f3857f082e0ff2245cbeb094e2ef220bd2510b7e002c26a849087fb0ff43558e2887fb127437840c99c2e129c6df40c385ae20540d0805b0b8a1c8c30884bb0cd21afc70b80c907fa374c06d8849092a124466380c303c61faa1fec4bb05b2133c26183fd0dc6164c061c48b01850ff65e78bd30342170c44184310fa6404c1e881cd08c6078c1fe88390b9a21ac20b8e148d7f113481c840b20d60f9c20884010bb6100c1e986390c6a208412485831f9a072c64d906d13f103260d085c51c26)))) (q (q (ReplayFast.packedGroup 6 0x4aa468c83510aa2212467d1ef0a9122d60ee80488f971f14133871da39a02d233bc04b00920fc40ee90de8c2b12ec38e452f8cee376225fc3650e510216003808501060d8c30a40c9857212843c840ab819209a42e780aa87b7167c25f40ab81ba036429780ab07b51e460758a9922f50f6e7ca83db1e8d1cde3c98feb1fca47a435843db9cfe34547698f9902320ae4250884901d61e543cb85cd0f9e22943c88f96815714bc06c80ab0e6d09a6064852f01b20f6c39b82690b9e037406c87ca8eef0fdc8f6426981b2032429783db0e6e173c13487768fbf127c1e8426981b21f7c6738ee11c860ae425083f70e32209c76381dd04d11f7e3ef8cdb1d1e229e1fb849d0dad1f7e3ef888787ee127c36b47df898e068468f8cf317120ae4250888724e2045c426884b10aa1e6c3c98feb10de000c076917b183a19c409e81dd043e1af4080821b04320b4414d832704591dde06c8d011cca3aec77a8f55098e04642508483109a212c42a879b0f2603ec074816d027a1f7c5fd8f3a8e6f1cdc2d185a72392173421545978196002c003859687b7173c1ed852f01b203743bb87cb8f9622d445348c787ee0f72461c893183922fe2538fba916b3eb47458edd057204641fb926e914f037468d4893843e216619f821a8f9703747a847778b8a474c42c43db8152173c3e584370a5e17148e9885901b21ddc1ed83f71c86127c2bd488789420ae4938891d01d50f6e26383f707b621ce24e849f1d1d1dde6738cdb093e347c3bb8d1c8f9710dc29780d9015634043e58869893e3992055c8590b1e06241c080ab0439165e2cb836f86de0132054c007047e1f648ab83350152105a42cc00b019627f2424c2b9094e03ac40cd26d07a51f2e1fb857a8a5f037400584532072102c29784250a6e161413380b48a5f102c29790388e6f002c39b47c1898e0f8238fc4c70e3d1eae250840d0a36121442587931fd61ac600382b90d611ea624e849f1d091d2626388928a5f14bc3a4478b84ce08623c4c14301d91d5e263875724e11d2606c800b0e911c7e1f08a311056146c7f2871e8eef49c43bb884a8e930cfc81982630436062403d80ae8e6f032c7f480af0716062239ac49f0d851c0611f8bc28dc7099c81946d787a241fc362c4c707bd03262e780c88d67002c13086e505c6076a356c2650781032602e80c88cef17cc6ef466d9c1217cc7074615a0b601fc30a466986760f02314c49f0c3918562ac840c89bb08ec8d844418b4616b42784417810202142b1905a80b7016c0648441082d111e2c09132888300b4947811b059d105e02d80c90b9a105c06e8447092e11046fb84330e9222d408d85fd0f461afa220c0dd0b8a124426a84dd092614ac22083b1076e0b3a220c6ab0b7e11042054447882e037415986151bee381471087e5086633340f181ad0f963f340e6862905b2111a314c4170c2a171408d82cf063e0c4c8118e228c2b105c08d82cf076e226c2268ca52072102c296866909aa1aaa219c5c722dd105e1fe8417056638846fb87e51c3d105e159866d0866105c30a862903c606b43e58fcd0396092430a87010cda0f5435f85f3089a40e410e863d0df619dc3c34629999612746674417886619b4159811b059e0ed41db841710523fec0d7821f04360cfc39180050c5110ce33685c700260084060801109760ff415988731096120c219466d87aa37cc37181a30d5918a63148411084210941e980d520b620a436280808c5349f4205461b8b8a0cec15883850439185e81c840b0afe155429b46159c161274703444b88961aaa2f2c081201e0222064c05b0bca0322304c62917c60212302c19b033e02022f2c99504c20b3c0ff82e303a915e613081d489f7124c24a85070971129620585810a6d10ce71487e51c4d0ce617981d4844318bc2f841ef80160a6c947821b06ba0b3a08dc35d086503fe93883f71fed032602d811b01fe03240f78e210e9207bc24b82210672171406e8491092615fc11f87d906aa051c29c90590ab218a4044808700262f8a110c0dd0dae0ce411044a383221792110c4a50946129c0d185c5092e124c28d849109760acc3d188791fda220c2e18feb1192404c41981af035a0f7c10f81df03c20fcc1f087a304410cb638486ec83df03742e284970926146c15985310dae07bc70b85cd1c36068470a878d0e1221e47f68feb119206bc57586ec83df1b5c2e681a101ba171424b84930a6212442bf84bb056607bc7058beb1c5e38dc2f988791106170c7f59013106606bc0d683e1043e078c21b8ccf0816086442486ab0492376c26b906d1c6907be24b84a7094612940f787890b8a1eac24941ef8566171424884930a3614c40f781a1097621e47f688830b863fac4649013106606bc0d683e107be087c13a81e107e6088610d8219065209247e48dcb0dde1bb438487410af20dd43868be5103507be0d084bb178e2f2c7048de31c1e17cc38488791fda170c7f5886f119220cc0d781ad0cde1bb41ef822304420c3c19683f703dd03fe02d811b01ba03fc6fa8e171c222f4415987150b9a1e3439a40ff8236016c07f8df70b9a0acc7108e050e321f9466684fb0f460ce619c85fd859e0cfc189839c89f71f940d080130d66371207fc11b0b9a016c15984fb034203742fe80ff17d638bc38a8e370be610c443c8fed1fd6) (ReplayFast.packedGroup 6 0x9a217bc49d05720bda54cc06301b2173c7704783898e1e0a52cca5900c62a6406e89211d152a660d0806307aa131c24e861d0fca228c42a82b9083639547e980ab1aa5296652c8a98952f037478d4a5983422a6c263806307aa296424f8c5924e2106c42a8fd3152d2a6e0318a5a9533018c06e8a5c952f02ac2e78da08fd30ca48ec418d8fd241040c68704952b1acc46c4a93952617542eb8fb095273d4c2e98f5494f3173453c4a8d8ba2173c7604a8b8ba23aea543c49d1155297e2e88a5e950b17447324a6f8b9a29ba53dc5cd14f52a0e91184169503099c8ab4a798ba229e253dc5cf1f1529e62e78f6294eb17342e88f52940717345014a718b9a3eaa537c5cf1dd929b62e685cf1d3929ae2e68f1c94d33a3c2e98e8c94cf17342e78fb094cb17347464a6380c6298a40cc41b10323fba531cc5d0d65207e40f8fe894c317cc7494a5f8b9e3d5252ec5cf1f59296e2e78f1e94b3173c747406381ba018a48fcdaf00ae3cb243ac0d91d7910e60b7900b202a1ed41948151043a146c43a40638ba2018a042c159094e249a031c063087202146c0903506b23bdc0ac8057010a018c21c8d81123e198c25384b5124e3ff420d85cd1eb5295679e87eb1bf1291602c8d70923f018c21c891e9487290c7ae85d51f75290e2eb85d31eb5247e2e7891e8eff036472240758efe01d251ac0d91dcd28c606c8eac9453163c0c44a238b9a173c7964a038b9e3eea449c5cf1d2d018e5018a2901ba10e403187d11125018e0d087970fa61d7402b8e570572018a449c5cd1446015c44988d5894e2792449c1a10ea23f947f3877b0016001c74a841b044a4324449807303560fc446a4a239e4a27b45114063894e03b403183d29453173406e80850872280c6d389212049288e06e8e569407280c0d0843901ba173c7938e9700ae05642e68fe71f76281e3bd841b044a01d2501c439010a03742e78da893f301546f047ab872207ca36ec4a113c918a645287d10f5510e623f84388a77127c24e853a8c3b12749384439810a17442e685cf096a27e421c861d093e0364314805702b21b744f28ebf06b2106c4938ffc93cb015c0d082b915591b767608eed0342106c7fe4629893e3ac475388d71d5d187636e853b093a03647238a1f1c7510e631489f90c3a002c003849d13ca26bc0d0841b044a10e472d83f107ee015c67087510ef23fac50349f9810a262c4fc8a0301b2359c6af88d71ac927e604289f893ab0d644ea4a1f88363ffa36ec1a10db9286e02b8002940f01cc46a81aa940703646a549f9931618724f6c225183927962e7898c93ab0564548435982ca0d6490a41b5801606d246cc00b11b1271e20d8057219126be24f849d1d39262e24f849d1ab125867fe80031273104442a90f9081906d61308219036a075a497c5cd1b1d24b6250927091bb015c3ae486190c214a246cc261132a08640eb8289048d21d681c87ad849210dc029408581ba02123adc8dd00b205bc21b8fe71fb640e43d9821f0a36086c19481548d8b1f747e445e5a27a1a0c11f87d922ae16043188875252214da095c93f23a62672042c65d000e021411b89010c0a086483b887504ce0cd414d9205078206ec10385e4810b173c3d6892d0256317c77b875b0d66016479e81a301b240d446c8ebd094e05bc3aa8ffd0d8a1e0420883d7010924b6095891f8ba23d7214cc0070531224e1e989af094e33723d6c0070f5a0a66213913d047e1f648ab863105311eb60d285cf0eb6068409587ad1f763a5448f8f248d63104435847ad834a1d6c0d087ad034a1d6c0d088931243129c46bc2b90fc9224e06c812b1e4e3ba4490805922b6224c0b787550ebe1f741f883f70f0217cc6938fc32076235a490cca70d663e123d6c0d9025630147228e570d6605bc02c915b1cea1d543ee878111260fc41fb8cdd11ae092481987ad1d35247e253805922b63ff480587d108221e54358471f894e1ba615c86e8810b1c7c04248dd80b2237248ec1e3229206b246ecfdb10ae014a46dc0590ebd23664498ef691af002c00381cb013e23560ee80b70099234e0ee9122912701647e990c9106a059e208816707b921d60038425081a156404447eb8016233a3e5c4530f8a099c81c86fb0c791eb62f9875e8f5712845b9475b87aa02aa3a4c00b08a61f2c81c471f816e0282372c33f12011b167fe8c431fa914ee06c8e4885d7032c040412b8ba20f54055812b081a102c28d84370d8a1b9429d80d91d4e01648038ab310aa2fec17546e58d8a14ec36ec0d91c791b1609583d50156173c36286dd01b20684206851b15661eac42a8fd31d611b76095840b0d8a127c21b871e8d8b173c0d0812b081a146c1ea80ab0a7603647248e3b093a176602c875a8a7704ac20584370e921032095c3d50156104421385cf01b204ac4c685d907a620947f88c5924e22acc25d84c51d4e149c761853b1d8917664c687eb1c7904ae06c81a10256127c1e98ffd1052209402c8ffb10ee1fac7578eb10c1e30744498eb4825706840958e3b1c92016424e8ffc82570684263843910ea0fd41fb83f3093a126c6068c090256396a29dc53b0e76176436e84090c69168629385f310fd0bae75b8c1505d63b0a21cd0cd0d8904ae02c816f1faa402c21c879d0b4203ec08087ad02550bae00586e504c20bac0ed412b8606)) (q (ReplayFast.packedGroup 6 0x38520c6c18d025618a422588d915263d4c6fb849d19ca2b0477a87eb01523cec6bf81a3143523660c68629089604ac46c85cd02563a3424f845719c9236670f8dc11bce174c24f8e2115820ae43cc8fef00b63502225c6dd0256127c446844b0ba63712314c18d025611fc31488d91526198c24e8ce5096a3bd44e3c939138d2366314818d11b2068409589c714d52366314812b093a127c53446e592722aaa314c18d0c521b7622686c28c5304ac24e892c831b063409585cd0156018c7418f4b1e26366436e83bd8b9e3e920c6c12b00c606342e68f96831b04ac0c6849f0b9a018c7a58f1303422aaa0c6c12b00c6398c7298e8303422aac2e987a88257063424f812b077a18a446c8ac10bee03bc3728ad5154e17043d18859046e000c54fc0571a811b960c6849f02560ef42e085f30c52236446189c71ade1b9479148d988fe063431485d7096a0ef42f9812b00c63e7442c833f046e1f1446c8e108c53063454f8ab7025603bc5518aa71bee18a45674ad5954e379a551c3bd031a2a7c55b85c10256127c4e38ef50c52296a54fc3bd0b8204ac0c6849f00c62a7c7a38f0f00b21d743148aa2959f173c71043bd877a04ac0778acf03462b5456d81b5154e381256dc1a303423cec3f58df695ab018c70887eb1ed92b4e08c8848959f0634198818d02560ef424f80631e1e2a7c2d0875f1f3a015c42c82371b292a7e0318f0f01563d1c6ca883f844a2b3a1dec83f0256063424f847f19ca0ef42eb84b5153e068c49c81b51e050ef60c6849f107e339421b8ac1077a04ac54f81a3000206844748f3b0b360924052816f1de92a7e54f883e91b3127c2fb842f11b2264420d8d9491b3127c4618d94907f2364031812b036a20fc0d18f6c91b304ac2fb88d90256018c538883f91b63c3a095c18d093e03bc09586c3107e11340318ad30bee1d243c688591bca087c11b8acf1a7d2b4e2fb80630e921e3405588591a7e379410f8acf80ae01d241fc18d093e04ac36185f30b82230c3d6844d00c620fc6b686e51e3120fe41f80630b9e3c5203ac41b02b201d41e9467f8fba0732095c12b001619fc4748722959344bc1e04a9f86620632461c41b00aa3ff233fc18d02560cc655b85c28257063424f847f0cfe198c2f384b502560cc454f88c2927303bc045816f127224fa54fc1a301de018c3a48451036a061c7018a5f82de24fa198c49f0662068c564412b831a19fc2f3843708fe198c25a849f00c6171441f8a5f034229c409587eb02de37d252fc18d0cfe230e24f8330907f127c0318ef3107e297c3e888c31e3119fe077818d093e018c3a4867f0bae06d478a8e171ee6068c555467f81de1d240c685f700c62a7c538867e955701640b7900b1ffa1ed4208840d0816146c21b8155149a014a538c1a303423ce233fc49f00c629c43d6867f1be91eb624f87ac94e3018c33f8ef294bf127c41f88a50c1d271e7e98ac0911b002c55f444b88fe002c24e83fd181629c20c6c47f01de112c44689c70bae12d42fb8a5f0be62af47478e93093a2a9c42c818d1b8208dc0b7842f1aa6106c5834a5f889622344e38acf036a2b4c24e8e7303462aac2d0887f11563a44749851b0976297a569c5d71d1d2b3e225888d150b17dc55e49c79caa2fdc54d488d80c639fc077888d0e9236fa446c47f0896175c25a80631ca63a1473f849d01de022c0b7888d127e179c49cc58f030d2236031844b1ca6175c7428e7f093a1eb602c8fd312723ff22efc0cb010517660018ac0889717642ef85d90b9e112c20d80ef0f5a12745608ce5111a3f4c553805b1a6d22362268e548897176422585df8016068447485df24aa2a12225c5d90b9e03bc00587ad093a0f4c4518ce5104a12ec7f880c107da12141f884010a36223453a8aa7177a370422589c71a6d29d602c90c8911b395466a8e4f17ee113c2258db914ea35323d6c00b18161c8c74745d980c6173c742849d0f5a104420d80631ca6398c73f8d5103421034055851b0bb11eb644685c10be6018c0778e530f5239fc744874920661b0c3d68dbe911b018c2e28e530f5239fc1e9883f104a22347f884852506146c7448859067e1c0c10f902a95971ed40aa4ac980c606d47804ac5849231ea561c5cf1b8d2b060058ab8889740e4225840c957f113c31f9254957b002c2268723081616cc2de819b033e2fbc21a4ab990aa20a45564ab7893e002c55ac7d310a62ab687b83d09557132445548d9800e2a5488388d8953340e454c840a955305242434aa78016115c3e28bcd04ce02d41c0904e9547173c7cc4aa18b9e3d3254fc063152a173c6434a9d97f21c8a54dc00b0e452a66204922f241e489226dc40109b60fb253ac225189d29c693c844f24a5297e2e28a5e90eb037474a42f781ba3a2a031c5d100c509a606e887480c70bdc134806314e929962e68a348eff03743bf42f78b9a09a417b80d900c63b7a496c49f14d90bde13482f700c6037453842f780c609a417b81a107aa299c53284a1125a27942e688551536367a17bc06314d509a603182f701b209a475d4a638942121252fc73b0a7a0a84382426981ba0bdc0318f51098e3bd473283d514be24b442a8c59083635fc134805917f6298c79d4a59870206220c6c5c503190bde52c82f69463037451842f79532018c06e80d91dba0bdc7214a9b9fa6) (q (ReplayFast.packedGroup 6 0x12745a4459b950a1e1229dc6a500ea166c29d877f1b8629a417b453b81521a94007800b0a7603bc4728a9a94d3068402c816f1fce1d543a88a690f663fac0ee81ab043e086410d824906522a2a54dc59b0152460c03a81a11b8201640b787550ea229a47f581dd0356087c153821a8a7702a48c180750342003c3c280d90a2e1954726853b0be612da352c07503421a9472a4a95955241ea2f3c05902de179c8054a8b80a631b40aa4a8580ea06843524a6580b205bc565900a94bb036472548f181b23b1a446c0d91d651b9606c8ece8d6341ec83680970005052e49f8985029604fc4d191a7124d179e3ce810080eb01d42f386b100ea1b9454280748ec3127c56040758ec2179c52e80750fd7002c4464075815239cc24f8f030fd602a4003805700e90a06478828094bb1d8462e85fb1e752956327868c9487127c67249d581b23ad23d5c0d91c9901d640c8aaf00e91d863d58a850ec11a36364868c91cb113439183ef0b96185c2d585b9230d1d863b089d50bce1eac095849f034602a40038ce508ae379c46187911add236606c8eaa8f0b036472147618bce275472a80a9001e23642e585f30346127c32d8f2105b2132462c84830836213442a879b1f9a22a4001907b1f921a843c280970ec2239246cc8d91ca928d624f8ab893ab1eac2f3893d034602a4007800713aa17cc2e587911b4a287c24e86551f6d27560d180a913aa127446c8a1f180648c46a949d58346275474789e58152003c3b249d58152003c24f8a1f0eca32649188da0927b02a446dc00f0a2d23660d18330916b08dc0e147ab916a1eaa46bc16f20f522d645a8ef503461a942f3849f034602a400785a10a2e3d6245ac1a30d4b002c2268aa307d61a9420548938d1a0c443454281a45244fc0fb917d03b207041408385251e0f02446c1f924191ffe87e81f9038224f40df47eb98d648c46c547ab80162fe43918e648dcb002c54e45e78bee037437285e68f2348c411b86048bcf179c54b459b801647bc12f859a820b041455345e78bce03742fb86e580161c8c55e8c5e8d67068c46d45e781ba02a400785e70be6172c32f8fae8bcf03742f280dd0346002c7bc908504c20a8410e45e5910603647e98aa71c39176600582a5053e08d40f9459791d21eaa247c0a90772002c247920881570fc48b040a981b2018c05580a91c8202a4055806301b2165c2e68ed68b2f02ac06c80630152037476a849f0ba2173c75c88d71db110e62e68f9e836b1744550412b81b238ea054c0a90156036472180a9015603640da40a9815202ac06c86b2815303642cb81a10156037409580a914de129c2ec8a64815304ac06e80ab00ae016421c849f015222346ec85e51a7102a605580dd0872375476f80a91ac110e651a84390bca358a095c59701561b942f380590f2222340954791893e06942e78ddb0572206402d8d388bcf165c372849f0bcd1b9637280ab0016037461187228dcb02ac21c459781b202ac2cb800b1c862fd4391459781b2165a359ceab015628c4358c49f0d61165e0558a8d094e165c54586b1889a33922cbc5d104d110e606e8edc836b2fd454d41058016115c1338bcd020a02d2095caa71ba902ae0da81a30156175c21c812b01de018c35886b30b2e129c06e8f9515561d2470940ab887202ac095806301ba3d2221cc0dd015604ac2e884388dbb068c3af46b381ba3a02358c0dd1e21165e06e8fa08a930fc48c841b581ba06d214cc069152107be4fd808d15c906d60f7812b00160a6433184b5036a39d47bc8c6f1e0a129c44692550dca381a0dac663096a06d40f780ab0256002c81a8c5f14aa3d4477b84a70dca495214cc0ab02560a640da812b0156290c2fb829918be2a5221cc00b18be1c8c7a842999e7a175c7c241ef8256018c7b7812b00c602ac0da8f48815704ac06e843901561fac36e84a70572198c35881a501de07bc4f282991c3a36742cb87911a350a66331888d00b6350a0f7c0dd0a92037425a87eb0d62223470381ef0d66236414c89d51a851ace06e8bdf10321acc6a146dd815604ac21c80dd14ba037444685cf1c51152670e8c910a923de2055c12b01ba10e435881a500c602ac7408d9700ae1ffc06e812b11691ac60318f11158a37a221cc89303422b5402c87510f261d743e880dd02561b7421c84a713ca3ff43588d9c8dbb2b3c06e812b00161b72449cad501ba04ac449843914b92b56567812b152e03746228a9a959f037409580631e223a0402c87ff116b018c4e347ff83421d443c9875d0fa2018c25389e51ffa1ac46cb459781961ffc20891c90b5a100c2cb47ff894e0ae4005800710921ffc08b88b48f23078c08c8790958b223454b475b823203aa21cc05903421d6c55580e508712ade2e685cf1c5d2a8e0058723089a017c81c4a93843e019c10c8249013d29a600581d903ae0b4456243bd8b9a0ef24e3c5cf1f4123667d5888d1c4d1fae745888d1b851b767458c050e4502a60548ce48c53155c29a45e783421762274c05b1a8d112e0d0875e831b13a4905412b825606340d2844b0baa018c7cb8a93093a33942f384571c3d179e0c681a50256112c549849d0baa018c7cb8ce50bae11fc25a89c71e39112e22586dd0bae175409589ae889704ac03185d50bae3e942f3849d1d0611fc25a8f13089624e43d6444b88a6) (ReplayFast.packedGroup 6 0x1bfa37ec7210df92aa622683ea952b0f149314791802e1e4252ec20b080617ba521c20102f113a602b84e8919f00944674a39893e39ca4eacc43079d1ffe2e887fe911f080444749a1849210dc82f496180b20eaa472c20b002a070246cc009001a1ffa1e5c3cb1095235e1f8927a8c4f08e410d86270c4a108c09348d3804e2afa446c4c5111a1cd22f4c6470bd122be0d181a101b23ada44ec2b31fb5223621b91688f733f447e683dd1552072a37bd0390dee18d23d6c49d20911e8642a8829093a1ee2027c93d009d1e1635e85ee8ec307e40ec47018a0e1ada375c41b1b211b963a087430dd51ac63d090130d611a9626284828c470acc0764621905221543dc432d8be60cb22fcc65b077116860b78b0c809f02a40079029009e0a9605482a485ef127c4b042a5801e002c84282a50b9505162938f9c8257131486c404f809e11fc0a280d909ea04ac7398e910f0a395426482d9034611fc0c78145015239fc17b8497093a1a943ee88af20da1a7c12486bd043a0a8414d8b4b029a149c75142f78016001c24186d7109a0fc41fb879b1f9a336c07e88d3039904ae027847f028a036427a82f7034604ac7438e5d14ba3a94263852721b2478c7f884371fda40e420585f30aaa14dc74f83318b060c4632386348257068c06c81450622390409587ab098a436442a87491fa636da188c0a9062212741988a391cb50cc606c8749028a0cc424b84c905b2068c054847f0d4a179c3ee88af0b860ff46e5906d0d3e17cc32a901b04921af46e2843704321a24310840a8663132406c8e8921b221343a4879b11ae36fa188c4c905b211fc241884d0f363f3445480fd20da073434f81170492077435e921d04320874150829b06760a9c5a38327096a030c258868b0b720c4411983c085ef013c0a280a91ce2394473e8e7b098a406c21b840b08220bdc24e8a391cf10bde728889d21b1013e23f814501b213d417b85f9009e0cc40d1849f028a3e6c4439271098e215462c800308223ee47908d210b423f4c02b8fb31c461c046d1404f834611fc0c7849f01b205140278ed3098a120c42a800311b23b9402c80570b4237546b08a811dbd013e0d1849f0016001c16c84c90906213442588550f363f347f2800320f603f483681cd07a2045c08c824903ba0fc410e804f054233cc0a48b4a8bf30bdc7bf80d908fe0bdc0a284f511e21324781847f031e127c054800f1f02149c5b285cb0caa12d217bc0a9001e1cd421b85cb054e17e417b87c501b2290c44686231bb90bde2fc81a30152003c2e582a7043a0a9439a8437093e11fc0a280d909ea0bdc22984510c62239437289d51b9a2684553896100aa3572372c1450c46374c80d8dde8c47068c3d645f98e6a10dc06c81450ec21044206851b0dca03643b08411081a1cd42c0847f0a6e155c054800f0b960a9c898851b043a195425a8437093e051427a8631082211fc31185f91d523b2c768814b0b41290e0d1849f028a1d5c4b08f1700b238624d0c5f301b23abc80d8ed691cb127c23f82d9099231645a38411018622ae29b840c8bf313248f189a111562d9c2fc8f708dcb1b948f18f74828b11fc0a24761893e31641e988251fe21d842648ea925063b423b0cf9325063c2a352ca950eb9165e0d181a11e7d0516054800f001603644728aad0b2e2abc00780a90a2e063c35285cb054e1f641ac8655096a127c55e8761130a249c0a289a28ec3036400780a90b2e2abc2e58655054e086c10f8abd15821d847fd8a43086e08741248053020a37dc60e8e2095831d847fd8ebb183a3b8255ec7610436087c7fd8f1f183a3bd255cc1a303423bc2557c00f0152036400588e501522abc2cb800f0a2e2ab40c786a4955f003c11c829f0b951a96352800f0152145c06c80750ec22abc0828e1f1f663ed40b78fd30992149c4a191d713592abe03a8f1c8d4b036403a8ede8b2f02a455786a5155a165c054800f0b960a9c10d8239157206847324ab9820a2ae455780a9001e172c153821d0492195455e8ce5086e014c6e04abd893a3a3a55cc0a9001e036400588e51ca92abe054800f01b2002c47287848b2f003c054851700ea3a845558e9f1cb2149c2648487109a21543cd85971cd206847e981051b89165e26480751cb2301c00581051b8a05bc7e9907b020239dc16885d90b2d2ab6054800f20512aae06c8e468bdb191c2f64aa983ba449a54ac4c90f3e214c54a4aa7847e109c3134aa3974a3fd2430c7210d1d1ff643087fc9543046407e459b8c9e166a54ec239242d2a6e4298ab2885308fc2144a9780b23872545c5570c452a160b7815494d3214c941477f893a2ae2374c49d155917960038239247914ee24e887e896f08e40e1448f81b23b22198c0d91dc50bde24f84b680eb0bdc247807485ef01d4054800f00160364472407581ba14ec03a81a10152003c28b82f71f5e17cc2f242f7801e02a428b853b05ee01d40d085f714861d8422b83311fa61e8a346c49f0f7114ee542853b08fe2a5a29dc53b1e35166e364868d0d161574258453b85ee127c03a80a9001e172c28b86551e461ba478f42f781ba02a4007800b0a761dfc07788e505ed14ee054800f0016166c07788e50a751a96005800f01de239229dc53b0d4a39cc2cd80a9001e172c28b865b054a1954749818f1d2212d4747852705b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c47481a10082074412e839d103a25c415482ab01b219540c28943195201e402381fd122e0f0406f8363125501e606880d500f216bc2da892b096603944d14041820606840d1804101a208445f98079064225c4495891701be3982020c1a1034637cc0bf88ed0082422475b8ab902de250c1c5818483db05fc08181a1034611f406981ed04c218c448090391e7507b65f188ed020611f40698013211205fc47481a103460cd419d821320820f044ab894304ea2544023831503fa081c48b897b01e23ada0bfc96702fe09cc13889b5044e241a0bfc967049a040c47481a1034605fc483830d1286024412587f70fc620140f6833506760f0417e80f712f60c5418b8951122e00cc0f440f785fa068c16d82dd01ee03c434889ad122e0c944db86951376162457742e1872e15948ab816a83db259c0d1824d02fe241c18689430122092c3fa880d0fe6065c081903311d22624114892b05c20d144dc8743068e204417e81ed07810b861b1821683db259c126830d1286068c0bf89070122092c3fa880d131208a449587f7100a1fcc0cb9033074607b44bd82e113120d144dc8743068e20441828303074f26dc1ec8916868b0e5c2b287d902d507b64c48967049a05fc483830d1286024481981a103460e2417689bb1be6378c7078ac7027e07b492f430d92ce09340bf8907061a0872170c97b034603bc06c82db05c20ac418283030d2219544db89170a321b42187c1a3074a0bf40c280ef05ca203a186c24d020623a40d18335067641041e0818b01de0bf4172858f12f6267c16d8095100e1fe4125424d86f20ddc4dd88fd128505fe4b381a302fe0932113c103206623b40d081a308fa484c0699157243a086450082371e821c947a285970e1226e20bfd0330fe6224408188ed043205fc06a80d30026455c03d8079046e08ec8448993081a24ac186822713690c360d081a324263cea113c7f311221fd440688e90e8e1194320860113721c9439485a3030e250c1138669131208a609f8345065d089e0c982fd058620441a5897082ff16bc22e847708fa264c4da86410bee180425f89b8820709ac1d782590206241c149828b051e25440bf8943122a23f42c7863a82ff255c4b381a1034606441bb824d0fea05fc3f6805d22ae089c42c8351069e26e40f6c397125505fe4da874712ae06843fa87f30fda05fc495834f1022089c1148307061e01b42fb860312e226dc4c989b90cf61d320bfc957034205ac2b18565137225641a88228820709644b383af04d6068c081895105120a444ab89b502fe250c048837704961fec3c78c2d00ba019c035892b2472264a081c3a7020606141da8103027209644b3826b0342068c4a1809106ee092c3fb87e303d904e60198139122d040e0ee825912ce0ebc13581a103460c3421f8df3045e255c0bf89431796040a21fc25912ce02440bf8942861b00a417881d282071f84081417f84b2259c1d391f711fa062c4dd85690b1e162c230899f135a10fc495410381de065c0d1809106ee092c18687fb0fe6245c3e3881102fe0c042bb897b020626b209cc031006e04e44c747e186a20d3c1a1c9b9226e24aa186c1a1034600cc18685e103d20d241a187e112e226244008295101f0b6c4bd44618b460ebc82d443f88c209ac0d081a3012a0de412687fb0ff21e3c40788e3018a10fc39c8067098a255c1178df89237205479e4915874e062a2c8c0d50cba1672174d0390b4a068c2c882e90b1626ec4d68f7f11da1a443498699136e25ec50090e491d70a4c069473d8e7a23f431e4815898a29c239ec33b066a23a40d081a3122a1cf432d863d15e2246c4bc8df31d6e05bc47a88eb05262f8c23e85cb0782034c17380130022037414d928d0d96083c40a83269237196c19d88e90016086448d82f303aa207415649158342068c48a8029003a37cc5f188f4922b036419d833511d206840d189791be623d41498be3078204b4172810a8e7b06840d1891512f237cc47a829308fa034c39e821892f30cec19a88e924362b2248ac33b066a23a40d08219051a0f0448d92130a3e00b417188f515de37d40ea8dcf1bfe16242688321122a25e4078894092370a340d081a31be623d423e80d30e7b01ec2058f3a8c2718b419f81a10346086430983a1071e40e405a80b3003612a411b8f3a8c270cec19a88e904320a341e0862d067e0ca40d080010346196c39e82e715e60b0c160831d063e39847a286b70976184c05a816d03122cb42738f3c8c27068c0d0833f1e8a3d0432d8335001a006c01185cb19fe3adc30981190b2e1c94384891a95e70cec15681f100164432578c62d0cb6068c5788ab91e0617441dc4af186760cd447481a1119e0bcc90d921305d207541e088f503ea3782577c33b067e1cfa576c00b000a195416482ad0b6316c41574ae98ede078c59d803e95cf194c24945e98b9a17a2571c40d092612542ad88998a0e2262345c31306321a2a570c52714c92b7e0b7809e95b736fc02a8d508bc71a34741405b80ba016a1b9c3730bc5178613d85e085030f1428b401f803e0a0246cc5d111b117962ea85e495ab0f1c8c042cd8b9a0b322a1c0290a85013600980cb00360132567c8a516e52b2e2f98efe958b12ec1f883e68803100464d4ac1a2c62f0a55fc3c500212af62289038955f09641e046298c52) (ReplayFast.packedGroup 6 0xe648e7818e80830e1c158402580821f1402380250082038c05d41078b320f02071c33b066a23a417380e2820702b451480b081770cec19a8047008223a405d80e395a224441e040bb867e02ec4b380e306f20ddc10140e3804a0c544a880bb12ce09bc18b8917032a0c644db874505fa0a544b8833f066a010404581a3049601e43f989b910220b841a5892a808f01041338025008e0a544b8833b066a010404588e901c60bd417383c1043209ac47481a1034647c4145828d12a2241c4da8307027211ac0f480c70f1e1f9a071c967004a011c19d833501c6010404588e90342068c7a1821902060f0417d828b217e041c2c989ad179a246a081c1a103460bf418a895104de093c3fb87e303d503de022821a81c7233c02040258082233c01281d112f602ec4b38371008240cc4b882ff01ee06840d18f451e7a038c32d821d1e862ae4194817f0fee201416d80ef0205038e0d180f7034200940e88f3d008202ec8198f4503e20aac55c8eb70652038c34881038992040c4d641d18cc219d2081c08b034200040d1847f165a13d40b690f308ae02d2071c97b0176259c1b8802512e20bfc0d181f705b902ee1338040804b03dc4bd80410342068c012825f18a6315c05d8989073a0da479e81030636038c4a84103804a0104474811b15a1038e0d081a30082097c62b82b3063a0b0c48b8f411cc2128456b8485068e212c2f08793120e03b40538943027e2ae205dc04111d20cd419f8103045a084c17e831d05860c6c4ab891712a2038c13a880110220d441a789b9017624aa099c33b0439009607b8041004a0c6c474821d067647ca012c97b12ce0dc404581a103462544137830104961fdc3f1880503d20b6c0128133063a0742099c0ef006206840d1813303a3398408c8916804b00940e940f792f6010404588e90342068c07b82c505822b444b3837103a2092c3fb87e303fa254418081ea8407080c4a141fd808223a416282c115a206c410c41d184de09b44a881b112ad03de4bd810301ee1fdc0bf40f783fa245c4bd804702060cfc4b882ff0346201416e869103a20c9407b89b712861a54101c38f137507464bd80470206068c4b882ff100a0b6c07781fd122e0cec0e888e9078208bc0928203026507f64bd804702060cec4b882ff03a2010404588e9034606540fe8ad10782259c135822f0496255c09287f306920a444088747136907f64bd8047020625c417f80e303ef201c3fc817f8082022c0d1826704a6259a081c04106e2099c4b340e38676068c07b82db128603bc07a81890b1626b2023c7c50083011c0718041058a0742020c0e312f6011c020817f020623a40d181f7131214941b481fd05820f041c5838d128626ec0c88741049a245c18180f104520b6a126c741032225ec4c48369034609344db83050d2a0b74114c803100220344088229068e0d0a126c3d90a32036436882278cb60ac20fec0e312f607dc4c48369008e149402088e9034225c415582a905fe197c2f280d912021c940b289b912561d0c0c982bb00f2037c1d341f781c6011c0bf810311d20cec10983c1058204940fa8321122e040c474833b0782011c071817f04260b04092820712e2255c0d181f70b52034448381651256019c06f8d4e83ef171405482ac824b06f40dd85c501cb001c15640e3808e05fc08188e9070a07b41e082c1062a038c0b5898881c7040c0bf838511d2011c0f683c1063226dc3a282e501c6250c1608317122e25c4020834106da0494072880d065d07b619a89bc83a30cd411a8391053e0aa20c3c8e90556176415440e5928606440bf8385008e010408188e907820bf41608319062a25c44db8079137203940b5c213219503964a18989120204fc495856502d5038e1c28184808f05fc0d081a3008e09846f9407983420d3433382bd1025011e023826102fd011e023817f020623a403c894301c625ec07283c1247644ac47e89ad0b1e26ec4cf83750d320c3c39c876d11cd05d608d82a881cb0cd407192151256086c19a8989075a25ec0d081a318ae314c023804102fe23a4022823b12e235ec15d81591de1038e023817f030a44ac17a858f05d101e6023817f020623a40d081a3157205bc0ba88af1d6e01e417283c1066a262409f892b06be0d8c1b391cf055e26e47a285c50caa1b647a089bb0e1218bc3128f3e80f32ae40d081a318ae314c023804102fe040c474897b00f20cd419f82130782255c17e80f7100220441a48351069e25c44dc892b058602ee2b2872680f325ec0d081a31d6e22bc62b8c5311d226241548897027e3d14495832b06be0f0417e89bf05b5011e0bf81a103460e8c19d838b070a09741c68989128637cc55c89bb02de04fc75b892b112e0d1492f8f44808305fc1328041120e09ec4a8817f04ee255c109804700f2262408188e90342068c40e83c106c608ec49580e3055207446f980bb1af5038e0d080d9030a250c09f8de1017635a203cc1a1074a0eb4190831b062a245c4b882a901b206144a18ca901be038c49589a30abe416a023c041120e09ec4a882090082241c13b8957046a05fc08188e90d5901060bf810311da23a40d181ed136a09e413e895712a2010411a81b1036608dc4b880d301a216bc2d380472112081c0fb8917030e0f040b58943070a24ac4bd80df01e238fa020c17f0426)) (q (ReplayFast.packedGroup 6 0x314c2268a7107c20efc26684c120c107ce0d081a31e75074e21b88e9034200040d1844d088629c480d8f3d0a5616fc0e98eb702de20b41df41d381ba19840d081a309b2124424b8513021a15ec00e83f719fd05d6133814b02ea18f405d814b02ea2ae43098638827304e40c741758342068c0ba4191863e1ad20bac4531e75052e09280bb067600940a591cd03160bc42db414b82ea233c0a5417581760cec01288e90742098432d82f303aa076c00591f306360ab20a5c261024a02ec19f833b066a009447481a10a3e18dc21b921312f2486c005802d00520f0417181d506360c8c0e882ad0a6e195432d85530882074c0a58de11bea37fc80d8df8829706840a581751d863bf47af8f67093a24e20bac97f0d261a5c4c1414b928225940488904824b00942c085830a3e052c05d833b066a23a410c8aaf017600942c085830b0a15fc09281750296086455c819103a20b4419481a103460b9417383191d6e3d0c0ca82671be50656828816f12921a4c4a3414b817600942c085830295064605d80250b02160c2bf812502ea0cfc19d8335052a0654109851f0cc203742488c3b078e23a40d081a31e8a18ec14683c1063e0b0c35c8190832b00942bf80bb030e049433080dd0b06124419f8c3b0b0205d41e3851f052a0c7c35c82c3067e06840d18f4503233d047a1897f13021c248258f3e830f02ec19d833511d2195c1e0417581ba19842d281750592130a0bac0dd0cc2169419d833511d207440a58175062a0f0414182910c7505d60de85d70985049601285830b0202ec092814b842618f2092c14b024a00942c080bb067e063c20582c1030e05d41568007015248d20bac5a50296168c47480bb067e00940c784b1024a160420582c102ea0c8c10382fd020e16142c185a7066a068c2e286552462051c2ce81eb12aa24fc4d4896d1356240c4d381910e860dec13b8078824b02ec19f8025031e1604205814b030e041c2bf85850b4a15a42d1833b066a23a40d183c104d608bc10c923f09620a1409282c90536416c86281eb028e04dc4aa893f124e26a4489890312ea26741a7874301260dca0c3c33b066a23a414a8175062a47c491f41758b4e168c0ba85d524ba10d400b81ba82eb169c2d1925d0379041e19d833511d216641e082e306760cd447481f3000a041c2e2829d248a070410981f523e5041e474833503e6002c19d82ad0582041a0a5c025029616042c1851e8297068c0d08f3d01760cfc7a28ab9004a063c1e2857f0b0a160c2c083290002052c75b81751be605bc596825d098e40a431a8f390bb60f9a0bac40b04ce02d4059863b0432006c03d84a8829700942bf85850b02169c05d833b066a23a40d081a301b2038c538814b052a0454087928500460c742c88df30782096447a414b81b2068c0d080bb067e3d1455c8c5718a600942bf85850b06169c19d8335065223a42e0815d1e86131480d8487128226cc4b7884d109e0dec45488450dda052c08a82d105ca1a7c1e0830b04d601e20a5c1a10346008c00e8df30b22024c48240e380561c8a05dc02511d206840d1821d01c61f1405d91d9049a0964132819501b2052c1e0817505ea3d0c0c385810afe046c1cc8f3d04360d94835881504f1061e012821d01c61f1405d91d903460684126819501b2099412c88e902960f040ba82f51e86061c79e811b0731061e55c86d308fe063c08d8047086e113480d8a708297009410e80e30f8a4764126819501b21b4c05d81a103460b941ce820305523cf47a0831d1572043c73081870afe12840a54195817606840d18df31d6e093c0ca816f1de109e62c1857f136226cc36c8986832b06840d18eb704ca1b4c10d81951e86097c79e84c9128209e42bf84f30b5a14ca13cc25f0da6097212fc39d23fa0e620cac8e90cb6065445b425d8346068479e8eb711d23d0c264894109ea185c1f28722849b009410e80e30f8a02ec0d081a323b223a47a2824d01b2225c8e783850626094e0228858849b197c012821d01c61f1405d81a103464764474824d1e820964132824f0562473c1899280849f06840d180dd009e3cf2126d1d9004a087407187c5017606840d18df30342068c75b865f11d20964132824d0562473c18982fb07821cec1b08336849b198c0d081a3001603747308f3d0942068c0d08f3d157205bc49f8553096616942838535241225042638a708453197c15891cf06260a5c17d42038caa27c20e9c1a11c023bfc7b08f691d8a061c0e98e6e83fb0d948d841f79df21c2477d41878aa61b1c25940bb91d202ec12e825501ee07b41e040f785820b8c0c340bb8176003c07b86550bae172a07bc0dd034607ac4de8901215203740d184b5127e249c4c2813f009e3c1205dc0f711d2068c0fb839905520abc4de83850b8a1954480821b028e08bc05d83c111020c5c91980d1096a07ac4b6893f129a26144d4890312260d041b687430bc107de47482c10436099402241eb83d6441473a41eb894e127c7c240f791d2197c0f491cf05620b041c280f683d3197c47485e5137a216411781e905820b245da838d078107a6003865f11d20aac1c283c1062a02a40e041d38942297a0cac935056105fe172831d0215038e3e280e2808f0e648e78047027314dc2aa840a81c708740128585225502ee47489bd07820b0417282a8808f) (q (ReplayFast.packedGroup 6 0x51e07b806d010a01e40688175058200040e8821b240a041e25a814681ef01b404280790002146c0d180f7081a061c33080dd09f503de11c823724ba2c842174085820e03da03cc19502ea01b416082fd075a000428d81a301a2021411b81690cc2037424a839903a24164269916d02ca084c18a8501081a01e47bd841b1b1505a6068808502ea01b416080010a36068c0c3840d018605a40a3c1a303d626a4493896d0cce269c192891301be394473e85271ce902160ca81750002146c0d18191207210340618219084a158c0929265028e05ac7868d93010a39f20cac17500da0b04000851b034608e42ea924d037a156c21181f503a505d603682c1075a05d43928727047217540ca81f5037905d603682c1075a19540ba8729032a407c17180e482eb08e4104814a80db23a40368175066a0cec1e0822f0b3206543938215840a052a0cac0010a36068c2b0855d081a074a0bac06d032a05d20e9c125030d05d64de885f0e4901b60ba806d11d249aa036c1d300da000428d81a3042a2af40c3421582ea074c03680010a36198406e8495073a161c2c48215070a18f20bac1d300da000447481a3066a0cec1e0859902ea061c000851b112a04920bac1d3067623a419a83c10b320344117817504320a1c4284215892a138426f82fa83a723a40ca83350676093a0cac21d0bae0b2432a88e9032a074c15789bd000e0f0411781c283a70654474833504260f04141814a832b0cec1c2852480db23a4036822f046a0f04132813280db07b4474819500da214410c828724810656474859907820cec10a406d8002146c47481a301a205d40c3866101ba125409281910a0e16fc036847720b62fbc217406d82ea064482d81a300d90646000851b0346061c09280dd0cc241642af806d97ba01b46c9824b1f1901b60d18f7b1b161c2403641879ef23e042938f0282eb000428d88e903461034592821b04320cec1e08285050e074c21a8563018604940a3816b1f1a364c47c922b093a24a4301895482d7068c2938f07245a35aa0a3c1a31f063e249168d8c824b198406e849281a3000428d88e903463e4478485271f0a3df405dc66101ba2b8a012c0c31131000647481a3004a02ec19a833b067e0494068816b032a06448548187000205d41e0822f028e493412e8d911f16106c4ac82930499097606880bb06760cd44748175049f0f04117824e828f034405d833b066a23a40ba83c1045e0cfc0128147049f48fc0a5417581a2049405d833f066a009416081750aae051c47d85370bae08e492781d082eb0344160802501760cfc092816b030e000419a8191215206540d1924d04ba05d40e88213062a052c1278f8a82eb0b0417e81a304ba19840ba81d107420c5418c82e5239a01e484a86eb1f1501e64cc892512d6257c4cd894b132e24ec3a1819306f609bc03c425d834614dc2a985951b223e2c20d81eb1321061e0688107017501b6499899900da2572000c0bb066a00040c38025067e04940b581950cc6051c0c890a904ba106c4cc425d83461c24125c41b124a3c340ac8e7c8003034401280bb067e04940b58195066a198c0a3924d032242a419d832911d200040d185c1174e2eac6b58d931b1e0cb438488cb118224cc3db888902aa093c10f8213045e182c4b483c106ee09cc17e82c112e60d2c3ba87f90496022c048836b1219093e01280bb067e04940b58195248625620c8c02501760cfc092816b032a034419a8237002e46f4044418781a202ec19a833b11d206441e0822f030d06460c880bb066a009402e90a90346034419f812502d606543318147249a3c1c160831903a214dc2a980851ced064605d8335004a017485481a301a20cfc092816b032a198c0a3924d1e0e0ca40c88e77094e05643d78667126509364a988ff124906562aa84090a71064605d8335004a0174854816b01a224c40c882390432256c93280671215064649881a31e0e056473b416b81a2049405d833f06760cd401288e9027206441e082c103a20c540b580bb004a06541d0863c8323064406841d3802e105a0cac0d101760cec19a88e9004a0cfc092813902ea0f040c8c22f0cad05d616082e703a1052e16485d70379034601280bb067e04940e9813901ba19841e3833b02ea062c0a581a1034637cc7a28ab9066a0ca4474819107420654126825907820b94156817f06360c7400e810f19fe136479d840b241e1aac6bd80d111dd093639e863a832b068c0d08f431d6e05bc4a4824d05a20bec18c8194849b0ab449b86990d2a25044a3831f0a162804368419181ba198447481a10002068c2e082031d6e05bc0aa87b711961bbc39686350c7a0a1c1e082e703220ab2101c0dd0499074e05d833b024a05d40c5814b0342068c6f9833f1e8a2ae41948025086e07cc1018eb703a611347a18a71049e12ec27390051e79093e0a581a10346080c75b802501760ca40928ab9067e3d140ba8df30676062c0f981d31e86057415982f5078a40a432d833511d2170435d810f0d6e1cb4319831d0d7a19f4377821907823d04460823310de165c384866e849b465c27382f502ba4a1409dc13b021d080e01280bb06520cfc092814b02ea07cc204833b031606840d18df3157205bc49d8f450b8200040aa87b711961bb42a68437201a1bbc1bc87b10f0202842338fd118ae) (ReplayFast.packedGroup 6 0x42a0d8c1dd03621fba14fc8ad06010a6e124917684f30f74001883483df0074025409f833e066c246407d882216f42d9925d00fa036410f809f03de0eec1db8211009e066c0ce80dd1716317c6028c6f1846311408c81e320de411450c87d1027a167a0f7c04f043e067c0cc819b033a243c06e8b8b18be30145ef8c23188a046419b805902de20a41a191e1142d027e027800b000e09e406e8c5e80fb0a7c1e285bd0b66497410f84110b5606641d883bb0752067404f807d017a084c0f7801d03d22afc00982470c3e186431b85cb0df20a6a1b6c2a30b9507be194819f033207bc0028013015a28341b68a0d076e0ec41dd83a9178a30cc60a8bf9174605bc0ac82dc83df3f5c50081ef178a30cc631805917f20dd6253828483df16e41db819f03320ec42d9836d09720b3c1ba805917ee312c15c84a703dd0dd65de8beb06e73074253876280fb027c10f841100be01f41b6c19f033a0a4c18583f11fd63214028400180022cca1b5c0010a950da60008a8685ef000417b436780021ac21b1c00114350d8600088dc86bf000429d434f8002179a1a6c001143d0d1e00088c2868b000453a434380023f6a1a0c00122b50cde0008fd282fb00040be415f8002057a197c00121a50cae000875e861f000443f430d80021d52185c0010ea10c1e0008fe6860b000480543038002220a180c0011fd90bfe000887885fb000443e42fb8002170a17cc00110f5000e000800280a7000402942e180023f5216ec001202901f614f840900fa0b841e282dc80fb01f4170c0010b7a16cc92e809f053e10243438bc5043e10442dc85ab03320ec41dd861f048e318436a8433182a316c2e78c6302be31942988c5f09e212bc61984c7093a168216ec5ab0a2e198409c42d78cc2412a127c5170a6d027e2de85b324ba0a7c1278409008e0ec41dd82470c3e0f142d585170272198404f42cb833e0664507409f8b7a16cc92e83b10776091c30f807d87720a7a023c29f049e102402f83c50b7a16cc92e821f082201f400882cb005a009c0158047170200041e28011005a30cc7ee906f1869011e00083bb076e084402f851b008e0b5c5e28c1505b605bc19490c91fce087481e8249013e00d401b904485af00040cf8199033a43243a88feb20de06ac5e48c17006e00e40b789c2808f000402f851b0b562e0c5bd8b7f05b60ca402342cb8002017c10f85ab033e066416b890f03ce084c1658b83008f3f6c15980468597000417082ca85af0b5c000805f043e0b74170c2e105d300041d542e19176316a16ec001078a004402f821f170622742d5804704260aaa16bc3c500220b7416b8b8485bb0f14008805f05ae0b2a16dc00114c90b5e13082aa8597319c15ec3f705250aae1e285ab0332087431e86fb074204e481482030c7200bc2ee82bc853f16f42d991450855093e00085bd0b66497410f83c5053e01f438d824f17062dec5c0805914022e4c7ed82b916f9093e20883c500221c6c81c844d086e0aac500824e857b16ac1d483390e7d093e1db83b10576093c32d82cf055a0574179802e849f02f421b832911ee319c61c8bd1191a00a460d824f053a31fa15dc33f01790aae00088f718b630e44b08bd085430cfc5cc429f817a084c2de85b324ba0ec41dd82470c3e186405e85f9078a172c14f86f90c6d0a7e2d583a90e7e18da14ec00115c10a6e357873e852f1044149427d833e066413e429380024322147c3c51fad0a2e000875c850b00047fe427d95ba09f44fb809d13cd09f60cf81990eb109ee28d8329017909e60cf819d0ced09de015922684e71744472426b8cb60ab212ec65521f509562e88a5c84a70fc42f7414d8592175c0a640418cc203741c08040849f164c09285070b0e13da126c02d04b6075c148863883231c9447d81910e51092e31b84550e7d090e18e81d0846f14342898490846b0a3c06b41f58ba2422a0f9c023022107a600e810a83a73c3c0a28f948377205c4318528834717540df41a188fa23aa0cac655059216c20c8c4ad15cd05d620e88430fe208aa0b5c005221105a625089231fdd051e189885905ae40ca083c2f900520762082c105002103de32a82ae819f154c2c185be8177033c106840500a1021602c8a8480f30994557406d8c6640e2000c08500da000428d833f0cbe1c14474807901760aac1c4821b24ee087205dc06d206601e403680010a360cfc32f870511d20e34129407980f201b4000851b067e197c38290330c6640e40f981e90582473a03cc26100f10216036865f0002146c19f81fd0e0501e6819806d800223a40d0806d00f202ec072810703a20e7419d80f70109041e0d0800100da02ec07286610a36037424a916d00f20bcc17882ed05c6049428388e901ee147c0a3858707820cd4121821681cb3bd47ac85271ea102ee072810702d201e406888e90e7e196c17980bb055905a603c80d111d205a40b583c105c609840ff81d482d7265403c416984aa051e90d8636820f000428d8abc81cb039400580790542421207bc26100f103968ec807881a30cec8fa40bb84c202160ea881d043101e603680010a3623a40d081a315723d142938f3b01763cf2036c06d058205d403c8655212a0c8c18c80e5059501e60ba806d010a0b04000851b01a201e407b8147062a06ec0de80070b8a086c90284fb020d)))) (q (q (ReplayFast.packedGroup 6 0xb2e0cf819b01060aae03e86048543150c6338c3901b216e42d58199033a13bc508810d05a2008c0e68bd105370d043ee427d987203640cc819d05ea080c1bb865b021e0ac463f802309760cfc5e88c8d02d701641cb408f81b200ac0ce8199021a12ec27f808f074e3112047c19d03320364015810d00ba0f0c008808f07c60b2c08582d1097613fc0cf819b17de028c2a183b707620eec1d4816b177a2ffc13e8059099905ae0b58c5f178a127c2418059084905ae0b581b7093e01646378ae9061505ae1e88829104a3fc42418c6f05362f7a051c04702d6028c539801309762e1c5be84ff05562e2a0b5c04702d62e1c0238bad0542011c19f8c8d01b206740cc81e9065216e42d5801d06ee04342778661191212ec1688c3918020eac249849707a2208441187d311521ecc17d86a10dc23fd21d5cc390723015c28d8466854316e42d580d9003a0ddc0ce8199021a13bc33083c7076e0ec42d983bb017a0e641508539157e086c00a824722ea0b3a150c5b90b56036400e8377033a066408684ef0a6231f20b5c0d90b560edc0cc83b10b660eec0ce83c309fe00ac08684bb02d6019c50682a1002a0e4405e821b0a6e091c8e789ff059d0e462d585b3067e14dc1c8829308221034648439187220e9e1558bf687230e441cbc52708f90e4660782ab893e49ea150cb81171611f428d8527054202f2033c199033a0364015810d09fe067c2de85b3059642fc1f1808f0c7e0e44109842d00cd05ae06c802b07b1028e06c819f0336020c302823f0c860044844802b170d011e051816b0332067402382d1021e12ec1ef8337106909f60cf819b173a2fbc5fc416b8332067406c804705a2042c01183970b7216ac508800503d22dec2a18bc9021e12ec1ef882b1fd60744159819f03360eac5f78605095e2f12023c4b10a86011c63780a309c22f2402c8337074620d441484bb07ba10ec21b8c6b092e0aaa023c047096203640cc819d02d612ec539810f021a008c13e8bdf0b26017c1868fcd1f92073412481dd03c62f142e881c1052a087213ec04701460a6c41a83dd086e016401883d50b7216f420384ad04f90a6e02c8bfa82d7011c5b081e307be20d414d819f033605ac5e28bef141a2fea023c04707aa0e5c258838b01b2150c0cc819d074e2dec5c2851f804628dc14d43a7878e03642a18199033a007408684bb074e004c1d584e117910eae14d8a0d07450e9e0ce819901b2007408684bb0a863f5c1d58bc8871703642dc85ab0332067427783a71715011e06c8199033a05ac25d8a73021a00745be8543170a028c02c804716f20a2c0ac87dd23d63f2404a82490715011e06c819f0336020c023860482d70f7c41a8337014712c42a180d90332067461a8c45078e19840518b81003a07a408682d109760f7c1d5882b00263f945d083cf0836412c62440a38962311433083c70332067405184bb021e10ec168849702d61f7441987d307ba10dc61f82ab881610441e6416b8a8630d40b581cc8147028c2a18c350962311433083c716c205ae0f191151865028e2a18c3505362f041ef851f106a404c417903d10563fac3b78031096231141ea80d90332067416881d102160e7415980050a962e8405c803d03c6071c61980a30ba210dc0b58c3f04260aaa14dc0d90332067414d451f8a8630d406c8199033a147c5e0829b80460a6c168810a8a3f20d4809882b1fd6150c61a819f0336022c5068bef10ba30ca258c39707aa03642a185b90b56067c0cc819b033a11fc2778a11021a0b44011801d096230d45c08bc1189a131487f8b61106a078c8098c331f922fbc4f58a0d23d512c60ce819901b216e41ea85ab072e11fc277810d003a008c50882d10a86147c26284b118ee016418691eb1f9a10dc7e48c9d04920aae15590388a3f06740cc80d90b720f542d5839708fe13bc086802314220b442a183df106220d47f888ad202614ec32f833f2066222c1248fc918ed0e5e06c8199033a1a4417a865b021e07a415884bb067e147c4188ff10a662e041cb90d9173114ce0cc820301b2147c41a837700460edc1d883bb075214cc623833717bd15760f181ac8a670664101819d05ea043c25d80d90cb60ac419f851f10623fc4299882b1fd63f4441a8377004600140ae82b30a76152c506830c8a97067c0cd8bef0c0a30cc257c21f095d14ee86c833717e114ce2a18c3518de436463c451f83320bd40ce90db021d144e21b91928a1b028c42b806e8a0f12cc0e54501833e066c009808289eb067c0cc819b13b227a40a08a1289c3067c0cc8267217d13360f1843e898330040ac8bac897f3fbc3c9830a89670a2c3ee44b197da13145e844af83c606a2256c24909530a2c362429b8046067c0cc90bf053602ba246cfd105f111962dc85bd07aa119223ec425090d119e7fa87b3060d11962038a0883df067c0ce81ee80cf067c0cd89f5156228140338b2888c30ca4196445d876e066c1dd819d038a078c1088a2a88ab078c0e5443fa28e0c32212c00310a910760cf819b017205644e943d9878600421d5c19f033a012402581dd07e22d821d3c01d02190e8e00188bc8743000c41c4397972e139c5c543918b5616cc29a80bc86ef06640ce8376871f32641ba8c028717067c0cc819b13a202744e6438996f20fdc5d6437b97120464601437785ea) (ReplayFast.packedGroup 6 0x66c0ce89fb13b6037c4e440a3a0660cfc32f83c31402028c82580bf04c200dc1d49209001608a205fd07d0b660ec408485c5017e00dc2dc85ab067e028c05e86ff0a621cec2794109806e16e42d5904d0211043611c81a282132b5427940a3a0fa145c2e885ab076216cc19f80bd0a6a17f42654047801a011a047c65f067e0ac2041c33f0739019e01b8c1109a23132023c19f033227f201bc03701b216ac0cc85b3033a011c17a82030cb609dc08781e905622e2c5c384bb17020cfc29b8b990a4e028c802404780ce0cfc05e80470b5616cc1e283c70a69011e2a18083067e03648e7885917e640cc32f804707e216e41db907d20961b441108bb481070cfc06c91cf008e0fc41db83b1003a07bc004801510b20b3c4ff885a80cf00dc02383f101b206640ce808f14e6043c08681ef05a2008c5cc8b7b0106019c5be4083808e0fc453981ef006e06740cc80d9021a008c5bd802b170e2e5c5c0819f0b260e2c293901b098a2c440498a1480cf00dc02383f103de2e0402c80670a360a2c3ee8fc90492086410e83290106119c5bc4083833e066c03e8082811f00dc2dc85ab033e066c25d808f000a00ac011801d02122e1c2778b7b170207441ce805905660ca45be812116f22fbc3028b83043e0d0a090cb7b00b2119c170851b014710dc81c8b88811f12ec02383f1011e028c09081ef00262e72090c03716f9028e0338199033a036408582d1006e067c0518b8117322de4090828b0fba3f241249157015a2e3c5bd85f30d65048601b8b8100b22e243428b7a8147019c02383f1076e067c1d883bb075206740f780510012004c00a81dd14022e8c0e68bb70faa3fac8bd408f8332067406c810b05a2019c2d583a90e7e011c1f885b9076e067c02e808f03de014400481dd1402073436887dd0bd2216c10c8267141a0a2a047c067006e2e045cc805705160c3400187dd1fa221547e490d904922e2c27f87bf170d019e01b804707e2150c0cf819d170a30d40f780510012004c00a81dd175231545fe805705161f448bd81ab18ea089432a904b18e500de023854300ce30d4051808f006d028e02383bb0a860edc01881210422050c0338c3518aa2ff4091803501be028c1ed4123808e050c2a18c350b5606642d9819d1442050409f8a33145a0cfc29b808f89fe023a090c54300ce00c4023819f03362fbc5d491fb0286048c047c3f718cd019e0338031008e282c02383f100562aa461f40678062011c06c8199033a019c27f802b02160b4401b81230286023c01a81211441050e0cf819b033a273c01a8a18824706640ce80d90056042c27f83c30a8616ac1db85b3077608442e885170a6e0db405e408f80ce13fc01b8199033a0364015810b05a20f0c01885430b560edc0cf85b30776023c09089e10422174428b8537017a0a5415189e30772037c6014121827a10fa047c19f0332067401d89c30ee204f41864037808e16ac0cf8199033616cc0ce8037007227044e18141027e272c85589c480cf011c0cf819b033a019c0478037007227040908c5b17de1302090c3f7008d023e02383f7011e0eec2a183b700620484108819f03362fbc0cc8bad00ae02e41458bd10fba008c36f80ac811f0eec2a183b700620484108819f03362fbc0238143011e30045d6805705160c2c13e87dd0ef21e4c1508071039a0b440e883c90c45023e0cd819f028623cc1dd8543076e00c409082110ba216ac2d9808f0246093a047c3b70062150c1dd8121011e08420a1c3bb0a860edc01881210422067c0cd8bef0982050c047c123017a0cfc0cf819b0776150c1db803104222fbc0478a0d008e16ac2de81a908b6324427a83d717f6215486c8ca0835302f42e880d90b7216ac0cc819d078a17e450882a32229050e2e885ab0b66048c29a82810a6d048e0cf819b17de023c50684b30cc203640d8883c8243019c023812102460fdc62d4123833e066c4e7804717de0fdc2604121808e067c0cc819b033a00d450c8a21027a04845f784c1027a141c0478091173605645de412198b6141c0478a2e80cf00c40238543076e066c1dd819d034a078c108806700be028c01a8a19028628ca051c05f033e066c4e7814313e5019e0f1828b00cd023e06c8199033a147a033c0d90b7216ac0cc819d0fa21f740e681cb05a2092410c821f03520acc0ae81d11421011e06c854303320674047804709fe00ac08684bb0146019c5068bdf17822f245fd885508fa436428d82bb17e1019e023802b0786023c06c80670021028e0cc819d01b2011c015810d097613fc0478543011628340518c35188a2fdc5fd8855093e120a051c08f011628340ce819901b2011c015810d097613fc0518c0508fa146c29380bd067e303a051c08f011628340cc819d01b2011c015810b05a2043425d84ff0a860edc1d883bb0752028c5d98ba9051611f43ee8fc90a4e09248198bba8147028c0cc819d01b200ac085810d06ee13fc2d5819f033616cc05c8159139a27044eb830b0242048c1f1876f0ef2276401e806f00e2117c13a8411081614d405e89dd15de0a542a089df083a0d242514047811e011c5d68c010a86011c61c815918ce015c06c819f0332067416f8bd1004642fc085824905a212a216fc0a3006216e40cf819b0b7a02e420389d6811f028c018808f059601742dc85bd05bd)) (q (ReplayFast.packedGroup 6 0x18fc1428497061a1e6c302800700662df45bd8375093e05bc0438b931716038432980fb0976124201bc05f00120f14023807d082200dc2dc85ab0b7a16cc033843500ba02fc3028109000e01a4232828516fa125c24f84a7171602f45c94069800e00241e28047082200dc2dc85ab18022e1c62d813f050a125c24f80bd18fd019e019806700be0024023807d084e01a40cc85d5014606fc0de801505662e1c60084c102320c140cdc79501cd028e0cc8009008e109c0348bad00ce077408e81f9014632220ccc06918b6017c0338069023a0662057c05f008e104405741998012011c2138411033e0674644819b03ba0664633829303c647945c3419b975a028c0ccc04700fa485a051c03318ce0d8416c867e80d3019c02f819f033a000c4148069014604740cc83f100a208040cf819d0066017c0018835105206641f8805103ba0c347e6819b077e10dc343911b179247ec043419b808e01f441e8c76833345840234149802a07d2051c0a30287290400440a38b7200cc02f8047082200dc2d58285092e047427b80a307ee2e4c3c1843b1715047600480f38b9a17e2034c009008e109c208806907120a4a034c009008e109c14587d1000620a41e28411006e16e42d58069000e2e741ba83d3176e125c08e80bda13a194c27b849080d3011c03e8411076e067c1d883bb075206740fa8ba3079e0fc4028804b03ba006c0d68b9d173647840434067808e16f42d980f3086a002405e8c3900be40e428d806700d20024093c3c505ad019e0048047084e0f1401984c700ce311432c87cc817b011c2de85b301e602f421a40f3808e01f402e80bf0666181205ec5cd008e002420480bd078a01f42d9904b0c8e2804035c1270c49017e004805f00d61c6c506406b80d6017c004804700fa017405f8605215a0cca035c05f0012011c03e805700b203cc05f860500d62dec81c8465151101ae00480f3008e01f4035413f808e1044019811908ca212464340f380121a145064009980603cc09f805f171216cc2de8047085a04242dc80090cc612e420880330332067425381191092294c5138149186504fe0048663008e10441c74009808e01f42d985bd085a0024215904b0caa3262079c5bd0b66011c05f842c81470a5c023406b88a601aa04fc5f305f5021e01983050f6a021a034c00310aa0ea41d883b70776311c5248480808f011c0348033081a102c371851b00be14c421b809f17be013c32f833f014640cc1588bd10492098416884c7204e2f2204fc033013e000c42a83a907620edc1dd8a4b188d027e16d8a4d00a501a661f804700d2015c18387b30dc6015c0198c0317b20564043c16f029e09ec0d14069808e1b8c0348bd90066011c16d851b057501a619487e9017a017c1858feb033e066c0348baf010e087c28082d480d3067c0cd8bef175d011e2d5819f0332066c2d98143008e01a40798539017a2ebc04f8087059602fc1098005015a16ac2d9853900662f6402c816f04420c3433084950f3612ec1bd80fa81e703cc02380690066103428d814305b649d45cd40f3808e01a4019840d0a3604fc33080dd0286067c0cd808717de0b2c05f82db0352001410f805f06860c2c1598feb055e06ac10981dd03ce2dec83781d7179101a60238c3f17420b2c05f840b089a0cca023c1ef008e015c61f404783de30fc0a181ef0b5616cc29c8229008e01a465080f3192204941228497069a3252079c03303320674293847d161203cc52840698066067c0ce841b1942325418387b3048a3244293847d02a6055403480f3139509162dc85b30cc204948ba84b8845300cc61f8bd902de0b740ac8c0284433244019829d194107be93a840b089a07bc2d585b3081a14dc61c840b086e0174506866101ba0f142dc82e10976019c84e84c283df00cc02e8a0d0286103428d82db03dd0846179888e83df119c5de41b187ee47aa0d4cbc5170618fc2328c5a82870ca40a18399078e00dc1d491d904be086c1db83b1205206e451f41a382de433c1834143817a16ac2d985368283131c23e413f8b5616cc455412183ba09242834033806e307c1e28033140230aa06fc653077102fe00982ab0a0102be1f8829280130024302406b833e066405780050c0900ce01b83b7033e066c1d88663006601ac5cf8bef059d02367fd830280d700dc01982b317ea129c01b8c1100ae00dc0908bf48067198c01b813f00d62efc019808d173e106c61480df0baa12dc01b85b90b6600545fa84b916fe02e405f40df806e305401b808d173e00cc09f86630b72066c2d98bf509720ae414c80be811b00cc208803700d62efc09f86630b72067c0cc819b0b66021c5fa84b90212087c05f8c150572307457287d1011a0a2a019c13f006e198c2dc85b3033a2fd425c80bf01be0f4c03e88291ff605045cf86050212004c60a8b7f057245ec0198a3a828300dc0358bbf0247015400140df8336067459e8abb01be293a035c037024601ac5fa8c1100ae0dd2035c0370cc604fc0918bf50b7216cc25c80bf0336106c034806b18522a4453f82b90472305209fc037094e2fd2091c037173e2fd40848c1505721b8c01b866317ea16e42d984b903360ec40ce8c2f0e4e28f43848c29006e091460a819f0332243c11f8c170c0a004c22e8b7e824312fc60841098336067c5f740bf833e) (q (ReplayFast.packedGroup 6 0x54404980708a27162423385c7015229ec536830d0f020c2c3bc919d002611bc0ac850d0122014c1e68a6e81230924048821d06520b72233c563105215942ca8a7b0a26280c23385850779119e4678467156d144e4678ab70b12158c41488350aee02a42e283f7057a0f4420884970816144c24845958aca29e42c4859186160c347f58fcd10b9163e3e887dd10b9162e2c48a79015217142b4c30b061a3fac7e685688b13158c41488350152171c511805900ae2adc23788d3151e0ef42b283f70b0f0f3c62188c68b0b0fdc49683d08af7004c55f4577877a119e536802d0ac6119c2baca351405119e05483a900f6288c53784bb08cd158e53c8ffb202615d453d856310ba15922b1c563156e02a42e38a8f08de000c02b8a228aeb158c4678ab68ae3404c7fd80a90b8a15a60d69173039915962e785cd1a59158e0018059144511be2e685cf1b5d0f3601482f108dd059e41987d302ce0f32237c0a90b8a0dfe23782ac86f70dfc1bd44f1804602d2254c31b066509ee18a831b03a102ce28484f0814717347e540678e3649d422987c504ce473410c80670165027605485c5062e0c74156409b842e028c15740998a36021204bc09704f604048ea879d01360c1204bc097106a0f8404e80990951025e8098bfb012e3f222afc2f3032b00b40b980a90b8a065494782ac8ab72c942068423010d119e0b780590232119a2abc0590b3d15468bd8c712165152e199821a8a87002c0d4418d867e17140c6453b800e2a0a1c0c381015914e618287950eb506360c6873b0c5227ba29ac52b010d11be23782b08a67156490242998aa649fc14c453183f246ca0d1c0590345147e2e7859a827704ec0e8436d889a0db228cc6590d6d09de06c827685c30b841544105804e0412276c4a109d90a66016829882ff03640bf412f803a04ba086c5d50219018e007806284eb050c13a401f802a007a28bc5cf14a90fae22b83ea89670d6c25943a981b60ea21cdc557073501a606c80688a23015454943ff8fa22b3a0dbc3ff036d141635b85890d6904ee00e8023087647dc09d42459e9a09147a04501893e0daa0c5c5850702062a258c37f00890d760278e1c867b12c442c86510ba61c84344831f06ba08cc03e833d0dfe08741c6804483271d0c0c944ff89c60f9a265c6610d75020e041814709950b1e16182c700f913de3e988530dd113d632c849489df149c551928289db295c60e44e1863a440a266c2670432019c05843eb804e0faa260c01b0196040a146c28d022512fe1e387ba82e312340b843798e820de42ba881a896f0a1c90c44b38dea23ea251c4a3055912c632885d310c112be00285810b0a02d2256c6510df9128e237839c891714b4092407b8b8a01ea237c17303b64a3c199436d87ce0db42054445888a102a097c0db09b204bc088446b81b2196c0888a7d0d6d119e186879b01f511961e283c31a290a5e02a829688bb16d482a445b80ae119a1f7c65f07dd09de27682f50d6e29f413b44478a2a1b42114c5d10452172a215c5110e0110762128482880317cc18088c906590fbe19f8283855e0a0c15843aba2ae2a9c318913c8543196424984910a56135c043428386260874150821a83870eac0e5410d8472043410d8219038648d4141833287b318e41c78634878317346d843bb90661f4c1dbc9d507b90ec62f98d24875313941d4407b80f612521d5c09500790ea62e28495005601ea092c593004a04921d3d1f704050a46148831500f90d4e2a8835302c10e5e002808883fb07f4392438f871a1cfa1c5c0571aa50e2624e8483158a0f421bdc35b00f9031e94490b5018d0026004825c86ef0c8c03e4193832615448a7850486db156c239808680cf11dc03343258a320c9436840c788d6031a199c35506fe01f2170c2ad0cb62bba11ac47104690b7e02b89f885ab457418042cb8b9a17b215dc51508de021a155c98d1eba129c733427f84fe26bc45f42a3894e355a13fc9af1d29031e13f80c685430e140224299a44a2ee42c08086852f05640d1406380c6172a13ec5850b16164a13dcfc92042040213ac1f5157d097e24884470929093e00580b0848b40440e5419585620ab4378835500f900260048194848300245764079801201e2012c0090049051e0048146819f002406740e38012038a116c009080108a600488d8844f00243ff4221801217ea0fac0090bc907be0048a9883cf002438a41bf80121aaa0dbc0090c8906a60048722833f0024116419d801220220ccc0090481050e0048570827f0024568411d801247ca084c009247d034e00491f0817f002492a40458012011205ec009193502be0048c968147002440e4087801216fa03ec009078101ee00483ef0b022ee424888b3101501a617a822680cf01ec801405f87a6011e7f282fe806f034c61891c2806b000c4684033891a1f02004c0af001216e41db8143023a1b442f440098012017c1e2804708220a140198bf706ea127c6258c450b9e194c2e54033801216cc2de8047086a01f401b863f00be104414983f1061a1e6c183903d050a181400380050066019c0348bbd02de0fac0438437006a0282034c3f1001218fc0198119010e05bc034848a810f0fc401990f501f501a624b80090c7e011c0db8ae708120faa033c0470822017c004807d0b7a16cc21a80bf006e) (ReplayFast.packedGroup 6 0x37406982828187021c06182a081a709ec19a833b01a604221e5d2590e7d0ea6016920c848701f403c864d0c7104de3a58243026d0db6253822d954a0bfa0d4caa1200242ca04cc73309c6026424840e381c608b4226903907b2113481c840b0aaa15fc1f381b707e2169c21a841d078a28042fc81a9089a102c20890390a360db41e5849d0752150c55f802104420f3c4108829104a3f347fd8ff1090e13247c78f6710ba34ca1b6c3d7089a102c81c851b082206a423f88d3078a185c1f383f114020db21e5c3cb09090db68f3836d093a3ac21b6d1e70526127402c8dda868b400455041a9889a06a481c41ef85620d5415641a9845a1134205855507b2169c0d4841d086906a60d4802106da113420585550822038c0f788d30afe160c1f3863d07e206dc12484230bf20f3c41088291f9a3fec215843320da43c41a28f04886738ac1a28f2888573b2442e8ce8884737e41a28ef6883b17443c843d9889a102c2aa836d07ae14da1b6c3d9089a44a481c852d09120db21ecc3d7089a10742d3842309fe0f642054423889a11cc205441d883a42b220fc52d0a691076296852b083910162118404883b021c26a843a880b107c04343d988ea0f621f6c49f05090f5e2a183ee879b0b6488d87db0d410f0602a80591a990ef602383ce876f129c02f43a9800a06a2116c44d0b9a417c1888647075208b41c786f7230508b62268311075217341e290390816172c11686a30bd10ea6226858320710e76365820f0599031e063860c8727134c18c844707d90dde76c849d1da90ce6192850b02210a2614483768547057403482c105370cec03e4299a4ea1c6c229855509e2060c29b426381b20fba0f3c0dd03cd095e1d484e518322b541dc825e832b095c13180450a9504a613e8a5881c3016469e40bf8c6e18e42c6873e814f242408840a1815217141a7839305b5026e05485c5066a026a04ec49d0de6231204cc02d053101ee03d80be81270bfc1818feb202606b40e682b305a2074203dc0a10b9a367c4698d450252173404e8d650142367c4698d4500a602a404c8d8f005a157c0ca83c105a20384049807b1ae612ec1a740998b9a02846cf829b197602746b288d31a8a02a42e280a703c6024c6b98557060e0f6c3ee87b30566446c1578db106520264399429b889a4a32070c49d0992107204ec0ef079a027449740bb867e0382050c29b0782173405d81c51b320f346b284d1148632ec7358835077a028214dc33901750a4619a8c8100f902ee05d892f0b9a014c14d8d5681770b4449785cd1b32027405382d9012636c405d84bb052232ec73581e308650a4602982a3014e024c05d84bb0152171415682b30562014c148839d0b8a1ad435e8671113e3f441f084370ed50e7605484df0d52367c15084050886192431c85f104b212a2148c0bb09ae198c05485c5091212e482c8290819f1b2c16740bb813a03bc05485c5055a0ac41aa843b092a1adc265849709c210ac365838307ae033c03e80bb1975069603e80791901068602c8d6c814f367c0538d990b9e36bc46987a1077a3512094c0591ae5029e04e85cf1b5e12743ab84370d86367a04ec5cf1b5e02746d3849d1aca02fc2e28129034232ec0608d571b320ae405384c51b62069445286710d7a096e17a86b6834b12743e9885307a60edc53141a18b9e36bc04e8da7093a359405f80a90b8a078c1eb8d9900560fb41f8882707a20acc8a188208253173c6d7809d1b4e02fc25d8d57014f127415c8c590aa249ec46281e103c6118c425879301da03ac2a7850302521c5c3d2409d9aca02fc0d285cf1b5e02a42e2825b08ce32ec00e8d57094e11bc168812f073a0ab4261835509760b3c1da809d041e05fc18f9083048e0fc402885f10342029c10c446f8b9e36bc6ab80bf05370ae40d280a90b8a35cc6cf8283066a0a6c10c821f048e0d0c821805908a6351214dc24904ce3f2414d8d4488cf02fc05485c503c60f5c24b8491097639ac219c57110690f5e1fb80bf03c60f442b88828877b0cdc6b943b78822146c148c40d1b3d096e6b283a91b31093626282fb10a64362125c2f3067240a4006908483af01f4126825b03ae0a44125433984c202a42e282f3067209ac158831b067604720a8c4c50942107207dc4c511a103e627b82fa81c302a42e28282817f17442e68d82814317346c788cf1a89024e2e68da680a7014c533409185a245c40d640538b12158c0548a2308ce024c1de88d3004210cc55b80bf08de29b421b815906160c343bc87810a1a02440298a6f075215d2049ca2308ce16242b18829106a02a42e385c501262adc547801b08de29b40ac830506161ed43bc80a1086e0f8425d80e108b6146c20684950822323c50140e181521714052c3290505028681c840b0a3610440a8807102da322a049ca230a2629b42b18829106a0edc1f884670b1202a42c5830b061a1de43c08fcd01260f8425d80a114de007436a846f02b214340488fc9014a0b4480440a1861a1e04182879d03ba05bc02980a1038e02dc07c811700a1024e2c4830b0ef20c143da879d08ce158c41480a9086e0f5c81c840b0a3610441e9809308de1b54537816f0346038407d409382b2024a289ca2308ce162405485c714f64674536801308de0c1418581590f6a1de428984372072102c28d84110127))))) (q (q (q (ReplayFast.packedGroup 6 0xc047f8817b0d4a3c3a0bdc49302923c7c17f8fe5011a00240168531072646d41f8853e82933c8404681491e1e002424984f901f233ca0a4c009011a00b424981f90ec2089c00b8e551ade127c08f8f1d02920c641664149801207e4016876121fa0e140cc82b503f601f2080d0870011023677a8009092602340808f1f093a05e478781491d56041c1008cf307ee454a0a4c1791e1e124c24e800901fe0844679410181fa3c3c0808009029205ea080c1dd02023c3c0bdc009020e3aac24986c90b9e17bc1f880eb0dad040600481dd020105e60048493009e00b432d82f306fd05261008cf307ee0c0c8a98ffb092e06b4159851682030bcc8d9408d811a3bd204ec3a900110236790809d011a002441b81aa813b00240ee809d03ba00242498149005a04047874149a41a0022080c2fb1066033a07ec2210011033e2628e6a813b05e4679409789920b645509021223500e60cf833b052100267818039013a124c72a849f019e0054027847f00123c7c25a80fd1e1e040404b8eab003a0bd44bb80108203124c027865b093e0b4413582b10582052410584b1222a258c0e3894e81fb124c027801500123c7c32d847f0786008427b82fb22a240a478e85f3031a3c8a067c493009e3bd407e8f0f02f63c7c72a81010976131c755865b05ea09ac0f780cf0d6d040624982550f59025e249849d0c3a131c04b8757109a379c21b879b1f9a006c8d0810082f7198c2498e55093e09b416882f51d56131c52d86c902f62134938426d8926395424f864f0cc6013c13582b114b61b2435b86b509760e0c163820d11ae17ba07ec26f01fa3c7a12ac3f104d903f632d8432813b00e407e827709263c7c24e8f210ba209cc10582b30582095478784c5210602741f8878484ab0304832825484ef3bd407e8f1f1e4209dc7878e5509260e541f884c504d909de78f803904df030420184bb1caa09b624982b90aa2248404e81dd14d61e1207ec0390926013c07e8ef5002a002207ecf2109263c0c07586550b9e03f416891831e1e124c2628483109a0816454869f0d7a05ea07ec5cf0caa124c0278a470566395424f91831e1e1314352908306d6228c8b4884d10960fc421b88a91fd606bc1b785ff1e3900e601c8cf31e06124c32d80fd1e3e081477a826d05ea3aac45385d1097109b667982051dea124c24e865b04da3c3c45383f720923aac25d9115001a11aa136c4931caa013c13582b3093a196c67982771d561d6c3ca87970f262094452884b071219c437483e50ed10816249849d0cb6081416882f51d56229c78781e3039a452c3ee8fcd0fa60be41e985ff14d6460a102c493093a196c027826b056615743e887cf10a621dc33886bd22be1ada07ec03919e6124c23f80fd059209040ae8eab1caa127c07f8f0f09b6147a07ec0fd05ea3aac679865b0926079407f84a883cb03ac24940fd9e0633cc77a865b0926013c13582b31caa127c38c84a8807333cc78180391e4103e626283f7209203ae24f8e54807303f477a8493040a3c7c2e882b71e1e03e401c91830cbe3c8c2f98f1d083a050c323823921c609b201cc2051e3e124c24e80fd1dea174461e82f905f63f3445487970fa6214c7e481cd07a20f4c13781dd03ca00e41f883fb07f217bc72a86bd02fa03a485980eb0d3a15041a5837881f30b64755802b089a197c79180f90be63c748718647083a08e4136d26710a2158421640f981f2124a102c0fd1dea124c027825d05a2395424f820505ca3aac264834522390816249804f059203dc12e837d040a052c1ab822f00f9081610281ed00f9047e20d805e81fb078c249826d1d56132416c911b079a24748a587dd1f9a0d243cf885305f241ec55080fd223a2314243857d023e126c15f86e10ff909b60f1849308e63c7c24e84c30cbe3c8c15b8f0f04da452c0e6821f0fba3f343e982f907a617cc20880a31e390ade1fb839484db0b44261865f1e4617240f18493009e30f4620802b04da17cc78e82b7179a482c08a88fd22561d9a15bc6470926013c25d84eb088e0acc15482e1066a18d43b383e300f20b2c19185e884db12740f182fb05fe2cac8a988531fd60fc41fd83f920de157425e826d056e12ec240851d0a420b4a261c1e30926127402784c314d61f9415982ad05a2452c0e687dd1f9a1f4c8d482f88987078c249849d009e130c15982ad05a207343ee87d30c2212e2261c493093a1c6425cd1831e1d11ce32a8473095310cc787447389261314239427d808e1dda101c59308760bd4101853d04f9128e2518a6a892712a4249417b9fa23f341ef817b039912a678d81cf8cc217440e744939dea124c78f8f1b078e19848258f1d0947248472a44938b9e124c78d44958b9e124e32981ce89131e1434f44739cd60fdc4158ae91ca9095e06e866104ad11be33084a288cf2254899444d8ba2460a223c49d035a1f943e887cf1fd629ac429887705fe456488586db0b96197c79140998cb20262219c5cf23050dbe2f483110d7a1a6a0c5c18b0435012e1b7804a88570b6404b40258cb2124c01284f4826b08dc09a427d84fa44ca1b2c36511f61032150c659054214b4249430986b60c220c4c50f0311108e205840d0886107a0c4c50908750106020818881a7198406943e9804e0fa20c5c18b20710f6633080dd05050f5e19a807881a7) (ReplayFast.packedGroup 6 0xc22d820b04da233403d826110e23412125c8711a1107de24a82fd108a0c0c1e386612096092c09283d90a360ca40fb83371dfd07de376833703ed098675f832d1519092e1818337001107fe0688f450cc20f1c79d812507b2412c24a851b065210920ddc24b108e06ea0eac12505c20f620ddc0d3037615e208ec49f1cfd0346423824b01a209840dd81d503fe04720ddc261132a034417181bb00f911ae19b846a831b20d4458818c88f33d642f98f5288e732ec2f98cc0806b131c01a447199a617cc666418d898a44940c690fe87630ec4695446fa09638ca091c1230f41051e02a814688d70fdc41a88290b0d119e1fb8d2288af37a402b8d4284431e5c429822085130fc4144444d809e3e82039c225083601ca1d5c3ab0ba60e6a223c21f235911160278e12834301540d042bd80aa291214fc29f0d4109b61fb826d057910ee0658013009110ce24f928283b3076460e40bb8cbe02ec8c1442d866e1a9a212cf4108023cfa1fcc3a507f1108616d8ec4882710842224403878e036c7ef43fb88e216721fcc3b505ca0e4a1f5c2fb093a1cac1af42df893a047a135c26b05be35a207dc00301f5095612a809e87cf1004575815e87cb0fdc1f1c2f91fa20f7c88c825e87270b1c52340b587ee0e4a020c005095e010405a439b87361f62048c52700ae02421edc3370f41054602a815087a3015c18243cd880a108a1d4c67900bd0e8e02c8008873744f421391570d0608fc1cd84ce80670bec42984c70ada00ca1b6c2e706d90e461948390873f0cdc77b4393893e097a1c7c40508150e261fb8388871b0b9c16181d087130eec17d437f86c636921bdc5550ab2177a1bcc1eb23cd0dbe503830681fb0fc407e436d85860ab20bdc2b906d900b6021802c81fb0c0c80982d9223603f40bd4017802e22d211ac0b5046a02b2188d05f071e0c421b5c4a7023d095e02b832a805b1984226802c836f3b942f98ede835b36942f98d9e814b01546d240a186520f62016c0e3014a37dc041802d036e3d5a016c083005a3cec12b8ebb0cc20282052c661078602941788e252096387c3d183c305fe21bc50087bd1c41029604180a503590766332860e835b0f0c330904b001201640db8fb9035a3eca052c36f01060f0c330904b04ae002402c81d906d602940d68ede86d700240ec83c30cc2412c7bd833706d5076612b8ee5014a3e02050c0a12305029619b81d9105212ec052436f810600b2052c0dd0cc202921b5c5f306050d9619b8302869f164c233843a821b0054086425f808e0f420dbc4e301ba19841e1902904be06da052c25f069d028616c80dd0cc2002405280a0836f02a4399865909c612442a981b6869f10ec2a483e686971de41854349873e0d920b1c5c50c4d04160548162813717dc03d40998152186a03bc0a90da900b633080dd078e00b404c809a80870f0c082845707d6099c01386390162086423c804300ee400a1a2ca8f19b10c8e065853a8077046401d42f394b202d2146c64b048d02ae0018829068602ac1ed420d841a0a32113c22717850bc649e83ee85db0fdc00183a3105212ec88b8610836f06dc27f42e18652146c16d42d3878e412a055c1dd01550afe118807c819b033420b421780f2085a144c2cb051217a20b4c2b902d10ad619f91ce8523016454f4281a4e60c2a137c1e32295019e033802304dd09de02a82f684df114c266927484db310c13c426b80ae016469d425b85f609564298833098a2212114c3f70775089e1f8821f190a0132110c78914c5084624f888c8387078c46383f70385082e26881d884071094242420192423a020fdc059050907e6010857a83cb02ec14041db803a15ea0ecc2d9069d011610d80450439075e24688c68377486c05f402980520bc484241ad8516027a0ccc199090d06a61bd9246833b0ae43e441999fe20c0204dc46f0b960bb4171802d04c2483404d81d6831b10dc1f8836e82f7237c17c409d8cbe0272015c02b156a0bea0bcc2b9068505ce25d825a82c7197426e861b00f905261e386592095051e1128342820f2b04026410189ce080a04ec063011f027404740fd83ba1e12048c4c508f9007e1818ffb03c6024400f40eb859643542f440ab843e0b2c05580a2819f0f1c16b409d91b6197c19f8147055d02360ee82ca803f078c1d94009813a023400f80091e4617cc54e8f1c813b0234004865f04510236004808d013a3c7c179849302f23c3c004888f19e6229c0b18eaa813b023400482f3011a193c0bc8f0f0012124c364909d111e1adc35a800d19e612ec0ec81db02e60fdc1c6927b092e0672046c4931dea002479080eb05a2033c78f849d011a3c3c2628395056e1a941f88cf3109a080425188a90911023678f800909260b44790809d040233cc1788eab09920232067cf2101d603f478782d10012033c5218cf2819f124c262801f187a31041fb80cf24f620ac418849909363f947f888ad079e121c350851b0e5a1b842b78f23037612b42098f1c81f3042c91d811081d7124c004888f19e6040407c8f0e811b06a472a401f801205240468493003e3c7c18082fb1fe203ac787861d1d5607e408340eb801200b427b8492803f02340a480eb1e1e00242eb801f19e60fdc24981f903ca041c36b8eaa81d70024249802d05f603ac55a414989263c840a48f1f093a)) (q (ReplayFast.packedGroup 6 0x12fc1c6810483671f641eb915683531b2c8604103a0be0a3431c40c7a0e6040a039c41b018e01ca0c1c3451b7d06061818ffb0862454c208822682cf0af46ca41658cca30720b1c98b1aa905361698d1a8047008c66d4113800620d432381c902260fc40ee83dd1342141a026c2f907663f447e681dd1f92013412483f1103d036e06d81da829709640d44133893e29a2098c01502cd0426250822081ef0c840de40d78ba20f142e5864702c502e602b834b1fb1023e0338015010f0f14201824480e336c41e58f2e802f005c32f81ed067e01c405482af058206e410b40718cbe172c007808e80472a3c6e04017804619542eb83b900460b2410a8017047207d40a591b101ee082414d401780460b2413982150bae005c1208071000e07b453b81c103ba01f419d852505a20e1c1c2843f046a0a42038c2150592175c32a825d01ee0cec19a807d0d161b3c184814c8047008c11c85d50432086c0f68071037a082408440718baa0b0414391dc8047174409981cf083a008c04380710172035c0988855105218843d0868d135e17cc751413186c6000c02c80e30bf20ada06bc6b307fa06d205cc0b901ae03ae72f85f31cb1035e071849f0c42000c2fc80d700aa37bc1088de481af09546bb40b985fe0bec7f288530d1a396c72c82df1a9901c615580d706560db43c383b101c602e40388e9b0be63a52038c159060e09b43bd8f9f083601c206bcd711cae3c94793831106d5021e0338023883a073c011832d03020a443d1800910e603ac1a6842d1f69008e20e842f039e12d40f68725031e05942b380d7004603640f682670f8a086417a833b045e060c151807d0e7e0b0417281f10b9218f47f084490366021c19c8131064d035e20e81ed04ce1f1410c833b045e01f40e080050206035c2d3844905e50cb61968d9d058b0c0c1b1800882670fec09981ed00f10a8e0ae82c5054504ce0f68133043109566b68d7304aa35e2212c2ab065504ce117813300f910861628079043a0b0416280790676244403e42b79a8e34fc65882b71a910d1e24f8346880b149c00443fb858248ca0e0c5d1058208240e040eb9b3a36946d08d530a4e03aa116cd9f1b4a1c242f9822c87970f2c1e84215845e0852143c28706650f9e2538672838f253c4bb81c712c50f2e3ca8fee8753019c12d439f80aa016403d85f31af10dee78c85f31e250db66d685f31b4d0cb67d585f31f5d0c4679585f31e4906061818291000504fe09f807d03020bd2148c29100110bd627883fb217d0b8e888861685c3127421642bd9c222a3c68a42ab857a115a149c0570db909ae82f858d0ecd09a67dc85f31f65096e7cb85f31f39091603387491fad07fe03c863a83ef006c21d41978c9e0db20b5c01306f502760688f3c8107065c84d4025804a02746fc8083004a02746fc8495004a37dc700816b013a033c6fc417d84ca08f40d2416b804a02746fc8dfd1bf602ee2f983011192027e09283d90a36118204ec2f1004a02745208df6813b00946dd80d11be637f42508df70c4202745fd8dfb073609aa04ec0251bfa36ec70085f302fa149c6f04025813e009404e8f4901c63d4204fc09d013e02ec5208f468283127c2164123893e206205dc0bb013e038c1e1815b001211e41b2409f813a048c04f81e51e8d048e05d809e81d72fec42a8a62813f091404e80eb0736038c7a68f4f1e96127404f885325063bca075c09d01c63d340918d7c813b0094075809d14823d4204ec0eb0282173c04e414181d605045208f591eae13140b5800882e70aec0ff414181d6193c01285cf0d922a5400480e500b2050423e81731d7503ae17880ea836b0ea41874167803a2afa075c0eb004a07dc12d8269036a196c031816707b60a4a0b3c49d00660bec0b383f707b63be47538ced023e076c6b441b59ed206d4027865b0bf200cc17d82831df62a3442983290a4e121c17a861505a909a612d8f55093a11e4072830e84b73d847ad85f3073e0c0a0fbc0eb01e6009407581f7048b3d547ac849d041710b400441f781e63d42075c0eb004a07dc122825b1ece3dac7b2804f093a17cc08f8033041636140ed8ec284b7131434081b504b509167ae8f611ebe3d6c2f9809f106609146c08269086e40e4205851b08220f9a134c1d7077e340c75e826903b509167b08f5b0be60aac08f41f781a200941cd85cd0c8e092c12481ff086e0aec0ee81f71e863d7c3dc8821109a1a3473641f787aa009406881f7098a44944188ff1118a091215dc4510c8e173416682cb0a2a0aec2028a8b0ab507de79e8d8100aa07da0ffd03906620c420fbc6470b9a1ee418640eb804a03ac7ab847905f63d444298f55098a2312075c0251ea23d5c1ea8f55098a1eb415b83f11a0203ac2d2845d062106d67b485f31ec5009601281f7005a07947a78661024a0f6428d8329005a0f1c8258f4b0b9610040da41f7805a3d1c012c08303fe196417081f708f2018c012851b05260e9c1ec832908420ca42f982db1d7d0b860a481fe85272b2c77c426198860a4a125d05f0ece11441e5420b8712341a07ec4d101fa05c2035c6470b8a1f6411f842900d507fe0ff83c70cc207dc82585cb08f20f6419481250a360f1c1308f6b1dfe39bc02c845b041609b46c3824b1d8909861ec8329024a146c1e385f31eca3be402c85f31cd2) (q (ReplayFast.packedGroup 6 0xbc405680bf1402042466c80f3049609241cd808d19f234cc0488cbc811b0f6c67d818d072a404c1f8808d0395042605680ab0be6337a05fc0ad002e00e466140ad802e00e407182f1015a11c466380f304223342056c2f700b2015407180ab0be60f1450080ad017e084465a839b1a3102fe65f839b1a5d02b60798cf68157005c01c82f1017e02ac66980ad1a560bdc02c8cfc815b005c1788039004a02ac05f84951a6a24840938d308157005c05580bf0072038c1e2849f0e6a0bdc21b80ad14020bc47d48e370eae01540bf40ad817e005c01c802509420ae4091879710a6042407690b314c615142b5852910ce21943e1886d0bee02b41a981610ce6088c0b24123802e00e401280bf057212843e888a507fe45ec60e86730ce217d40ee81df06a21af43f882cd015a08aa055c0170072009405f82f1078a048c0978e2d00b228047e182b9015624847df412f824602fc00b8039004a038c17883c50cc20f6409283290a36116c8258495025e01640ea83070f66054c0aa817702da05fe77788711b6905b60018829060a21dc15c8375124247b41f384631f4e0fd40c9412f88de248471b4123802e00e401280bf078a0bc479582d71e62248424a8f3481cb134421540bf802e00e417880e519c600740918e9b07b247dc1d38335067604bc03c807d0c9602fa097c2e502fe0742091c2f1002e048c6ad80391b960f14056815b1d460f6c72f412385e2338c07280ef0f56076a072c0e505e20f140918e4d098e28043408ea282470bc40918e9b002e00e41788dcb03aa397a091c2f11c99039607182f11d1102c60ea8f18815b11fc01c80e305e201740588dcb1d12015401a80ad1c9902c602e847f0072038c17880ad01623e9c1a38e1a8163127c39a82f7086e01543ab852e815b00e407182f1015a386c7448d9b04ee3e8a056c3c500720bc401280b1015a3efc74d892114023f0a058c3c505e236cc6ad8921140236d2056c03905e202b471982771d4102b601c802505e202b40ae82b3028e372c0918df0815b00e417880ad1b96084471c40ad85e2015407d82f71d4901be3b38383015a069201cc03900ce00e4020c3c504d60a3c547801b803606e4133871b08a6122c02080b122d607b409783cc807301bc66d806f05e200e405cca611d1900e63e2833b04ce0bc401c80ad8b9a090c323820f035240a2037c0b90f8a002419d833504d60394024878b05e201bc0d680cf1b3a149c1448b1a80df1f1400480e50f16087c19482670036056402b830b05ba1de40b6806f016e02b2072c0b90be60bc468e87c504ce455c194833b196e002422d84051a36173412940b985e2348c13582f100861f143c58329043e012405c80091b4a19841e382f11eb207042e540b980120bc413d80b908f20904072845a80931f1419d8267003604cc00990b101961304172812d0b92012418d81f081730bc46518c9f1f5e369424f805708b602e441f8255074109ee1788f9c825f0b94097419f8432067c10d4195807208740ca82ae84d702a400785bb0f8909861128d4e84b33e2c1128d9084ab21b420c841507ea148c43540a3a48e476c0514253897e090e135873f0ecd09060128a811b0d08d600b823484770f0c500423580860092117c0171e8d089e02a81b91c11088620880b8842f06e40008e12842b00940dc8f5084130cd419d81a4840306e401241ed80721f120e7cf830be63e220e4c26104f106e613387c50f96019c229871b0532006c38e41679a2a1b0476941498db619ca0a2c4a50819040624b833d1ef903868bf83e8816736340008e068137026c6f180551ad5026e02b80e080ef196c178809908fe026c2fc80a90202226c08282e7055a0c7c18d86b70d6a141430b862d0be214240598077080d040600b85f90cb602a4141833502020bec36e87d310a61a340da83c1093a2b0a08ecd6d0002379204dc09905e2002404d8149028a047418741498cb600241788063020e065c17d86b310a604cc71284331b8104ce32e81c8820f0bc435983031ff60bec429887300be097c941841107e2119c0838e24818f2fec2b4882903ba094c3ef409b8132002417882c505f636940998d528133196c04d85f901520264063889b020a0b9c156831f0d6e141406184390402271a063c0990cb617e40548283066a005c0808425002e17e432d80a905060cd40808329024a146c19581a115b634fc22d8de4813317e4054865b05e20be47e880991136041417382ad063e1adc28284bb01860b8a04cc5f906063fec17d865b01520a0c19a809905e2005c080832b0556122c06381b9032e059a063c0c706820d840a48d471a6e24846a240c7818e01546dc8ded13da05246f540c7818e3532061c4d7018506e615084ab0185059e221824282031e2c13384530205031e03d8d750e3e35e204dc00901363e541e380dd058a1afc35981668137196c0048063018e065c04d865d0372073c225409b8cb6018c00b86bf01361b72063c65b00c6005c00482f10d7e1b7404d83031ff60be47e8865b00c6031c25f834f020a12ec17386cb04f60f7c15686b507e20acc2f881af0c5e1f5a063cfad1d16346c54b84a70301026e00480571b3a32dc14883c7020212fc04d878b04ce1f1400d8fd701320d5c06341cf952e07263c587c504760a6a0e0c05711aa05641b780528373) (ReplayFast.packedGroup 6 0x55c1cb90b080db0bc4000801504b601b41788001002a010c2f987a3005a3eac05c807f893e082a036c2f1002a000412d80430f4600b41e18d231f5e3ed4010804f216202946d2841b07da02e200ec3a5003a0364172812d022224240854015802a043401c80250002034400a806d010238140488d8b01463b1c478801d00fe082409682e503d20cec053407f843a023c03f40a380020344178800900b205bc1a182b301460e640c382971ce5028e068800106520b740ac8e72812301b406880011c0a0bc40048059002a02047c087d9047e455c0d98329011e3b1c820816f053a0b6c1a18f790a361b84159859315b245b40e840819c0a087c10c821b04920ca41048009011e0164763816f061a0b743c081570122144405b8d8b00260202048c05915bd023e00e80d9025a0b9407c4071841201fa036c01505e21734038807f00da08f41ad924680db01e4036407f843605f410e40718b9a005c01c801505e20eb41ce820f00da0b343678325063e0c64051823f04260aa4003800b08f501b6037821c802b00040048015002e00e400082f100e201fc6648d2300b210b4001806d2096119424e818d1a3e044c690406d8caa005400b803900020094036806b196d01fe0008d1a80e3000423f8661029901b617880011a46198432a8d1b1a3e149c0b48cda80a321cc94140359b823a2c1708e8e802b0344685800181a2005400082f1006a01c402881cf00fe036c036407f85e2000401a8051039e00540388013078a03bc122866d07b20494194851b05b600da028c2f1000200d423f81b90cda014402c803680db3b442f98eca80a30bdc01a82f1000239dc2f98e7c806f3c342f98f06806b0eac00ac03501a201b400082f1002a0354686401581a2000400a8cd7006a0bc406a4015802a03440368001196606e413b8cc4802b00d400a80390002034404d82f6806b03440368001006a363c7c1822705ee39da01ac2f10002034403681b90cda17cc6c980551f12038c03d8037004a051c01a80fb05663b440ae8f92806f000403680d105e201c4071807b011e10dc03f81b9088600dc028842104e501461f8820700a20c74139407f837201fa047c40b207202362aa84350b4e04e203fc09b04f101ee7bb85f31ee1005600a827480e30bc468785f31a2501b6092851b07b20ca400081bb00da01a46778cb308b6335a036c08f0071000600b8039011a01fc000806989160f6409280d3066a01a42da8443084602f423b847500a204dc1d3812d15de07fa034c125006e02b420f40018186005c084807f007202ac2f98025078a0bc4034832906b201b40008da70622116c0ac851b0dc21b6c09081052072087c0fe82190c662b32000c0170072009407180ab021217cc03f80c300da0f14178810500e240a403d8053073e000415c84a1040622940a4407181220ae42508071085a3c4c0a88d7281233f1c7968daf01223e92082c6630caa014c1dc406d8be60f1474a8e59085a280413f4069802e030c084807f01c602ac2f983c505e2086c10e91c70692046c03681051d06355c74a8055140200d47238aab00d20a0c154827f1d3e171416884c5040a2134240410581560bc410d807f0212005c1a4806d043e00e401285f3078a0414090406d843a146c03688e08243369c188836114021f4460e8fba820b038c27680530bf20ee432a891f1f8e03ec7d240c3802e042403f8039015617cc01283c505e235146e280c30f0e280471782b909420f2c6f540c387b20494194851b08b637aa03fc1090cba01fc33083d9024a0cec25981210186041416381238b9e1a3a061c07f0cc20f1405585f30b96014c05585f30212005c1e2808d10e201fc0878039004a0ae425380c2824301fc00b889b024a107c1e2808d10e2042405585f30072009424b84ab020a030c08782b91dda0754796410f9c8e075472c410580fe198400b8039078a03ae02d85ca8187005c44d807f09160f6419a865d067601f404481250a56416c04683c510e2004c01c80e3015617cc0848025015e3abc02c81fb088e0d0a057c1d51e2603947974089824a107c06e80c30d9a0b9c28c407f802e0f14046803901c602ac2f9810905e202bc03f87870f1a38c42628681140238ba03fc3c514020f14046887101c60bc408480af015617cc03f840d082209fc08281fb11463abc2638f1280ff0bc40448559028a01fc299821a8113146c00b808d00260bc408480af078a21c401c80e3015617cc012810f0812022410f827f020a10b40758f2c821f102c2088017007202ac2f9810905e209fc361810f050904167738f9f01ca3ef2075c42d09da03aa057c3c510e2038c814865b020a0b9c365820f0d6e1ad430b8441015e1d3a087c31100b2389a084c2f1011a0356084839d01aa087490e806e8213092c06a820f02e5035613285cd034a08f40a5821a815b198406980dd031208dc028408d811a038c05585f3078a02b468b82d71a3102fe2e6821b066a028a056c08d015617cc00b8039015a226c32e80d5017e3494092841f1136197406a80bf199a0f1433080dd23ee172c11b8cf7020a075467580f389b20b9408740bf88521d4a056c08d002e00e417880ad0762332c65c805503920fc416580f30242092a056c0ab0be60f14178866107b2049482583290a3611cc67b845b19bd023607180ab078a)))) (q (q (ReplayFast.packedGroup 6 0x4c20b400d801e172400682ad0147028c18b831503ed028e1be8013192601f41ab82ea801b032c006835501360ccc1c0807c81370c7418d81f6812f17240078282812300041de408f80020be2014c0291c09022e04d800281033fac03fc00105fd01ce00082fa805300a47038dbd093e000401481b51c0d01b6000884080d7000435f403b80020a4a018c03100d601a401d4031800201ac01d80d10052005c01280310cc20f1c6a082fb20960bfc148877d1c3e2224000822500e501ae0688029002e125433083c701d50156009866101ba0cd419d819100aa018e11880cc80ab01f43458392807703440148001092a00e400b80250cc2037400f82fd108a33241788cd30cc20f1c04f904b199900e6000803b1c2e00b401c403b8076000402a8ddb00c60344705806b1c6a0b6417d84d1060620cc1f0829f202610dc39687131f9101ae00080d11c161b7471085f909d237b2031c0551bb6000400b8e0b09f2333c1fb81711c6a19643f583e480ab388400082fb0712333c06d8d4706c237b201dc001007338a417f82fb1fca214c710868d1b8d00de00087c88053000470282f11c1e033c70482fd108a125404f8e0a802b0f1c5ae40038656000601480d1002a00dc000803101c6019c1d5800301ba026c027826d1edd000e014800301c60004018803901a2019c0178abf011e00da01cc029006e07d411c821b0432020412e80d6805300ec01b80390baa00a400a80030f2208e40048a9d1d8e3e046c5878b07a2015c0ac8e050f6a068c0b786e7029d00ee01c8015006e2a747394039802a00e40688e72807300540018037000203447638f3b00723db41e1802d0086056c7bc8e051efa128415c85390b9a460c02a806b1b1500e600a80031d8e00dc00080cf110e3de2014c0d10052000c00a8ec7000239cc08c80370f4e07d46c58009056a0f440ac82b3033500a600180151d8e00047398119006e3cec3d38d8b00120f440ac879501ce03a415c8100802b005400083f7007200a401b85f70b1e20cc3e98009118e39ac30883cf0aae0d8422f8573087a20ec0d34015807200a400480010122015c2c78557002a00dc6e0878b008608fc6ca4039800200a42c78229000200c403380290122038c00a803707562b6a014c01700c6005c7328015806e033c00b8015004a000401880671ea2005c00a80250086000401880670006127c75d80ff1e8d005600a80ab0002163c04887d310a61a3401b80010062019c1d582aa802b00041788003002a00a477284051536163a014c00103c600a4045858f0ee6488401d84690f16087c051803906e209c412887fb0f1e031401ac361001100a600a800103c604640648097015600dc2c780710012155c1ae8e21032e388a00ac0ab006e024400a8008800702ac178800301a201b47bc803700da00240018015002e029200ac057152e2a046ce40038052000400b807f004a078c01a806d0012000c24f8e7f002a3702001c029002e01fc0128001006a01b400480ad00da00040018203105218440e9407f8052005c0e2806d006e0004018878b04ce08fc11e8233003204fc06c83f91fc201fc25a85c903e221cc5f981c6805301b400480370052233c3c587c51f0239cc11f8329093e13bc6c54035808600d4014c02900da00247c08e730282381201ac043078601b40048037014e3a4c0ad8034814f010c00b802500da0024000849f014e02b602c858f14d23892053c043002e029a055c0cf006d029e0488024814b02447a840a3a1a2000203fc03705ca01c2036c0010062019c01b83ab00fe0094071806d0b1e0244114811d03420d8469f409589b204ea036c0010062019c01b83ab00fe034404d830b1fd6009404a821f0356077401b82bb00da0cc481c409584c600dc1e2815b017d02462c88000811f0eac00c407f800200c4033803703ea17540a182390432086c132808100fe444c0c5407f8216045403f9120810300dc11c85d5052a06f418a814a80ff0c7407b407b83d6080a036c0370b9a191c16585eb057614541c7403984de000201bc2f100da00e40688036807303440368039000200c4071806700f611ac336406d800200e4036858f045201fc016803903ca0dec01c807f005a0794000803107521e3403685570b1d01fe01c81e500fe038c0408fa30be63e7a040c03900fe038c000806d0b1e214c3e980810be6178a040c03901c601fc0f2800100da163c42987d30d1a3a2203fc001007201b4114858e80db005c01c8063800200c4033802480730bc406880630002005c23c858f0072099c3d18341001100e606880630002005c23c8219043e002417480590f46010c01c825a80c73e042f98f7a807300041fb801708f2078c133878b0b1e087c41987732296231c735803d007e0b4421b84bb016e045c07a824f03e606da00ac05907ee06c414080950a0d00061788001002a02e403f85f300020bc40408fb70caa00540688f81002e00e43d1800900b20094036833710aa173c24a80631f5e127c06386a50d9209a2040c2f1002a0004068807f0be63e0400b8039004a248405c407f802a00040408fab01a23dec00b803905e202e43d1807f1f690206000801501a23dec00b8039004a0bc405c87a31a3a0f1c33080dd0012016414583050fa21e542e58053183a0ae425388d506ea087c076822d0822) (ReplayFast.packedGroup 6 0x8c4007812280b30004141865501f5013e07180591e02000407180591ce2127c20e8d8907de001c29384ef23ce0ca442f804e80b300041f780070ba217e403987d310a61a3473d80c91ca1013e6c4841b1ee100de23f8200800f001400380371b25001e02780071eed013e02780e91a25013e00080490052000c02c8f0c806f00dc001404d878a2d72025c087037100ae000802a80770004154403780ae3c32007c2b304c200da005c44f081e49e428d84110122028c1f88ff101c1001e07180048003001c00080d901ba09ac0278a31017a375a003c2a500020374027848e800303740808105002e080408081e5009e036406e80a9001e001c0058411081610340a285810ab216b42d78001205249e427980c100063fe41554001809e0404082800b0822102c21b80dd03ca051420680650152000c0358073017a015c419803b155a00046cb816b0889000603988330822102c21b83bb077e0f246d580011c5500ee68b83bf0bf234a2005c9e5009e041400580dd00d633740778d26801704040f280d901ba02a4007803b081610340a285810b5a002c81484f30181002e08080dd03ca00ec0a2840b0152003c556800b00ba1d94026400b809e04142d6843700ca036406e800b000e024405e807507e211146cb80cb009501d60828065009e036406e800b000e01cc04880bd10660fc41df804b1b56032c715403b820200ec21389e5009b019406e8003016e015c0b1403b820a040402780dd015200ec43a80751d0217e40758e98807700ec4f280dd009a01d413f80b6809b0374077844c80770414032804f01ba2ab44f2803b016e02f4253816307fa3f0416c804c820b013c15280dd020a27947c241058212104406e82a5009e0414083809d1cea01941ba837315a6016410f8d0d00520c8c10d4109854a013c06e8101020a003c0848f8300ea3dbc73a8107013a02a4205843713ca3e140f5873710560efc2fc8f868213056c1cd4105854a0374027810500c9041e032804f054a03740548791020b018c6c64101854a040400b800482030a940028065009e0374054800f205204041358655054e2a5c012821b043a087c124828b0fba41b474c81791f810196004804f13ca03741528f05002e3bdc72b8f2705720414792839b1ae203bc0528065006d041606e82a51e0a005c77b82f11e561c7c72b41018152003c2e540d5898e149c06a40f1893e03c207fc43502890236046840a81fb015c6ca40fb81ee004a000c001030101de00080768133000404c40f98002140207bc00107d503ce000817a809b000402640f1800206d2077c001076d03b600082de81d7000407e40e980020e22073c00107c5036e00083e481af000412f40d580020662069c001023d03360009152803f000400f40938002024a064c0010499031e00082d480bf000402f40c580020da2061c0010dc902fe000835e817b000435940b980020cba05bc001086102d6000830e814f00048d240a380020c0204dc00105f9011600086ec805700343604013800a004c7a0841d1b2200ac7c281e51f220114784852708360de2015c0dd000200b47b980131e820f1417d82290f6e344409283d90262423c784851b06523b3404280288027004c0718f728027000400981b900520d9478440139cf2198406e812507b200ac784851b0a660ca40948ecd05b6004c01480490826344409a841f02320fdc0c48a1d144a04f4176402b80f6004e784802b1b2209640098e7880f70f6419a833b024a198406c83c50d82226c32e8067083e01f48fb823701e500ce0008032808b3e2c23f807b07de01147c8407b809e3e12022c39b1b223c2402b802b1f0a149c03d402b8736364409283d91cf20e4478440278002075a009c0130a36088420640138142116a002c005014e3cea002c00501360022002c0051ef200b40228f6c800b029c79d8a390026028c7be8e73057200ac05a8d0b0a721d6c56987950f2e1e6420887cf114a1dfc0d783e7000a009c10f860700ca1c1c7bd86091b15028e11d801380020cac7b68045009e028c0248012805700040158ec6814f107404b8d8a8137029c04d8655002a3de205ac09b0011029e0008f7d1ce606747be8e73094e011c1e98001043e10440bd89210e0e3dec2e6862a808f00040234045814e01147bc40a78002342c0538f7d0ca603741f24045808a342a056c0010605029e0008d0b04fa39ca04dc04f014e012404d40a78002095c6c5402b893e00aa051c3a30051026e01483a30005025e004806380ae000a022c001016a39ca009cd8b00ae0022008c013002200362e38791001a011403182d10156087490e821906fa0afa031c0450b92003c15881ef00260cec0314045808a00341e383c3078a0e9404b809b05860c7418982f1030a12d40c780a303a6251448c897d134a03c41bb40a3800200941e28009020e029a04bc3b5001a003c2e482ad055e0b4418c80a3012e0864055c24900022d8a053c3c7078a2a5c001409780020bc401283c500120f1c2e485c7047e224c04b8a970db9025e1e384b5078a063c1e1809703a61ea44d2409780020f140834045801e1724022801d05ca026c1564045801e172404b82b1055e0bbc02240a58002112a04bc01306760cd4031c06300f9003600083c500120344006802500520164225400d812e00341d782310196)) (q (ReplayFast.packedGroup 6 0x1400c807310a60bc400f80bd19a64a0c24f8cc2803f038c004401b803201cc42980ad05e2003400d801f19f600342628009078a03145008cf8803f0cdc669812b19a1006e0028019002e01dc0124019800e06e40398019006a32da00cc043002601cc429801902660024043805080330bc4691400b800e001400b8025037201246bf8f510f161f141ab82670206002c037845907061cfc7a9824701da08347aa4011802200640068235000900660038005002e006410a8027011e0fdc00280190036011c1e7854708be078c7e887711f9a0f7c0e1803f007a11540e684bb09fa15cc08b80f504e20b4400f808300c2029200fc00717c202a4612401b87ee03340038019000a005c10a401987ee035c002806b000e001400b8025037221a2006c007001a3e54056800f1c260cdc788400d8032001400d822f0052007c011800d000a02b405b8e1106ce01dc7cd402980320124011c01b1a2a007e002801b002208ba00dc00f0032001400b8025002201cc3e988530d1a0f1405980bd1ca5006600c801b1aa2006c039885300fe3f943468d948037025c007807300c6047200cc0071b2e001c7ca821700e5004e009800f000e346c0038049002b025c6ce4013801e004c00a80491a2a03e466d4015801e004c00a82f1000e01cc42981d3156639fa00ac2f1015a0024064837e8027003c0098049012e368a009cd21001f001c0dc400b8ece0a3431b4007800a005c003800f00160092007c0070916001400b8013075601c41e6801b0032003c02e82e50129004e0038011000a005c00f807b0036002c1d383d90652049428d866103ca00a400a83b9004600b466080131a6100b60028029000e049428d83d90652007c03d801700160e9c00d80110cc200541dc80230146232403980c70186011404f870b0e1a2e3469783bb01260fd41f9872f0e62077c0f0881a8047028c46480ad1ff601cc0f280531a6a2e546998b91197a22e4063804507760fd41f9872f0e62077c0f087110e1e206a00fc007000a005c0058031015a0cdc003848b001e226c1ec83350676197403e8089000e0f6419481250a36007c05188c9008a00440028017001600c433080150046396c01b810e8047007c0028017000e002c01880231d6224847574023800e00a4002802d015e03943848f32803f001400b8007001600c40f2847f00460044027801e8047001400b8007001600c40f2801b00d6007e05e8cfc801f001400b800b038a00b400d802e800f00a40028017078e1984003802505e2033c500878b1eb23d4c7aa821f02be01d420d8d01009235fa003c007003e129c00280290cc201cc0498091001e03cc490805f03be0fcc1a8854d006a05d2003c007003e0f1c06780091d1a02b40098d53066e008a003c0070009007e0028009092a1984026801f1a3d013624a807306820d8401880491b4100a6016804d001200a407e8002805300b40268005002e3d1c3308029003e3452014c04d000a00a4004404d80aa1984026405587b20ca4092851b000a079400b802d001600c402a8069075602f478c8f1508023c4a02ac005002e01540058031005a001400880bd19e101560028017005a0094002801700163d1a027c2f1009e01547d7806500da3e8c77580e501323f1202ac04f05e200b402a8f9d00da02c476d405580aa0bc402c802b1dc9016602782f100da02f475a4055809e039405e802d05e2026479b404f80920bc40188e2c8097127c20280b4805f0064017805c808307940a280ff08da0234592403b800a046c19a921d00760b4405540378136211400282f1013e338c72f80131ab600a602480bd0061004e03f8feb044a106c06981af0cd602e2008c06b0009001e330801e800b03440038004801f020460e400b8082019a003c00b0096171401b800f01a2079c003804f024a0f6400d851b06520124036802900220134009404b806e003c068800b03ce001c027812507b2146c194801b009201b402a80850051006e034801b009500de068800f0ba21e441e280590115003e06080d10016003c04e85c5006e173c009403781a2002c0f38007005a013c33180370a360284053409d81a2002c02780df002601cc04e800b01a2079c05d80068183034406080cb0026028c46480d8813b00b404e40d981a2002c0f38007009e027c78340cb81820344005802d0ca63c0403a8cee81830344060801300e6028c46480d10016079c003804f06c2027c6c740c1801600b4068865300e60d846c480751965029e2008073013b3dc41148d0e810b004c008c07308021edc76580851e0d003e24581bf0845002e520800b01a2003c6c6841d013a39d40278f8305e2001c00981eb03b2183c384821f114a22843e9884507a6104405340018002004205bc00102cd02ce00081828047000401140a9800207ca048c00101cd021e000819680eb000406d406d8002076a032c00103f1007e000801e80bb000455f40598002423a024c0010091013e00580d1024e01cc0dc83ab016500de00085ad09f5003e056800b01a20d8c782400b81a201fc0398fe510a61a34007800b1ca20d04014400f80020fbc003807f1fca01cc429868d0146232402c833506760ca4027803700da125c24e80131ca2149c0228707001e39c40198e3e801f00041fc807d00020fe432a80ad066e00a40ca819f1cee) (q (ReplayFast.packedGroup 3 0x3c00c83d5002e004c00283d500ed005e178801b002e002200dc00700122a5c0524017815a01cc19b828b0522389401580d51ba9003e52080190036003c071800d0076007400f8007000a005c0568023017a000c6eb82ab00b617e40758e2a80470cdc29380bf0071007e00c80e3001a00ec00e801f006603dc758401f801e038c01d801d000e3ab40038de9001a001400b802501ca01dc794401d800e003c0028017005600740388079059e010410c821d02ba168c1238aef096e18da00dc007000a003c1788a4100363cac0788e5e8037001c05e8e2d01ee00e200cc0070032001467a80bd1996003c68d40198036) (ReplayFast.packedGroup 1 0x220064178800b001e0064002800d000e008400082f10012000c02b838b00963692003c00d004200040038014800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36239 : (runProg 6 (evenMask 217) (s36239,get4 s36239 0) p36239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h57 h69 h74 h77 h85 h89 h98 h116 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36239 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 Z1025 116),Z4849,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1852 116),(R Z6198 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2748,Z7094,Z2748,Z2748⟩⟩,⟨⟨(R Z294 u69 69),Z3773,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1229 96),Z5097,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6576,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2989,(R Z7258 u74 74),Z2989,Z2989⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4017,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5267,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2255 48),(R Z6798 u37 37),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3155 u117 117),(R Z7414 u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z767,Z4505,Z767,Z767⟩,⟨(R u96 Z1601 96),(R Z5970 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2429 112),Z6952,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3384,(R Z7611 u37 37),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,Z4921,Z1108,Z1108⟩,⟨Z1954,(R Z6264 u37 37),Z1954,Z1954⟩,⟨Z2780,(R Z7149 u37 37),Z2780,Z2780⟩⟩,⟨⟨(R Z322 u3 3),Z3845,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u89 Z1292 89),Z5140,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2146,(R Z6626 u37 37),Z2146,Z2146⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7286 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z579,Z4148,Z579,Z579⟩,⟨(R u96 Z1456 96),Z5363,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2307,(R Z6861 u37 37),Z2307,Z2307⟩,⟨Z3189,(R (R Z7466 u37 37) u77 77),Z3189,Z3189⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4649,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1642 32),(R Z6042 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),(R Z7013 u37 37),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3430,Z7779,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z179,Z3677,Z179,Z179⟩,⟨Z1134,Z5002,Z1134,Z1134⟩,⟨Z2004,(R (R Z6319 u37 37) u77 77),Z2004,Z2004⟩,⟨(R Z2864 u55 55),(R Z7179 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z374,Z3865,Z374,Z374⟩,⟨(R u89 Z1335 89),Z5173,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2198,Z6730,Z2198,Z2198⟩,⟨Z3056,Z7317,Z3056,Z3056⟩⟩,⟨⟨Z622,Z4229,Z622,Z622⟩,⟨(R u32 Z1520 32),Z5636,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2350 48),(R Z6893 u37 37),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7498,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z933 u81 81),Z4733,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1658 96),(R Z6110 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2501 49),(R (R Z7045 u37 37) u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3456,Z7830,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z251,Z3733,Z251,Z251⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5064,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2039 48),Z6382,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7202 u74 74),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z472,Z3883,Z472,Z472⟩,⟨(R Z1386 u25 25),Z5236,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨Z2228,(R Z6761 u74 74),Z2228,Z2228⟩,⟨Z3119,(R Z7374 u37 37),Z3119,Z3119⟩⟩,⟨⟨Z695,Z4389,Z695,Z695⟩,⟨(R u96 Z1558 96),Z5807,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2388 112),(R Z6924 u37 37),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3327,Z7551,Z3327,Z3327⟩⟩,⟨⟨Z991,Z4768,Z991,Z991⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6143,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2671 116),(R Z7068 u77 77),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1030 116),Z4861,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1899,(R Z6221 u74 74),Z1899,Z1899⟩,⟨(R Z2755 u50 50),Z7102,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z298 u69 69),Z3810,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1238 96),Z5105,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,Z6594,Z2110,Z2110⟩,⟨Z2993,(R Z7264 u74 74),Z2993,Z2993⟩⟩,⟨⟨Z558,Z4033,Z558,Z558⟩,⟨(R u32 Z1425 32),Z5280,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2273 112),Z6805,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3163,(R Z7420 u77 77),Z3163,Z3163⟩⟩,⟨⟨(R Z773 u77 77),Z4533,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1605 96),(R Z5998 u37 37),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),Z6962,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3393,Z7617,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1117 u21 21),Z4932,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1970,Z6274,Z1970,Z1970⟩,⟨(R Z2784 u117 117),Z7155,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z336,Z3852,Z336,Z336⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5144,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2159,Z6648,Z2159,Z2159⟩,⟨Z3031,(R Z7294 u77 77),Z3031,Z3031⟩⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,⟨Z1466,Z5464,Z1466,Z1466⟩,⟨(R Z2319 u37 37),Z6867,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3208,(R Z7472 u77 77),Z3208,Z3208⟩⟩,⟨⟨(R Z905 u50 50),Z4665,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1646 96),Z6050,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),Z7019,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3436,Z7795,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z188,Z3686,Z188,Z188⟩,⟨Z1148,Z5016,Z1148,Z1148⟩,⟨(R u119 Z2013 119),(R Z6330 u77 77),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7185 u74 74),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z379,Z3870,Z379,Z379⟩,⟨(R u89 Z1342 89),Z5185,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2205,(R Z6740 u37 37),Z2205,Z2205⟩,⟨(R u116 Z3080 116),Z7325,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z633,Z4249,Z633,Z633⟩,⟨(R u32 Z1530 32),Z5688,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2360 48),Z6899,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7532,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z958 u51 51),Z4744,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u34 Z1723 34),Z6118,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2518 113),(R Z7051 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩⟩,⟨⟨⟨Z262,Z3756,Z262,Z262⟩,⟨(R u119 Z1193 119),Z5068,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2048 48),Z6416,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,(R Z7210 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3902,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1394,Z5247,Z1394,Z1394⟩,⟨Z2232,Z6772,Z2232,Z2232⟩,⟨(R Z3126 u57 57),Z7380,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z721 u77 77),Z4413,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1573 32),Z5841,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2401,(R Z6932 u77 77),Z2401,Z2401⟩,⟨Z3335,Z7565,Z3335,Z3335⟩⟩,⟨⟨Z1010,Z4776,Z1010,Z1010⟩,⟨Z1813,Z6151,Z1813,Z1813⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7075 u77 77),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3614,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1036,Z4866,Z1036,Z1036⟩,⟨Z1924,(R Z6234 u77 77),Z1924,Z1924⟩,⟨Z2771,(R Z7137 u37 37),Z2771,Z2771⟩⟩,⟨⟨Z308,Z3826,Z308,Z308⟩,⟨(R u96 Z1245 96),Z5120,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2133,(R Z6602 u37 37),Z2133,Z2133⟩,⟨Z2999,(R (R Z7270 u37 37) u74 74),Z2999,Z2999⟩⟩,⟨⟨Z562,Z4053,Z562,Z562⟩,⟨(R u32 Z1432 32),Z5298,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),Z6815,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3167,(R Z7454 u77 77),Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4593,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1627 32),Z6017,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2437 112),Z6968,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3399,Z7631,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3647,Z141,Z141⟩,⟨(R u85 Z1124 85),Z4945,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1974,Z6292,Z1974,Z1974⟩,⟨(R u119 Z2823 119),Z7165,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z349 u69 69),Z3857,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5148,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6713,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3044,(R Z7304 u77 77),Z3044,Z3044⟩⟩,⟨⟨Z601,Z4177,Z601,Z601⟩,⟨(R (R Z1488 u21 21) u25 25),Z5540,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2338,Z6877,Z2338,Z2338⟩,⟨Z3224,(R Z7482 u77 77),Z3224,Z3224⟩⟩,⟨⟨Z920,Z4685,Z920,Z920⟩,⟨(R u96 Z1650 96),(R Z6072 u37 37),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),Z7029,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3443,(R Z7809 u37 37),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z192,Z3703,Z192,Z192⟩,⟨(R (R Z1172 u21 21) u55 55),Z5024,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u119 Z2017 119),(R Z6346 u77 77),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2924 113),(R (R Z7189 u74 74) u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z400,Z3874,Z400,Z400⟩,⟨Z1360,Z5198,Z1360,Z1360⟩,⟨Z2209,Z6746,Z2209,Z2209⟩,⟨Z3101,Z7331,Z3101,Z3101⟩⟩,⟨⟨(R Z640 u9 9),Z4293,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1534 32),Z5727,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2364 48),(R Z6908 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,(R Z7539 u37 37),Z3317,Z3317⟩⟩,⟨⟨Z967,Z4754,Z967,Z967⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z6134,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7055,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3495⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3761,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1209 32),Z5072,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),Z6424,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7218 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z518,Z3977,Z518,Z518⟩,⟨(R u89 Z1400 89),Z5259,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2237,(R Z6784 u77 77),Z2237,Z2237⟩,⟨Z3132,(R Z7398 u77 77),Z3132,Z3132⟩⟩,⟨⟨Z736,Z4449,Z736,Z736⟩,⟨(R u32 Z1577 32),Z5883,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),(R Z6939 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3352,Z7600,Z3352,Z3352⟩⟩,⟨⟨(R Z1015 u52 52),Z4792,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1818,Z6166,Z1818,Z1818⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7081 u77 77),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3618,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4905,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u34 Z1942 34),Z6244,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2776,Z7143,Z2776,Z2776⟩⟩,⟨⟨Z315,Z3831,Z315,Z315⟩,⟨(R u89 Z1284 89),Z5128,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u34 Z2138 34),(R Z6618 u37 37),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3018,(R Z7276 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z567,Z4104,Z567,Z567⟩,⟨(R u96 Z1446 96),Z5306,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),Z6851,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3180,(R Z7460 u77 77),Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4613,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1633 32),Z6026,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2461 48),Z7004,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3420,(R Z7773 u37 37),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z161,Z3656,Z161,Z161⟩,⟨(R u85 Z1128 85),Z4981,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1995,(R Z6314 u77 77),Z1995,Z1995⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7172,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨Z1327,Z5154,Z1327,Z1327⟩,⟨(R (R Z2188 u74 74) u98 98),Z6724,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3050 u115 115),Z7311,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z616,Z4212,Z616,Z616⟩,⟨(R u85 Z1501 85),Z5603,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2345 u77 77),Z6885,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3236 u55 55),Z7492,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z927,Z4701,Z927,Z927⟩,⟨(R u96 Z1654 96),Z6094,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),(R (R Z7038 u74 74) u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3451,(R Z7817 u37 37),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3715,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5059,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u119 Z2023 119),Z6352,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2933 113),(R (R Z7197 u74 74) u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3878,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1380,Z5221,Z1380,Z1380⟩,⟨Z2219,(R Z6755 u74 74),Z2219,Z2219⟩,⟨Z3109,Z7367,Z3109,Z3109⟩⟩,⟨⟨Z676,Z4353,Z676,Z676⟩,⟨(R u96 Z1548 96),Z5744,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2378 112),(R Z6914 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,(R Z7545 u37 37),Z3321,Z3321⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z4760,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6138 u37 37),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 Z2665 116),Z7063,(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3501⟩⟩,⟨⟨⟨Z287,Z3765,Z287,Z287⟩,⟨(R u32 Z1216 32),Z5083,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),Z6446,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R Z7224 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3989,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1406,Z5263,Z1406,Z1406⟩,⟨Z2241,(R Z6790 u77 77),Z2241,Z2241⟩,⟨Z3144,(R Z7406 u77 77),Z3144,Z3144⟩⟩,⟨⟨Z740,Z4489,Z740,Z740⟩,⟨(R u32 Z1581 32),Z5954,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2409 48),(R Z6945 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3372,(R Z7605 u37 37),Z3372,Z3372⟩⟩,⟨⟨(R u116 Z1019 116),Z4828,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u34 Z1831 34),(R Z6178 u74 74),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2737,Z7088,Z2737,Z2737⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3574,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1027,Z4854,Z1027,Z1027⟩,⟨(R u116 Z1854 116),(R (R Z6202 u37 37) u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2749,Z7098,Z2749,Z2749⟩⟩,⟨⟨(R Z295 u69 69),Z3774,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1232 96),Z5100,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6582,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2990,(R Z7260 u74 74),Z2990,Z2990⟩⟩,⟨⟨Z548,Z4021,Z548,Z548⟩,⟨(R u32 Z1419 32),Z5269,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2260 48),Z6799,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3156 u117 117),(R (R Z7415 u37 37) u77 77),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z768,Z4509,Z768,Z768⟩,⟨(R u96 Z1602 96),Z5974,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2430 112),Z6954,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3385,Z7613,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1113,Z4926,Z1113,Z1113⟩,⟨Z1958,Z6266,Z1958,Z1958⟩,⟨(R Z2781 u117 117),(R Z7150 u37 37),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨(R Z323 u3 3),Z3847,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 Z1293 89),Z5141,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u34 Z2150 34),(R Z6627 u37 37),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3026,(R Z7291 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z580,Z4149,Z580,Z580⟩,⟨(R u96 Z1457 96),Z5368,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2308,(R Z6862 u37 37),Z2308,Z2308⟩,⟨Z3205,(R (R Z7467 u37 37) u77 77),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4653,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1643 96),Z6046,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),(R Z7014 u37 37),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3432,Z7781,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z180,Z3679,Z180,Z180⟩,⟨Z1139,Z5007,Z1139,Z1139⟩,⟨(R u119 Z2006 119),(R (R Z6320 u37 37) u77 77),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R Z7180 u37 37) u74 74),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z375,Z3866,Z375,Z375⟩,⟨(R u89 Z1337 89),Z5178,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2199,(R Z6731 u74 74),Z2199,Z2199⟩,⟨Z3075,Z7318,Z3075,Z3075⟩⟩,⟨⟨Z627,Z4233,Z627,Z627⟩,⟨(R u32 Z1521 32),Z5658,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2351 48),Z6894,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7499,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z934 u81 81),Z4734,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6112 u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z7046 u74 74),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3458,Z7831,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z256,Z3735,Z256,Z256⟩,⟨(R u85 Z1188 85),Z5065,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2041 48),Z6390,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,(R Z7206 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z475,Z3884,Z475,Z475⟩,⟨(R u89 Z1388 89),Z5237,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2229,(R Z6763 u74 74),Z2229,Z2229⟩,⟨Z3120,(R Z7375 u37 37),Z3120,Z3120⟩⟩,⟨⟨Z697,Z4396,Z697,Z697⟩,⟨(R u96 Z1559 96),Z5809,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),Z6925,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3328,Z7558,Z3328,Z3328⟩⟩,⟨⟨Z992,Z4771,Z992,Z992⟩,⟨Z1796,Z6144,Z1796,Z1796⟩,⟨(R u116 Z2672 116),(R Z7069 u77 77),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1031 116),Z4862,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6222 u74 74),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2756 u50 50),Z7104,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨(R u96 Z1241 96),Z5110,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2116,Z6596,Z2116,Z2116⟩,⟨Z2994,(R (R Z7265 u37 37) u74 74),Z2994,Z2994⟩⟩,⟨⟨Z559,Z4037,Z559,Z559⟩,⟨(R u32 Z1426 32),Z5287,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2274 112),(R Z6810 u37 37),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3164,(R Z7421 u77 77),Z3164,Z3164⟩⟩,⟨⟨(R Z774 u77 77),Z4536,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1606 96),Z6002,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),(R Z6963 u37 37),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3394,Z7624,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1119 u21 21),Z4939,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1971 u98 98),Z6282,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2785 u117 117),Z7156,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z346,Z3854,Z346,Z346⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5145,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2165,Z6678,Z2165,Z2165⟩,⟨Z3032,(R (R Z7299 u37 37) u77 77),Z3032,Z3032⟩⟩,⟨⟨Z591,Z4169,Z591,Z591⟩,⟨Z1476,Z5476,Z1476,Z1476⟩,⟨Z2326,Z6868,Z2326,Z2326⟩,⟨Z3210,(R Z7473 u77 77),Z3210,Z3210⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4669,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1647 96),Z6051,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),Z7020,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3437,(R Z7798 u37 37),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z189,Z3697,Z189,Z189⟩,⟨(R Z1169 u21 21),Z5017,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2014,(R Z6338 u77 77),Z2014,Z2014⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7186 u74 74),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z380,Z3871,Z380,Z380⟩,⟨Z1348,Z5186,Z1348,Z1348⟩,⟨Z2206,Z6741,Z2206,Z2206⟩,⟨(R u116 Z3087 116),Z7327,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z634,Z4277,Z634,Z634⟩,⟨(R u32 Z1531 32),Z5693,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),(R Z6901 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7534,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4746,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z6119,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R Z7052 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3489⟩⟩,⟨⟨⟨Z263,Z3758,Z263,Z263⟩,⟨Z1201,Z5069,Z1201,Z1201⟩,⟨(R u48 Z2050 48),(R Z6418 u37 37),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,(R Z7212 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3906,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1395,Z5252,Z1395,Z1395⟩,⟨Z2233,Z6774,Z2233,Z2233⟩,⟨(R Z3127 u57 57),Z7382,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4433,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1574 32),Z5868,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),(R Z6933 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,Z7566,Z3337,Z3337⟩⟩,⟨⟨(R Z1011 u52 52),Z4778,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1814 u115 115),Z6158,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7077 u77 77),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1070 85),Z4878,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u34 Z1936 34),(R Z6236 u77 77),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2773,Z7138,Z2773,Z2773⟩⟩,⟨⟨Z309,Z3827,Z309,Z309⟩,⟨(R u96 Z1247 96),Z5122,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2134,(R Z6604 u37 37),Z2134,Z2134⟩,⟨Z3005,(R (R Z7271 u37 37) u74 74),Z3005,Z3005⟩⟩,⟨⟨Z563,Z4093,Z563,Z563⟩,⟨(R u96 Z1440 96),Z5303,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),Z6817,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3175,(R Z7456 u77 77),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4601,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),Z6018,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2456 48),Z6970,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3412,Z7632,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3649,Z158,Z158⟩,⟨(R u85 Z1125 85),Z4947,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1975 u98 98),(R Z6294 u77 77),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u119 Z2833 119),Z7166,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z350 u69 69),Z3858,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1307,Z5150,Z1307,Z1307⟩,⟨(R Z2185 u74 74),Z6718,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3046 u115 115),(R Z7305 u77 77),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z612 u74 74),Z4181,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1489 u25 25),Z5541,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2342,Z6881,Z2342,Z2342⟩,⟨(R Z3233 u55 55),(R Z7486 u77 77),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z921,Z4689,Z921,Z921⟩,⟨(R u96 Z1651 96),Z6074,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),Z7030,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3445,(R Z7810 u37 37),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z193,Z3704,Z193,Z193⟩,⟨(R (R Z1174 u21 21) u55 55),Z5037,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u119 Z2019 119),Z6349,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2927 113),(R (R Z7193 u74 74) u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z403,Z3875,Z403,Z403⟩,⟨Z1369,Z5203,Z1369,Z1369⟩,⟨Z2212,Z6747,Z2212,Z2212⟩,⟨Z3105,(R Z7362 u37 37),Z3105,Z3105⟩⟩,⟨⟨(R Z643 u9 9),Z4333,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1535 32),Z5733,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2375 112),(R (R Z6909 u37 37) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R Z7541 u37 37),Z3318,Z3318⟩⟩,⟨⟨(R Z983 u81 81),Z4755,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z6135,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2553 113),Z7059,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3496⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3762,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1210 32),Z5075,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),Z6430,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7219 u37 37) u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z3980,Z519,Z519⟩,⟨(R u89 Z1401 89),Z5260,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2238,(R (R Z6785 u37 37) u77 77),Z2238,Z2238⟩,⟨Z3138,(R Z7402 u77 77),Z3138,Z3138⟩⟩,⟨⟨Z737,Z4461,Z737,Z737⟩,⟨(R u32 Z1578 32),(R Z5887 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2406 48),(R Z6941 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3357,Z7602,Z3357,Z3357⟩⟩,⟨⟨Z1016,Z4794,Z1016,Z1016⟩,⟨(R u34 Z1819 34),Z6168,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2686 49),Z7082,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4910,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u34 Z1943 34),Z6258,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2777,Z7144,Z2777,Z2777⟩⟩,⟨⟨Z316,Z3832,Z316,Z316⟩,⟨(R u89 Z1286 89),Z5133,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u34 Z2141 34),(R Z6620 u37 37),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7277 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z568,Z4113,Z568,Z568⟩,⟨(R u96 Z1450 96),Z5342,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,(R Z6856 u37 37),Z2295,Z2295⟩,⟨Z3181,(R (R Z7461 u37 37) u77 77),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4617,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1636 32),Z6030,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2462 48),Z7008,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3424,(R Z7774 u37 37),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3671,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1129 85),Z4984,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1999 u37 37),(R Z6316 u77 77),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R Z7173 u74 74) u77 77),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z356,Z3862,Z356,Z356⟩,⟨(R Z1328 u25 25),Z5158,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2189,Z6726,Z2189,Z2189⟩,⟨(R Z3051 u115 115),(R Z7312 u37 37),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z617 u74 74),Z4217,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5610,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R Z2346 u77 77),Z6887,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u119 Z3248 119),(R Z7493 u37 37),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z930 u81 81),Z4705,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1655 96),Z6098,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),(R Z7039 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3452,Z7824,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z3716,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨(R u119 Z1181 119),Z5060,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2025,Z6366,Z2025,Z2025⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7199 u74 74) u77 77),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1381 u25 25),Z5224,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2223,(R (R Z6756 u37 37) u74 74),Z2223,Z2223⟩,⟨Z3113,Z7369,Z3113,Z3113⟩⟩,⟨⟨Z678,Z4357,Z678,Z678⟩,⟨(R u96 Z1549 96),Z5745,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2385 112),(R Z6916 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3323,Z7547,Z3323,Z3323⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z4761,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6139 u37 37),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 Z2666 116),Z7065,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3503⟩⟩,⟨⟨⟨Z289,Z3767,Z289,Z289⟩,⟨(R u32 Z1218 32),Z5091,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),Z6448,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,(R Z7225 u74 74),Z2985,Z2985⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3993,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1411,Z5264,Z1411,Z1411⟩,⟨Z2242,(R Z6791 u77 77),Z2242,Z2242⟩,⟨Z3147,(R Z7408 u77 77),Z3147,Z3147⟩⟩,⟨⟨Z741,Z4493,Z741,Z741⟩,⟨(R u32 Z1582 32),Z5958,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),Z6946,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3375,(R Z7607 u37 37),Z3375,Z3375⟩⟩,⟨⟨(R u116 Z1022 116),Z4831,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u34 Z1833 34),(R Z6180 u74 74),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2742,Z7090,Z2742,Z2742⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1028 116),Z4859,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1863 116),(R Z6206 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2750,(R Z7099 u37 37),Z2750,Z2750⟩⟩,⟨⟨(R Z296 u69 69),Z3806,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1235 96),Z5103,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6584,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R Z7262 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z551,Z4025,Z551,Z551⟩,⟨(R u32 Z1420 32),Z5272,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2261 48),Z6801,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3157 u117 117),(R Z7416 u77 77),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z771 u77 77),Z4525,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1603 96),Z5978,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2431 112),Z6957,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3390,Z7615,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z4927,Z1114,Z1114⟩,⟨Z1959,Z6267,Z1959,Z1959⟩,⟨(R Z2782 u117 117),(R Z7151 u37 37),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R Z326 u3 3),Z3848,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u89 Z1296 89),Z5142,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u34 Z2153 34),(R Z6628 u37 37),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3028,(R Z7292 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z586,Z4153,Z586,Z586⟩,⟨(R u96 Z1458 96),Z5375,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2311,Z6864,Z2311,Z2311⟩,⟨Z3206,(R Z7469 u77 77),Z3206,Z3206⟩⟩,⟨⟨Z883,Z4656,Z883,Z883⟩,⟨(R u96 Z1644 96),Z6048,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),(R Z7015 u37 37),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3433,Z7788,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z181,Z3680,Z181,Z181⟩,⟨Z1140,Z5014,Z1140,Z1140⟩,⟨Z2007,(R Z6322 u77 77),Z2007,Z2007⟩,⟨(R Z2866 u52 52),(R Z7181 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z377,Z3868,Z377,Z377⟩,⟨(R u89 Z1338 89),Z5183,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2203,Z6735,Z2203,Z2203⟩,⟨(R Z3077 u52 52),Z7319,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z628,Z4236,Z628,Z628⟩,⟨(R u32 Z1522 32),Z5681,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),Z6896,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7500,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z936,Z4740,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7048 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,Z7832,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z257,Z3738,Z257,Z257⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5066,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2044 48),Z6398,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,(R (R Z7207 u37 37) u74 74),Z2958,Z2958⟩⟩,⟨⟨Z478,Z3885,Z478,Z478⟩,⟨(R u89 Z1389 89),Z5240,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2230,Z6765,Z2230,Z2230⟩,⟨Z3121,(R Z7376 u37 37),Z3121,Z3121⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4397,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1560 96),Z5838,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2390 112),Z6927,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3331,Z7559,Z3331,Z3331⟩⟩,⟨⟨Z997,Z4773,Z997,Z997⟩,⟨Z1809,Z6149,Z1809,Z1809⟩,⟨(R u116 Z2673 116),(R Z7073 u77 77),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1034 116),Z4863,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6223 u74 74),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2757 u50 50),Z7105,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z302,Z3816,Z302,Z302⟩,⟨(R u96 Z1242 96),Z5116,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2122,Z6598,Z2122,Z2122⟩,⟨Z2996,(R (R Z7267 u37 37) u74 74),Z2996,Z2996⟩⟩,⟨⟨Z560,Z4041,Z560,Z560⟩,⟨(R u32 Z1430 32),Z5292,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),Z6811,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3165,(R Z7422 u77 77),Z3165,Z3165⟩⟩,⟨⟨Z775,Z4561,Z775,Z775⟩,⟨(R u96 Z1607 96),Z6009,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),Z6964,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3395,Z7626,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1121,Z4941,Z1121,Z1121⟩,⟨(R Z1972 u98 98),Z6288,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u119 Z2821 119),Z7157,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z347 u69 69),Z3855,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5146,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2168,Z6686,Z2168,Z2168⟩,⟨Z3035,(R Z7300 u77 77),Z3035,Z3035⟩⟩,⟨⟨Z599,Z4172,Z599,Z599⟩,⟨Z1482,Z5511,Z1482,Z1482⟩,⟨Z2332,Z6875,Z2332,Z2332⟩,⟨Z3211,(R Z7480 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4673,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1648 96),Z6066,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),Z7021,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3439,(R Z7800 u37 37),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z190,Z3699,Z190,Z190⟩,⟨(R (R Z1170 u21 21) u55 55),Z5020,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u119 Z2015 119),(R Z6342 u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2876 119),(R Z7187 u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z391,Z3872,Z391,Z391⟩,⟨Z1351,Z5192,Z1351,Z1351⟩,⟨Z2207,Z6743,Z2207,Z2207⟩,⟨Z3088,Z7329,Z3088,Z3088⟩⟩,⟨⟨Z638,Z4285,Z638,Z638⟩,⟨(R u32 Z1532 32),Z5712,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),(R (R Z6902 u74 74) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7536,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4751,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z6120,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7053 u77 77),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3491⟩⟩,⟨⟨⟨Z267,Z3759,Z267,Z267⟩,⟨(R u32 Z1203 32),Z5070,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),(R Z6420 u37 37),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7213 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3954,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1397 89),Z5253,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2235,(R Z6779 u77 77),Z2235,Z2235⟩,⟨(R Z3130 u57 57),Z7389,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z724,Z4441,Z724,Z724⟩,⟨(R u32 Z1575 32),Z5875,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),(R Z6937 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,(R Z7597 u37 37),Z3339,Z3339⟩⟩,⟨⟨(R Z1012 u52 52),Z4779,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1815 u115 115),Z6162,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7079 u77 77),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4889,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u34 Z1937 34),Z6238,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2774,Z7140,Z2774,Z2774⟩⟩,⟨⟨Z310,Z3829,Z310,Z310⟩,⟨(R u89 Z1281 89),Z5125,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2135,(R Z6610 u37 37),Z2135,Z2135⟩,⟨Z3006,(R Z7273 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z564,Z4097,Z564,Z564⟩,⟨(R u96 Z1444 96),Z5304,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),(R Z6848 u37 37),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3176,(R Z7458 u77 77),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4605,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),Z6019,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),(R Z7001 u37 37),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3417,(R Z7769 u37 37),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,Z3651,Z159,Z159⟩,⟨(R u85 Z1126 85),Z4956,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1976 u98 98),(R Z6298 u77 77),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7170,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z352 u69 69),Z3859,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1324,Z5151,Z1324,Z1324⟩,⟨(R (R Z2186 u74 74) u98 98),Z6722,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z3047 u115 115),(R Z7306 u77 77),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z613 u74 74),Z4197,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5543,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R Z2343 u77 77),Z6882,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3234,(R Z7487 u77 77),Z3234,Z3234⟩⟩,⟨⟨Z922,Z4693,Z922,Z922⟩,⟨(R u96 Z1652 96),Z6076,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),Z7035,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3446,(R Z7811 u37 37),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3706,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1175 85),Z5057,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u119 Z2020 119),Z6350,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R (R Z7194 u37 37) u74 74) u77 77),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z404,Z3876,Z404,Z404⟩,⟨Z1377,Z5211,Z1377,Z1377⟩,⟨Z2217,(R (R Z6749 u74 74) u77 77),Z2217,Z2217⟩,⟨Z3107,Z7363,Z3107,Z3107⟩⟩,⟨⟨(R Z644 u9 9),Z4341,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1546 96),Z5738,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2376 112),(R Z6910 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,(R Z7543 u37 37),Z3319,Z3319⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4757,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1765,Z6136,Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R Z7060 u37 37),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3498⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3763,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1212 32),Z5077,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),Z6438,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2978,(R Z7220 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z522,Z3981,Z522,Z522⟩,⟨(R u89 Z1402 89),Z5261,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2239,(R Z6786 u77 77),Z2239,Z2239⟩,⟨Z3141,(R (R Z7403 u37 37) u77 77),Z3141,Z3141⟩⟩,⟨⟨Z738,Z4485,Z738,Z738⟩,⟨(R u32 Z1579 32),Z5943,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2407 48),(R Z6943 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3361,Z7603,Z3361,Z3361⟩⟩,⟨⟨Z1017,Z4803,Z1017,Z1017⟩,⟨(R u34 Z1820 34),(R Z6170 u74 74),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R (R (R Z2705 u21 21) u37 37) u55 55),Z7086,(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R (R Z2705 u21 21) u37 37) u55 55)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4911,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1948 u37 37),Z6260,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2778,(R Z7145 u37 37),Z2778,Z2778⟩⟩,⟨⟨Z320,Z3842,Z320,Z320⟩,⟨(R u89 Z1287 89),Z5138,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u34 Z2144 34),(R Z6622 u37 37),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7284 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z569,Z4121,Z569,Z569⟩,⟨(R u96 Z1451 96),Z5345,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2301,(R Z6858 u37 37),Z2301,Z2301⟩,⟨Z3182,(R (R Z7463 u37 37) u77 77),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4621,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1638 32),(R Z6034 u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2466 48),(R Z7009 u37 37),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3427,(R Z7775 u37 37),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3672,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1130 85),Z4989,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z2001 u37 37) u55 55),(R (R Z6317 u37 37) u77 77),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7174 u74 74),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z366,Z3863,Z366,Z366⟩,⟨(R Z1329 u25 25),Z5160,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2193,Z6728,Z2193,Z2193⟩,⟨Z3052,Z7313,Z3052,Z3052⟩⟩,⟨⟨Z620,Z4221,Z620,Z620⟩,⟨(R u85 Z1507 85),Z5618,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2347 u77 77),Z6888,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u119 Z3254 119),Z7494,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z931 u81 81),Z4713,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1656 96),(R Z6102 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),(R Z7040 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3454,Z7825,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R u85 Z1185 85),Z5062,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2030,(R Z6370 u37 37),Z2030,Z2030⟩,⟨(R u113 Z2936 113),(R (R Z7200 u74 74) u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3880,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R Z1382 u25 25),Z5225,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2226,(R Z6757 u74 74),Z2226,Z2226⟩,⟨Z3114,(R Z7370 u37 37),Z3114,Z3114⟩⟩,⟨⟨Z679,Z4361,Z679,Z679⟩,⟨(R u96 Z1556 96),Z5746,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2386 112),(R Z6917 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3325,Z7549,Z3325,Z3325⟩⟩,⟨⟨Z989,Z4763,Z989,Z989⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6140 u37 37),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2667 116),Z7066,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3505⟩⟩,⟨⟨⟨Z292,Z3769,Z292,Z292⟩,⟨(R u32 Z1219 32),Z5092,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R Z6570 u37 37),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2987,(R Z7226 u74 74),Z2987,Z2987⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4009,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1413,Z5265,Z1413,Z1413⟩,⟨(R u48 Z2243 48),(R Z6792 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3152 u117 117),(R Z7409 u77 77),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z748,Z4496,Z748,Z748⟩,⟨(R u96 Z1599 96),(R Z5962 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),Z6950,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3378,(R Z7609 u37 37),Z3378,Z3378⟩⟩,⟨⟨Z1023,Z4839,Z1023,Z1023⟩,⟨(R Z1843 u52 52),(R Z6182 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2743,Z7092,Z2743,Z2743⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1029,Z4860,Z1029,Z1029⟩,⟨(R Z1866 u98 98),(R Z6214 u74 74),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2754,Z7100,Z2754,Z2754⟩⟩,⟨⟨(R Z297 u69 69),Z3809,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1236 96),Z5104,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6590,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2992,(R Z7263 u74 74),Z2992,Z2992⟩⟩,⟨⟨Z557,Z4029,Z557,Z557⟩,⟨(R u32 Z1424 32),Z5278,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2269 112),Z6804,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,(R Z7418 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R Z772 u77 77),Z4529,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1604 96),Z5994,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2432 112),Z6958,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3392,Z7616,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1116 u21 21),Z4930,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1960,Z6268,Z1960,Z1960⟩,⟨(R Z2783 u117 117),Z7153,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z334,Z3849,Z334,Z334⟩,⟨(R u89 Z1299 89),Z5143,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u34 Z2156 34),Z6642,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3029,(R Z7293 u77 77),Z3029,Z3029⟩⟩,⟨⟨Z588,Z4161,Z588,Z588⟩,⟨Z1463,Z5459,Z1463,Z1463⟩,⟨Z2314,Z6866,Z2314,Z2314⟩,⟨Z3207,(R Z7471 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z894,Z4661,Z894,Z894⟩,⟨(R u96 Z1645 96),Z6049,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),Z7017,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3434,Z7790,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z184,Z3684,Z184,Z184⟩,⟨Z1147,Z5015,Z1147,Z1147⟩,⟨(R u119 Z2009 119),(R Z6324 u77 77),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7183 u74 74),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z378,Z3869,Z378,Z378⟩,⟨(R u89 Z1340 89),Z5184,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2204,Z6739,Z2204,Z2204⟩,⟨(R Z3078 u52 52),(R Z7324 u37 37),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z632,Z4241,Z632,Z632⟩,⟨(R u32 Z1523 32),Z5687,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2359 48),Z6898,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7531 u37 37),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z941,Z4741,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6117,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7050 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,Z7846,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z261,Z3741,Z261,Z261⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5067,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2045 48),Z6414,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,(R Z7208 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3886,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1390 89),Z5242,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2231,(R Z6771 u37 37),Z2231,Z2231⟩,⟨Z3125,Z7378,Z3125,Z3125⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4401,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1561 96),Z5839,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2399,Z6929,Z2399,Z2399⟩,⟨Z3333,Z7564,Z3333,Z3333⟩⟩,⟨⟨Z1001,Z4774,Z1001,Z1001⟩,⟨(R Z1812 u115 115),Z6150,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 Z2674 116),(R (R Z7074 u37 37) u77 77),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1035 116),Z4865,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6230 u74 74),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R Z2759 u50 50),Z7106,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z303,Z3823,Z303,Z303⟩,⟨(R u96 Z1244 96),Z5117,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2125,Z6600,Z2125,Z2125⟩,⟨Z2997,(R (R Z7269 u37 37) u74 74),Z2997,Z2997⟩⟩,⟨⟨Z561,Z4049,Z561,Z561⟩,⟨(R u32 Z1431 32),Z5293,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),Z6813,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3166,(R (R Z7453 u37 37) u77 77),Z3166,Z3166⟩⟩,⟨⟨Z777,Z4569,Z777,Z777⟩,⟨(R u96 Z1608 96),Z6010,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),Z6966,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3397,Z7630,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z139,Z3645,Z139,Z139⟩,⟨(R u85 Z1122 85),Z4942,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1973 u98 98),Z6290,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u119 Z2822 119),Z7164,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z348 u69 69),Z3856,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5147,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R Z2183 u98 98),Z6712,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3038,(R Z7302 u77 77),Z3038,Z3038⟩⟩,⟨⟨Z600,Z4173,Z600,Z600⟩,⟨(R (R Z1487 u21 21) u25 25),Z5537,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2335,Z6876,Z2335,Z2335⟩,⟨Z3223,(R Z7481 u77 77),Z3223,Z3223⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4681,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1649 96),(R Z6070 u37 37),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),Z7028,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3441,(R Z7802 u37 37),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z191,Z3701,Z191,Z191⟩,⟨(R (R Z1171 u21 21) u55 55),Z5022,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨Z2016,(R Z6344 u77 77),Z2016,Z2016⟩,⟨(R u113 Z2921 113),(R (R Z7188 u74 74) u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z398,Z3873,Z398,Z398⟩,⟨(R Z1359 u74 74),Z5197,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2208,Z6745,Z2208,Z2208⟩,⟨(R u116 Z3093 116),Z7330,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z639 u9 9),Z4288,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1533 32),Z5720,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2363 48),(R Z6904 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7538,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4752,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z6133,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7054,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3493⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3760,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1206 32),Z5071,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),Z6422,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7214 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,⟨(R u89 Z1398 89),Z5258,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2236,(R Z6780 u77 77),Z2236,Z2236⟩,⟨(R Z3131 u57 57),Z7396,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z735,Z4445,Z735,Z735⟩,⟨(R u32 Z1576 32),Z5879,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),(R (R Z6938 u37 37) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3351,Z7598,Z3351,Z3351⟩⟩,⟨⟨(R Z1014 u52 52),Z4789,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1817 u115 115),Z6164,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7080 u77 77),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4904,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u34 Z1941 34),Z6242,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2775,Z7142,Z2775,Z2775⟩⟩,⟨⟨Z314,Z3830,Z314,Z314⟩,⟨(R u89 Z1283 89),Z5127,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2136,(R Z6612 u37 37),Z2136,Z2136⟩,⟨Z3009,(R Z7275 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,⟨(R u96 Z1445 96),Z5305,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),Z6849,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3179,(R Z7459 u77 77),Z3179,Z3179⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4609,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1632 32),Z6022,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2458 48),Z7002,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3418,(R Z7771 u37 37),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z160,Z3654,Z160,Z160⟩,⟨(R u85 Z1127 85),Z4969,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1977,(R Z6300 u77 77),Z1977,Z1977⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7171,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z353,Z3860,Z353,Z353⟩,⟨Z1325,Z5152,Z1325,Z1325⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6723 u37 37),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z3049 u115 115),Z7307,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z614 u74 74),Z4205,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u89 Z1499 89),Z5591,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2344 u77 77),(R Z6884 u74 74),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3235 u55 55),(R Z7488 u77 77),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z923,Z4697,Z923,Z923⟩,⟨(R u96 Z1653 96),Z6090,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),(R Z7037 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3447,(R Z7816 u37 37),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3708,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1177 85),Z5058,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u119 Z2022 119),Z6351,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2930 113),(R (R Z7195 u74 74) u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z405,Z3877,Z405,Z405⟩,⟨Z1378,Z5217,Z1378,Z1378⟩,⟨Z2218,(R Z6751 u74 74),Z2218,Z2218⟩,⟨Z3108,Z7365,Z3108,Z3108⟩⟩,⟨⟨Z671,Z4349,Z671,Z671⟩,⟨(R u96 Z1547 96),Z5743,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2377 112),(R Z6912 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,(R Z7544 u37 37),Z3320,Z3320⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z4758,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1770,(R Z6137 u37 37),Z1770,Z1770⟩,⟨(R u113 Z2557 113),Z7061,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3500⟩⟩,⟨⟨⟨Z285,Z3764,Z285,Z285⟩,⟨(R u32 Z1215 32),Z5078,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z6442,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2979,(R Z7222 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z531,Z3985,Z531,Z531⟩,⟨Z1403,Z5262,Z1403,Z1403⟩,⟨Z2240,(R Z6788 u77 77),Z2240,Z2240⟩,⟨Z3143,(R Z7404 u77 77),Z3143,Z3143⟩⟩,⟨⟨Z739,Z4488,Z739,Z739⟩,⟨(R u32 Z1580 32),Z5951,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2408 48),(R Z6944 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3368,Z7604,Z3368,Z3368⟩⟩,⟨⟨Z1018,Z4816,Z1018,Z1018⟩,⟨(R u34 Z1822 34),(R (R Z6174 u74 74) u77 77),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2734,(R Z7087 u37 37),Z2734,Z2734⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z4916,Z1095,Z1095⟩,⟨Z1953,(R Z6262 u37 37),Z1953,Z1953⟩,⟨Z2779,(R Z7147 u37 37),Z2779,Z2779⟩⟩,⟨⟨(R Z321 u3 3),Z3843,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u89 Z1290 89),Z5139,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u34 Z2145 34),(R Z6625 u37 37),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7285 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z573,Z4124,Z573,Z573⟩,⟨(R u96 Z1452 96),Z5353,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2305,(R Z6860 u37 37),Z2305,Z2305⟩,⟨Z3184,(R (R Z7465 u37 37) u77 77),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4629,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1640 32),Z6038,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2468 48),(R Z7011 u37 37),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3428,Z7777,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3675,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1131 85),Z4992,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2002 u55 55),(R (R Z6318 u37 37) u77 77),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2840,(R Z7175 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z372,Z3864,Z372,Z372⟩,⟨(R Z1330 u25 25),Z5167,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2197,Z6729,Z2197,Z2197⟩,⟨Z3055,Z7315,Z3055,Z3055⟩⟩,⟨⟨Z621,Z4225,Z621,Z621⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5632,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u48 Z2349 48),Z6892,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,Z7496,Z3260,Z3260⟩⟩,⟨⟨(R Z932 u81 81),Z4725,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1657 96),Z6106,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R Z7044 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3455,Z7826,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z249,Z3724,Z249,Z249⟩,⟨(R u85 Z1186 85),Z5063,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2032 48),Z6374,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7201 u74 74) u77 77),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z471,Z3881,Z471,Z471⟩,⟨(R Z1383 u25 25),Z5230,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2227,(R Z6759 u74 74),Z2227,Z2227⟩,⟨Z3115,(R Z7372 u37 37),Z3115,Z3115⟩⟩,⟨⟨Z680,Z4385,Z680,Z680⟩,⟨(R u96 Z1557 96),Z5752,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2387 112),Z6918,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3326,Z7550,Z3326,Z3326⟩⟩,⟨⟨Z990,Z4767,Z990,Z990⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6142,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2670 116),Z7067,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3506⟩⟩,⟨⟨⟨Z293,Z3771,Z293,Z293⟩,⟨(R u32 Z1221 32),Z5095,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,Z6574,Z2083,Z2083⟩,⟨Z2988,(R (R Z7257 u37 37) u74 74),Z2988,Z2988⟩⟩,⟨⟨(R Z537 u3 3),Z4013,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1414 32),Z5266,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2249 48),Z6793,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3153 u117 117),(R Z7410 u77 77),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z749,Z4501,Z749,Z749⟩,⟨(R u96 Z1600 96),Z5966,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2428 112),(R Z6951 u37 37),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3380,(R Z7610 u37 37),Z3380,Z3380⟩⟩,⟨⟨(R u116 Z1024 116),Z4843,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1850 116),(R Z6184 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2744,Z7093,Z2744,Z2744⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36239 ok36239)
