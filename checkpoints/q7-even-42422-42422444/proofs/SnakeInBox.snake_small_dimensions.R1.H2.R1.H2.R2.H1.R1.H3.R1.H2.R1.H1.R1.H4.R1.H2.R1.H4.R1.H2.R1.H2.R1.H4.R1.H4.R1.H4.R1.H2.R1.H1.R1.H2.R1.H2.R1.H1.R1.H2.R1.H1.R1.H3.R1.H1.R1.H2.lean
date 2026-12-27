import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34903 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 1098960780235522070) (lf 57349)) (node (lf 1319069) (lf 1080977171206242382) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 9371765743541136310324) (lf 1646665) (lf 1646665)) (node (lf 974919) (lf 945864784204152902) (lf 974919) (lf 974919))) (node (node (lf 13624270987) (lf 3473789) (lf 16375513196) (lf 13624270987)) (node (lf 11879702701) (lf 6862900447727854010392) (lf 11879702701) (lf 11879702701)) (node (lf 14027448463) (lf 9298276008120105762874) (lf 14027448463) (lf 14027448463)) (node (lf 9298276040563618513076) (lf 107761266884616) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 97316511015053) (lf 878304192388087836) (lf 135247849947186) (lf 97316511015053)) (node (lf 8120639529) (lf 9371720694350722990108) (lf 8120639529) (lf 8120639529)) (node (lf 1098997070630109380) (lf 666609719321985036) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827243728959) (lf 747674510937079820) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 12282175639) (lf 900815593925050414) (lf 12282175639) (lf 12282175639)) (node (lf 12819292335) (lf 9371765731446508404766) (lf 12819292335) (lf 12819292335)) (node (lf 137453652033738) (lf 141297311383574) (lf 137453652033738) (lf 137453652033738)) (node (lf 3473689) (lf 9932996628) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 11140481062) (lf 1409392645)) (node (lf 57727112241161) (lf 5829873768000938803216) (lf 57727112241161) (lf 57727112241161)) (node (lf 972891882211819656) (lf 8043735278220454035508) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68726792233005) (lf 1157560357721391178) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049483) (lf 783715955024183312) (lf 882796793409601574) (lf 95118293049483)) (node (lf 64325524299827) (lf 6862972505321892069400) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448841) (lf 9372062994310682837068) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445145505848) (lf 9076545756577952743432) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 115458788458643) (lf 900809546275553310) (lf 9224281872839343685702) (lf 115458788458643)) (node (lf 8254906427) (lf 9371783744745506291740) (lf 8254906427) (lf 8254906427)) (node (lf 16577618071) (lf 725160913396727822) (lf 16577618071) (lf 16577618071)) (node (lf 1056881) (lf 82472901722126) (lf 1056881) (lf 1056881))) (node (node (lf 119307280507017) (lf 981883685752750132) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564857) (lf 8043735266125826129950) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 17248698450) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 945837291111596052) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 16509747250) (lf 4764852231)) (node (lf 19998916654) (lf 9297870661063897497616) (lf 19998916654) (lf 19998916654)) (node (lf 8634058124478159274122) (lf 8043708257722201391158) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129454063665) (lf 141303753916524) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980775231620) (lf 734172511369134104) (lf 9002956955159259398182) (lf 7527046286980775231620)) (node (lf 31339772796967) (lf 8043708241229526974488) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855378520966094717072) (lf 9372026973210245202010) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1702429936701104186) (lf 74774039298056) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 117108257235091) (lf 819747502097350696) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094074925) (lf 6641584558137745408030) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 141296774479886) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 747675610448707598) (lf 3350935) (lf 3350935))) (node (node (lf 1946329101) (lf 1144014371850010678) (lf 1946329101) (lf 1946329101)) (node (lf 1630403) (lf 8043618178033072422952) (lf 1630403) (lf 1630403)) (node (lf 778273) (lf 945847192018108454) (lf 778273) (lf 778273)) (node (lf 3457325) (lf 9002902902068126203924) (lf 3457325) (lf 3457325)))) (node (node (node (lf 84122371432581) (lf 3408249) (lf 137452242026566) (lf 84122371432581)) (node (lf 11879702671) (lf 7822338300747308433424) (lf 11879702671) (lf 11879702671)) (node (lf 114362968260748) (lf 8043708259921224646714) (lf 114362968260748) (lf 114362968260748)) (node (lf 68727329169461) (lf 7453124191697502322696) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198713999) (lf 927831143637172248) (lf 108858631045170) (lf 113811198713999)) (node (lf 135802505322663) (lf 9297870667660967264284) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 725160912994074632) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372081034555501002938) (lf 9002686724887965515788) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7822230220957683957892) (lf 810742501865848876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9298010295745849426076) (lf 8043564129339985739806) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626341195859) (lf 1098966829697499156) (lf 67626341195859) (lf 67626341195859)) (node (lf 3408145) (lf 78072574181390) (lf 3408145) (lf 3408145))) (node (node (lf 34636696838159) (lf 927851485340483656) (lf 34636696838159) (lf 34636696838159)) (node (lf 125907571875973) (lf 8043618180232095678508) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153043564894748832) (lf 134148203626529) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3522871) (lf 10067181590) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 7453367393773962166294) (lf 1335429)) (node (lf 1368103) (lf 1080983768276009050) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8043618184630142189620) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 1098987171535028294) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957921293) (lf 3383707) (lf 137455329034356) (lf 24740957921293)) (node (lf 11879686313) (lf 7822131139562495524888) (lf 11879686313) (lf 11879686313)) (node (lf 14966972619) (lf 9150503904843137646664) (lf 14966972619) (lf 14966972619)) (node (lf 9298276040562678857908) (lf 9127657480) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 114910844559503) (lf 954870333855924252) (lf 7748542345840383574084) (lf 114910844559503)) (node (lf 12416639129) (lf 7822230220953321111580) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070629994644) (lf 10805673996) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 14093889002893308837950) (lf 7748515293456293724172) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 12282224791) (lf 954858789453594670) (lf 12282224791) (lf 12282224791)) (node (lf 17114325167) (lf 7822257243650597011486) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 11141390374) (lf 6241869853) (lf 6241869853)) (node (lf 3195163) (lf 747678905359712276) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 115459861659686) (lf 10000343173)) (node (lf 10920940896786848227336) (lf 7379400270195359711248) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 181424653697099) (lf 9298140896832749518900) (lf 181424653697099) (lf 181424653697099)) (node (lf 17114734799) (lf 141301337915474) (lf 17114734799) (lf 17114734799))) (node (node (lf 112709673787525) (lf 900809545336029200) (lf 7748524314949199642662) (lf 112709673787525)) (node (lf 93091568025198314593337364) (lf 9371765728147973521432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436416017) (lf 9298113889528636407886) (lf 5436416017) (lf 5436416017)) (node (lf 136905775325369) (lf 74773770420232) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46731190542357) (lf 927831144039825438) (lf 1098987168515031110) (lf 46731190542357)) (node (lf 1007675) (lf 8043699236229295472668) (lf 1007675) (lf 1007675)) (node (lf 16577519767) (lf 10805690382) (lf 16577519767) (lf 16577519767)) (node (lf 2105585) (lf 9224047654872394416142) (lf 2105585) (lf 2105585))) (node (node (lf 7969822190145161576596) (lf 1135006073083625524) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548473) (lf 9298140884738121613342) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 1319020) (lf 17114587355) (lf 17114587355)) (node (lf 3375401) (lf 1107966880112853012) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1122313) (lf 3178861) (lf 115461874925636) (lf 1122313)) (node (lf 7315234829) (lf 7822194185559232315408) (lf 7315234829) (lf 7315234829)) (node (lf 59928551710789) (lf 9372026953419035902006) (lf 59928551710789) (lf 59928551710789)) (node (lf 16174948529) (lf 5460866824533992112136) (lf 16174948529) (lf 16174948529))) (node (node (lf 25840603766799) (lf 878294296514854936) (lf 1098969576328986662) (lf 25840603766799)) (node (lf 34638307680295) (lf 6198817663272125448220) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823505580115) (lf 9298276037806919712880) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204713140459) (lf 5460875833932270125068) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86321931657349) (lf 900827139132686376) (lf 86321931657349) (lf 86321931657349)) (node (lf 8389107757) (lf 7822176178857304195102) (lf 8389107757) (lf 8389107757)) (node (lf 2040025) (lf 1157562552718147598) (lf 2040025) (lf 2040025)) (node (lf 3514795) (lf 882783596854001678) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 918836589504331834) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 7527172394363048755240) (lf 46734412161093) (lf 46734412161093)) (node (lf 729169) (lf 91270270517286) (lf 729169) (lf 729169)) (node (lf 3522863) (lf 909808495837659156) (lf 3522863) (lf 3522863)))) (node (node (node (lf 110512261111941) (lf 3506553) (lf 134153975529546) (lf 110512261111941)) (node (lf 12819226767) (lf 9372080975723843518480) (lf 12819226767) (lf 12819226767)) (node (lf 44535523139599) (lf 9371873833230728282170) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104664576213) (lf 6124985639985762959368) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927837190414786698) (lf 1080953530968047640) (lf 1126008766681628722) (lf 927837190414786698)) (node (lf 1107989974287310998) (lf 6715371533333206204444) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 102762089264516544363790356) (lf 88519813251080) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072701) (lf 108861046964236) (lf 2072701) (lf 2072701))) (node (node (lf 30238650343447) (lf 900827139401121836) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 7600869293167915466782) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694859) (lf 10066599958) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522833) (lf 6124994653782087483412) (lf 3522833) (lf 3522833))) (node (node (lf 122606218043535) (lf 1080973872671359048) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670172896167502018) (lf 9371864818334892130348) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 141304022384690) (lf 1876131) (lf 1876131)) (node (lf 3440961) (lf 137449020801046) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597579) (lf 3244363) (lf 7748542320551616135190) (lf 1597579)) (node (lf 3154436103) (lf 1144046257687216240) (lf 3154436103) (lf 3154436103)) (node (lf 110514274869385) (lf 8855337974269622157364) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 1157562556476244038) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42334217805837) (lf 3539327) (lf 909818389160411174) (lf 42334217805837)) (node (lf 16174686377) (lf 9297870665461944008728) (lf 16174686377) (lf 16174686377)) (node (lf 13893165199) (lf 9298276015816687157320) (lf 13893165199) (lf 13893165199)) (node (lf 17114800375) (lf 137448081276936) (lf 17114800375) (lf 17114800375))) (node (node (lf 6493974569610265067656) (lf 1116982328255512604) (lf 945863681135755332) (lf 6493974569610265067656)) (node (lf 16711622837) (lf 9371765730346996776988) (lf 16711622837) (lf 16711622837)) (node (lf 16577667271) (lf 891789696731193356) (lf 16577667271) (lf 16577667271)) (node (lf 17114816703) (lf 1098955282677825548) (lf 17114816703) (lf 17114816703))) (node (node (lf 84628054144109948558278664) (lf 819754099167117364) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 516129) (lf 9297996769550045495326) (lf 516129) (lf 516129)) (node (lf 8389369933) (lf 13153894433) (lf 8389369933) (lf 8389369933)) (node (lf 3326235) (lf 7748380189865518874644) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 135251071254566) (lf 13221666949)) (node (lf 101166882300070) (lf 6346391609265000529936) (lf 101166882300070) (lf 101166882300070)) (node (lf 113813212455051) (lf 9372080995515052818484) (lf 113813212455051) (lf 113813212455051)) (node (lf 17114685615) (lf 1157562557281550418) (lf 17114685615) (lf 17114685615))) (node (node (lf 95118293049477) (lf 927831143100301328) (lf 9224263840848648126502) (lf 95118293049477)) (node (lf 134702859460757) (lf 7822257240352062128152) (lf 134702859460757) (lf 134702859460757)) (node (lf 16174948559) (lf 9372081009808703979598) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302812229816) (lf 9076680864566774104072) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46731190509573) (lf 981891931754414110) (lf 9002956974950468698186) (lf 46731190509573)) (node (lf 137451705696443) (lf 9298113862040845713436) (lf 137451705696443) (lf 137451705696443)) (node (lf 1108004269683425430) (lf 88520215904270) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3219847) (lf 108861181181966) (lf 3219847) (lf 3219847))) (node (node (lf 6107160605) (lf 918834390481076278) (lf 6107160605) (lf 6107160605)) (node (lf 1515697) (lf 9372080983420424912926) (lf 1515697) (lf 1515697)) (node (lf 1826975) (lf 16778535034) (lf 1826975) (lf 1826975)) (node (lf 3162411) (lf 7748515297854340235284) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541129293829) (lf 3457393) (lf 135253084520516) (lf 22541129293829)) (node (lf 11812577420) (lf 6862999522521609830416) (lf 11812577420) (lf 11812577420)) (node (lf 100344827939109294114947084) (lf 7527172404258653405242) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662547) (lf 7231754255613330292744) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961448981879765196806) (lf 878297595049787416) (lf 891820483057057842) (lf 9961448981879765196806)) (node (lf 65424633258023) (lf 6862900449926877265948) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410819158163) (lf 88520216551438) (lf 120410819158163) (lf 120410819158163)) (node (lf 139105067032763) (lf 7231763265011608305676) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 117108257235077) (lf 954855490918711336) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685107357) (lf 6862963501421172195358) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 1157516373631746068) (lf 14564368537) (lf 14564368537)) (node (lf 3195149) (lf 882783599538503694) (lf 3195149) (lf 3195149))) (node (node (lf 846764701413179532) (lf 981891933633462330) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1459212463857270853) (lf 9371927866530652176424) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827025) (lf 1125991177113255974) (lf 1827025) (lf 1827025)) (node (lf 3277107) (lf 81371109064724) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261243017) (lf 3244411) (lf 14093746258) (lf 110512261243017)) (node (lf 3288719377) (lf 6862891440528599253016) (lf 3288719377) (lf 3288719377)) (node (lf 100948774286038799349235726) (lf 9298113878533520130106) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028053) (lf 6124994647185017716744) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9346855575561) (lf 734173611149213724) (lf 1098989367538040882) (lf 9346855575561)) (node (lf 3825655861) (lf 9371702679952213475356) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771155) (lf 1157533965012746248) (lf 134704738771155) (lf 134704738771155)) (node (lf 114852675792889672658288700) (lf 9396125708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1252030385236410391) (lf 981879287706239020) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341879) (lf 9297969747952281223198) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 141297310908438) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 9224047658170929299476) (lf 3162391) (lf 3162391))) (node (node (lf 999903581619609742) (lf 927853684363739212) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8412670172895966150788) (lf 9372026947921477763116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 107762944901188) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 747680008763654166) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1089541) (lf 3391821) (lf 9224317875248083648534) (lf 1089541)) (node (lf 95668787273890) (lf 1144052856904466556) (lf 95668787273890) (lf 95668787273890)) (node (lf 972891882211819716) (lf 8043708256622689763380) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16846250187) (lf 111061479817290) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887797121271134789636) (lf 878288798419763216) (lf 1107976775717503014) (lf 9887797121271134789636)) (node (lf 168228903354419) (lf 6715371531134182948888) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465229) (lf 9371927886321861476428) (lf 5436465229) (lf 5436465229)) (node (lf 1144050661371822262) (lf 7453232278088559411208) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 7674638256168252833928) (lf 810737553727979550) (lf 1098986069003403332) (lf 7674638256168252833928)) (node (lf 9150418326558640242840) (lf 8043618171436002656284) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16577716435) (lf 141296640262156) (lf 16577716435) (lf 16577716435)) (node (lf 2105473) (lf 6124985643284297842702) (lf 2105473) (lf 2105473))) (node (node (lf 84122774184073) (lf 918833290969448500) (lf 84122774184073) (lf 84122774184073)) (node (lf 466977) (lf 8855337962174994251806) (lf 466977) (lf 466977)) (node (lf 6376087631) (lf 17248600134) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 9076545763175022510100) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 13556596786) (lf 2617319431)) (node (lf 101166882300040) (lf 7526983229984559317008) (lf 101166882300040) (lf 101166882300040)) (node (lf 8634058124478226456770) (lf 9150422830154240180278) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 131957100495022) (lf 141303753916520) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 6346382602072256233604) (lf 981891930814890000) (lf 9076707902657212792870) (lf 6346382602072256233604)) (node (lf 134152768102548) (lf 7527172385566955733016) (lf 134152768102548) (lf 134152768102548)) (node (lf 14027432081) (lf 9298276022413756923988) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979483) (lf 9076707886164538376200) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10182981059645284720644) (lf 774711505823563816) (lf 1108019656671527016) (lf 10182981059645284720644)) (node (lf 4094124085) (lf 9371927859933582409756) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 891790796242821134) (lf 5973385289) (lf 5973385289)) (node (lf 3285391) (lf 9530343438) (lf 3285391) (lf 3285391))) (node (node (lf 155037179559964) (lf 981891933365026870) (lf 155037179559964) (lf 155037179559964)) (node (lf 2105521) (lf 7379508369780556333096) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 1157533967026012198) (lf 778333) (lf 778333)) (node (lf 3309867) (lf 9076680871163843870740) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3178869) (lf 13288407110) (lf 40134926016521)) (node (lf 1433647) (lf 8855274904083629555728) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8043699252721969889338) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 9076428662987640897544) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387275) (lf 878304192119652376) (lf 1098986069003108402) (lf 96216999387275)) (node (lf 65424633159703) (lf 7822131141761518780444) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 141303619682337) (lf 1744981) (lf 1744981)) (node (lf 140204578660539) (lf 7453151215494289850380) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 6641530511650192507012) (lf 1116985077504344104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16980091061) (lf 7822194193255813709854) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 909808497246945300) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 909805197034340366) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 1135009371618508858) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 7822230229749414133804) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105561) (lf 141300532297778) (lf 2105561) (lf 2105561)) (node (lf 3424565) (lf 107762206408726) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900812294652502148) (lf 3375485) (lf 884840) (lf 900812294652502148)) (node (lf 7583703085) (lf 6346391613663047041048) (lf 7583703085) (lf 7583703085)) (node (lf 14027448523) (lf 9371927876426256826426) (lf 14027448523) (lf 14027448523)) (node (lf 139104664461493) (lf 9076473698983914684424) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 82209907429036952849072140) (lf 774708756574732316) (lf 1098993765584617522) (lf 82209907429036952849072140)) (node (lf 3825639465) (lf 7527046286976412385308) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 1098966828892192776) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153060609606975676) (lf 747674507313201164) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 100615582834835) (lf 1144008874291871788) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325111) (lf 8043600158137004769310) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967331868874) (lf 1157536164975558678) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293463) (lf 108861583835156) (lf 3293463) (lf 3293463))) (node (node (lf 270365) (lf 1080976071694614604) (lf 270365) (lf 270365)) (node (lf 4899528711) (lf 8043618181331607306286) (lf 4899528711) (lf 4899528711)) (node (lf 16376438980) (lf 1098986072023400516) (lf 16376438980) (lf 16376438980)) (node (lf 3293509) (lf 891795194289471510) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 17314136068) (lf 3293511) (lf 1107967979624480790) (lf 17314136068)) (node (lf 1319065) (lf 1080980469741125716) (lf 1319065) (lf 1319065)) (node (lf 57729259987013) (lf 7379535397975390371892) (lf 57729259987013) (lf 57729259987013)) (node (lf 974887) (lf 1157540566243360838) (lf 974887) (lf 974887))) (node (node (lf 111060205011083) (lf 3506557) (lf 16509747308) (lf 111060205011083)) (node (lf 11879702697) (lf 7379409281792660979736) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 9372062984415078187066) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298276040563618382004) (lf 108860778528776) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 114908697059469) (lf 900809546141335580) (lf 137447141638194) (lf 114908697059469)) (node (lf 8120639513) (lf 6862972507520915324956) (lf 8120639513) (lf 8120639513)) (node (lf 972894631594852500) (lf 675616912134291468) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14093889002893577470014) (lf 747674511205515276) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 100615985488019) (lf 900827139535339566) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 7379535385880762466334) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 1157559254720086038) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 134150351650836) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 107763280150566) (lf 4630618117)) (node (lf 57727649128457) (lf 6346382602065745772560) (lf 57727649128457) (lf 57727649128457)) (node (lf 972891882211803272) (lf 9150539922645040398388) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1639378441600868428) (lf 1157562556744679498) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 112710479093899) (lf 810737552788455440) (lf 9002893904764476096550) (lf 112710479093899)) (node (lf 64324987412501) (lf 8043564126041450856472) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965261) (lf 9372081008709192351820) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955257345633878072) (lf 9224119709167897591816) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1220629) (lf 900827138461597726) (lf 945864780378947654) (lf 1220629)) (node (lf 483379) (lf 7822320292945868685340) (lf 483379) (lf 483379)) (node (lf 16577716423) (lf 675618011645919246) (lf 16577716423) (lf 16577716423)) (node (lf 2105599) (lf 675618012786769934) (lf 2105599) (lf 2105599))) (node (node (lf 101715094446217) (lf 981891933230809140) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564849) (lf 9298113863140357341214) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 1319016) (lf 8523603999) (lf 8523603999)) (node (lf 3522847) (lf 81370840186900) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 16778215474) (lf 2617434119)) (node (lf 1417261) (lf 6715389541134645952528) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9371873831031705026614) (lf 1679437) (lf 1679437)) (node (lf 13577380161132188794928) (lf 137449758998636) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7527046286980976582788) (lf 734173610880778264) (lf 9076743931454231822374) (lf 7527046286980976582788)) (node (lf 31339772796951) (lf 9150566928849641881624) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 9298276025712291807322) (lf 1728595) (lf 1728595)) (node (lf 1702428837122097210) (lf 1107960283043528712) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 99516339626131) (lf 878301994170105896) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074909) (lf 6715371534432717832222) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 141296774512654) (lf 8120901657) (lf 8120901657)) (node (lf 3416479) (lf 747675610717143054) (lf 3416479) (lf 3416479))) (node (node (lf 6241361941) (lf 1144021519950659638) (lf 6241361941) (lf 6241361941)) (node (lf 1663171) (lf 8855274917277769089064) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 91266444738593) (lf 761945) (lf 761945)) (node (lf 3506477) (lf 9076689878363098628116) (lf 3506477) (lf 3506477)))) (node (node (node (lf 92918464454789) (lf 3424633) (lf 115462277578826) (lf 92918464454789)) (node (lf 105015105872015) (lf 9371864802941729341456) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713499443340) (lf 8855364999165921312826) (lf 112713499443340) (lf 112713499443340)) (node (lf 1675407239156768852) (lf 7748272096877392019464) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 113811198828687) (lf 954852741401444376) (lf 108858899480626) (lf 113811198828687)) (node (lf 135801968320663) (lf 9371657643955939688476) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158293) (lf 1157506477221642248) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372081034554964132026) (lf 91268860657676) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7822230220957885309060) (lf 819749701120606252) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564735) (lf 6715425577628246376478) (lf 1564735) (lf 1564735)) (node (lf 6376087635) (lf 1157559254585868308) (lf 6376087635) (lf 6376087635)) (node (lf 3440913) (lf 1107963581578412046) (lf 3440913) (lf 3440913))) (node (node (lf 52231030431767) (lf 954873083104755784) (lf 52231030431767) (lf 52231030431767)) (node (lf 125908377247941) (lf 8855274919476792344620) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 135250735710258) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 10067214358) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 7748515298953851863062) (lf 1597573)) (node (lf 30239724216359) (lf 1080983770423492698) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 8855274923874838855732) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032777) (lf 1107994370789785670) (lf 8121032777) (lf 8121032777))) (node (node (lf 42333143965709) (lf 3408255) (lf 137455463252086) (lf 42333143965709)) (node (lf 11879686289) (lf 8043492068447412797464) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 9371864833728054919240) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023543) (lf 9127690248) (lf 2023543) (lf 2023543))) (node (node (lf 97316510998665) (lf 981874339434151964) (lf 9002920942854914785348) (lf 97316510998665)) (node (lf 16711622839) (lf 8043591149838238384156) (lf 16711622839) (lf 16711622839)) (node (lf 14564352199) (lf 17248124940) (lf 14564352199) (lf 14564352199)) (node (lf 17114816759) (lf 882782500026875916) (lf 17114816759) (lf 17114816759))) (node (node (lf 819742003801809042) (lf 1080959579020197934) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 17114325151) (lf 8043618172535514284062) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 409633) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 7231871355800711905300) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 11140923430) (lf 13221568645)) (node (lf 97318121824393) (lf 7822122127965194256400) (lf 97318121824393) (lf 97318121824393)) (node (lf 181425459003467) (lf 9150666023434607001652) (lf 181425459003467) (lf 181425459003467)) (node (lf 17114734767) (lf 1098993765584617505) (lf 17114734767) (lf 17114734767))) (node (node (lf 95118293082253) (lf 900827137522073616) (lf 891803992664358950) (lf 95118293082253)) (node (lf 11363716799950764785684) (lf 7379535382582227583000) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7583965201) (lf 9150566958536455831630) (lf 7583965201) (lf 7583965201)) (node (lf 136905641107641) (lf 1107960283043086344) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46730922074117) (lf 954852741804097566) (lf 1107994367903989830) (lf 46730922074117)) (node (lf 12752224443) (lf 9298077833243826683932) (lf 12752224443) (lf 12752224443)) (node (lf 1108007568621060294) (lf 747686058359308302) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3162371) (lf 91268994875406) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576584) (lf 1144013272338382900) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548465) (lf 9371927861033094037534) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 2105452) (lf 14967070879) (lf 14967070879)) (node (lf 3408169) (lf 1125981278890770452) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 13154189380) (lf 13745036271623)) (node (lf 11068532865974057410572) (lf 9150359758868735950864) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 42336231399437) (lf 9298276005921082507318) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663295664) (lf 76974940848136) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 43432789811215) (lf 774708756306296856) (lf 1107976775717945382) (lf 43432789811215)) (node (lf 34638307680279) (lf 6346391615862070296604) (lf 34638307680279) (lf 34638307680279)) (node (lf 22683533395) (lf 9372063014101892137072) (lf 22683533395) (lf 22683533395)) (node (lf 140204713140443) (lf 78074720927756) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 99516339658901) (lf 918826693899681832) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107741) (lf 8043537107742221467678) (lf 8389107741) (lf 8389107741)) (node (lf 1777817) (lf 10805739540) (lf 1777817) (lf 1777817)) (node (lf 3547567) (lf 78072573739022) (lf 3547567) (lf 3547567))) (node (node (lf 87971467526284) (lf 927843788759089210) (lf 87971467526284) (lf 87971467526284)) (node (lf 42336097181701) (lf 9371846801737359360040) (lf 42336097181701) (lf 42336097181701)) (node (lf 1056857) (lf 141298385125414) (lf 1056857) (lf 1056857)) (node (lf 3162419) (lf 9076707892761608142868) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 135253487173706) (lf 92919001391241)) (node (lf 855780697969049742) (lf 5829873772398985314328) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 43435743043599) (lf 8043735281518988918842) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576181) (lf 666607514997129224) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 927837191354318991) (lf 1116982327987077144) (lf 945866977925742642) (lf 927837191354318991)) (node (lf 1107986675685179542) (lf 6862945485923151052828) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 102762974726248130400632852) (lf 882794046778015752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727732084845) (lf 111060070252556) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30238650327047) (lf 918828892922937388) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341883) (lf 7822230222052832739358) (lf 8523341883) (lf 8523341883)) (node (lf 6107586635) (lf 10805755926) (lf 6107586635) (lf 6107586635)) (node (lf 3178773) (lf 7231799298206673846292) (lf 3178773) (lf 3178773))) (node (node (lf 855771900802154638) (lf 1117002669690388552) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 7822338331541218279556) (lf 9298113870836938735660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 891820489163980868) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 7231871356900223533078) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335443) (lf 3260747) (lf 909809595349286934) (lf 1335443)) (node (lf 3691307015) (lf 1144046259834699888) (lf 3691307015) (lf 3691307015)) (node (lf 114912455614601) (lf 9150485879449511854132) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 1157540566511796298) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887652997286160605188) (lf 734170311808974864) (lf 945847186716246054) (lf 9887652997286160605188)) (node (lf 16174686353) (lf 9371657641756916432920) (lf 16174686353) (lf 16174686353)) (node (lf 14966972559) (lf 9372081006510169096264) (lf 14966972559) (lf 14966972559)) (node (lf 140204444672183) (lf 747672308289945608) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7674566190327676371080) (lf 756694358199435294) (lf 9002956971651933814852) (lf 7674566190327676371080)) (node (lf 12416524441) (lf 7379535384781250838556) (lf 12416524441) (lf 12416524441)) (node (lf 14564253847) (lf 891801246301208588) (lf 14564253847) (lf 14564253847)) (node (lf 17114783967) (lf 1098955282677858316) (lf 17114783967) (lf 17114783967))) (node (node (lf 84628054252200188107210772) (lf 837768497676632116) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1056831) (lf 9371783745845017919518) (lf 1056831) (lf 1056831)) (node (lf 6241755165) (lf 13154656324) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 747678908983590932) (lf 3391773) (lf 3391773)))) (node (node (node (lf 882786900221427845) (lf 3424597) (lf 137450094542886) (lf 882786900221427845)) (node (lf 96768366002312) (lf 6641539514444890226704) (lf 96768366002312) (lf 96768366002312)) (node (lf 129206375243915) (lf 7600896327959819272246) (lf 129206375243915) (lf 129206375243915)) (node (lf 17114456239) (lf 17247862888) (lf 17114456239) (lf 17114456239))) (node (node (lf 112710479093893) (lf 954852740864573456) (lf 7748542329347709157414) (lf 112710479093893)) (node (lf 103366442524820) (lf 8043618169236979400728) (lf 103366442524820) (lf 103366442524820)) (node (lf 14027448465) (lf 9150566961834990714964) (lf 14027448465) (lf 14027448465)) (node (lf 1153058410315055288) (lf 891787499989942280) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46732801187861) (lf 1080953531370700830) (lf 9076743951245441122378) (lf 46732801187861)) (node (lf 16778756283) (lf 8855419025868775440412) (lf 16778756283) (lf 16778756283)) (node (lf 1108007568620961942) (lf 141296774037518) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3227907) (lf 111060204470286) (lf 3227907) (lf 3227907))) (node (node (lf 6107389981) (lf 927841589735833654) (lf 6107389981) (lf 6107389981)) (node (lf 1515681) (lf 6862963506918730334248) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 17249026170) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 882786897804951572) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 137452107808836) (lf 40133315338245)) (node (lf 103365905588364) (lf 8855247882485865283600) (lf 103365905588364) (lf 103365905588364)) (node (lf 100344827939109294114897932) (lf 8855337977568157040698) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846348531) (lf 7453115184498247565320) (lf 16846348531) (lf 16846348531))) (node (node (lf 9961593097067841052678) (lf 810737553325326360) (lf 909834881834975282) (lf 9961593097067841052678)) (node (lf 65424633258007) (lf 7379409283991684235292) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698569875) (lf 88520619204628) (lf 14698569875) (lf 14698569875)) (node (lf 140204578857179) (lf 9076437672385918910476) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 117110136316053) (lf 954870334661230632) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091067) (lf 7379472335485979164702) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 882794047583322132) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 9076680867865308987406) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 1080966176089964602) (lf 1302559) (lf 1302559)) (node (lf 1459208065542299652) (lf 9372026945722454507560) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105567) (lf 107762944606258) (lf 2105567) (lf 2105567)) (node (lf 3309875) (lf 1125981278891212820) (lf 3309875) (lf 3309875)))) (node (node (node (lf 756688309946753156) (lf 3277179) (lf 134154512400466) (lf 756688309946753156)) (node (lf 7583703087) (lf 7379400274593406222360) (lf 7583703087) (lf 7583703087)) (node (lf 12322848423588720623630) (lf 8855419042361449857082) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104933028021) (lf 675614714251886600) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 26939175854089) (lf 878288799225069596) (lf 1107996566926999602) (lf 26939175854089)) (node (lf 3825655849) (lf 6715389547731715719196) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 88519813693448) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672121417788) (lf 134149814779916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1252030384833748998) (lf 1080958479508570156) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 4228243487) (lf 6863008537417445982238) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 1157532866440626198) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211543) (lf 91269397528596) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843072142) (lf 954875282128011340) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 9372062976718496792620) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 141300398358596) (lf 1990819) (lf 1990819)) (node (lf 3178821) (lf 9076545764274534137878) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 872488965) (lf 3457357) (lf 82470620692502) (lf 872488965)) (node (lf 100066833784994) (lf 5756068777307456864272) (lf 100066833784994) (lf 100066833784994)) (node (lf 7969930299079227113608) (lf 8855364995867386429492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930637) (lf 141300801044554) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720907) (lf 756694357259911184) (lf 1125991174495420454) (lf 86321394720907)) (node (lf 168229171789875) (lf 7600815246673852039192) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465225) (lf 9150666036628746534988) (lf 5436465225) (lf 5436465225)) (node (lf 2039929) (lf 747672311913824264) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 819744752982736926) (lf 9224480030123436720196) (lf 10134659219)) (node (lf 1531963) (lf 8855274910680699322396) (lf 1531963) (lf 1531963)) (node (lf 14967005335) (lf 141296640294924) (lf 14967005335) (lf 14967005335)) (node (lf 1056895) (lf 666610813532012558) (lf 1056895) (lf 1056895))) (node (node (lf 101715094462613) (lf 927840490224205876) (lf 101715094462613) (lf 101715094462613)) (node (lf 401441) (lf 9150485867354883948574) (lf 401441) (lf 401441)) (node (lf 8523604059) (lf 13556596769) (lf 8523604059) (lf 8523604059)) (node (lf 3359007) (lf 9224119715764967358484) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 14093533234) (lf 4764803079)) (node (lf 3959808045) (lf 7822131135164449013776) (lf 3959808045) (lf 3959808045)) (node (lf 8043708269824413548682) (lf 9297996782744185028662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139654084542638) (lf 137449758998632) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7526974222789667537028) (lf 1116982327450206224) (lf 9224281855247157641254) (lf 7526974222789667537028)) (node (lf 134153036538004) (lf 7822320290746845429784) (lf 134153036538004) (lf 134153036538004)) (node (lf 16174948553) (lf 9372081013107238862932) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979451) (lf 9224281838754483224584) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10182981059645553156100) (lf 783718705078321192) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4094124077) (lf 9372026939125384740892) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 1157536164438687758) (lf 8120901717) (lf 8120901717)) (node (lf 3293443) (lf 134149948997646) (lf 3293443) (lf 3293443))) (node (node (lf 155037179789340) (lf 1080963977066709046) (lf 155037179789340) (lf 155037179789340)) (node (lf 2105505) (lf 7822230227550390878248) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 909818389160312865) (lf 778329) (lf 778329)) (node (lf 3326251) (lf 7453376399873705295892) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926082057) (lf 3342709) (lf 13288439878) (lf 40134926082057)) (node (lf 3154436111) (lf 9150422809263519252496) (lf 3154436111) (lf 3154436111)) (node (lf 114912724033677) (lf 8855355991966666555450) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867093) (lf 5534662808028219293704) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113809185431691) (lf 900809545872900120) (lf 1107993268392067122) (lf 113809185431691)) (node (lf 93694038668630720082395158) (lf 8043492070646436053020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972369477) (lf 725156514947497992) (lf 48933972369477) (lf 48933972369477)) (node (lf 138004481663163) (lf 7748299120674179547148) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 7822122132367603810436) (lf 1134999476013858856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992669) (lf 8043555122140730982430) (lf 12684992669) (lf 12684992669)) (node (lf 6241869907) (lf 88520618999828) (lf 6241869907) (lf 6241869907)) (node (lf 3244303) (lf 9224281842053018107918) (lf 3244303) (lf 3244303))) (node (node (lf 4228112399) (lf 1144016570873266234) (lf 4228112399) (lf 4228112399)) (node (lf 125907840344261) (lf 9371765739143089799212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777825) (lf 141300800766002) (lf 1777825) (lf 1777825)) (node (lf 3506485) (lf 108861718052886) (lf 3506485) (lf 3506485)))) (node (node (node (lf 900812294652559497) (lf 3391869) (lf 16375513192) (lf 900812294652559497)) (node (lf 3288670225) (lf 6420178589958019465240) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 9150666026733141884986) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664330421) (lf 9224047651573859532808) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072136) (lf 810737553593761820) (lf 1108000964973576242) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 7822194192156302082076) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 1125988426656464904) (lf 119311307415701) (lf 119311307415701)) (node (lf 140754468946108) (lf 7231871351402665394188) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10268893331) (lf 810743601377476654) (lf 10268893331) (lf 10268893331)) (node (lf 12819325103) (lf 8855256897381701435422) (lf 12819325103) (lf 12819325103)) (node (lf 122060489244874) (lf 88520753217558) (lf 122060489244874) (lf 122060489244874)) (node (lf 3375385) (lf 111060607123476) (lf 3375385) (lf 3375385))) (node (node (lf 270361) (lf 1117004868713644108) (lf 270361) (lf 270361)) (node (lf 1468216364308684806) (lf 8855274920576303972398) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 974953) (lf 1107993271278157892) (lf 974953) (lf 974953)) (node (lf 3342661) (lf 945838390623223830) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 1138821) (lf 3342663) (lf 1125982378402398230) (lf 1138821)) (node (lf 1319057) (lf 1117009266760155220) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 7600896326860307644468) (lf 40136939708425) (lf 40136939708425)) (node (lf 581671) (lf 108862456528966) (lf 581671) (lf 581671))) (node (node (lf 1155085) (lf 3539325) (lf 16778215532) (lf 1155085)) (node (lf 11879702673) (lf 7526983234382605828120) (lf 11879702673) (lf 11879702673)) (node (lf 13893198023) (lf 9372080998813587701818) (lf 13893198023) (lf 13893198023)) (node (lf 9150688575524852891828) (lf 111059801817096) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 97316511015049) (lf 918823944650850332) (lf 7453376426261984362564) (lf 97316511015049)) (node (lf 12416639157) (lf 7379481341585722294300) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070630109332) (lf 725162012774154252) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 115457138711704186634616894) (lf 9002758782482003574796) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671546515) (lf 918829992434565166) (lf 10671546515) (lf 10671546515)) (node (lf 17114325175) (lf 7527109338470707314718) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 1125988427595989014) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 135249863294996) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3162451) (lf 108862791794726) (lf 4630683653)) (node (lf 10920724719606218145800) (lf 6641530507245635469328) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1663051) (lf 9298113875234985246772) (lf 1663051) (lf 1663051)) (node (lf 1639371844329504812) (lf 115459526295634) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 112711552835723) (lf 819744752043212816) (lf 9076680881059448520742) (lf 112711552835723)) (node (lf 11363464596172608782356) (lf 7379508360984463310872) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5436448785) (lf 8043735292514105196622) (lf 5436448785) (lf 5436448785)) (node (lf 136905775554777) (lf 882780298319118344) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15944596496389) (lf 918823944785068062) (lf 9076743949046417866822) (lf 15944596496389)) (node (lf 8254873651) (lf 9371846795140289593372) (lf 8254873651) (lf 8254873651)) (node (lf 14966907031) (lf 1157507577135939598) (lf 14966907031) (lf 14966907031)) (node (lf 2105597) (lf 7453160223793056235534) (lf 2105597) (lf 2105597))) (node (node (lf 6789122479188201341064) (lf 1080962877555081268) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564833) (lf 8855419026968287068190) (lf 1564833) (lf 1564833)) (node (lf 1827035) (lf 2105448) (lf 1827035) (lf 1827035)) (node (lf 3260711) (lf 81371108622356) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 108864805060676) (lf 4764917767)) (node (lf 3288702989) (lf 6862963493724590800912) (lf 3288702989) (lf 3288702989)) (node (lf 59928820162635) (lf 9150539923744552026166) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577380161131920359472) (lf 1126034058066739316) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1171471) (lf 878288798956634136) (lf 9224317884044176670758) (lf 1171471)) (node (lf 65424767508531) (lf 9372026936926361485336) (lf 65424767508531) (lf 65424767508531)) (node (lf 185823505580115) (lf 9372063002007264231514) (lf 185823505580115) (lf 185823505580115)) (node (lf 1702429936633724986) (lf 1125974681821446152) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 117108525670547) (lf 837761900606865448) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107765) (lf 6862945487022662680606) (lf 8389107765) (lf 8389107765)) (node (lf 1777877) (lf 1098966829294845966) (lf 1777877) (lf 1777877)) (node (lf 3449251) (lf 9002758783581515202574) (lf 3449251) (lf 3449251))) (node (node (lf 6241361933) (lf 900822190994817082) (lf 6241361933) (lf 6241361933)) (node (lf 1728707) (lf 9297996775047603634216) (lf 1728707) (lf 1728707)) (node (lf 761937) (lf 91270270484518) (lf 761937) (lf 761937)) (node (lf 3457327) (lf 7748542319452104507412) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 13556842570) (lf 110510650499205)) (node (lf 12819226791) (lf 8043735258429244735504) (lf 12819226791) (lf 12819226791)) (node (lf 114362968211596) (lf 9150512904345811009594) (lf 114362968211596) (lf 114362968211596)) (node (lf 1675405039931916340) (lf 639585920856735752) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 783713206245908618) (lf 954870333587488792) (lf 1098987168514752562) (lf 783713206245908618)) (node (lf 855785096552431766) (lf 6346436651858344083484) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 64327672045637) (lf 1157507576733286408) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 9395650572) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 837764099630121004) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 6862999530218191224862) (lf 4228341815) (lf 4228341815)) (node (lf 6376087627) (lf 1107974028952256532) (lf 6376087627) (lf 6376087627)) (node (lf 3457297) (lf 1107963581578444814) (lf 3457297) (lf 3457297))) (node (node (lf 52231030431759) (lf 954873085252239432) (lf 52231030431759) (lf 52231030431759)) (node (lf 117111747289221) (lf 9297996777246626889772) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 141303753916466) (lf 1990885) (lf 1990885)) (node (lf 3375425) (lf 134150485868566) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 7453376400973216923670) (lf 1204363)) (node (lf 3154452519) (lf 1117024659922944112) (lf 3154452519) (lf 3154452519)) (node (lf 114912455614661) (lf 9150422829054728552500) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 1157560357452955718) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217707533) (lf 3441023) (lf 882796790993535014) (lf 42334217707533)) (node (lf 16174686381) (lf 8855148807692109463576) (lf 16174686381) (lf 16174686381)) (node (lf 13893197967) (lf 9150539933640156676168) (lf 13893197967) (lf 13893197967)) (node (lf 8523817079) (lf 134149546344456) (lf 8523817079) (lf 8523817079))) (node (node (lf 114908697043081) (lf 981891931620196380) (lf 9076707919149887209540) (lf 114908697043081)) (node (lf 12416622761) (lf 9371756723147742019612) (lf 12416622761) (lf 12416622761)) (node (lf 16577667283) (lf 747686058225090572) (lf 16577667283) (lf 16577667283)) (node (lf 140204578889951) (lf 891789699281633292) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1253401) (lf 1116988376039227438) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 8855274911780210950174) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 1318962) (lf 8389369941) (lf 8389369941)) (node (lf 3277083) (lf 7305658332095684329492) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3293523) (lf 11140956198) (lf 10000375941)) (node (lf 101716168335497) (lf 8043483056850111528976) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459019851) (lf 9372026952319524274228) (lf 181425459019851) (lf 181425459019851)) (node (lf 16174932143) (lf 1108000967859552338) (lf 16174932143) (lf 16174932143))) (node (node (lf 112710479126669) (lf 918823943845543952) (lf 9002902911963730853926) (lf 112710479126669)) (node (lf 11363716799950966136852) (lf 7527109335172172431384) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448525) (lf 9298140911126400680014) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410315284696) (lf 882780300735184904) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46732801155093) (lf 954870333990141982) (lf 9224480031222948347974) (lf 46732801155093)) (node (lf 137451705696443) (lf 9371864809538799108124) (lf 137451705696443) (lf 137451705696443)) (node (lf 999917878626533526) (lf 1157516373229092878) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3187075) (lf 9529868302) (lf 3187075) (lf 3187075))) (node (node (lf 7969822190145161560200) (lf 837769597188259894) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548449) (lf 9372026940224896368670) (lf 1548449) (lf 1548449)) (node (lf 1827023) (lf 16375881844) (lf 1827023) (lf 1827023)) (node (lf 3424553) (lf 7305793440084505690132) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133315338247) (lf 3408241) (lf 13154222148) (lf 40133315338247)) (node (lf 103365905588364) (lf 9297933711458680799248) (lf 103365905588364) (lf 103365905588364)) (node (lf 59928551710733) (lf 9372062982216054931510) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 6124949611188743929864) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863553039) (lf 878296495538143256) (lf 1125991174495862822) (lf 43433863553039)) (node (lf 65425170161715) (lf 6420178592157042720796) (lf 65425170161715) (lf 65425170161715)) (node (lf 14698586323) (lf 9372081028500401651824) (lf 14698586323) (lf 14698586323)) (node (lf 140204713140411) (lf 6124958620587021942796) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 117108525703317) (lf 918841537642201128) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107381) (lf 9150341752166807830558) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 17248190484) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 1098956382189010958) (lf 3383707) (lf 3383707))) (node (node (lf 103364831715476) (lf 954865386523361338) (lf 103364831715476) (lf 103364831715476)) (node (lf 46734143692805) (lf 9371864816135868874792) (lf 46734143692805) (lf 46734143692805)) (node (lf 106390194915959185433296928) (lf 1098969579348983846) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195187) (lf 9224281845351552991252) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 137452510462026) (lf 110511187435657)) (node (lf 1450033) (lf 6346382606463792283672) (lf 1450033) (lf 1450033)) (node (lf 52232104534031) (lf 8855392020763685584954) (lf 52232104534031) (lf 52232104534031)) (node (lf 134706483601589) (lf 7231790284410349322248) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 927837191354310794) (lf 1134996726496591896) (lf 111057654333490) (lf 927837191354310794)) (node (lf 1107989974220062870) (lf 7379454319987958022172) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762974726248130400518164) (lf 1157532865501102088) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732084797) (lf 115458116829196) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10256632915856673923078) (lf 927836092177694764) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228309039) (lf 8043591150937750011934) (lf 4228309039) (lf 4228309039)) (node (lf 8255135827) (lf 17248206870) (lf 8255135827) (lf 8255135827)) (node (lf 3277077) (lf 9002686729286012026900) (lf 3277077) (lf 3277077))) (node (node (lf 999887088878010510) (lf 1135017068199903304) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8412634141899923931268) (lf 9371900847131911159852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 1157533969039278148) (lf 1925315) (lf 1925315)) (node (lf 3506497) (lf 7305658333195195957270) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 9224281846451064619030) (lf 1597587)) (node (lf 10846928735012546469894) (lf 1135043456478969976) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 114912455598217) (lf 9371864822732938641460) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056427) (lf 111061479784522) (lf 2056427) (lf 2056427))) (node (node (lf 9887797112474236461060) (lf 734172510832263184) (lf 91266444836902) (lf 9887797112474236461060)) (node (lf 32439284441139) (lf 6420223625954293252120) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 9298113888429124780108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130743) (lf 7231871349203642138632) (lf 16712130743) (lf 16712130743))) (node (node (lf 7674638256168252850316) (lf 774708756708950046) (lf 9076743947946906239044) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 7600896313666168111132) (lf 16711622825) (lf 16711622825)) (node (lf 16577667223) (lf 909815644810723340) (lf 16577667223) (lf 16577667223)) (node (lf 17114783935) (lf 1107962482066817036) (lf 17114783935) (lf 17114783935))) (node (node (lf 84628054252200188107210760) (lf 900818892459933748) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499745) (lf 7822320294045380313118) (lf 499745) (lf 499745)) (node (lf 8389369885) (lf 17248583748) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 747678909252026388) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 13153894450) (lf 1006706695)) (node (lf 101166412513416) (lf 6862900443329807499280) (lf 101166412513416) (lf 101166412513416)) (node (lf 129207314800843) (lf 8043618185729653817398) (lf 129207314800843) (lf 129207314800843)) (node (lf 139654084772046) (lf 141303619682408) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 112711552835717) (lf 954870333050617872) (lf 909818391173873702) (lf 112711552835717)) (node (lf 134153036562613) (lf 8855274908481676066840) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432137) (lf 9298140914424935563348) (lf 14027432137) (lf 14027432137)) (node (lf 1153058410180837560) (lf 909801898499457032) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 46732801122309) (lf 1116982328389730334) (lf 1126010965705195594) (lf 46732801122309)) (node (lf 16778772667) (lf 9150566931048665137180) (lf 16778772667) (lf 16778772667)) (node (lf 1108007568218308758) (lf 882794047180668942) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3252619) (lf 115458251046926) (lf 3252619) (lf 3252619))) (node (node (lf 6107389983) (lf 954863187500105782) (lf 6107389983) (lf 6107389983)) (node (lf 2105529) (lf 6715398561528040243240) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 891803990382395425) (lf 14966972575) (lf 14966972575)) (node (lf 3244331) (lf 882786898073387028) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 111063962566726) (lf 22541666230281)) (node (lf 12617883788) (lf 9371765723749927010320) (lf 12617883788) (lf 12617883788)) (node (lf 114912724082885) (lf 9298059835337991585850) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880275) (lf 630578721601978376) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961593105864873598982) (lf 819744752580083736) (lf 945863679390810162) (lf 9961593105864873598982)) (node (lf 34638307581975) (lf 7526983236581629083676) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309182611) (lf 17247830049) (lf 16309182611) (lf 16309182611)) (node (lf 140204578857147) (lf 81373255860236) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 117108525670533) (lf 981877088682983464) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058221) (lf 7527046288075924013086) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 891801246838079508) (lf 14564270233) (lf 14564270233)) (node (lf 3293453) (lf 891790798524825614) (lf 3293453) (lf 3293453))) (node (node (lf 2080563215) (lf 1080971125435793466) (lf 2080563215) (lf 2080563215)) (node (lf 1459212463588810756) (lf 9372080988917983051816) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1826977) (lf 108856349179937) (lf 1826977) (lf 1826977)) (node (lf 3326259) (lf 91269531746326) (lf 3326259) (lf 3326259)))) (node (node (node (lf 900803498022609028) (lf 3309947) (lf 135254024044626) (lf 900803498022609028)) (node (lf 3288703017) (lf 8043483061248158040088) (lf 3288703017) (lf 3288703017)) (node (lf 12322848423588720590862) (lf 9150566947541339553850) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905641074869) (lf 7231799291609604079624) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361898505) (lf 756694358065217564) (lf 115455700910130) (lf 44531361898505)) (node (lf 3825655833) (lf 6862963500321660567580) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 141296371826696) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792886373586534460) (lf 135249326424076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10256632915856673923078) (lf 1116987276527599660) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8523341871) (lf 7379517371482252951582) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 1157533965952270358) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227927) (lf 9932521492) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 954875284275494988) (lf 1318945) (lf 1318945)) (node (lf 5302198343) (lf 9372080991117006307372) (lf 5302198343) (lf 5302198343)) (node (lf 1089999767986520226) (lf 107762944933956) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3227973) (lf 9224119716864478986262) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1409359877) (lf 3490125) (lf 1098960780235964438) (lf 1409359877)) (node (lf 100067236438178) (lf 5829855753602429288464) (lf 100067236438178) (lf 100067236438178)) (node (lf 936859236700815496) (lf 9150512901047276126260) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930605) (lf 1098989367538040865) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95117487743115) (lf 878294295977984016) (lf 7453367402570055188518) (lf 95117487743115)) (node (lf 168229171806259) (lf 7822176175558769311768) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965263) (lf 9372026965513663807564) (lf 7583965263) (lf 7583965263)) (node (lf 66528440393833) (lf 747672312182259720) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161191059) (lf 837759151492251678) (lf 7748542346939895201862) (lf 14161191059)) (node (lf 8254890043) (lf 9150422815860589019164) (lf 8254890043) (lf 8254890043)) (node (lf 16577618119) (lf 1098966829160628236) (lf 16577618119) (lf 16577618119)) (node (lf 1056893) (lf 7231790287708884205582) (lf 1056893) (lf 1056893))) (node (node (lf 119307280507029) (lf 954862087988478004) (lf 119307280507029) (lf 119307280507029)) (node (lf 96718788214909369626001440) (lf 8043699237328807100446) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 13557309514) (lf 6376087583) (lf 6376087583)) (node (lf 3440927) (lf 882786895388885012) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3408225) (lf 852018) (lf 1543626759)) (node (lf 19998818348) (lf 8043492064049366286352) (lf 19998818348) (lf 19998818348)) (node (lf 8634004080183119200394) (lf 9371846809433940754486) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139653681889454) (lf 141304022384744) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 7527046280383705464964) (lf 1134996725959720976) (lf 945847188192903206) (lf 7527046280383705464964)) (node (lf 1098981675520925844) (lf 8043681219631762702360) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027399313) (lf 9150666044325327929434) (lf 14027399313) (lf 14027399313)) (node (lf 68727731871803) (lf 945830695518486536) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86321931657363) (lf 810740302842593320) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094124061) (lf 9372062967922403770396) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 945844441963970574) (lf 5973385241) (lf 5973385241)) (node (lf 3318163) (lf 135249460641806) (lf 3318163) (lf 3318163))) (node (node (lf 155037179789342) (lf 1116992774085738550) (lf 155037179789342) (lf 155037179789342)) (node (lf 9445588753034933305504) (lf 9150404808059149271080) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 909818394999078950) (lf 778321) (lf 778321)) (node (lf 3391789) (lf 891794097059708948) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 134153707094086) (lf 79790579942186610048679940)) (node (lf 11142112670088899641358) (lf 7822320286348798918672) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114362968260804) (lf 9371864826031473524794) (lf 114362968260804) (lf 114362968260804)) (node (lf 68727597867061) (lf 78074452492296) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938927759) (lf 900827138058944536) (lf 909835981346619442) (lf 96217938927759)) (node (lf 93696104730989123407757334) (lf 8855148809891132719132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995625029) (lf 630578723279699976) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372081034555501134042) (lf 666609717912698892) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7822230220957885309074) (lf 1144006675268616232) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16980091053) (lf 9371720695450234617886) (lf 16980091053) (lf 16980091053)) (node (lf 6241869899) (lf 141297177133076) (lf 6241869899) (lf 6241869899)) (node (lf 3293455) (lf 945833994321805326) (lf 3293455) (lf 3293455))) (node (node (lf 6375596047) (lf 918844286085726280) (lf 6375596047) (lf 6375596047)) (node (lf 125908377215173) (lf 7379535393577343860780) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105553) (lf 10805411890) (lf 2105553) (lf 2105553)) (node (lf 3359031) (lf 111060741341206) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597722763) (lf 3416479) (lf 16509747304) (lf 9597722763)) (node (lf 7583703081) (lf 6641539518842936737816) (lf 7583703081) (lf 7583703081)) (node (lf 14027448519) (lf 9298239979323086733370) (lf 14027448519) (lf 14027448519)) (node (lf 134705544077493) (lf 91268592222216) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 82209907429036952849055752) (lf 819744752848519196) (lf 7248609330) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 8855211860285916020764) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771093) (lf 725157614727577612) (lf 134704738771093) (lf 134704738771093)) (node (lf 140754468896956) (lf 7305658327697637818380) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 100615985504407) (lf 819750800632234030) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325087) (lf 9150404802561591132190) (lf 12819325087) (lf 12819325087)) (node (lf 137453853434066) (lf 141297311350806) (lf 137453853434066) (lf 137453853434066)) (node (lf 3408153) (lf 115458653700116) (lf 3408153) (lf 3408153))) (node (node (lf 270353) (lf 1135019267223158860) (lf 270353) (lf 270353)) (node (lf 13893181639) (lf 9372026949020989390894) (lf 13893181639) (lf 13893181639)) (node (lf 860231) (lf 909835987185123398) (lf 860231) (lf 860231)) (node (lf 3211591) (lf 82470351814678) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1204357) (lf 3457353) (lf 7305793441184017317910) (lf 1204357)) (node (lf 1368227) (lf 1135023665269669972) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 7822257255745224917044) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121098345) (lf 141300532576326) (lf 8121098345) (lf 8121098345))) (node (node (lf 24740152582149) (lf 3359103) (lf 135256305746036) (lf 24740152582149)) (node (lf 16174686383) (lf 7600770210677578252312) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 8855355999663247949896) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298262528114529304756) (lf 115457848393736) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 114908697059465) (lf 954852741669879836) (lf 7748524331441874059332) (lf 114908697059465)) (node (lf 12416639145) (lf 6862999529118679597084) (lf 12416639145) (lf 12416639145)) (node (lf 1098995421161226388) (lf 9395511308) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093889002893577273406) (lf 76973062111244) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12282159251) (lf 927837191689322542) (lf 12282159251) (lf 12282159251)) (node (lf 12819226783) (lf 7600896314765679738910) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 11140382753) (lf 8389369947) (lf 8389369947)) (node (lf 3162395) (lf 137448886583316) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9463472261) (lf 3195219) (lf 111061815083046) (lf 9463472261)) (node (lf 89464347826477860678582280) (lf 6862891436130552741904) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 50033081294923) (lf 9150566944242804670516) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639378441399271468) (lf 141301337882706) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 86321394720901) (lf 837759150552727568) (lf 7453376409769309945894) (lf 86321394720901)) (node (lf 11363716799950966136882) (lf 8043591147639215128600) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965257) (lf 9150539936938691559502) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554745) (lf 891787497708077064) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 29139004497941) (lf 918841536971112478) (lf 9224317901636362715206) (lf 29139004497941)) (node (lf 8254873651) (lf 7822338307344378200092) (lf 8254873651) (lf 8254873651)) (node (lf 16577716375) (lf 9529729038) (lf 16577716375) (lf 16577716375)) (node (lf 2105593) (lf 9076473702282449567758) (lf 2105593) (lf 2105593))) (node (node (lf 7969714099905612644488) (lf 1116991674574110772) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2105535) (lf 9150566932148176764958) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 884769) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 1098959680723894292) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 111063828348996) (lf 4765048839)) (node (lf 7315267629) (lf 7379472327789397770256) (lf 7315267629) (lf 7315267629)) (node (lf 51132458688581) (lf 9371900852629469298742) (lf 51132458688581) (lf 51132458688581)) (node (lf 111225898279994892218925104) (lf 1157562559697469558) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 17043571204103) (lf 756694357796782104) (lf 91266713714726) (lf 17043571204103)) (node (lf 31339772698647) (lf 9372080980121890029592) (lf 31339772698647) (lf 31339772698647)) (node (lf 22683484243) (lf 9372081016405773746266) (lf 22683484243) (lf 22683484243)) (node (lf 140204713140467) (lf 1125974681821478920) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 117110136283283) (lf 900812295390167080) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009373) (lf 7379454321087469649950) (lf 4094009373) (lf 4094009373)) (node (lf 1777865) (lf 1125988427059118094) (lf 1777865) (lf 1777865)) (node (lf 3482023) (lf 9076545759876487626766) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736230924) (lf 900827140340645946) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 9371783751342576058408) (lf 1613893) (lf 1613893)) (node (lf 1056861) (lf 91268123000870) (lf 1056861) (lf 1056861)) (node (lf 3506479) (lf 909808495569223700) (lf 3506479) (lf 3506479)))) (node (node (node (lf 92919001325701) (lf 3473785) (lf 13556875338) (lf 92919001325701)) (node (lf 11745419407) (lf 9372026932528314974224) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 9298086856935755857978) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 81372987424776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 927828394321764490) (lf 981874339165716504) (lf 1107994367903711282) (lf 927828394321764490)) (node (lf 1107989974287311014) (lf 6641584557038233780252) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327135043605) (lf 10805641224) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372076526007534436538) (lf 107761535320076) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 17044108140551) (lf 900814494413422636) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228341807) (lf 7379508364282998194206) (lf 4228341807) (lf 4228341807)) (node (lf 8255168603) (lf 1125988427461771284) (lf 8255168603) (lf 8255168603)) (node (lf 3490065) (lf 82473304375316) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550765582) (lf 981894680869027912) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125908377182341) (lf 9371783753541599313964) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 137449758998578) (lf 1876163) (lf 1876163)) (node (lf 3408193) (lf 135249997512726) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3195211) (lf 891795196571336726) (lf 1335435)) (node (lf 3691372583) (lf 1135039058432458864) (lf 3691372583) (lf 3691372583)) (node (lf 119310502125765) (lf 9297996781644673400884) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 1126008769299300422) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 24740957888517) (lf 3506559) (lf 891803990382493734) (lf 24740957888517)) (node (lf 11879653521) (lf 9150296712871999160344) (lf 11879653521) (lf 11879653521)) (node (lf 14966972615) (lf 9372026963314640552008) (lf 14966972615) (lf 14966972615)) (node (lf 69827109511223) (lf 135249057988616) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114910844559497) (lf 1080953531236483100) (lf 9224281871739832057924) (lf 114910844559497)) (node (lf 12416622745) (lf 6863008536317934354460) (lf 12416622745) (lf 12416622745)) (node (lf 14564352151) (lf 88520081686540) (lf 14564352151) (lf 14564352151)) (node (lf 17114816735) (lf 909804097522712588) (lf 17114816735) (lf 17114816735))) (node (node (lf 13745439023113) (lf 1135002774548742190) (lf 13745439023113) (lf 13745439023113)) (node (lf 516145) (lf 9150422816960100646942) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 2105394) (lf 6241820701) (lf 6241820701)) (node (lf 3293467) (lf 7453232284685629177876) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 134151559610406) (lf 13221601413)) (node (lf 828759099802173576) (lf 9371648630159615164432) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410416455883) (lf 9298276004821570879540) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114685647) (lf 1157560358258262098) (lf 17114685647) (lf 17114685647))) (node (node (lf 112711552868493) (lf 918841536031588368) (lf 9076689888258703278118) (lf 112711552868493)) (node (lf 134702591025301) (lf 7600896311467144855576) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027448521) (lf 9298276019115222040654) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410315284664) (lf 882780301003620360) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004465157) (lf 981874339568369694) (lf 945866979402203210) (lf 29139004465157)) (node (lf 137451705696443) (lf 8043735265026314502172) (lf 137451705696443) (lf 137451705696443)) (node (lf 1108007568621060246) (lf 78068681285646) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3195139) (lf 107761669537806) (lf 3195139) (lf 3195139))) (node (node (lf 3959676957) (lf 900819991971561526) (lf 3959676957) (lf 3959676957)) (node (lf 2105533) (lf 9298275992726942973982) (lf 2105533) (lf 2105533)) (node (lf 2089183) (lf 16510099574) (lf 2089183) (lf 2089183)) (node (lf 3522857) (lf 7453367392674450538516) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13745036271621) (lf 3441009) (lf 134153572876356) (lf 13745036271621)) (node (lf 12617908397) (lf 9371720687753653223440) (lf 12617908397) (lf 12617908397)) (node (lf 59928551661581) (lf 9372080996614564446262) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 630578717978099720) (lf 16846332147) (lf 16846332147))) (node (node (lf 43433863667727) (lf 783715955561054232) (lf 9224471006431507546150) (lf 43433863667727)) (node (lf 30239992635415) (lf 6641539521041959993372) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 9372081032898448162936) (lf 14295916691) (lf 14295916691)) (node (lf 139105067229371) (lf 639588116256112652) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 99516071190661) (lf 927833893154439208) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685107373) (lf 9297915704756752678942) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 747686058761961492) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 7748515294555805351950) (lf 3211529) (lf 3211529))) (node (node (lf 103364831715468) (lf 981886984287633466) (lf 103364831715468) (lf 103364831715468)) (node (lf 46734412128261) (lf 9298140890235679752232) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827033) (lf 1107976778603741222) (lf 1827033) (lf 1827033)) (node (lf 3227955) (lf 9076743921558627172372) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 14093713490) (lf 110512261177481)) (node (lf 3288719405) (lf 6641530511643681980440) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720623686) (lf 9150539925943575281722) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104933028069) (lf 82472499068936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187857) (lf 1144003925751349272) (lf 111057922768946) (lf 1187857)) (node (lf 1515577) (lf 8043537106642709839900) (lf 1515577) (lf 1515577)) (node (lf 119311307530437) (lf 891801246032773128) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672658419772) (lf 9396092940) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1252017190694215686) (lf 954857689941966892) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 4228309023) (lf 9150395795362336374814) (lf 4228309023) (lf 4228309023)) (node (lf 8255135819) (lf 1157516373765963798) (lf 8255135819) (lf 8255135819)) (node (lf 3293461) (lf 9076473705580984451092) (lf 3293461) (lf 3293461))) (node (node (lf 999903581619609750) (lf 1144024267454660680) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8412670170696942895236) (lf 9371927868729675431980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 909834887673495620) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 747680008495218710) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 873787397950750852) (lf 3342667) (lf 945838392368316438) (lf 873787397950750852)) (node (lf 100617059377319) (lf 1144052854756982908) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502109321) (lf 7822347327737772490804) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925323) (lf 141300801011786) (lf 1925323) (lf 1925323))) (node (node (lf 9887797121270329483268) (lf 734173610343907344) (lf 91266713272358) (lf 9887797121270329483268)) (node (lf 1378133375436881971) (lf 6641584554839210524696) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1712209) (lf 9371900864724097204300) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 7305658325498614562824) (lf 17114783927) (lf 17114783927))) (node (node (lf 7674638256168252850312) (lf 783715955963707422) (lf 9224317900536851087428) (lf 7674638256168252850312)) (node (lf 16711622809) (lf 7822257242551085383708) (lf 16711622809) (lf 16711622809)) (node (lf 14967005383) (lf 76974471839756) (lf 14967005383) (lf 14967005383)) (node (lf 9445881521099733975230) (lf 1125976880844734476) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84628054252200188107194376) (lf 900827139937992756) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 466993) (lf 8043681222930297585694) (lf 466993) (lf 466993)) (node (lf 1826911) (lf 13288874054) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 9002758786880050085908) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 13288128562) (lf 1543577607)) (node (lf 828759099802173576) (lf 7379409277394614468624) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410416439435) (lf 8855274924974350483510) (lf 120410416439435) (lf 120410416439435)) (node (lf 139654084772014) (lf 135250735710312) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 112711552966797) (lf 981874338628845584) (lf 9002920926362240368678) (lf 112711552966797)) (node (lf 1098981675520925844) (lf 9150422813661565763608) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16174948557) (lf 9372026969911710318676) (lf 16174948557) (lf 16174948557)) (node (lf 2056315) (lf 909801898767892488) (lf 2056315) (lf 2056315))) (node (node (lf 10182981046451145187332) (lf 1134996726899245086) (lf 1108000964973756498) (lf 10182981046451145187332)) (node (lf 1548349) (lf 9298140883638609985564) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 1157532865903755278) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 9530310670) (lf 3260675) (lf 3260675))) (node (node (lf 155035032076316) (lf 981884785264377910) (lf 155035032076316) (lf 155035032076316)) (node (lf 1450145) (lf 6715425583125804515368) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 891803996489564198) (lf 17114587295) (lf 17114587295)) (node (lf 3260715) (lf 9002893894868871446548) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852274697) (lf 3539313) (lf 115462009143366) (lf 40133852274697)) (node (lf 103365905588364) (lf 8043618164838932889616) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724082829) (lf 9371846811632964010042) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846315731) (lf 630578721870413832) (lf 16846315731) (lf 16846315731))) (node (node (lf 87420906365067) (lf 837759151089598488) (lf 107759119401010) (lf 87420906365067)) (node (lf 65425170161687) (lf 7600770212876601507868) (lf 65425170161687) (lf 65425170161687)) (node (lf 8929206032956583854226) (lf 17247862817) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204578791643) (lf 7231790286609372577804) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 117110136348821) (lf 1080956280485314600) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 7600833264370896437278) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 909815645347594260) (lf 16711884953) (lf 16711884953)) (node (lf 3326221) (lf 7748542316153569624078) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 1116994973108994106) (lf 4228112407) (lf 4228112407)) (node (lf 1459212463857246212) (lf 6862999537914772619308) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777873) (lf 108862456250418) (lf 1777873) (lf 1777873)) (node (lf 3391797) (lf 10066739222) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900812294115631236) (lf 3342715) (lf 137453047332946) (lf 900812294115631236)) (node (lf 3288702993) (lf 6198817661073102192664) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 9298140900131284402234) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664461525) (lf 7453160220494521352200) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 82209907356971112272592904) (lf 878294296783290396) (lf 115455969345586) (lf 82209907356971112272592904)) (node (lf 8120639543) (lf 7379472334386467536924) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319253) (lf 141296371859464) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067245757) (lf 137448349712396) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1252030385236402182) (lf 1135001675037114412) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 8523341855) (lf 7600878300367170224158) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 909809593067249686) (lf 138003407855819) (lf 138003407855819)) (node (lf 3277079) (lf 107762072190996) (lf 3277079) (lf 3277079))) (node (node (lf 270367) (lf 981896879892283468) (lf 270367) (lf 270367)) (node (lf 43435608825863) (lf 7379508373079091216430) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443547845) (lf 141300398391364) (lf 16443547845) (lf 16443547845)) (node (lf 3260741) (lf 882787994900512790) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 4630585349) (lf 3359055) (lf 1125982378402840598) (lf 4630585349)) (node (lf 1384489) (lf 7379382255796850196496) (lf 1384489) (lf 1384489)) (node (lf 972888033719779464) (lf 9298086853637220974644) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722466349) (lf 1098989370558283850) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787531) (lf 774708755769425936) (lf 7748515307749944885286) (lf 112709673787531)) (node (lf 1482805) (lf 6862963498122637312024) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 9298276018015710412876) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950812216) (lf 9002758780282980319240) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 878304192522305566) (lf 909835983359918150) (lf 14161207443)) (node (lf 4228341811) (lf 9297996768450533867548) (lf 4228341811) (lf 4228341811)) (node (lf 14161600663) (lf 1125988426924900364) (lf 14161600663) (lf 14161600663)) (node (lf 1056889) (lf 9076464695083194810382) (lf 1056889) (lf 1056889))) (node (node (lf 101715094462601) (lf 954870335466537012) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 8043708244528061857822) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 14094180434) (lf 8523604047) (lf 8523604047)) (node (lf 3473695) (lf 909808493555761172) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 884786) (lf 2617368583)) (node (lf 19998916652) (lf 8855148803294062952464) (lf 19998916652) (lf 19998916652)) (node (lf 8634058123378647646346) (lf 9371864823832450269238) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 141303619682412) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980976582794) (lf 1144003925214478352) (lf 945847188461338662) (lf 7527046286980976582794)) (node (lf 1499191) (lf 9371864807339775852568) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 9298239996915272777818) (lf 16174948497) (lf 16174948497)) (node (lf 69827243499579) (lf 945830695786921992) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99516071190675) (lf 878300894658461736) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107771) (lf 9372080982320913285148) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 88520216346638) (lf 8120901705) (lf 8120901705)) (node (lf 3326211) (lf 7453232281387094294542) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 1135007172595253302) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 9371765736944066543656) (lf 1614019) (lf 1614019)) (node (lf 1056863) (lf 1157536166049300518) (lf 1056863) (lf 1056863)) (node (lf 3440941) (lf 891794097328144404) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 135253218738246) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 8043681215233716191248) (lf 11879702695) (lf 11879702695)) (node (lf 936861435992506508) (lf 7822347331036307374138) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528305913909) (lf 639585917232857096) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124972175) (lf 918823944382414872) (lf 945864778902454322) (lf 113810124972175)) (node (lf 101717107859607) (lf 9150296715071022415900) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 725157614459142152) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372081034555501134010) (lf 82472767504396) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7822230218758660702340) (lf 783720904101576748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980091037) (lf 7379481342685233922078) (lf 16980091037) (lf 16980091037)) (node (lf 8255152219) (lf 81371108483092) (lf 8255152219) (lf 8255152219)) (node (lf 3375377) (lf 9224317870850037137422) (lf 3375377) (lf 3375377))) (node (node (lf 6375858207) (lf 918844288233209928) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 7527109346167288709164) (lf 117111478853765) (lf 117111478853765)) (node (lf 1712289) (lf 17247862834) (lf 1712289) (lf 1712289)) (node (lf 3424567) (lf 115458787917846) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13624254603) (lf 3441021) (lf 16778215528) (lf 13624254603)) (node (lf 7583703057) (lf 6715326495137909162008) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 9372026955618059157562) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298276040563618513108) (lf 9127215112) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 79724190736521) (lf 837759151358033948) (lf 137447141605426) (lf 79724190736521)) (node (lf 3825541145) (lf 9297933718055750565916) (lf 3825541145) (lf 3825541145)) (node (lf 134704470204565) (lf 725160913262510092) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 7453232280287582666764) (lf 2089087) (lf 2089087))) (node (node (lf 10671562903) (lf 837765199141748782) (lf 10671562903) (lf 10671562903)) (node (lf 17114325179) (lf 9297978755151535980574) (lf 17114325179) (lf 17114325179)) (node (lf 137453853434058) (lf 82470620110870) (lf 137453853434058) (lf 137453853434058)) (node (lf 3424537) (lf 9932963860) (lf 3424537) (lf 3424537))) (node (node (lf 1319071) (lf 954876381639639118) (lf 1319071) (lf 1319071)) (node (lf 113263121064130) (lf 7600878312461798129716) (lf 113263121064130) (lf 113263121064130)) (node (lf 860199) (lf 1157536168196784198) (lf 860199) (lf 860199)) (node (lf 3227975) (lf 82470620250134) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p34903 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a0c1868a7d06861e5c76a51a780260c4c184821b1dc52d3e0df8b4f14ee0c348d34b4f876a0ecc1d481bf02ca0c3c1898317168e2d345a08555034e058477384ff1de6197437e8b4e834b06ac0ea816500a6013c02881fd003a006c0248019154246ac1d191b9034a08e453b51c1898604828dfc53b09d946f630e8a908f2f058c77383d909fe2a142c981c70f2e1d1c40d84530dfa2a4430d8a8d237712ec32551b98032012400d801f003a07f4028804f00a606ac0b28aa123560e7c1b18ed5037e469c0ad8ee7236f13fc15a51ab83aa059406291ab034a29dc8d891b5875608e28d9ca910cba2a3a0d2c203034946ae0df816506c6469c8d8834d23562a028d8d19523570c8c77251a782b23b52336cd0b1a120ef21b1c165158106ae0ea816500a6013c02880f303fa031400e801b009200641b1866d035545d61a19174835703bc0df800d017207f40628aa103560e940d291a594ee2e561d18238834b06948c38b95027e15541a18b669b6736c46d983bc9737080c8c385d9077906ae0d5833d23562e5610181a5230e04fc0a085550aae2d9c5ca8b9b05fa163c32f9197838e0ab43ca87d990ca1f62551c6530be92a8606281ff154207aa1b1c1d502ca013c02880f303fa031400e801b06c619b617783a107524684195919b067a467c53b830d060e29f48ba8a7e86c7465c0df81d502ca014c027805101e607f407780c5003a007c00d80490032469c1d291a515422a0c336839f1eea0acc1918a7d06c62a02367c0a5002d0d8e1a1839f06c60ccc1bc86cf14fe2a44178884895432a840d98aa2a34b17c42f281bf034a461c2eb85510aaa05841f791b10186469405c51b1a35a193c82951a7837e05948d091a7150619b47ba8f870ca60ba47c282d314fd19b60ad81590cda15348d6919d018546b61aa82b4a34f17c42f281bf040606948c391a70bae15442aa80c301720fbc8d2c07f08b9465e0df81d502ca013c02880f303fa031400e801b0032465c1d083a923420cac8cd919f14ee0c34183815914fa29fc14a8f74a33f0cf4177830f06260c245a08b4322eb0a541b291750549465e16381bf03aa0594029804f00a203bc062801d003e012400c919f1eea3ddc7b991a30646081c8d680c3234a46848cb8a8315020f641ed834d06a62a2453e8687152219847c151ad818a46bc0d5519f837e07540b28053009e014407780c5003e012400c91ad018602e403f919f073e46c40ad8159056a13fc27b9035208e4124191856b15422a0439a837b019a2d7a8d8c3a5074605948c385cf0aaa07b411c8b46a33f06fc8d08ac1233d46b606291ad235f0e7c1d1824ea35b46848d391ab94ee46a61448238a34f080c8c385d90aa215540b08b4706aa0a241de41aba34246541a781aaa34b0e8c0b291a303aa2a8453b8a8106f20dec10e8236a347080c0d24ac18a96461a551c3a5018a07b41c385cf0b5616d48c38aa3019a2b028d0c1ff03d5467e0ad8a830a9a467625a8aaf87b2108a550c3a5018a07b41be83870b9e16d48c38aaf019a2a828cac32b232a07ac0d5ca8103562e0a8cdcb4506262a028ccc7110c79465e195919503d60694540519583fe080c5404d519a9e35441de519386f20caa8c8c3c1002d2d7e5af81ab14f51ce61df8738a31f1e348c6c84b0f6d462e2fd906aa31341ac2fd9064a297452c11f41ab840615540d55187840606aa8c2c1ff06fa07aa8c1c019002d4606264917f885645f64088828a2f706f4361878f107221d28bcc34b10911d6e42e875aa2ef18542fa4d178e16185431a47098e36167c38448718e361c22424c71d0b2a0e740e387e7101f21f43c947a58e4219143b8c39d10a2214c3f5473989ea135a39ac1bd0f1a1ce4409842c8e6320a4396c85d10e111be444881e858f0b1c0ea804f08dd188e3d885c790da2122237c25b000208f43d982d58e621dcc0b742c783aa013c000805104b61e9416382d502de0d1c00e801b03fa03cc121825b037e03d4077801900021dc43b987750e5a1cc439a88490f66203c3ad80d50bfe181412081b308de071c3c987970e861d1c3f387c1073a092c38e87210c46110c0618d1688df16e42e38593073a10ac3f7846f0e96208a8bac7d70fb21d0c3a287e70f2a0e742e381c68f4b000410a816d0f4a1dde4258776a2e7177400b802b004e11928b8c3b9075e00bc12b48039072200a8a8d151085945be39e82408e671ccc001515b84b609028a7d14f0f15456603e915a8e831d043dd473d8f721cee001873d0e75380e216914b0481376630a82090e521c9c39287230ba645bc32986dd0dbe456431a86990ab20c6c2bd82bf090a37648b086051c0537663028dd8a2df180c8b7475990de1d628b7c5ff1c711ff63fe886f104d204642e8810a2db0f0c017845907e145ae3f988248ed721b43b55169838206ea8b3c29b22be1322416c83910594596425882aa2c7046c00b516189960a748afc82d10721f4a8aec86f0f99456e0178016a2b31c9c39183b5074e1a6429082e482770704010813aa2af0b4414e515590961f428a9c42b22a3000c408914f90ba1cca8a6c07d01d1452e3dc8815907220528a4c44908551fce43687f2a28f01f407f80e8a28b070404c514380fa005a8a0c86f0ff91ed642e87b4a27f081c135513d894e09f43088644a27717742ec83fd0831) (ReplayFast.packedGroup 6 0x2aa40d68141002d05460a7804907720ed411c414f8e461c9c626872918920ee41da814f0c1e2efc0a8823883c71c8c3948c490e4a313c30d83bb075e346c04591cc82a31c8c3948c490e4e31340a7860f177e01bc52a80711552479467b83bb075e05440f186cf17b602248e646cf87720ebc12b41e38e4a1c8c627872918920ee41d78d1b0c3a095c5ed41518e461ca462484ab0e4e31342a181fb07760ebc04280fd0ec61d943a287470efe1fac4208197032a048c0a881cd162105460b287250e46313c38c85d307760e9c2ca834b0b9a0e740f181ef1701053e3918727189a1ca46248725189e27044e185dd0bb238cc30e861b17b630fc0a791e723c61174232807f010a02bc05b8a55162207f413f8595069647843b087430f26071c09191db0a06150c55484cf22e605420a7c7230e5231243928c4f0c3630fc30e8bdb0e4e31344e089c30bb20eec1dc83b5075e0c0c17e91e5155230040d69187029e095c08d86cea3cf33d43918727189a311c29d8725189e196c38c86a310c61d143b18729189238cc30d8c3f0c3a2f6c1dc83af19ee095c8f0c085015e29540fe91e0a3cb0c041818bbf00e22aa267bc27d04fe2efc0378a5482a31c8c3948c490e4a313c4e089c30bba17641dd83b5035a33dc0a881410c3a186c00b8bdb187e029423251e38e461ca46248725189e0f6461f861b1c65476e3918727189a1ca46248725189e1c642ee85d907760ebc0918509039a196458886a323b60704431861d0c361d145ed8c3f0ec611940578a5504fe478625580fca3bf09fc2558646a3bb0d1437a51db8696165435186f523b321848ebc87d10f547562ee83bb077202bc08c47f990721fe28e9c74b0f09474662185a11701473e1dd83af039d47360e78b108dc7185437151cb864a45828e4c4cb1057000c415884b0e6d471e2ee85d9005e009c21151c58652470e0ea8b8aa37b15bc61a51bb8ad213228dcc325053546d639185b30bc146c61be81f0a3570db4178839c969312d45a440f381e6071a1b1c5d30e460d8a8d4c3a70ba607c28d3c5cd0e0a221c41d4b4784022d1a8d2c283042e08da8cfc3511b29466e100835106f20ef20d3c381034d44fe1d883a1227d457632785f496bf0a041294b4d869a0caa5a4c3d908352d1e2d385e0968715342824773877e12bc2d387730bc210bc2a683f096831ca48dd4a938ba617541de464b8e52192a548c65322ed2a3e6a68d4b07792a363f3839c951300041fd4773895e1dcc2f04a87885e118253fc28304710fbe1df83ee94ef081c11747898c9a1a620f6c1ff03d91dce207849486c7125430b863685af0b3c7cc42d5864a0a720d5c74b108d069e10b82e4834b45743b940f58e8a218a079c5cd0f2621f441e405390fa1ef2028c1fd01e60144027805303aa069407a80c502ca0e848d081a714ee0c54547801d061a29f41838a7f0e3e06ac8cd81eb87520caa0d5c3650355069e1d982ef02ca00740248001061e0c4c184831715922d1c5a18b41169a15540d3814d1692197c29d81eb067206dc16a878883d71c7c15687d70e861f9c430839d05ae1a7a07ac04900a2013c0ea836303d6469407a4a8590fa20c2421c74910861732462c56f0e6903d60ea804f009206941b181eb14d60804543835701ea07323dfc34916bd03d60ea804f0092006c00f801d01ea03cc02881a506c607ac5358a8706ae080453b88c3118a031400c814302ae2a248d48a790f7e0ef41488a8d15222a4c542919f039d2a4e2c5861f1525467e0518016a32b173c24a4a918092013c029816500a229dc5358357235229e419d91948f7f1c94393872915222a3c546858d0692196c29d861d09da092c41988650f7d365610081cc950f0754027804900a20d8c0f58a77236a2a1a5afc5910c422a4e12584530f862076422881c950f07f4079804f03aa0694024805100a60d8c0f58a7d152629ac1008a8314ee05941de828316be033454385ad040236528bac23b036d221e44488869b2b12bc2a385e0953710bc2bd4a93803a000438c87230e4a1c9c5498a91151e0d1432e82fd055a1f5c3a187e7073a0dac1b881b702da1e2454ac86f0ee507ae0248051009e0d8c0b280c503fe07ac0f68383070e16d46ca8a95019a2a6a6cac3a300922d3e1178b45840e0872152d0770ad641b20d5c33905e20a541ce81ab05492a8643e87d683571f5c43e87e6834b07540b2804f00a203cc0fe80c5003a006c0d286b703560bbc1d083a923422a8453b830d060e29f453f91750662466a550c3a907420c4c8cf8331168906ae0d281d502ca014c0278051018a007400d804915420d8c53b81ab169e3b525cac5530d652d3e0248b95003601245a791b1069a2a041938ee4969f06fc00d801902b2058c08e84d91dca3bb4193856d0f2f13243c5c1bd069f20a4163c85d0f1506ae024804f02ca07540d28363058e07540b28aa106c60e7c35b833303550b1e024804f154206fc1a782c7069a06aa1a7c04f00a62a0c0288a770d6e03bc00e801f009200641a791b51a9635341de8289052229e45468f810df646f21a7c15902c6003405c80bb05120f646ca8d93206a0ef4193834f15010b1e35b833103570ca454041a5858e06fc0ea816500a6013c02880f503fa031400e801f0036012400c81ab034a0e841d483b1076a46845a791a714ee)) (q (ReplayFast.packedGroup 6 0x2ff400b83bb0236073459d834b0b2a0794562821d0cb2047c38c85d310f61bc40d886b70afa33025fec7290e460eec1dc83a700fa349413591a917fa2eb40648a67013e027452a8b1123de372a10ec7250e461ca46668727199617641dd83b5075e046c08f82b70a0a07346168cb7043a19746b14ce583ca33943918729158a1ca439185d307760ed41d381ef05ca2eb40b4814e9a9307941dc83b5004e08bc696d1c71799349639287230e5233342e983af074e01f403f8d2d1bb20cc42bf8d4918fe1af46604ce59aea35bc8f78d250e461ca450983b9076a12441ff86350c2e35cc2088d7d046e33941108bd29ae735e46c085dd1ae611742248a54a3df1ca439183b9074e031412d826b17f935d66b786051ae91ef63de887d0ec147b639487230bba0d8c31d4c8f83f6065c07e88638efe21943b141e183f6218c43487450e921d8c3f4878301f20e740f08192906b1d2441a41e583ca05ec64747e18e961f82647cb9b0e521c8c5088a1307760ebc1d3801700fa322c8d48b3b191e2eb271fc26b0c6d33661988c7e911321e43eec8890fb9323e0d7832b18fd2e6e2ec83bb076a00b401381ac83cb0ee41da83af074e07945cd4c8b814631220f2c027010a1ca43918a111426079400b83bb076a17640d481230e4a1c8c3948ccd0e4e332c38c85d3074e04740a0813f027a07bc65b8c2d0d122cec5d6858d0cb60d1466c8c970f3206c43a48cc1110615f435b86f083cb0eec1da85d90352048c39287230e5233343938ccb0ba60e9c03e81f3175a079459d814d1916028c0508cb714aa2fc432d86211c7d07960fb80850e4a1c8c3948ccd0e4e332c38c83af0b2a0d2c64b87930e861f9c8f68bf103ca2f4c1808275073a0dbc1b4814f232631fa0f2c7230e4e1ca4665807100d6323c533827703c947b639287230e5233342ca81f7010a325c3c987430ec20d2c024872719961c6404e80a514ce295425280fd01ee09ec5e98071191e14fc0ee80f283cb1ca43918725199a165425487190a7e07e441e85cd0fce1d841a585d9076a03f407c804900ae0794562839d230e0bdc0c0814ea3d717743c98c97010a11928f4c3030d3e065c8f3c86923cb21143c151e38102005a62ec61118b94786394872304ce18da8eec181230d37b61b7839c992f0d2c0e34be98cba4772418cbe9106237b42038df297971ca43918bcb0c1a325a5e5c7290e462f2c64751db8b9a03e43a388408f371e6c41d47478e8e1d923cdc8890f3547562ec85d3023a046c29651d18e4a1c8c65d85dd0bb237dc1e484191925473601883f0a32f065c5df81c69c83131c8af829899e336046ef83b5074e0ba472082d3029d33b61da83a705ca14a41734c4998922952650c207046131265548b111b552fa6418840917d12c4639487250e462c446248ccc987b377c72083b5074e30f264cc7250e46326430d861f193b2aa45fa4c998e521c943918ccd15522c4264bc61317a52cb65ea860d16592f2e3078bca99171c9c392814d02961a2262ec05919e9313e39287230e4e333c3948ccd0bba17642118c930c1a015c67a4c4d82ae19fa624c61f17e92c46394872316212fa62028e06979b1ca4393872319962b145e98c8f0c262cb602d8cf49623186c3108bf082871c9c392814502861a2255fc3b5075e46dc1594a638e961da252acaa90e461c9c650872519461ca464e83bb07720ed41d78be90c3a38cc306860f19162f3411c804900de01a45318a55165a073c3948723193a298c255872519462fa430e8cd7069209e438c8085017a2afc07e807f0ec22c443a1887b0ddd311e39387250bb21a0434486510a05310e2ee83bb0772030c060807d022d30fe0fc9196987b372c17382d1029d30561da8bdb875e0ad255fc7270e4632843928ca3076a0ebc32c865d0cb6305464b82bd0246055c0a98b2d157e07e42ca834b038e150c1818197177f1e4c43e877c97031d1c4284b118d6e1c8c3928ca30ba60ebc1d383310afe317435e8c98961b196415e4aa987720ebc1274a55837e090c30e80890186346a4e1c239043520c66788ced080633d2403c6a30816219c42988068d131a242f28682843b04b40948b0c83c700ac11c414f8e461ca46248727189a053c61e81518c1a36920a7c7230e4e31343948c490e4a313c4e185dd0bb2053c0248151187e186c0f18c470cb638fc21187270e4a0ed41d785f70d120fc401882b283c717740a780490bb2108441883df078e1c8c3948c490e4a313c0a88c3f0c36335c2518591029e01243938c4d13821c641dc83b51c66183c5df8237043a078c0428aa908a62c4440c8743107a21342e68b8114aa09fc3214b818e4617741dd83b9022e038406e91d083c71c8c0a88c3f029e01242ee83bb077204640f18a5495531c8c3948c490e4a313c0a88c3f0c36053c02485dd07760ee403e91a9022e350c5c08a5501960ff46214831829e01242ec85dd084505460a780490bba176455787230e5231243938c4d02a22efc3078301029e01243928c4f1382270c38c85dd0bb20eec1da8c470cb614ec2c686a310c21d0c41891cd0c3a2f6c8ea8a5500aa2aa40d691870246046c27683c708ba119403f80b5002d47363918727189a1ca46248151177e183c7194cf7803e0f4a600c07f002d2c460a780490e461c9c62689c1138617641dd83b50a86) (ReplayFast.packedGroup 6 0x1a2c04e84ab04fe048c39287230e4e333c38c8147028230c456382fd0686150c0f0869e88631c8c3928c49016e2cfc052802d0e4a1c8c50b8a190776174c1d38017023a046c2bd81ef198e06c45d84143989210c4042814300fe028c04f86ef1b4a1c943918727199e312404e85dd07720ed4307860d17aa324c11c841108b91bbe32c809d0e4e1c8c38c83b9076a1d1459e8b01145e09e41a4861d03fa12ac377887b0e861d8442680fd23be0124307823915e11d1662481230cb2027439387230e3217740fc85950696071c4bc87950c3a1d1422e8bf310660f1c27f91bf17d9050e3c483c10cb210c40168123010a1c9439187190ba60eec1d380170286047408d80b903de2c445fa8b01069607e42ca81c70f321d2444186f10d6e15f45084b118862021404e87250e462c4430e8b3f1a9219343928723074e174c1dd81ef013a18745d887270d320afc6c78b251b412c461d385d3077607bc39387250e4633c46ef8e290c9a1a6415f8b11167e2ec4592c1b1035e4582588c3490246196438c8cd712f21c9c3918b3d013a0ee41da8e330c1e18345788b2500de08e24bcc595192e2c4437a4789813a1c943918207142e25e4676861d0f111f5e3eb8a54972717742324b5d8bee34b2590c1fb0606150c0c991e70d452c464418abf908a1e62533c64d0be91f9e8eb87e6903f0f9423244338bba10cc2fa443188620ebc1d3832a8f4717dc2fa474d8f46299c58844338bee1192218c431167210ca218c4310e4e1c9439185d30c9e1b7c2f186190cfe11c6266857a88670ebc1dc824d013a1c943918c8517ce18746d5443188621c94391864f0dc110c61d783bb039e1c8c5908b3918f210c48d4843288632ce41d783bb039e2c8421884708ac70f642324471818a1c8c3928c850696165463c865907e6027438c85d307760e9c0d88b9303de147c55f8e310de215ac2b188791c461d34243881f18d212742384abf87821c9c39285dd0ade15b47098487087611042f185eb0d0219fc55f846496730ca45ae4b218e4a1c8c59f8b3916421af45aec3231bd110c61dc83af04a610c23d1cae3167206d4590474b8e961e8a588cc79086706c45c9443188620ebc1dd81cf086528463918b5d03622fba219c081078217741dd83b908c229545088b110232036c70d8d1b07fe112c2088df688630ebc1dd81cf0bba0ee408a86cf0106284421884331425284652a8b1114211bbe3928723167e1c642e986f50dde161c35b857f16712cee30783010ee31dc43234ac5813a1c9c3918c830c1e2f1a533c1b3035e2eaa3c4c7891879293e194823e94271ca4391863494231c8c1dc83af1a36094c5088a2f0122293a508c08b011a2c024e1c41100e91f5e5888d1a8f27048c15e477f8052005a154c0cb1a8508761a585950de2476434f41e5899a140a04ec09d07720ed41d783a70cda36ac3918729013a0ebc1dc825704922fc20c2c65d05fa0ab20a7c2fd03f2150c0938192813b1c943918729199a1c9c665808503ca2b140fd854306060274616814f177e0eec1d781cd029e1c943918729199a1c9c665809d185a19744e18a111426322c00b811b0286360a0a7c7250e461ca4666872719960274616865d030a2eb40f28ac50606150c0428719076a0e9c0b28169029e0ba4345869f10c21d0c3c982a9043a2cea154c1fb0b2a049c64b421d8e461c9c3948ccb03ca2b1418185430e321c94666809d185a19740b28185175a05a40a783b5074e0ba4345869f10c21d0c43d87d7068a270c5088a1307760ebc0e681230552322c00b8145196e163437886b7064e336204ec21d17b61c8c3948bd3076a0ebc60a82b3013a35ca10ecbdb0efe1c8c3948bd3043a28442ee85d9076a0ebc21180490436305432c8a6705652f360fd919694cf1c8c393872919960794562854303f61c641da83a7024602748f487e98d160ba23bfc9c303ca01e45e6409d8246270c3918729030a2eb43938ccb03ca2b14181854303f628443928ccd14261c641d783a702ca046c0c980170efe1d1419587e918fe0cfc1b4839d04f609d4533809d17e12f6e1da8bdb1ac6048c3918729030a2eb43938ccb03ca2b142a181fb0e320ee41da83a70cb235bc6b68169029e0ba434591e91aeb012411c4d738e4e1c942fb8abf1a5a19fc3268d489adf312409189c30e461c9c3948ccb03ca2b14181854303f628443928ccd1426059408d8193002e1df405187431676056c2ca84ff23d5358e1da83af05651e2639387230f1135262ec85d30a5d34b6393872509e6194433f4d25873a06543f48cc190ca1dfa4e1c3b9076a009c11c802703ca34b20c2ccc103ca1ca43918a1114260ee41da83a7030a270c1748183002e009c8e382391799270e0c2821d0ba60eec1d382e303dd0616660821d0e461ca45088a13030a005c01389c2977f2cec2ca8127192e2efc0c94ce58fd20e724e1c3b9076a270a0c2c5d307760e9c0c281ee99830eec03e91a897fb0eec1d781cc843b1ca43918a11142635246728bfd002e08740c28bac843b1c943918729199a0ebc6728d49142628445fe80170776046c0e68b3b06960794562821d0cb205943938ccb0606150c0fd871907720ed41d38cc10e861df43f38861032a1a8c34f80490d1608dc1738bd3029e088c6f64cc18e4a1c8c3948ccd075e33946a48a131422))) (q (q (ReplayFast.packedGroup 6 0x333c04e83bb0bba17641d780b1057a32ec29d81470c1a183c6498bd5084201bc038804909ca29a456381fd095603ec181876510a61e040cb8123016d051e15480b10e4a1c8c50b8a1907be3574018814687bf1c8c39282bd19761c9c66780a51c6a197c61883b5075e1e4a15ec2bd1b490c060188016857b0aa40588069018a029439287230e4e333c50b8a19013a17742ec860d0c1e324c5ea842107b20f7c037804909ca01c4651801714d22b1c25181fd0606150c07d876510a61e040cb8123099e1412154c0b100d2031439287230e4e333c04e83bb0bba17641d7807d039e2cfc0fc8da50c1a183c6498bd5084201bc02484e500e229a456384ab0606150c07d876510a61e043778196827f11841f540b18162104439287230e4e333c04e83b9076a08e421840a3882208e2034c0b100d2029439287230e4e333c04e85d907720ed41d780a3057a3694618860f17aa08e420880711a9a1424563812d1975028e05887250e461c9c667809d1b4a183c5ea83b9076a08e403484110e461c940378a690246139418080490e4e333c0388ac70a860c0c0518c8e8163027439287230e4e04fc66740a3810a1c9439185dd239e119459f808b194501a62ee80690bb2108405187230e4a17741dc83bb00d2045c5348727199e0274649860d1a8233d40788d1881471c9439183bb0ba60e9c3a280a30bba0ee41dd8069022e1c9439185d9016200b415481cd083620c464942a98e4a1c8c0518b3f0bba1ca42e98495036206bc6638c850afe1b6c31a41cd88b201fc05d40b18e4a1c8c0518b3f010a17741dc83bb00d2045c5348727199e02742ec83b5035a2b1c05883c7039a108464941cd8a8612ac13f81fd0c1a015c07e840b0ed21fc440540b18e461c941dd83b50bb206b456380a50bba106c2848c931976015c0948ce2814702943928723142e28642ec81cd05522ec40518017005e00b405842a9877646a2058c0b3016214242e28bf4839b07345fe809d0e4a1c8c3938ccf1926183408d874281471c8c39285dd07720eec034811714d202742e9807f0142028c24a8bf5194632c430f82a8839b177403485d9084101a639287230e4e333c04e83bb075e0124223860d0c1e324c5ea84e500e201bc5638a690606150c2558069191e048c0e68123014a1c9439183b5075e1b3a3b3c2bd186101a6042809d0e461c943938ccf088e1834649860f17aa01bc5348071158e01a42ee85d9083202943778d4d0ece30548e781628ecf0214392872307760ebc1ec8ca301161d260e78b3e8ddf0294392872307760ed41d7812303a21b3e15e8b3f024e30c22e2c7230e4a328c04e861f23a10c0602480a50e4a1c8c3938ccf013a0eec2ee85d9077217242e284ab094629a4651811500de01b405780ad010a2f545638bf5167e0c041a38bcd02521bba223c44709ca027439287230e320eec2ee85d90ba60ee420c86cf0c8a12ac24e84a314d232c4651811508b21252367c44709ca012439287230e4e333c428885710a61fc43d786cf158e01c45ea830104511b3e3c0886719aa1c943918727199e1c642ec85d30606150c35081950d16059429944e5813a1c94391827d04fe2f540378a68888f012405287250e461c9c667809d0e32324c253853f0e86111c56381991c6a3574272840b1012211442a8645227a09fc5ea806b14d1139605287250e4617641e384e70d9d111e39287230e4e333c38c8303192614fc024874302ca07ec0ca809d094e1e143f888470776174c1d384470b9a13943a2c1f1176113960ee8d40888f027439287231926129c0248727199e14fc0b281fb060606543c287f11016102c1e387190f06211443486a3031a029450b8a19077617742ec83b909ca32ec2848029023601d400b8115013e01fc65184471c2d1d0e39287230ba60e9c1dd81f3176235040ea8d7c8ddf048c367c50919751a0e42a8433908a1d9a0f0c27f095603e20a8c6150afd029605283bb075e0734391872502a230c40528d6282a31c943918b3f02a2029432c8727199e027438c83bb0bb20ed414f82fd188e0f1c0f08ac7035a0124341843319251a0e253860d0a7e201a219c151014a311c1dd83b50bb206b401587250e4e1a243918b3f07b201b46518a6901162aa406187d683c31c9c39280a50e46333c04e81270c0e35720a8c7250e4632742fb80a507760ebc0f081cd02a1078639287230e4e333c2ee85d907720ed411c8423179636920a8c1510286090c2fb85dd03c2117403f80b90e4a1c8c3938ccf013a04fc39287230e4e333c04e806f08632f543078da483c3090c39287230e4e333c04e8ca31886030c30f8e330c1a183c649806f17a905462fb80a50e4a1c8c1dd83af0d9e2e4c0e88bf519461f5c0488b3e82871c943918727199e02741dc83b5238e2e6c0138c93158e08e459640b78252073459f40a58e4a1c8c50b8a190bba31240528143016e178c2f285f708661174016807f028f475400b40b78e4a1c8c05280b702861c9c667809d0bba176420c813f82a2324a05bc0a502861c9439385d90ba62d7427f867f0c9a14aa052c6cf1892048c32c87250e461c9c6678a17143202741dd85d3074e021401680a5015e02dc5348b3f04fe12ac2188459002e047408d81ef17623524326814719761a0c29d813f158e0c0c6278049191d051e08d811d1a92) (ReplayFast.packedGroup 6 0xffc23384290056110c1f542eb85da0e841754cd78646455a66ac0bb0502333e1ad824e999b180c65d4ccb89e60fba663cbed07ad32fe012873e997717ec8154cb78bee13cc1f84cb187fe123c1f583ff09de11f42f04ca38f721fe440a83d310cb21942144c939926135a33ec67d0bf115ce2b985e0993b18042fd90aa992f17dc1f64c93800e0fc2554c2af0d09091e554824699171fcc1e943d1898e20a441288110fe610a443283d0990b09247724c8397da0f4a63cc037003a1cda634c0351e61313e30a87a29893123c2974c4786be1b92621c4e3098d30fe2b58b10987b45f4216475d8eba1ee2411c8230f7130c61f884d909911d5e3ab87fa985b10341ff4c15952a05da5fec7a107392fd623381d301d92086410883c97e715642654bf183322fbe014807897db1fcc00142478c06091a5f4c0210e752f9e07f80768ccb1a743324bdb806a1cfa5eac18f003a00dc0b98bd38eee1cda5e8c0350e750a6639d87d305312f3639f881708512f2e00e873e978f0c1c1744bbf8c9e185437386e50e221bdc1de4bb18aae057a5d6c35f09c92eae3878634972b21848eb86f09727199441f87ca9693007439d4b3f889233da59ece6f003e3f6259dc4b1165b0a4432548598892138442c4b25857e2d12590c56b07fe119c588c42d22fa2132580c44915e315ac563d17f10992aa62fd887d207929a601b873a8eab1d543dc4a2f84ce086250cc7f50e660f4c01e84011e6e285e24883fe94230d7437e497989c60a8c720487d8ad62134191882922c21ed4437c2bf10db090412c8b4490cb100423383fe888b138422247a3877e193c3d1485d84ba1f143954859804a0f5a313c249089a189a411c82d098d091e2fd82472129111601284c7058b45ac1eb42478bf618048638dc71b860c8c2b5884d22c220a416682c5058e1ed440881bd037608fc120842d08560d1c12385a1019e1114403882308e9214e2b58323085a0a743ea8816909b15ac265484b89fe17dc426484984fa2cea079c1f901e504fe1df813e843b1c7410e484783f225e2422c343187d069e18381a6908307e4424483983f245e233bc53d0ced068e01481a28fe31c7c5904185868a0612205c58b0815058e38e81628fc71c7c5f446a38e3e1a8a350c71f0d41071e0fc81c68e0b1c6c38247078e361c1a381c71b0e0503de0fe80f68d3f1c7c34f40fd83fa03f207cc1fd01f1191e3908646832f07ec0cb419183f606420c9c1fb032506560fd81948de31c7437846f58e3a1bd2379c71d0de5190e39086428f931fc43e447a1908a1e8239fc7e30e7d1f563f187d48f231f8c3c847578fc61d5a3c7c8390f1d1de641c87788edf20e43b7475590721d52410c8531041206e429881a8f8b214c3e247c190a61f02419c86510651f7e43287de903321f440c478d90961e323b6c84b0ed91d4e42e87528e9f21bc3a7483f90da21622e6c8470b9920f642085cc907720fc2e647ed907a17323f5c83b0b990e763f6839c8e571fac1ce40038e56000a39fc73f00051cbe397800290f70efc8ac40fb83fa03ea0f3c1f703cd1b3e10086ce90e71c9c5ca46db8e4a1b6a0e6c02f0399029610180a481630f0c0584147868a051a0f0c1fd03c1214639091de909b0efc8e6481f8a9a2d22405c1ff2361202618691ac8233081408c4113840a044a088c2050221045e102811687db0efc1f64115840a04520e5c2010395073e10081ce887b0f0c21e41f383fe07ca0f7c1ff03dd0fae1df83ea87e30efc1f847ef8e4244f21f4c3bf07d10ffe1e083fe89af0f1426b4439878610e2220c3c3088106b610181ac8353080c0d44219840e086221dc3c3087510fe1e1843e8dfb1c9437e46b58e4e1ad210dc20704351ace39386b28d631c9c35846af8e4e1aba356c7270d5907c60ff81f08e2f1c8c38b46fb8e4a1bea37cc7250df1107e102841e888f080c22347ad90ca1eb23e8c29d0fa208fa0d5c39d0b9a06ac3f747e58fca0e72403c39d0fe21fba3f3c29d04821f468c687d08faf01f407f80bc8f7703fc07247af857e0a723cdc69905c614b23ccc2a309c6305a39bc73700051e56266867e8ebb20e43ae47938e4a1c8c2bb86dc8f13212c43947858e4e1c8c04e8cc50c1e2f423c1c7290e4a027465f86bb18e51da62ee881e8ecf385c3b2c56f08591cc6362873109951d263dd86c50fc621da3a2c6bf0d7a01a23a1cbdf15ea022c52246ef819603345b0467783f204a417f81968cd319a433b85f483a3176c1ab81d08dc316bc29541a38346057a20fc4bf0526045a20ec41d0bae107a36dc35f0df51b3e01380290395191625a85e08b8b1c8432244e5840207420b1c34b0de505760b1800702b9111e0c08309014910c62a385ad095e1782205c3c90942114a1efc5cd0f36079a1ddc3450e3a09bc31091ab0fce051a15ec1fd0116164c0e342a9875a0eac25c80ad0231051e38e858d0cc21bd20a1c003229e06da05bc651078a047427b84d6816301fc21d40a58a9606a2034c0b1014a050c034807d0e4a1c8c50b8a190ba60ebc1d38017023604741958c851672352432986df0dc218642bd40a58e4a1c8c5fe80a5167d02c62ee80b108ca02da052c0b1014a1c9439185d9076a0ebc2848cbb1a9a04cc3b340b78e4a1c8c1dd83b9075e328c1298bf50fae02443a440b180d2031439287230e4e)) (q (ReplayFast.packedGroup 6 0x207e6cc8da48e8b1d146cc8e168e8b385c39487230e8a18dc30a8e2316722d1415f863b01660ebc1d38ac50bf6388428e8e131bb60cb41fe8c5723951d160598b391c2e2b1412c87270e46174c1d783a70bf6388428e8e131bb6207c7118579065a0c943a28241042e1ee434c882d0bd6132c50983fd18ad207e059865323e51da663b81af166d02ce40f80b30e461c942f185e50ed21b7c71188311c421ca43938699057e18dc12c8ddb064a1f9a3b4c81f0bc61ca4391863501662aac059881f23d21c8c2f187290c6a17742e980c5092a1da452248318166207c4184b399986385a555cd3b092247845e74a459c4220c62fd8e16903f178c39187290c6a119c2f2863704b235f41dc83b5075e0e9c40f8db28e73047439c481f8bc61ca4391863704b218d4233856f0652380a3ebc0270fad1e6e2b584c88f27357427a8e268ed31c8c39285e30bca1b7c18d86dd0ab202cc39386990a3a0afc70991611bb51c6620083d487c3452c21540b38bc6474438c85e50166178c39487230c6e477c1f08e0d1c0d1c662fe8da487c31c9c39185d90ba61e6a1b1c56d2395078e04080ec8167078c23380b30bc61e4c2f287290e4e1c8c2ee83e10e321a6415f8b390ed203141b18259103d1d763ae80d4903f207c3f38d70903f09043d98759007a47523b4c71907c21c9c39185e50d320afc0f1848d23da09643f38d328e330f8405985d30bb214ca1f0c5e323a1078e2f18a128167178c0598a12816b01fc22c843c8167047c2f187930bd2179c39485dd0ba60ebc1d3851f065a02cc00b808100fe10dc59c836303e22d7c0e78d0b15ea2f840d88b508167147c1d783a70bc61e4c290832d023e17a42f387290e4a1c642ec83b5000a078c1f084cd087e1da48b9881f016a02cc0428b9b005a14241598b390cb220c46298c5518062f745898aab0c3a0d24093884687c3078c2f187930bca135c21787270e4a0ed41d7913b07c220c401482b30d1217e21f0cb39075e0e9c19687290e4a314c62a8c510c36383471941e3875e0e9c2f18793065a1ca42ee83b9005e0f840f19171005604646858b3917ba2f8c5228c5d1765379602b8c8e9b73093c05c4d998bfa366265ec24f01792b1639487230bba174c5628cbd0c2a18d424a91e10bfa17fc6dc4cbd958a38f42fe8e10958b38f46f28cbd0a3a2b1265ece3d1bca38c42e985791c46182c39487270c1215ac65e4de5a3ea47cc3298e3f0bf63884717887d1bc947d632b91f38782185471f91f1840e17d271fc7290e46185431a87290e460ee41d384910c2a38fa8f5c3b9076a0ebc1d38db29b57194c2974d0b9b5609246854e3d8d6e182404e8e3d0d72182c8f551ef8bba0fbc1f4802f08c147ae39487270ba615fc65e4e3d8c121ca439387250c1633220f1c3b9076a078a562cac51c7935f639287230dba1b7c2ac831b1c052f5667a8d7d17aa3572723c23100ed37fe40a842a9b7f1fcc3d84cc38bfe36fa5e7cdff0c0a36fa5e2c5d3099a15e2562c5fb1c8d1e163c1860719851d165e28ac50e8a1e125e2c7290e4e1c945e787450d7231f4640860f17892f3e39287831986183c5e786bb1781330e393872519861aec63a51e9875e0e9c1984c578e8a1c943918c570d723152706c5fb0bfa38328efc7290e460ee41d3826b091a18d23c9c6570f2547661038aa2a3ab075406a51d18e521c8c24286348e931d2412051cf830607ba8e6c49d238f475c3f651bf90a21a0c0f051b1878e030a8d6c30b0d6546ae002811502260a3c03c51a98396073c1ab815ea32f0d440e7518d83de07c408d91e2a2fb0e1c0f84d3780e20c4c0d64d359a6a34dc2f0517986120b9a8acc0ed01ce453e1428118964b09645924d7b9afa35ec1de513d867e1bc4863d1d7151913c63da84f09df711241eb842b09b2156426b4e29857e086a70dc73d047d37de12c82bf0fcd37b61be832a969300dc5a44de980460f9a6efc03d07cd376632583ab0df9372e39b878d0371371e0f780ec9b870d5414083bc9b43193c33d86e49b1f12dc3254d8389be3e5a6c0c44d08923bea6bcc54b0a5535ce25883fe979700e45e54d6f8646458259fc409167d35b6408842a9ac718e414980e8993b180c64e4859804a2fb442c4d438ab2132204bc249012d333622183f08f5f1ebc5a24cb186461f9a634c01f1cf928661eb84d909ad13c600f80370e65091e12384f090cb00ec63444f18c0217ec82c43e78e66320c408886487bb0a74176d1550e6d030e061801f003a3dda061ce81004a399a05fc0c3000a02fa123c5fb199a091c32b8207078a18542fa8da51b460bb482585f908920f9c1ee84f709e23dfc6a1802508fa147c1ff8fe10802104c64180371d110f9e22485fb023e04747f0903d1efe0b4c19180250fa20a743f38a1904921f4c8aa825910223bbc39d8c79085200f47448467228e3cda1eec4491b46369432b84d71a9a156423e842b07fe203420084130fe62cfc74442ed8bf6368c6d28d4905da0f8c1f383dd19610bb62fd8da31b4a353408f811d1fc240f47bf82d306460a743e99155102a31e41768e889a9b195c26b850b0ae5352623e8c2c9a87145c2f04d418dce1b74696c3530df9346e013807899ef0c8c14e4cf186b21bf2676c30b0d61333e66780ba99c70b4c14e4247848e33662fd906e989331241ff42ed8822) (q (ReplayFast.packedGroup 6 0x80c55985db07660bd41818c3518ea1a5435952038bbe0edc3254bfd81f61ca63a3872a8d7f05a417a8bfd03cd1aee0ff82010d7e1aec394520183fe080435c87238e462e428ffc3ad076e093a8fec70b193147ee22c802f016a10fc70985eb07d947e6012813307ad36e61db83ad040208146dc51f787fe100471051f5a3ea3e0c270904ea3eb137c2718f76a3e7075479c4ad383f207f40fb8a2100da2b4a8f7c5a50a59024e0fc81fd0125346e08a8d1b022d47b618886750d6947ae145811889f313e419a51e985c6330a5afc35d16bd1d763ae82408f1709542b6878aa3c310fc2568440a3bf00ac1f551d5849211341f051d1902e10b28e3c25112d5469e2db8716a34b116421d519b881e0fba5dfc4ad0cae2efc26b517389c213228b8c6170881373601391429a7f34fc70285ff1b6d34fe2fe86051b8934d63028dcc9a5708140ff80e697ef18146e04bb9891a03aa5b3c20503fe2af624380e6950734ac2ff8d3e94bf00b405d4a5d8c9618e251bc40503c928a66e086051c01287e2ed85d50bbe34d42708d3c83cb08140ff8201040645cc8b8802d150628a450f8a37157a04a452e81e514bd2af68b8802d15792bb66608ce494bf06c452f4a83a2e200b45418abd875a0ecc1db83a5151d0cc61d683a506612a961a586f0950745c48b98aed005a080c0ff8a83040229cc5528abc960b08846d14aa58406080453983b3075a079455d813305662a92576d171004e00b40038005076608140ff8201076e080c673818f00aa35ac0c58b6715a62bb4117821701ca46945824b67840607fc673818f1ad6062c02a83b3040a0edc093919b17722d9c117821701ca2fdc8d2c0c91a51466e1d983ad05650a5e093829683cb176c0f24abd83622af28c2c52105cd45ce0179171874a0edc1d983ad0cd933be204840319dd35f62598d7ca2d70c34182821a88e3169423842558ada132a128c251075609525e6c04108d62f328a5c07900e6151c25e8334a27709fc25585c48a6b0c0c2a1819510c603ea298c5350b9e14c286bc3c507820f0c2d684950bae14aa71fc5df0bb6106271ec3c5078238e62a3852a9c6b0c1c8d24e3386061a7a718c3cd098d38be8c2837d0a3607c2713c56d0991388e34c85110d6938862638e17a2d60f52709c081090e10f231dc6390c7618545554d73968235cc3254e1187fe151c2114e0d8c322a8a703c6171be7123421e4ddb897a045a6e1c309043536961c585b703e1366625a84649afb0a1407081149af716a436c87169ae31b8c373864f0df935761c287169a9b18d469dc63d1a670a1c3254d1987fe315e2d28c569a170c241724cf58b6245f2676d1c70de11b0637586c0998b1e4440b4cc384ce2d1264fd0e1080a435a64dc06b0359326634c8c5d8a921ad262cc31303152c462b48b1098af151c3224c55881e0cd20c4c38303124682628c5b50b6e18f2601c3fd09292f760e08d4e97ab0f5c8b584c8979f00c40ad4bc58b6207b25dfc545177716b419a4b3b8c6e18f459d8218976715dc21f4b9d889210a25cdc07d01fe009c3eb80bb16bb0d6c6ca4b5b8c6a038431b4b478d2a33b259cc5490d652ca62a284cd0a5d2bf618a86b495ef0d941788a8c95cf0bf432e869e955716bc5554ac581d62b0e2d88189070607ba555c3850d2e1c5a54bc557062e06b2523ca97011602445234a9795ee02345144a55852604623aac5570351025e12480970eaa08f2522c5570d6925e654b8bbb02522b9a335c66b06b217d4433c6150df5207e06080bb0516045a3d7c03d182901a60348dc28f2701a45df477380d235322b9c0690ae519160348644886301a421845eb80d21dca2f0c069168d0ef6034919a866b01a42f0433380d20ef215dc333073e0cd215cc2bb07520ae20bdc17b014902ce01381a10bb101a605985eb00d2474440f47858ab2119c22047298ed22ea2391c1b1163d02ce03483c301661ca439186170c6e17d410391de8f07092411e476792b6255c30e89388e8b168c1bb91a68e4f0ddc38347258b460ddc0d5468d857e25e22eec467187d174e5948b9d035e31621d7cbdf15f206bc5aa43a795962d6c0d98b5080d3207c05985d300d20e9c8fa857a874f1c9439183af074e0cac371406980d247aa2ecc0ff00e915e630d8afc898b09643d743b98606150c350809d8b8a2e0443340698e8a15bc35b85d30afe027403486b7075e0e9c1988784813b01a43938723013a181c66243b58e5a1ed411f86210d8501a63a286b7016638cc03484670af217743b384431932113468c802f07e213645e283b51c4e0ca426288290f6a1cb434643b5903e0ffc2088cf50e4e17641dc83b5075e0e9c261851d0a3e13d43c98e391af6461c5ea818f0d1e2b0a3b3c5790e8a10ac40b874110261e242bc86b70ba615fc3c145dd8af238cc3a286b70bba174c1d783a708ba37cc22483310afe0ca462c45798ade1d12034c7670e8a1adc2e98813102e1e243a080690af2389c2b4878386521a3671986b7075e0e9c361823f0c3a0cb43c14069902e1d04406883f1c66207c39387250a3a38e452a8b5d148a38d437580690d1a32ba52ace330e8a1ca439387250bba11746f9844914aa1a3464f8c9b0d76187411f4a45903e147471c8e3301662d7471a86eb00d21a3433183fd09b247ba509c329048120c62e2868301f5) (ReplayFast.packedGroup 6 0x58e0b185df076e070c90441dd8b461c9a0e2cb950d45070e101816315660bfc63a8543060613a41008b19040a295c0ff8b8b03ea0eb41db827f095607140e18347049e2f820e2c2031566081452b81ff1716076c0eb837306de14d45fc8c350092015471a8bc083870774255827f03560e740e181c5086647940f081d50325077613f81df03ba07641ce843323ca0c8217fc4e902c6080c5598201040a295c0ff8b8b063a176c2b3838d05fe0bd417d8bc1186a302490185d318e61d3425585a315fa080c5598201163207fc5c581f50cb219d43398c6b0ed2163c29e8cec89d3058c2ef83b70e4248221c6c1630b86159c1c682031566080458c820514ae07fc5c5831d0bb60ecc0fa839d151a47948eb855f1782015433b8c6b09d21ad22afc1630b86159c1c6820514ae0c74901855f095631ca2e1c1ff171608041bb836f0e9a174c61a45678402058c58c81ff17160eb41a1834b181228b43b4455f84062acc1008b1903fe2e2c2ed81f5073a2a348f291d715fa13a4635858f0a7a04a40d581d9032513a632c86710ed21654378438d840a295c13f920318e5058e18e820503fe07d41008a8b071a06bc19e8a3d02c616ec2e585c30a7a150c5d08ba70ace1bbc3a684e9121a157c403490d8bb607fc17f82fb16962db433a8afc89d3176c1d981ff11222214382868b0d62196433884e88ddf176c1d986bd8d221aca2b3c1ff04020d941b58b790ba61d320b1c1ff071a06bc1028a3d067a2a2c18e83b303ea08041d681631696015413d82ff121a1d343778ba50e4212ac2b3836516f2174c5d3860f0d7a323c07e8123024e1d8c5b680f5161a1a8a35ec1ff04020eb41db80850112095c1d3456785fe09ec02a839d0ace10cc35e46ef840a07fc51e81f50c5218ac5cf80eb16c2127c377836719a22ff2486ca8b05fe08140ff81af147a09ec02a833d03ea1c6c1b58567100e0e740e08891086603f42de870682c707fc1c681af1516058c17a830316f22e9c34a890c945b19cc37e490d8bb60ecc35945d38bb60ecc34986b282c70e340d781ff063a08040b1836706ca0dac5b08b790e9a085c3158ba50ba620de1d983a505cd174e0ff870b0d262e9c3038e3a82c70e340d7820503fe28f40b1855f84fe157a274c6f11751058e1c681af03fe13a45b68a8b040a28f40fa85d3067a3394660839d086621ac9018ba5157e201c41b8885075a058c37e86590cf62e842c782bc89d307d41c681af0ba60cf46728cc11516049c2748196857b04a40cb82bd09da012c0278c8282c70e340d7831d03fe08041d683b724022ea40b1890b8c3a093c1d3486b80ae12a40cb86bd838203f22e9c1ff0e42157e9018ba489d307fc1c681af0bbe0edc27487210c962e92274c38d03fe06bc5458205147a012c027873f105e015c5cb8049024e0cf42ed81f50402177c403839d106e2afc15e85d309d22abc5d044e98bbe163c0e3808508ca0f1c26584e8871b2a2c1d9820503fe07d410083ad076e080c56d8a2d06d20e3459b86fd0abe19cc3388b0b02ba2cbc19c82fb025a14f4669856715de480c599827f19ca33046ba81968acf015413d8aed032d157e1d68201071a2cdc37d86fd0c9e07fc56d8369121a242c54585df076e2cd43258b330abe1b242b38339161619e42fa46bb810a03f22b3c201040a28b413f854306061c7c32c81f5100e21ac30386a28abf08041c68b37075a1bec37e864f0c2a1b9a1c6c1ff04022b6c1b48a8b067e0e3459a83030402081451681f50bbe0edc3258b3304fe12ac3d28201076e177c325860716650e3619f871d03fe080456d8369040a28b4545831d0bb60ecc0fa85df076e0e343a6864b0d661ad4599868b0cb209fc381888b1122475c40386f105f616345858675165d0e3637485db0baa0ecc1d286910e2e1ac430a864f0dc90c762ea83a50d6e1aec38b86910d760eb435b86fb03fe080418e838d036a06cc35e8ae0871b1adc2ea83a50e2e1a2c1028201163a0e342af8a750362289c255849f163618a458a455f8726150c18183ad0d6e1bec391871d0ace157c10281f50402177c1db884310d2192c34f86ed035648140d88a2704fe2c6a902c20503fe28d413f8b8c871b0eb435b86fb0e460e4c2ea83a50e2e1a2c902838c963b07fc1008b8f03622c72391c1ff04021c8a902c205040229d40d88373144e2c0c255862b163529d610281ff146a12ac24f8b8d0c522e1a1c9c1ff0402080c53881b115010e361c7838d0726159c2af81ff03ea08042ef83b70a86210c43488550c961a7c3758643171a06c458d431d8d6e17541d286bb0e2e1a2c1d686fb040a07fc0fa85df076e080c3258a75063a2e2c52b8c77156631d4639871d06960c0c2a1827f0956481453191d3100e076c0eb832183c207040c9431d840a07fc0fa831d06422a2c0d78ba7175228f49038ba494eb08140fa820104062c6459b8b35145a29d4599831d0642481e38e83030a8609fc2558807240b21ac42b869f0dd6190a900c1af0b2a2ea2545c1ff0402080c54581af14e91aee1d686b70df608140ff82010bbe0edc3a686bb2402295c902827f241148161008b19075a1adc37d8c770b2a0d2c0ff8b8b0b460ddc38d81f50bbe0edc9028807112221c434592072413192c639520783ea080c559820514ae176c1d984ab0356150c3598c74a40b))))) (q (q (q (ReplayFast.packedGroup 6 0x115c21e84b316bb02ec5ae80bc970b104c03a4b4786f22d1a5c1c23904350bfe5c182ff159e06cc5b642ff836a0bfa5c1cb07181206c45b24a7f8332066c0c0821b14fe2d125b9c32305352d9e22091e117750b7e16f8c5904352d868c9832b168f0dec5a24b378bc609945a283850c792cd62eb850896671c2c36e4b2f845a086a594c69d18192c7605d835b01792c66101820102b12c5679b8b138bf63cf2587c285022d2c361918240961701fc4354a458ad62912581c70b0d312bf62b5842a95ef11242224aef8c863cc2576c5e505c61c2c10d86990a2a2bf2575c82f098d2b8620983fe95b71cfc56cc82f10992b462a786ac957f15ac2164abd957a180c2fd8f40957b3d1c2ff8f62955f00b40af4aa580fe11e422b843c951b119c5f98440951715dc3a68bbf088129d679f85ff1eb1298e79585ff1e6d29562b59152948b0c8c8b34a3d8afa012a513c3270ada459a486c28704d5242e1e385f892031564420486b890a10f4424cd190881211e24291f69083110c21f483788861004641480990561322392c71b0e491afe0fd86be874f14f41d3436b83f60daa18ec1fd06391d160fb87448fd70f0c8c647dd8e3e21223e3c07f23f51e9e19c8af68f27103462a477f80961e4a1a5c34b108d18be256862e838709fc0e145d982361dfa23ac0270bb108d62a18474846708d41d882328ef7150c719477181022af23b4c07f23491d562d28b288e9b18645d947278a9e47b2391c08116cd1c161c591a68df3154c57e46ef862e2912364c549168d1a8625f8a548cf30c5c3aa437f86fe35ea33bc5551a6d19ce00f840907a919ae18981a88cd30f048f846438bfa3cda317c5d7095e0fb41f586078bee14122e9c3a307620b920e1c4ab01f21a0c0e145cb84be2d122e1c2e31689162629f860d0d41159e1ac86f88acb0a0413545638a9e1ad22afc1fb05f62a32274c3b107560aca16ec19505ba1f743bd447586061a821d3c1290727065c2768a850ef90e36382868b0d650dae2a183031a490d9e2fd86a28643195c2fa431d84fe12ac3b842ff835e2c2a15ec07f087d078638586e683bf12348b841db840a07fc00780e6838709fc321416388360792027c25901c9012e2ed83b3040a07fc0fa8201075a080c18e8163009606d40d98a6b1442480c56e87210956013c0e1874d03be0dac37d870715c2222c4438587067e475c3f586f10a86196435a8ade8387013c1008163009606d410281ff036628849018add09561c8447988f103ea0eb40e181db2276215442185870b062b8456c86fb0dfa1b2433441db82c6012c0da81b30386013c100820503fe28849018add09561c8418e85db076607d41d681db0d161c2c37d8e4315c2161c19f861d0fda20ec1d391d701ea1bc432c86b515be183c5738ac910122b3a0edc20103fe176c1d986b30c0e2b7a0e1c20103fe080c53585430dde2b7a027c20102c6012c0d981b503fe23cc47883ad009e0cfc19c8ae1159e1bf433c866a809f012c0b181b5036607fc100859b0e9a166456b8633159a0d9c1018a6b0dde2b7c18182051442480c56e84ab04fe07d430387a4809708140ff85df076e012c51a81e12406058c1c9804f163a150c0fa81ff0402012c568858903b6070c3a6859b108621541028a35171a44ec0ff804b02c6013c58e82158c0e2e320e1c5df076e192c0ff804b03b6058c1c9804f163a150c1008ad10b1207d40e1884310aa2e3490286070b89070e0b1804f163a07fc100804b123a247c18e83ad076e15942cc8b870c522e34317821503861bec721890b0e45070e38581c2842b07fc1fe84851706183470a41c38bb617541d6852b0a66195c08f86e50386135a027c1db03fe012c0b18201042a0af4027859b0dde1d320edc1ff0096177c1db872103b50af60ff804b04022b440b183930bb60ecc29e854117122e0c377874d2406481415e86b30d6a47b434a867116ca2dcc3918345024e0bec1b88840857b07fc1028a3504022b442ef80850116158c5c2421583fe081451a85df076e078625581da809f058c0ff820100962b442c481f50bbe0edc42187ed0b9a220c4078a8514c6474c02781db8c962e32027c16303fe08040258ad10b12081451a8393063a176c1d9827f009e196435a404f83fe081451a820115a20eb45528b910dfa19c43398b8916ca0bec1a1886b0579012e102820102c606c45139203163612ac0ff804f0e9a1c6c025859d07260c742ed83b303ea0eb4383888f03be1bec39185871086150c58e81db0d69077e1d686151ae1076e32c888b23ae223c0fa82010b0e1bc442183450a7a2c1c33a8b16809f08040b181b10bbe0edc027864b1635013e0258163009e077c10282010362289c58180c9095609fc390859d072607d42a181db10861f1c42a825d0bfe17120edc201075a161c58f81db0df5013e027816283b71b240ed404f840a08040d88a270b3a0e4c3188633162a032c0ed804f03bf1bbc58e404f8a86013a0edc201120223fc1d685870b062c7c58b81c38cd21bf2027c2050402289c255827f0e42176c0fa85df10861fac2e6885508de298c2e2847501f618341f9804908422c4a025c2050402058c0d88a2707260c740ff838f06ee076c0eb837306de1d345818b0f0c56174c58d8b1d095614d40258055009e1cec57587a7042e08546e8870b106d) (ReplayFast.packedGroup 6 0x2e746418bcd08ce3bbc1f992110cd63cda928c5fd2499493e1928240a49b49142fe80b316024192905d20b0cd5479e11a91e70329492e66a9146a493492408e811b1fbd49267b3811f1ef9491e2fe92459efe047483752439f02047483852419f02046c7f1523fa0e2047c7f1523d9ef6046c7ee523b8ad645fe8bf879b89be1e6a91bc70b0dbd48ce2fe90b4a40f008c77543f59ef6047483140b3a43a0fd408e80b3246e48cc903802123f148e69098ee6a46f0fd408f8045241148d682685f7210138860118e20a46702cc2fe873b1dde1ee4918907887eb0fd48645231864648be124823ea45b07540bb4757a0e617dc82440998eae0262915c5b503dd0fd626183f5243948a67ec85f71fc948762fe903ca42700847bb4ffd8bfa3ff2907c4e122830fe49004e21804a3b521fad20f1c4200842fe8e310bfa41e4124920506461f4411f82bf0f661ee46619141105a0fd479b4e219c42483c05985fd20f209241289213024638c480dccd30646406a909c5fd20963dfc2fb82b920f60a8c2718bd90a8a1412710d20f004617f4710921302363f842f1800d008a472439785590882119c02285fd240a12349138f369c432a341fcc3f91c41484e2708f7ea41f02cc8fcc5fd1ddd3ed68fc802300423ed28fccf0b004a3b726a1c26716752e56146864a95df1c2c59d4a8d8bc60034663873f088620bc6a1843e903f059409043f58082178c91383f5151902ce2f18aef0bee116490791f9018a02cc08e8b95103d02ce05990c8a3f706f43c787d2a3f30fcc90e4b7385462dca8e0c2bf1985469e00691fb088121062f1800d037a06dc2ac884123f146962fe8f92a29b00947b94df3831a05b2577c0b307e6178c006914d15de37cc2468443088217f4837904b023e04747f091fb008a030c9088c82a26f180489b514d8166453408e90c8a29b17f49028f7f209640f419180250ffa1ee43e99119898a0902864c5fd20dd406e3dc823e8ffb010439d40b38bfa02cc2f1901b0ffa17dc22c82bd0ab241ec271903d21430c8c15191668ffb1ff480ec5fd2095406e2fe811b1efd02ce0598123238102ce2fe80b2904f2d1418382188167209c1f98df315de02cc32c91a68167181422c87fd09864464850848d0166099c517914d1a570a3c90d4c15982a1f325fcc3270f15209e5fc86590c0a46948d384671fc2178c15e855900820214265882722821d6454a83fb03aa484c80d80d501a605dc0b7909500a212a413882c30a82323a5fccbf909b201043028d2b203a131c41391a52192119c913c1d520352fe669580410ffa001c2f19119234e2fe2695c7fd0bee412a3ffc32518b11ff61f98d2b0bc61ffc15e87fd004a15648b9882f244b010439f52239eea046c7eb4e319efe046c7f047fd801a178c3ff843d08ce0af42ac83f31a56010471887fca4430c8c11f521f8bfa4252909c041239137de10d8df704313e0e9098f828f0b1e148e447ff88860fcc69587ff088a38c61fa8403008248147bf811b1fc2075480d88271c621cba80dc759152a406a546c00d151a0fea3ffc5fd0c020fcc6958041240a41f43ff8f7f004a1384900c73f15d51ffe22b84c30bc6003408d8fe103aa1ffc2338441100334ec90047ff80820fec3ff88010eb61ddc80dc0d5164a05da7ffc5e31a993f467e8901a9f473ff408d8fa29f2b3e5408d8ff09fa3046c7e84fa59f4a046c7ff4d2b9be6115c577800d0bc6123422085591a55484620291f188063a22695c6010bfa481481e907d198634ec15f91cb20fd02ce07f8457000e00342f1848d088234ac8a391f11a66099c1308b9f242215f431a80b303421b2c2a6855300e61a241868230a43b469c6f9521b84322d141838238a43340f411090209be737cc577521382363f92900c5e3085e15f42d4920116752fe61f5840117f1207e003800d087a484c2598117103e0eac6ca5217808a472290ac2e30435484e003800d16b937ce00685e31be5484621791fa972b02d422c82bd0b4e001c5ca520f800e48360068db8a3bf1f5443b4b9589a22e5419a841723bd19ae8d185d10b9e2e6c33583db083119ae07f80070cd520262b58808a417001c00680ff241603942da81ef073e0e8c1278f40a4173354256845ca41317f47f052078bfa3dfa902c6050bfa40aa335c4750cd601da901c5fd1d11335607f8007001a33543eb51f1801a178c8f852019a6618d28fdc00d01fe468c2d580e6a3e316ac2d480ed01ce34cc5ad51ed850a0cca8d1c00d234534ee2f1870b1a76345a8d3c4590bf146962f180b50bf1468e07f914701ce46361c381ee97ab138400685e3088210f42ac844317a935b66b687f4a2bf468c0d4855500ed454e33786de9eb315142814f419b2a02e2549c3331526176c2964e438b4e15fa71dc1991c6b33d40c54e3380fe2e7c19a8477087938560ad8201066937461468293017935ee22085a50af935d62418b9e86ab0d541274d71856a0d5c0ad4ac1861e2b0269bc449190534961008205017133962a2850899a7011439d4cd1869a0ad2392c1f70e49316637586c298ab047415c4c358bca2c0a604d15f098d2ff6191804505da0a6a5fcc07f057a10f42ac84670ffb132c3fe83fa97c317942f186970dce1b745e3c35323252f061c4869897670de41994b9f88ae0cd25cbc633168a2f1c10c4b9580fe)) (q (ReplayFast.packedGroup 6 0x854911821515ee49b4270802523ee119c94e929b20714a7610a8af7108e49b2920c03f2401484600692a71fb93e5643e8f9495ef484457b8215248211245789248973b06ec5ce829aa4234a7410a9211247d4a7657b802509c247dc233929aa4232bdc958811f0a5248442709274a423085494e9210a563048c10a8fe102421474695c5fb1fcd211e01284e1108d2bde6958215247a085457b92a90e821f547de9027255f0c8c88c52ad86360a72955c03f0e7d4aa62708aeaa54f35ac43552a1859e0a627dec5ff20c933de0118eec908317fc7de421599ee085442085ff2489456e0ea915b0f5e1eca94cc32325270b3c1ee4cf790824a4c167802500861cec3e98cf6a5272104905c5ff207946f62ff906e908302cc949811d108246f47bc4b37803e2cda8dec841042a4a4c08e92451bbf14742fd8f84908302cc6ef905b1bbe02cc94990371082409401292731e620c8c212811d02ca0f1c2249059166e3a0c90584631dd209440e0824915f22f7c1a884e49bbf377c8168ddf004a46f493987851e7146f681f8ddf90824a4c0b284d30a3a377c810903105d60c8c1698247057646f48194ddfa526210401284490a3a377c3c28b14966f102401b8c82908321040598b371e56409493e9026966f4a640b280b31a562cdc7985299816641543c28f3290832104949527383aa00f414bc7370eee1cec3e987b9064609040a18259168a0afc14b816c908300f42f1929924e6009439d87d3108240e41918ce30a3a41aa420c03d0bc64a6493980250e660b1c39d87d31c261fec00681d510823634435484186462102939c11d001a49cc7bd5299807a047405990551ef240dc19181d5004a384c39d87330ff61f4c163884190820a6a949c21525264a649509028a54b3ffc69d85af0a5d4a8610a92a125472b1479a52a1807a08540b2906f03aa40ec19180c5084a178c950825904be09043ae8d730f72119c31a878f0bf606f483a856f0e160a92950c4250bc62d1410c8b3b060e36941c282e90e1641dc2c082bb0ade2e2a94cd293042a4a6294fc1d506461d7294ec5fb20e94a662f1800d1b3e21ac8315293842a02cc82b4b0d84b22c3259bc5e3001a099c2468b3b08822cdc07685a903dd448e2ff9122a52300f439d51fb9ee617fc7bf51f38bfe41626b6c323198b10ac66281bc99ab47ec14e4c8b9ada0f5a10ad2992522322c00f8023252608540068ef1207e3a2c2b583230f2e0f440e991f3088603fc66a80e4a533322c94983cf15e1492e2ff902c99174a4c10a929925222b6439f80370086322c221844b253a12443c28f0324963a7294ec73f00863d2c43e8f42a53715ac61e9172a5334a4c01e8adaa52f075419181bca52708549499066831b0a7c0df815d031a05ba94ac203075a08041d982b502b94a4e6959291842a44a6059905aa15b42b42ff9128a23f17fc88f4901905e331c4809172a51f00dc72e527d8bc60034424527588920f4210acb010429468e24885232345085610a84c302ca49d493e9038a4eb0854719c0b3206d35d66ba85751c6534ae1e385e324e92b162488267198628bc9468d2b15894a362488267198628bc562806f07fd08565808214a5171e340de4c8b95fa2c844068401191535d62208d75087d4a261358638a50f0e04135528583aa1e5a941c7f9105a49de93b83d690931c8c4245281891a3cc293fd22720b149de48084c8842b49dc10a8801064602cc82a84c30bc617ec83587851e6600f40ea927916763694385927b8b0241b415d856d171549e612c825f0eba09046b984670f72345c416825520d92a960ea803d06461cec39981430f721f4c1639221053a0a6c0de824924f120062ff90268f0b00341338cc309222b0c0764215a4ee0f1c2f192750166489c059832309860594090927b1e6200f40ea878500463ba42f18aa50166048493d8f31001a17ec82f82150882200421e42158bc6119c244875d03da096459d8b450c521c2c34982bb042a2e3a3c2c03d0f0a1cba93ec5e3001a121443585df0baa176c6bd8d3b0a5d489e2ff90248f0b00f42f1800d0f0a489a93dc5e30026001c0068267091a2cec59b80ed0b6e1faa93bd27720c949e6161855b108949de05990590bc600346d1886aa4eb001c006848510d610f42ef8db908c949ce6a5886a9c2700f439f48499c26121c4244fa38bfa3e8a5cdc5d708ba2e6a938cc5103dd49be2d2857aa29315ac8a4526da076047c7eb526b8bf64452934c57b0dcd499e27184c8a4af0a4c1488076a49b00942738cc6816702cc90e523b889248ea800d001023e43e28e8c46b244a47423ffc5fd21d919ae0fb88428167495c059924d0cd649a492a86010bfa41bc922907d06460a8c14d87cf0e5a499c83f856f0ffd49a633585f70bfa41ea933c5f709a6498a932d049023e3f62931c70b24c317942f18d40a4bf110c3eb525d8cde30d292dcd171a7619245a0525989c60a8c522524d8166493492a466b8cd6407292bc5fd20f149562fe90649ed73dac08f811b1f613dae805811d1ed5494e2fe8fee97eb09645fa525182ee06d414e466b8bfa19aa8a0c025228119ae3359078a49b21f4902466b8bfa19aa57bd063023e3f72335d24d0cd602cc8328af7242341bc08f8fe0973b0bc4422466b8bfa494401280450e7e205c80d82490246059405990650892) (ReplayFast.packedGroup 6 0x425c88087851522148c7a59103057616040f691c49f2b12f42114f438bf643b266cc14119b137760068ddd10d643ba66cc1871f4a401423384852535211e66c9074828305044238cd88283211c0a090749e23407c08d8fd29e1f0c1c1734847908e180c42381411e0b17fc83e4ec780f201d414782309d770054009911882d705ac5fc4b0d9d764a347ad4847908e061c8168141042a059400a8013001a36ac3c2887d064641ac7828f32908f2c3442381411d8e32ee65d90309d6b20b49574b0d961a061c7ca8eb492031384012800d007e4aac48042c589c2009421e8441088615641624f0585a6338c01e81d518291ebe0ea87ae858b0b148b94effa17217ec85a4173806e063c0b94eb78bf642e275ad01302363f2274fc56b1add385e2ed8501252929a600f8a68960307540de4ab38faa35d253ac73b255d05060a0818720e11e6e2b591808283004c10a80151fa205940068dab1c2e007c0118013042a005475b85f50ca60aec191864d1fa2059409085810f362acc26f814116023a7c81382cf22b629d274fc16523463bfc2ff8f0e96034abc836882d1c4d2ace8348523064605942b5887d1566468c0f68b8b03aa3cea559cf110bfe3c123cdc013042a00542fa865305760c8c326868b1d1a137c58081411d3217fc75a414189be15ac3cd879718d620bc0a087d5156605a414e4b0186460054009878510fa2c0270bc013042a005475b85f50c9a194c7e88165042a0054009800d1b563a7c70b906909be47dc57584912381385e191929302ca2c8456d887d080200f470b8f4523463c142258af09d3f3a7c7428ff10ada41b274fc32325262c8495b887d0802385c74f4eb7a576007c0118eb71fa2059410a8015002600346d586150b02185415d81871d8e419c191856b257a148c0b28f032346470c7a14ec7830e21f48334eb79fa205940c38215002a004c0068dab0c2a3adc76392b3064e4af6167829d0faa2b6295dc61725754a4e0219292a533010c94c52af8fa61ee495752bb9fa24ae40c39066a38707b48e152b995b615ac56c87910faa0c8c6ba52b78ad63fc295ac87d20594ace43e8e9c9fe300dc8e443dd864a0f727e8c5291fe204842ff818702463f4270bc4df1c2e1e6a51ec3a5075a0cbc51e4ff18a523fc2908c56b2175405e1518a269fe3405c0c38ff0a02f14a47ef8529202e484429492b190fa3f7280bc1870c2e405c0c3887d202548462129210a5170a2c1aa4ff5807a0bb20bbc03d03aa05dc39b4f9b9fea046c7cd52798ada0c9c8aec03d03aa4a2c39b50039ee6046c7ea4f939f52046c8014f8380461cea0aec1cf02b90f466c4886a830f061c1e8884707a23e0c0c341778eee05da7c2cf8502363f9a7c1c4c3042a0054009800d161a05946d54eb9864a3a42730c619088130267c9811b1fdd2e762e884b50afa10ea580ce611d72075454887970ada3aea41bcc0919c52036197804a89bb185485d43d1830e085400a8013160220dc911923d089248ec8a48b2107a23e0c4068813080213743f9878d22aa0f4c0118b9d064e36bc88cc61522b92e762b58b9d22c120de0c3802509c2322c41b8187204e40e495483230e821f5488c4b01830e2c040b28837030e130c10a8015002640e481387851e660c8c01e81d520ca17ec8358a9124f20aec8368581168a15b417091a117154a9e438874b83ce1d2c4485005804a13848fb4faba00a046c7d54dab890a185c43585f51af617542ed8daaa1e700540098a9121e549062488f5a961b10940068b0d023635ac4354daf9fd2046c7c34837830e20dc261800d1b5e121430b8d7a9b5f085441b80150026003430c85f50ca6180c6d7886a906f20dc92085ff1c6149069058187042a005400982cf1f7a48ec8a488130bfe180c8aa829d064e41fc30a8a910bea193c8434837804a4904006886b106e1c8c01f8d28a483061c2708025191647dc24892411e6547067098f32a1f715bc21544d582660a6a0c3c18709aa41ba41bc00d090a185c1ff88370879430e281868489ab13540c3924489ab0854861801500261352861d0c3023e061c7f050c3804a14740c3906520fa112430183e7205600f43c28f369aeb06f40b5829c80d345ac0344b0d801a352c4358f7a830f35d40c38215002a004c924903b0bfe40a42fd8b0d20ea0fd43c28a9108923cd483b81d50ade0c9c6624d75823a061c6ef463b8922099c31d8cc29a57470414e4ca386222ce20c3c1871a562c360068d9f10d52bde30c8d74830f061c69585fb15ee43ea0c3cd2b0246048401285ff0bf64a9c2248af71946430c0c38b0d16894a9e294913290d7185c4354d2b9a562bdc939c5fb2081135626a91289a5734ac30b8215002a004c26a85f4a253185c2fa4d2b823e2bdc69585fb004a17fc894903108922b141f3803d1e7944a62ff9027158a49cc7994bd58dd22f52190c61906412f5614f868695ef048c41fc5290a3a048210ac83f0166085408d8af71ef120fe059883f15ee40da41fc83f15ee02cc82c483f907e2bdc8944a8d8546417241fc215254e047c95884e1004a2a345ea4665907e1992546c0b315ee0c8c546848d1e6200fc81285fb20be170c12c882304814ac60598af720ad4a9e10a811f15ee02cc94ec02520ae41542708c8b8ad61124645421595ee08540598fdaa5374a6c8774af795ee))) (q (q (ReplayFast.packedGroup 6 0x1dc4795480f80ca0634011863b0bfe198a3b8c0ff00fa124407391470b6246321e8c07f0bfe0f42331d02b1b460b3c74f8bd520c918ee77785ff1dc5063693f818d09bb21f482a443b864615ac66283cf0f2d063603280230032071c0c6927e84c70b4c407418d840e0f0c41c416b84b61f9a032c065031a098c43e918904c605ac21d83230c2a1c2c59d825904821ee439d803d1e6510ee562826282d705ac709927915d64aa43b88fcc82d710ec0b58f5a8877098c0b583c7161a490402483ff1c2212ec31d4263a57210ec13192991d6d10ee1e081c7106e00f470992790e6e20bc8aa8a8908760c8c14d84dd0cc62a4400484c71be64aa47c74663807a1cdc8aa829d057e45742ac92792176194c709885b0e163e6c61a86dd216e1a6c37484df0cc520de41b843b1e7e1adc26e870b092218d41ff863d050e2d0241bc16b151110ee2ff8263a53242d20c6d2b920aa019641b8065161606341e384c3038e059458a82070786098c04084870c320ffc2a38b9d0a5e108c2d28dcd08ca10ea585c065157b4164552c5fb20bd019641b8abd00ca063670992a915d6137c1918aa5031a3e02032c617038e0f1c261816500ca3ce4694848516160ffc7658401089e09241e98dbf244137ce01e872f152a13640ea818d053e0a546f9477186460632032c2cb04c60204243852303b218641ff851103de2e7421180650ee12af655e8f110646480427084df1e6206345528fbe9e2300f47984e239ef200a47414abd8c2e20dc0ec81650102099c246927101d920de41b92991c463c3478882d302ee2af2788cf0d1e8e384c191882f098e13840c68f989e1b1c8c7c24e23a53220dc85585fb215d37ce6f9815e9b5717fc89548379f464a6441b8e230bc6098c7a24837a5323e8c1e18f111c1a05942618dab0c2e299c78684df106d36ae1e180811b553e8e94c90249c47178c13185e51c45063601e873722aa1ddc26c81d50319388e242870b1a2e18f4143826b07420e041bd8e2322a630d27cdc70b007a1cdc8aa85e50bc6457414e8559057e497436e4f938c321214385886b0c7a0e941db826a9f0b0204435416b8ada0d8c0b591c89e8b3cac93c90329e23003c94c83d09e1b433c93c8f449b5f11ac61f4c8b8c0241aa41bc837206506360a1818d0535305612c82bf196130260ea891a97ab01fc4354a89a53242ea480c0432541222e1038a90909320bc3fd9276907330047744837864e389c41b882f0faa0a741678f2a906f0c9c2b692848f0b0a6c8ef86c28597081c162c3c323c5098e0408848838f071c41b82c50f0a1eec01284e119163f4c86e41c7838e3f4c13182c50596071e3c282c5038e18640098015042a2a8c39842cb842a004c00a81c70c320b2a41bc8371fa60b141318fa4906f1e1416290e285972a8c3008f92858b1eec7e982c50f761e14261929d20b50b163dd8fd30f0a0b1481281c70c321eec270802505964aba162c785038e18643dd800d058a240494047bb838e18543dd860104c6071c10a801500262a8c7c247bb8f0a098c1fccfdb02363de2131c1c70c2a098c3dd84df07f2071c10a8015002618042fe85f50c9e44e2407cc1519c51eee1fc85fd0f7640f2401c60120811eee263882d255e0fe43dd82630c02181484c47bb87f2131c2fe882f0faa071c10a801500260c8c671829d059e2a8c86543f98026005410a81c715460fe43c2873087f3071c3c2821507f2137c75d905c87f31e14131905f064620da165c00d2505098e0e38215002a004c551413783f207ec09b41d985c2098c5a2416d83ee07ec0b641c7859607640e383f91fa63eaa1fcc2cb03b2071c1fc80250bfa3c421fcc7bb059607640e392af0e760fe42708dae8f770b2c0ec81c70c0a483c7cd41d9838e410c3dd81d90596071c00692af10fa200c41684c709960f342ac8a8908ce45c483647bb8596071c302864d8bfa43320ecc2cb038e17f487f82cb008a071c2fe8a7503b24a6486642cb838e1e1483041d98c0a426a0e3c1d90596071c3268025244519362b688391f46071e194856d09860594022812104aa048c41482c70e5a06ec36185950c02071a165c64d03b215b416587bb101e009441cc4e122e63f44417480f8bfa30223ddc60503b10b2e193856d0986059402281210996472c8e4812310520b0c1658023058e1ed439681bb0482293c361826f10711e6e011873e83b31e140ec90368e63439c2fd90e083b30764326d2af105a09520ecc7850652076444587bb02363e34398856d0f0a085400a80130c9a3efc2fa86171f7645242248813101e1e6a3ddc78506523f6c2b68785001a409494c82cf0046007c3f3829d04b2096c3e9878f037a3ba47418f3103a61eea445c785215a137c7138829105e1ed43ea8241053a083c812480f89b20f5a398c6031f850f5e8aa878905362f5436141d98ada1e14003800d004a13848b98829104a1fcc78683d683af0c9c8b441c78ada0ca412a878b0e6220a441781d703b20b1c3da873f10e206ec11f802311160d1c40781c69fa713848a04fd187f21cfa786c4430f6a0b1c1949169037608fc1da81bf048603047864ddd8ada44823c2c4c30f091ef63de824a99b30a3c08b4785830e05046ee8cd9084a15ac3c24fc9a41640827a5c5fb20791e160a0818721fa05940a08187042a005400985ff0bf6) (ReplayFast.packedGroup 6 0x9467043cd840a07fc13380e48723156418d804a84530eb41d282278656012a106c1f923360cd20fcc4fb066906262a78bb082f30e841cf82b282eb140c64b8504814b05340524105820a377488e41058ad615bc8934093958605d41e6809303f207f40fb8a211f7e23cc478806b020a036400b8a2f02f20e04685410583ee07e40498049079a05d456981fd1442041c0358ac903122b74082864a831307e40fb8acd07360e643088229041a089a0bac3cd012607e40fe81f7009205d422f8a2115a601ac3b58ac915ba18440c482298f5a213c3f7418987360e64114417582ea0f3404981f903ea07f40fb8189021a152c5dd4175879a024c0fc81fd03ee0624226806d15a60ffc36781f903ee024c1e681fd0312113456b854b030201ac564810b021a0c241cd839907221704024877507ee05d410482190ea2089a3bac61315be1a5459c475187021ea43d68887109e1fbc56e862b15c61fa4438417583ee07e40fd82bf250e2b343a88d2302ea1dd416381b7064634ba3a8c1f508d6096c6dd807f1c2645c2367c3cd089a1b3a0c4c18914411b3e69c83cd03fa024c0fb81f9144201ac36782bf19623752367c25904b608646da445f879a11361c1817d23410f360fd81f9012607dc535818903f207ec04981fd14360f3453680ff02d90f360fc81fb012607f450d80ff04a1024e5618092877b0a0c039439583720e541de801682db05b46d343bd919608ec4674395919a08ec46841b991ae236400b4171870247b209fc4b908bd04f6145824c814302ac1264093812602840fd81fd03ee04fc01380ff143a03940dc830902f204f40d3915e827f024c05090a306121b3c0e581cf027a06640a681b9020e01b40b8813f05960e7c17241b983fa07dc44b8899002d05c60fb806100da0fac6c880db02e20f244928927002d05c6496892b002d036e4908923002d024e05081fb03fa07dc03e809301b6287406c8a7b0476465c54040db814201f40e580a101b60364184807d00d606643c3839f039d036e04980a100fa07f40fb81cf06be0d5c52081cb01b605b61248d0681b707dc0fe8a3307320e54091814d147619840a3887f0fb20ab2049c0a100fa07f40fb809314620d6c0e74093814201f4082809306b60932049c0a101b6041c040807d000a07ec0fb8a7900da024c09fc1cb08be053409f409383ee07ec53c80a1010201f415f8b55012606040b8409383ee2d5c0fc8093000205b43ba82c70372109c6cd41719a0635dc2268d7e81272f4c022817101260ffc688417183f607dc3a88a9502e102860fb82bf2146028451a806100da425c0cc814d077a026c1e68b5316b2349c1f58b5507923642693c4b9202e0eac08a43cd83f207f40fb8d271ad200f47e8816c877b428c51a9097029a066403681f7057e0ef41df892d1246349c6b48d91079a40121dec1f7214628d40309097027a0664184886f0ba60ef46c58323123f247448f8016a12f111c8514fd18eea1d6c163917501a128d60fe81f7212e3f4451a40a1a1460d6c85581cf004e02840fe81f71132225c6ca813d002d42ae1ad80ab039d428e0fb81fb1fa22a0484bc3231b15407e1a8832aa02f02b40e74183870616ac0f786cf0305404e25c80ad08c1401601e8bd29e8b0f247c8478784320b923b5c4bf1e8904de3c3876b026d3fc60bc80168307060c00b4fd39b4a18f27e8c35123252f4e5e9816c9f9b07ec0fb91b314f93f0e1ab84e49f7f07ec0fc81fd03ee29ac0308a209f470c247d14fbb8612477266bc07f1a4a0cd25d9c30517650bb61768cd69f57138c80b4fa5839e05627d1c54b23b93e6e2d483349f333d5c2b78f5e9f233e442b5856d221d3e4688b856f22110a96152856f0ada418a7c7cf8f218a15bc8594f8f8ada48427c5c42f0afd1afe06586be9b07360c84f90a309c63e2a6c1cf8f1b063e427c7c4e709c243027c2c5310a5e151c1ff4f4781ca48ac07441ed8b6a037c0f647c98f9222427a2c29302293cfe32884d69e230e0414383329deb154c3564bab891e2eaa09cc18f003a04e275bc513035a062a5b3c54516cd2cce30a8b329d3f1514709c5a50669384619383d69c1b12cc1ff4b0d961a0fba6f9c43d0af536fe1af8d9497f3112c2154be787060b9a5cec557062e1aca5a0c5af0dcd2c361f88c5709ad2c2e1f78aa38a8a0cd2545c7130d312a2622c83ec9387262c4af861d131d21be10380169093137c42446bf86de1afa1d3c58f074d0c76390831c8e8b1c6c3a2432187860c8242dc3c31c1920e630c8a8a86971c741a548378046484a407c02b138520060138be68ee3080c100815b1a9d0f4618782b480cb01942fe875d07a221f4832475d80ca17f43ae82070786071c3b880190046300477747718eba0c8c0328cd30f7201148e4872f152a1f4c43792508ebb01942fe83d180ca0636302902a80cb1dc40c683d110fa0c8c10383c100ca007c0008165038e3a1490390651b9a3ccc0ea85fb20d6148c0f688010c2a1c2c59d825904be1d746b984671a2d2006261927a8ee306341e080650032071c1e88207002e01fc165801f004605942618ecb1c963bbc0ea84850c2e0ffc2a3841317f23bdc9528aa30cc717ec77a463b8782450a1e8c18d00ca007c011863b0cc60f4421dc5ff1cf90f46032818d004618ec331816507a22004407843b03aa)) (q (ReplayFast.packedGroup 6 0x4572129c0811c0d03ae10281ff0e7e45bc40b8259085a119c07541f5840a07fc1008b551596022c5184167948e010c0228db682c700f40ea8dca811f11340b1407b8e7e2122027c5db07660eb41d2832d083628cc0278167056e142403d81f50402080c191808f1ac2070458b8a71025a2c1a047c3230402023c6b381c109ce2c5a0fac2011bf2354c151832303822c1a03dcd930662106c2ed81670a120eb41d982b7009e28cc1d2832d0586094c040807b03ea347203dc2c30bb614240198205040201ea161c205040233fc6b380bf064a090c1e7425386620eb41d982b7074a0cb40258559006608141008025048a01fc03dc0bf14de090c03d845f064a0f3a03dc7b900f6293c722407b8546139c03d8c06848b00cc3a88cfc83eb1b3c68f41678662094c6848205040201fc52f408f8046291c02592930ab2080c53e83cf011e457438e86ed048a1b140fa878f1f0606ec0de816701222ab20faca4703ea1ee43e9824105aa0dd4161885c809f0eb41d2832d00961564523820503fe374c6f3833109e20ca4011915d1a6202043918dd7008a3e0c3dc804f04811b3e19284e70546301a20dca3314f20eb41d2832d0662094c27883231b26012c2ac8a47040a08043678d1f00fe29bc05d8cfb08360064707915d0e46351a367ca47078a012c1028201079e090c05f86cf0482096453d87d305aa0afc1678b451a1929ee2ac8a47040a07fc3c78b01177233f2367ca470096156410187b90f6e1e3c8aa8b01037a0b546ba8cfd02d21cec04088d723050f3e523804b0ab2080c52787d10f721edc3c79155037a35d40b4873b155a0f3c2668ab089e30cc452382050402374c6f38d0f00fe02fc537824309e233a2129c3ad074a0cb46c6832304a61b3c53d408f90ea21dc3c787410faa06ec11f8d75011e1cea367c0850d9d094e191825294fb1b0c43a88770f1e2acc7c14253810a0eb41db82531b52113c1248bde94f7291c0ff82031bea09243e88b5102d22a7a53cca79042a364a53cc331002619441e2912894df009c6dc468d823a1a32536c08d15f529ae0938aba9493081410081cd0fd1291e0198d6a948319bc35a4a3d85a6373a4bcc02112f1058e04285db0bbe00bc0b14a3797ba343251ac2050402009c05d4a299aaa07046894775960a1dd46e249798e6e1e348b4492d95f6022c52448d9888637fa20dc5db0bbe0fcc20d40338066363227dcb19236e056a20dc41b146d075e1d683a50aee089a019c1d70066147c08f81ff040613ec0c582e3124d13ee019811f076607fc1d2820309f5075e01985210ee1036e0eb87d301b5233630b8330909f47fc05f47f1801e45da3b8c5fd0c0238da346c201040613d45e744fba30a062a1f2c3e509ad075e3c785590aee1cec01d8ce119b6075c67d40db853a0c6c025857700f70ecc1d683b7074a0c9c6d94033806613ec03d8bf701b628ca019c07b09f600cc00980b304af28cc42d87e88067095c03d803309f607fc101868d03160afc171877100321fc40188e168fe30ecc1d683b7074a354402387f08ee313ec12b868d00f607fc101818b05c618143b88a3d1a9d1fc68e4873b0ab21f4c956804a84af01ec01984fb146634d406dc1ff0406081c171818b01662332019c1ff040628cc01985f700f6036c496818a81b701ec17182bf09f618141d683a50656012c2ac8d6f1b8101ee27d83f314d900ce27d83f314da177c2ed84fb07e6106451989790cb205941d9820503fe0edc101818b05c61a5406d82310c9601ec46c8033109e1fa2019c205040601ec10083ad0bbe0edc0f280850066119412b8123148e322455c8c871792183c3f8484f876e177c32585e90bce178c00b808117c24a1c21b863881b707fc1018a3312f2177c2ed84fb07e610641028201075a0e94427885b001e0024195807511b2036c4e281af1205213e0ff8203146625e40c582e30baa15ec025831b040607fc0c582bf09f628a4302884f22c125e62ed84fb07e6175429580b3125b004c46644fb948214a449684fb12f2071c5198013146a29aa520c4fb125a071c0098979148237aa536c5db0baa14aa535cdfb0bf637c227dc92d03fe080c0c582bf09f6012c2ac8d6e948328d45194979925a080410189790236385c018815b147b2c6426c829f03fe080c0c582bf1c8125e64bc8d4a947700d48e4468d83fe080c346818a92f324b44bc82a31b5928962ac822692f30eb41d982b70bb614141028201076e080c51d84e109c637e4704880f19f228f45378a2500aa08e44bc4a3d8baa08140ff8201040604a40e08a7d1a3a06c40e6857b154d28ee0ff820116122dac0d881af22cd24b67008529125928d63d186190fd128ce2ea8a3c945307fc101818b05c614a451448cd90b623322bcc57915fd287670f8d57249a37ba50dca910661236646c844d1bd524b671685fb1c49249e70585fb1c09248e3a7872e91e70b3c16c8de287c3110c1f048d9889a37c42038cea91a336f46e482471b9d233608f87e8913308140ff849101cd213e6de856b1b811fbe6a284e71a411fa62ea857b04510cc62ea857f06611ea61d98205076e080c11880728f0f194c599477584423622278c4f1149d1d466878d0506464572367c3b7075a093227dc3ad074a0caa198c3310095117e6b38cfb16923612226ccef19e6101470243f7803e) (q (ReplayFast.packedGroup 6 0x9fc07d44f9823a00c427a803289e32aac31e445f80221fc2226c013016617d2115c22b045a034a21bce7f1d1a0a8c73341e18ca618540f044318b5a0fb425683b688531944279803287cb0ea41868fa483db16d406f84b303da07c48be83a107460e0c08b8115005206641f2807f092a0ff45a2823100f10f96259811707ca12cc08d8117033200a424a83c310de106e118820287ef0e9421f80ad02b50f960cc80290a26036c2098e0d17090f6e2358b10879f12bc25d8d16879b27744ef85f4806700cc5864069806601a20b8c03302e10ede0198b0a83f300cc0fc43b380662a8a1d6c0331e210836019820c874b00cc5b3439180663e6a19ac0331d3d0cce0198bb2866300cc57b432f806620e215bc033173d095e0198bd4848b00cc4354229806613e2113c0331a31081601987c6840700cc8a542018066315a0ffc033177d07d6019879283bf00cc3b941db806615ca0ebc0330c89059e019843082c700cc2f54151806646d206dc0330669034e0198332816f15a4563408f8102077a027c02b0589012e2358428806700cc0478770806700cc04789268067080c0278205101e0ecc06983b70472036c1d683a50656012c0028033011e0ba42ed85d5043602dc29785771b1a22640b3826b1506234412d8bb481b70e9404785d50bbe0edc38b8331119a1214325863481a70eb41d28227074a00cc04783b305d2080c0278205101e176c2ea8201075a0edc06d81510afe15ec34686b302c61e8c15b8239043602dc6c6816715d22ef454c8bb7024e034a0b3ca4711e628f20b1c04f0baa05442bd868d074a00cc04783b305d2080c102880f148e0edc007820703ae29dc8ff8d25016e28dc479894082a305442ea80330bb6023c2bb852e82a31c8c06d83a50066023c1d982e90406013c102880f0baa0edc38b84850c7a2e0c13540db8c2e17540a840b78eea339a047c0db02ce134c0b380db0ab2058c1db85df009e02dc32585db076617dc35a85e3077e17541028203011e00ac4378073039a15fc21b8fff0c721bfc12c8d8d1b620c8c3a441cd8bc61c2c61a82170c6d059e06d83b70bbe192c01985db0baa28cc2bd8d17090a14b206dc3ad009e02dc2fb86fd074a012c3c3832e811f013c05b83b3075a17dc15a816702c6013c05b83b3076e08e41d685f70dfa17942f183a50a3a3634195808f246e36ca047c6b71b2e013c10082050baa15fc0e6808f1c52036a0b1c03307660e94172804f016e176c2fb86b5075a30d40b1880c82cf013c0188b1882c702dc02785db076617dc35a8033074a0b942ea8c350afa147469f40b7809e0efc01983b3040a08041d280b705ca058c0e681670d1a195430b85f503ae076c28e8a2883b70e940ed803307660b940eb83ad0656012c2ac804f040208140e6808f048a18145ee41db891a076a0ebca4703fe080410188fd118205a4478416782c602dc519804f077e00cc1d983ad076e0e94548800f15261c8c7c941638fd202dc027816303ae0fc4221851d075a0e94195804b0ab2023c0b3873f102e07d4302842b1b7907d62158dfc83af0eb41d2832b08e2012a0b1c331009e0efc0048a9081d7001c1f240b7809e0efc10382570caa17d430b804f077e081c50d408f811e006490681630032023c0278201040a073405b83bf0066176c2ea820303ae03ac407807507b60cc4445853283af006402783b304020eb410184fa82c7013c0eb80eb0d1a058a0ebc0190f51058e0478a49009d03ae67383b3075a0edc1d2801d151d034e6ad8d610d3a359205fc7bd01f9023e02783b3040a0eb41db83a5040619b46d1801b19ce203c2fe8d96809f364c07585df009e119403f8a6f0bb647fc2ea81d707ee023c39181630886320c200872f152a1ccc3ad8cc71a4a001c52380bf03ea34840ea83ff0452119c02b80d283eb100407587231b26291c0c7822903aa07d43f7422982de291a0fac4d901d61c8c0278a1f1e7e10bc1ff40bf809e110c07585db1b2647fc2ea85df08ca075c03f8a6f07ee023c3918163198e1cbc54a8a4719c2337c0ea80bf025205ba047c0eb009e364c8ff85df08ca01fc537808f1a4907961948b0083af00b466b41638836291a075c5df08ba013a05fca47007a1cdc3c680ea809f364c02780231a1202de1028201109d013e52383ad076e058c042804f03aa093405f404f809e02dc52381e50102075c69e875d1a61079602780b70e9a07941298d3c83cb02dc0278619087a121405b804f0c3210fc2ac8a47242e365a0b1c0b702c60f3c01982290ab21d420b1c0b7009e186403f8db9146a10f42ed85df08460794242844c817f02fc0fa40eb83aa06dc1c88162817f08140ff8201017e2b540448a38817f08140ff82010122023451040b7879a02fc075845f0f36205c6ce8bf90ab215ac05b8d9e88bf47fc100845f1aae38640e0844f04922be2075d1ff017e0f34075845f0bb6142410282011aae387c50e81c109ce29b4515445f8f36205c1d683a5144a2fe2075d295079a02fc26c8cc70896367205fc3cd040a080422f91ff017e34541028201017e0eb41d284f119fa289407544f1948e0eb41d28a2522b9117e1028201064647fc05f8d0e879b291c0218d8908be0f34523803719ce001422f8205040601d45628e3e88bf291c01e8d28883700dc01e8cde879f094c67e42c38ade) (ReplayFast.packedGroup 6 0x81c02d80552432239c2cf8599116e12f455389ef13ce0a541bf89c4916f229445f88b7052a0dfc45348e793c212f445848e180260024103800f11aa234c46388e10b3e166447788e706fe06e414a92191cfd0cf602c88da81e70c5418b80f3118e0cf444989bf11be0c2c46a8a7d0d4e1aac53c8a8f95aa39fa53cc05914f2236a53dcf7304423dfa4dfc3170622234c0098009001e0ea41d88443137e19c40af88e3151e093c05e84e5125e3b524dfc89307520ec447684ff049e232a27fc4430012003c121808d0c4202f477840f3867a29f435386ab040e0c54188830b062e0bbc1d483b115a613fc4a0893d129e226c24f89bf049a24e41a0827714f6252c04680f30ce2256c3108f031e0e0b4478a40f3927a004c004815f12a2139429e812d0b1623d468080f294f712d406d842307b2254410085b10b5e14f44aa891312ba160c39249bf862a13fc19e8ad30d5626fc53c894a937f002400783a90762110c65e44ff89fe0cf4188830b07520e8402a89bf114929e625a8a7a937f228c1039219052a0cac45344ff95a60cf453e86ab002600240078311062e0ea41d8834b02be13fc21184b5049e02f47d246bb936e268414a89ce869729f435386ab062a0c4418582ef07520ec41d0834b0ce21aec4a0893d12a22b540968e6a8d7739fc35d8ad5136a04b473346bb9cfe081c4c888a313362b5c4ce849f04f63a84734853d05a604a40ca88fb0f0213943a386ba869719642f980090bd2081c00785ef0d0e2b742798a79096a12ec21e824f017a139473f834b15ae266474c8d811d390d2e56a89b1114a26fc47e89bb0d9e049c30d834a95ab2b5456fc2071cf92b762f7800f0a060f6421e820715be2b7473e4adf9cfe17cc2f78c2d066a036c2d885af0a4a1b741968323072226b40b4891c95a70cf453e86a7062a0ffc56f894715262b4a56fcadf00b6015c44d4adf87fe2b4e5698add8c0a3a0a56bc99115ab0b447474ad387fe081c75086011d2d15ce1038572958f3a0c8f88e8095770cac4e24ab386562512549c05500b622a21c8ce7b0f8e39da19eca7d0d4e1aac0098009062a0c44185831707520e8419e815f09ee13fc3388f9507fe2a4c1c885d109720ffc55985f30bde19b42f7800f1be50e467ca85f30bde0cac55986e507221b7a549c8d511a6004c004800f07fe2b1c46d433d94fa1aac0098009001e0c44185831707520e845498abb07fe0cf446d88d511a62b1e563868d852a1a32566c5af0db90cf61d483b1049e0ea41d0832b06792ace1968ab3127a264c4ca805b12052ace5598941128e251414a8ac91d4a3a9c2018ea89593327c203840921a12b1e73f9037080e40f2559c207156626b44e2805b1cfe3a3c1688e7c9567081c4818aa7052a4862481ceb91cfd0cf63558a7d15262aec18a831106160ea46ca833d120623ec47a88fd11fe016c14a8e7e867b07ec3558a7d15262aec18a831106160bbc19e8ab3024e04a44c8893d1336264c4ca8961133a09d41b28541093619c44d4871d0b2a06aa55dc4bd08422ae628b80da95672344558c0090bd2332a556c2cf05a23dba553c94100b626ba54fc5ef1a9929ee06d85ef14f52a4e35386ab06160c5c54983ff153e2a8e2d8852a953f0ffc0098a6c953304b4093890695271aac2f784bd14f6036a53ec6ab062a0c5c53e481b90362202547c085049a1394465809111812a0e070913e94fb002403c8073097a036c53e85ef150316b42d7863c94fb12f42f7913f01c229ee2d78d4c94f3036c20c8a718a2e140a537c94512260d0e0da8954867b0cf41a3834317ad29b60c5853094bf0ea437e4a37840e0c1c51b47f18522081c3f84a49840e3c3a523c65f05fa1a7a0a5c14b056528f62f7863c9473243431a4a37870a0b9a51ac44b079928ce28781ee94530a0c1354a2587fe28862d6847d01b5287e2b58d6c93bf081c024805513bd2876252859101f21bcc8eb8760943712b405e49df846624f2497c133025a2302424c84912c1249e50a8a070cbe26a2479c207046523461038f731eee399c7bf84090442251a466c41d117a23447408e8308062332468c207117a08848118409119b27ac30789e8917b255c4ac860d128d226600480750be6004c2f4820706aa093c0ac83a906ba08bc45e89ed0d0226a44ad8059086d222e382838b0a4207ba437d039207e112481a486b854640fa42ecf8104923b52427d1f5209241cc2738f7c909325bc09988f890731ee43c781ba901b00242f4800f07e203047858f1309ce3b723f8c31304611fbe1d587e9875208c2323c35d051a093a251c4a30c8d1f1e2b787bd8652273a3d4c499084e11ca3a6c74d139d1e6e19190d28f273b9c2248eea8eeb0a4c325477386463c1a3aec5e900120fc44e4875d0ea217ac7894771835e24ba3aec9d90c4227223adc60502091d464ec89d70cb627323a6c1b112391c8e0d989c88ddb27cc09488de8d9f0224045896a8d8b01240ca468d865606e2336c32b0dc91916004800f01764a2c06045eba09a112c83345df86fa2d322edc2071eda3e5c1678fa68bab17cc00980090bd2081c2e7854512de15242a3854b0a2614444ba83ff12ce232c175849112c617541018075051e08c41d0830d03e6068c4b08685122a197c09681691ed9175610382331272184c02d85739d363b0c1688ea889f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf641af8c7d132a080463985870b9e02fc25a8337233a106402486a9156a1eac43f87ba8f570d441ab8c0b05fa173c6608197024629c23c4c35106ae302c17e835f18fa26541008c730b0e173c05f84b506b62f8c1d48337073e1e24430877d0f561a7c34589a1156a26ac43f87d9030a0a9c0918677035a2f0c0248275044a082416882e7186d26ae1a8835f18fa161c19b87bb8f761bc24d0c12d032e0ab402487db084620d41e384ec8f13161c8eb87890de1265625a87c18a8e036a2b1c57d18e502fe25a835106be31f41ab8c0b0752196432e866118f631b42a786b107b2036c28c850080e30d441ab8c0b066e0d6c5f18c5b06be31f43108071156a0bec0248591075202fc52c806f178609d42b186590dea21fc44087d90f820ab41258123106302140e54563a10219743308c7b0ac631b205fc62104ee02fa252c053049501c6024807100da2f0c52c8275094a02fe04680be8f770d443c4c6b90b5e31fa354c3a9029a06a428f85028d1b0d342dfc37b01a50ce68aa91650f120a6c26486610d850cb68b683350ed10c4600f80231c95093674387bb1d0103ce19685ad065a0c541858317067223541268aa701e509362a984af01b503ce188830b0672264418b88d5065a0934079801300120c5403c84370312036c25984b10b7d0ce6196824d01e600242f4831506220c5c2a480db092e12cc25784b1095a0ce447783ed067a1a3445189a50d5218444ca46a984f6081c74d8831041625ea346ce7f002600241038e7d086e0b3c0af8e6f0a42140219eca93067a224a16bc2d305ad16ee10385bb1cfd0cb6346832d01e600241038315062e1aa44d08e7c8d530c5c19680f300120c5435489a180f2154c77a80db0d5a17bc38986348d5b0ec432546a98d1a17fc744434b8d520d2a13ec27d04ea25ca1cac0130012003c1ca46a9840e16ec16c8eaa8d1b0cb42a480db065a0124356824d01e6081c18a830b062e0ea41d092190d521a3402d8aa7052a2aea346c0130012003c1d483a10d1a2352356c049065a09340798311062e234c02d89950aa6036c354c5530d5a148c210432d849a0c4418b86a9065a234c4ef805b114612f44ca46a9862e0c5447786a8906344fc062883091df002403984bd00f10cb647784bd062e0c2c18a824d114a175c07980130012081c00783a907421ab490c83cf052a0cb44538055037123be18b830b062a093445285d701e6081c1d483a10d5a486414a88ef00b62a4c4e284bf1a2e0cb2477c0130012003c46d81b900b20cb444984bf1a2d229646a8aa700aa12f445246a98d52175c07986910d591c364dd91bf11491aa62f980090bd2003c2f783a9076218d425f84b7097635cc127843d07da02f47428ac71d0228d4725424d81e609342a486ac8d4f16bc31a43398bae1ab2126c33906220c5449e8317118e03cc00482ef07520ec435486a708da12cc25784b1095a125c039889b128e255c2e084370a8209fc1268123010a323a353c6a9062a002418b83a907421a9c4778079097a036c4d0870d0b5216dc1968a6e93431aa4353831700120c544778079097a036c4a78311127a231c185894101e617cc009800f0bde257429185270b62169420c8913088225540b48fdd084e252c52f83d912b61b740af89510d7204b47b848ef8d4e1aa419c8311062a24f40798013001217a418b83b1086e057c0ac869111de036c08c85230a3202b421083ed0a0123be2f788bf897e18d2353c3150d520ce400485e906160c5c039869111c21a9c2d880db096e12ec1f683ff158e251a353c89b001201cc4a788c71282004c007818b1226039c0b480cb1cb50ce618a8317118e0c4449e830b07520e8419c88b70d4e22fc25d869111c317bc31a48bf918e22dc4a080090bd20ffc4a38057113612e41f68ac9052a2aca353c54901e61ab219cc54901e61ab418b830b062a152406d85970092231c4a083b10d16148c34885b108422574489894706e205a402b889b022e031495340f3862a0c5c35580f30672231c353846d116f12cc257889b0f03015c4a346a781e61aac2d680db09660ce418a80f314fa0ea41d884b1095a093c2e0c94b12ae226c004800f017a24e4046861f1cad0ce60798a7d0d4e1aac185846d096612bc258833915262a3c2dfca93135e26ec3088e888b770b4c1678ea088db16b406d434b9cfe0b4473c433f840e3a3c73e8ac705a226ba19cc0f3095a12cc18b89bf11bd03ce53e86a70d5619642f985e9062a0c44185831705de0e8407985970b7216ec06d88e1067e24f44a7859f0b3225744aa871706fe1b2c35b89450d0e256c19c84cd0eaa1bc4295816510fe30b466085030246064a19fc6ab01e6165c06d85c10b7e16e435386590be617a4188830b05de0e841a589911336167c2cc89ab13421c5c1bf86cb0d6e264c34389a906ca0cfc26686f10a5622141ff8807097a09ec451434b87420c5c1858311062a1a9c53e80f311c21aac2cb80db075222fc236859f069511b673f89b3052a0cac4e5434b94fa0c2c18a86a701e61aac2cb80db05de0c5c18888e1117e39fc2de85bb001e17bc2cc88ef097a12d445b834b087a09ec09181970f021d1c07d846d1d0923be079859906160c5435386ab0b2e036c1d08317062229f447088bf07fe2a3c2f985e9136e270438b852b0d96239e2668686917f) (ReplayFast.packedGroup 6 0x30dc0c18c7282230d440388c53009a29641d5835718160d7c63e835b17c6014c05f8ab501f6046402482fb00c2065a07dc2fb03f61c7419b83ab073e125c25c818501f6316c44181490b222e342e691d30556044406e8bfb06da0dd461b815518fd0aae2e88049020e06540b281f28293220c0fb871d066e0bec1ce837706de0dcc63f8c3717f635f4631849b029205561d483370ba2175c25c8c5b0b2218840aa86f518f6196434986b082930cdc0a4419d83ee014c1a8804d14b201c4629835f18fa0d5c6058337030a02fc55a82fb0291061638e84970972172442141498a8a036c19a85ad0b5e31cc6318c7f0b0e126c39240fb8e3a125c25c85c90355018609181ca80a70d440268a5900e2314c4ea89d3075214dc2a08ab5029a05ec0d68061002e026c0e5404d86a201c46298053010a013429c854118da2ad405fc14d039501361a8835b17c6014c0468c5b010a01c462984a904ee07f41af8c7d0e3a0d5c60583a9066e0e7c0268c6d0292061405f85cf033a161c421883d11061d1c07d82ab18c616d42f085b3171a1bc463f87450cb2197434586b118f50aae06585b1171906762d28c72817f0ea41a8807118a601346368185073e0d5c605835f18fa014c1ad8be3011a316c13b80bf033a318c63d865d0d520aaa0c2c057030a154455a42ab85fa12a407d876301ea0d9c573419d873e0d4419b835b06be0d5c605807118a6014c5f1808d18b601346368c7d017e318c13b86a909520ea42a7818501f610cc0fe871d093231fc59c8695186e0bc41b8839c830b015c3c487ba82ab1c74421888310d20cdc1cf82fd0cba2b9c0d586f10d161c0435b871718fd05262cb808718c602fe25683b2810f165c4e985a10b322e3463981cb08e205543f5404d866e0d441af8c7d03fa01c462984a906b62f8c029808d18b60d5c60586610ac62ad42b08123029206742c68087010a09dc38e839f055a061415582f118f6155c25286f11106210c05f80c5053a03ec3e9804d0e75129625481fd0d6e13ac3f68a8509da0f1c14e84650fa6129439d804d01f513ae2cb886101b612b463141498b1a1c743ed87d9106a210c43f814909d5158e33082fb00ae04b40cb877d15420ab22b0c83100a502962568a8680a70d440388c5309520d6c5f1827703fa0d7c63e871d06ae302c19b80a50ec21d8c219874723ae03d42b1867900a631b42c68661028e20f437886210b2e1adc62d886118c612b406d8561156a155c63d82fd0c161a8a2b0c12d0ac121862cb85a10b3e16645c68c7f18e6222c2be467987520cdc29b8541156a06a4223817f186e2e34178836f0739014e2b180a50ec2014c3a3835100e2314c254835b17c609dc0fe835f18fa1c7419b81cb0cf220f42cb824b0c42316c2a280db0b2e0adc2568c630b321f062388c728cf3158c0e5835106be31f42c3859118e6316c2a284cd0cf11eee0248057035a2ad233cc50308b60cd2335c9d513a60bc417d82fd186e2ad463d8ff10cf117262c88c5a8ac312a42b04563814a0d440388c5309520d6c5f1827706be31f41ab8c0b066e048c0ce8c6d029a2ad42a0856185f637920cec761150a475c3a384a903fa1c7429c858d0cc213ac41e81498de2130c2cb86b70ac2158a052c35100e2314c254835b17c609dc1af8c7d01fa015c55a85c9039205240a6819d18da029462d45c986a20d5c605835f18fa172463d82fd00e2314c29f84a906b62f8c13b80fd00ae2ad402480f9018a0ea419b839f035a173c2a88c6d0b1a19ac62984a9019603243928c6317f61eae3198c7e833b0d441ab8c0b06be31f42e48c7b0cba0bf40388c530a7e12a41ad8be304ee03f402b8ab501f207f438e839f024607240a68c6d0d121634252819d0b2e210c3f68869150a1a8c20484ec833b031406d81f1033a2e340ea8ee0894b031425245c986a201c462984a906b62f8c13b80fd00ae2ad402480f9018a07f41af8c7d0e3a0d5c605839f0aae2a5c09181c90292053463685390b1a19840528c5b017e1fb454284ed078e1194252c5d1095a07c463180cb171902fe2cb80db03e212b45c685a118c50296221862107920fac785407186b60d445f1835f18fa0cdc1cf80a518b6188405f85c900e2174425784bd18c6296413b808d094a1d8407c86a9818a032c335c1f1171912661d486bc80e30d4405f80a50b9201c429b835f18fa0d6c5f18c5b0c420eac06d85ad0b4a16bc6318c7318fe1b8c21386b9226a02c408c8f17011a296205fc351017e126463184af0f81126605f835106be31f41ad8be3014a316c31085910e3a0d5c60583a9066e1264038866b0d52051c37a87e318da196463d854d0d691e260a68ab48d53126444088830e8e210c2d0859f171a31fc2a380db1b4a12f40628a5904ee023407c466b86a20ea41d581fd03f6296455a84bd023215540e481ac817f0d441af8c7d014a316c2c8871d0b2e19ac44185ad0b6202fa335c5cf06a20d7c63e835b17c6029462d86210b220d5c60583a9066e1bd43f186590d6a31ea2f0c5cf0ba205442f08c7f071b1ae463940bf98c62e3424c866a814b02941a8835f18fa26541008c730b0e173c2cb80bf07520cdc2d885af171a31fc1bb86b90de221e4443838c814b26541a883a918f61aa429d854318da2ad41ec80a50a3605347ac46a986a231ec1a8878918da)) (q (ReplayFast.packedGroup 6 0x199c1e183bf08ba0f14418881d0fd60f048258819158d20c63388500903b152459687eb0cce0f041df84190016206c32582870526086403b87c29037254c1e4894c90330efc1e08407081241123f6c9a313a20a544dc47758eea01da3f5c66707820efc2a48419138e192c146828712d208ec4c146a58d4a376209bc00b00f224244f288e513ea267c4a988b500b604da3edc35914591ace2448d4c8ccf199c3ed80f30a921acc38980da8fc71f0c4f147db8cce152406d85ad153d1f66093812913391f5e14882308f9303cc59c47c38f822b1c204840520b11f06740904b0442408a099ce6702662c8c0968a72826704cc53545398a72150454e46ad8ce22b42337c3150461199e32583ab0dfa1ab4333866f15211eee7d08fa709be3e7237dc4371dde088477146ad8c960eac37d46678f761ab435786670bea192c1d588668f7719bc32583b10d5d1eb610085a5005e116c1db47ab8ba2175c296478b8a32345c3c4c4b701b51df622a80da8ac7186405a8a8922da12bc2b14763822e13b414782188ec30cd421c474989e63cfa368c477185914f632886d111cd0e4e29e83928e8f103406d4745895e12f407347258332062a02fc92300bd1c0603f8459087d157e2af83fe8deb001412244ed896613b2170c71505c23262379c50b01b51afe10d8c150431093600f824d062201fc74286bf1d0e21f473f46bf803e3a242fe8e830a3a17ec74746ab83aa2312126c01f2362006401283c7049a480c741424d840e0f0400b811d04991aa62248cc4870b16942bf426584ca2cec1c28b448d37398c72d80651cbd1a4e1e18c008cf3195c1e291768cd719ac0128023003e3922335c66b1cda006c76b466b80420074728460b8bae4652196cc2d0659181e2d5857c8bc30a0412745d98b5645f216bc27506820e72036c06d05ad0cc603f833086670d3419945c98b5a0eda2dec07f065d16e622c82528b2f18643d145638c3208a41ec8575087d15861cf83ab04d513f632786ab09fa2aa22afc5ad0941154628680da89f707543c544ed81c22c3a11bc28304d60e8411b44eb860a0b9c1cf82b4894b1c2c30a8d171a9a19246c744a180620fb41f784ad03f1126636980db097618d222fc07900e612f420c445394fe11466b8815e886718e40a486348817156450c43df87560ec415a43cb8bfa441c2fd852922290e968d4815a87370e9426b43998a96056a1c6c10701cd0da6303850282bb2abc0ae43678aee135a16bc2851bb5026e1c5809a855b1c2c30a863685571c741b4913c855321c43e4825c84970c4c117422586de16840f3419d80ae0bd42a08194830b10441ff4183955a0b5c7b441558bee1944649414987121c5a0a3c5990d7d051622f8244826f022c0938e4880c344ec3418060822305fc0f740fb8ce21ac206cc53b148d035e0fb849f019602fe2d083de814f0a7c34d84d90cbe1a241e481331f6d026e2db81ee8127009c03e87d706b602ea043c6910d5d01c63488b3880c312ac27d4053a0b60924774404d86be0d5c1ad83510756302c4e98c7d17c601c4629804d14b2014c6368661010e01843108c5b09720aa42329013022a00ac16283ef0bee49f4059905c80c30d441ab8c0b06be31f41ad8be300e2314c0268a5900a631b4043858d0a721c744ea89d3066e0eac1cf814710fe220c44291d70f5a018425c82a9022a024c04d8c630936210c2cb85a1171a072c06b85d903dd026e6be80df17f62e341b9826f100e157c17c8ab500d62f0a049c04903ee07ec1cc839b01262e3455a8c3701ba01ac5fd8bc304160892030cc7d18da051c43f883317c6314c04386610b1a14e462d83c900c213b2043c085015a316c310840b1036051a029c351009a29640388c5306b62f8c1af8c7d06ae302c19b805301360e6c1378bfb010e021405681c918b6188425080a7171a02fc2d085a30f56318a05fc5910e3a210c3f6888310321bd43f184530cb231ec1e3854f0a11029e1a8807118a6013452c8087015a316c250835f18fa0d6c5f186210b22026c1378bfb0736014c38e8337073e029c06e884303e2369444185ab18fe0e343794087873e0d440268a5906b62f8c04d826f17f635f4631808700e2314c24d827517860e3c1cd805306be31f438e89d513a60d5c60583370756151405f81150232036c19a80d900c616bc639801718fe161c0a284cf0d72210c28288830cb21bc205fc3a9066e12e40c28c5b111e220c2c886210dea1f8c32c8c7b0d621264345887118fd026e1a8804d14b20e7c04d8597017e021c63184b3076502fe04d85bd0b720d440268a5906b62f8c1af8c7d066e02140568c5b0c42044440e8451084a029c5c6859d0f81029e1a8804d14b2165c1cf81f102060eca04dc05309b20d440268a5900e2314c1af8c7d0e3a0d6c5f18357181606fc19b80bf010a026c05380ad039219ac62d85910c42128407d8111103a210c2298d5f079604dc0db411198b618843e1824a81f718842c8871d03ee1c9442187ed0356220c40c83730de611442b78748817f014c1a8804d14b201c4629835b17c60d7c63e8357181602fc55a80fb171a06740a440fb87560d440268a5906ae302c1af8c7d06b62f8c0388c5300a602fc55a80fb0232045417d81fb0e3a27544e9833701be035c06e8c6317f6126c08891e519820e7441d836d0b0e) (ReplayFast.packedGroup 6 0x23821a6ca7902fe17bc00781670b62151c06d84b5087a12ec2f980090bd2081c44a80f30fb627b405e8a87057213a47e182b30cea1b3c1a683f10dbe1a4420d8a77120e24bc77887670c4229ca483c9071cad2a1e004800f0b62151c06d84b502ce12ec2f789ed017a29e40bf843d150e1c4431a48958b62151c06d84b502ce00240078895017a27b68d78355145a07c244aca7902fe17bc00781670b62151c06d84b5087a12ec2f985e90c6a0e2c54382b9112a19fc2388b4d1b41225612885b10a8e036c25a85ef001e059c21e8a7902fe12ec31a838b150e072c36782b91a2e17cc00980090bd219ec36584d707e22964551830d082624bc7788a7d120e27b409488f500aa2252543c5f3002600242f783a514be11c46d08cf10dc92a1633d815a925f094446588df14f6224a3ecc92f0fb223ea53ec2070e96217449c4a7b811a1e4c7784a798b62059c0078667178929ce02a88ac88c7002400784b90172118a538c47f07fd29be2f485f30a8a14442868685109d29ae37e86de94bf004c004832b06a20d340ac484f840e08cc00485e907de213c4f1887f12a129662f985e905720acc37b867e949f230446580891125176e32f85da948f07f40fd8892946b18ac0744a2d801e0a2c14080e89433003c2f782611ac5283e49e876710d51f6649787d911a528361038be6941327d43c0c33d11361e0446349f5886e264c1918e7e93df081c5649219128d08ee1038d83139a25bc11d898893db238c4a88055116527ae103884f12a228144c48a030c1e40ac12d8f3693ab002403c88c7128e22f444d80571d1123360048079040e0cf446689ba91d323a4465861d11d926a64ea894a920f394c1238e588b2b03cc1778907140e28142ca865d038924be4978a9911c51e9e00780090172258447d89a51352228c044861d1de11b3e3d386cf12d527a62f985ef039e1bdc1a886de93cf00242578075040e08cc45b833d1d1122de2578009096601dc45b88c693cb081c1c1917893c30e0c524461193c2283430889ea93c3183c30989e8916f12b445b85c08a6b015429a49df840e08cc3678ef113aa1d2c4ef812791f2258409388ca93bf17bc007843d0ee63bac30f8427140127564ab861f12711b3e3d386cf11f1271e47c8965036625c24e0c00f001202e43d38eeb0ee615ac776477393ee273c504861f0ee51e9e4e080890f4d270644a808d120926fe00485e907e221fc45449bb9d36181475949b98bd2110c004820707da01dc43f89e9135e27b44c0861b041640b23d3c6cf1159188631087a68d9f1b3c048889e936f227c02b88ca80d7081c147806b045d26ae07e827f04e2262a4d1c08d0c3e070a4d0c009040e0c4c03a82328f4f25cc30d89768d4718ac0748da4813b027435142a7854e187c4e484b513890a9e19d827f03fa0a543d38aa1054d1e9630787a4932f181478148218c26432a394c2070bde12cc484863885930b2439447a98f521614410498f8902003c2f780e9097e18e2084c481001e098408480e8871b081c0078283045e0e341354917931e245c0668896931f033c06588a092d303cc4b44983801212fc25d807692d3081c3eb410f801217bc38880d30c92043c31c84af00ed254e1038ff304b63c9a4a6c4b907d9252600780e5096603b24a1c4b70c7116462c6859113e524fe2eb8009001e17bc281862f08aa10f2491c9ad035e23f2484c28504d523de38780da91cf00241038ec68443081c7378fd504423f823f1c5e90be61a1400483ef040e213c3f148e58e160b9a46ec2071e6e088479548c98be617a41ab82b3189a0ad2462ca8d1ef122d61868cd0915f081c455c37b0ac20caa44ec2cf20612216323863690cf081c433488381e61ad2310c61f0c42283a435cf8110d6420227fc4ff13091f0e10389570f8627a227fc95f114213fc4c747718902036a3a6c74d03661dc2440c7210e3e283243fc2070f8521e61c4837b0dbd202e2d5880a90cf0de41734861838239523a5ca7b1ccd1c0e2d1874b0e0520f62d280da900b169c54d43fb8e7e20141fd48358c3215dc21c48339d96092479c48319de60a8c76a481d949e0ca441c481ba4a63fb240ccfef078217f47f64775a29a408a359c5d10c2e1aca352c07d01fe3d1a337c2070782050400b466781ce463407444298bee10a22c9caed1521155e7f28fd705463d9a2a9c55317d60d04612455386920d145ec43a7968a08c217dcfb91f9e3ea40328f6e831315f421c4137826e06242c6858f1655062609b8b270b2a325209bc58b0b22164c598413387820f0c06f849480b3037467a400b8eea0d4c0058315052219bc5a380d280171f6c3338015001620640c485530aae0f0c1df845d172a004403c8059052604646df80c080b320642ab85530cce002c03c87db002a06242a7877506a60f0c1df845d172a004405e8059175a04dc09983a70d4a0bea1d3c00b00f20f141df881d0cb2213a17dc30b075a1abc10c8659103624fc44e88c911ee0bec1d348198eea206415d481d8436206c49f889d1286232447b82f1074f015c1d3481b877e0f043e140598016004405e8077002a0efc1e0815f175a04dc099881b07922b1c02c88ae8267002c00a815f00ee265c4a488ab0266015446e481981b6199c2f6870f0fd716b46a647758cce0efc2a48b2d0782106400587750a92))) (q (q (ReplayFast.packedGroup 6 0xd5c0ab80f701e615243ed80db0bbe1b7c1c58da50212034a0abc35702ae365207bc1c3040e002403a817504661e0407e8357158617cc00780f707420e8c1c582b50d3227a48d780bd1b1e07444a088bd0ae503de00481c3040e01d40ba823301fa0d5c56185b10be6003c2f7819d0bbe073c6ca81ef03e21b7c373808502460594062835501b614dc51980f7088a191c54f8805017903de3c088c7128e226c0c884a910c603da1aac009040e01d411987811cfe11c422289470a720d52238c009001e12dc32380bc888b081c004807504660cfe3c081d18c223a220cec0090bd2070c1f7820700ea08cc3c08ac30b6206745198a2503de39fc290833e833b070c2d8819d144a11c20cec0090bd2070c1f7820700ea08cc3c08e7f033a14dc07e817506ae070c0048075158616c40e880d31d1211143148a1903e111163088355840e08cc463894112b222f4181853c83a3081c0048075046614dc2eb85e9001e0ec417784fd06aa192c0e880bd08861114463894112b222f429ec2c91d351116103874b0c223ab42228ebc833b175c07e817506ae070c56185b107be33c415a8355061a073c0f7864b033a144c4668766867b081c7668ecf05a23b4a0cec5b1001e02140f781f10a2a03140ce8629146906760048075033a0cf430885730e1911c6385852a845f002403a8207098208cc45b861113cd05d607e817506be16c42f980130012003c2f78dbf051a073c55783b3045e0e2c373847108ae46bc05e422f82ea03f41af86fd0b6205d400980fd06be073c6df8aaf0766070c0f88a710a8a2b0c2f984f70ce22c0c295417581fa070c2f985e90bde05d42a2822f0d0203cc14686bd0dbd0a361be8a5f233d08be2d8854501b617cc00485e90bde08bc14686dd0dca0e2c52f428d8a8a14f2117c5450be600242f485ef0396467c28486e50f5a0fb20bac00900ea17cc00985e9040e057c3438d95233e0eac1d4822f141103f60e180090b6217cc00985e9001e03f405d80b902ea056433a867b0d0e1a8c1468d8e8d471f64004801302b20d1a33dc5f30bd217bc2a280db08b62cd47ac8681099a03cc35e86dc8ceb05d4007800901fa02e405d808503862b0c2d885ef0c8e0d74127826d05120a0433a83b3095a18e233ac0090026056403a82070fb21d2c463894112ae251c44d853905ea129c6f24175801e002407e80b90176070c00981750dd21f6c44c8a11150a13a2153c5f3002600242f482a682eb16c42f98013001217a42f785df0dbe1b946d2817501b60cd42a482a782b619fc15c4175895a28b41aa40fd838616c42f98013001217a42f781750bbe03f415c83a50a8a036c15386e50a7b1334238850108aa0fb2153c17519e203f60ba81c3001203f41218ac3002617a400785ef0a7a1f6c33d82a707de056c2748d8f0c961b3c258885d1de210f43c986ed120914f62d881750bbe070c56185f30bd2003c2f786df0dca369429e86750cfe0cd423884b1096e10f233ac54901b618ac4c7453d854e1a44651417581fa004c004815902ea106e3ec885c868f049c0798c5c82eb05d40e18ac30a8a0d1c44182a6868f16c42a280db02ea0024009815903862b0c2f985e90bde0a9c079867116721a4436f86dd0a7a24fc23841758012004c0ac81c30b6217cc2f4800f0bde0d1c2a280db096212dc21e83ed02ea11c4284841b0d021bdc6f686a30dcd106e2f7800f0b62151406d84b7096210f423885f30ce21b9436e8a351c5d0d1e3ec80090026056442e80fc824f002403a820711e61d2c4ea40fd84a203f40e1800900ea2b0c2d8801312c6259c44f88f9136e0bd42a084a9024e23cc49c827b068e048c1d28c8f0a8a1b3c06d84b70e4e0a9a1a3c93912ce0ae4733812912de19d44ba861310c1049e009800902b2049c73340fd83862b0c46a80fd04a2232a07ec8db112612a4460800900ea291c04488f3118e0cf41798cdd01f90b2616782d123cd03f6103834704ee022407e8e4d0592393a1a6c9bd0c2626ba0cec207001201d41198941128e231c44d88bd12ae015c4288e9b1d52215416791e503390a9e103800900ea08cc12882a7128e231c49c889b117a23d402b80891ca90a9e128800900ea081c19e827d1cfe392c52786111d363b04124897512ce25cc4b184a705a20ee20e1ca8f112a27b42d8854701b612ec4708881069a29e40bf85ef001e059c25a843d092e100456185f30bd2106c6f686e50dce0e2c6d280c501d22d7c37e86cf138e19643428eeb13821dcc2798a011432070c45d80d30f260bbc4d882a71331106e004801302b216c42a380db096a12ec0b385f30bd2081c1d583a9083629dc12886cf14fa049c39183530d021e9c37d8a0e8e4709443678009002605644ef87730e462412547c89513da17cc2f781cf232e311a546c013001246a244ac9ed11c20d3453c817f0bde003c0b385b10a8e036c25a843d0be6004c00485e9112a1b2c3408a8d08e246a2546c2510bde003c0b3843d002600242f486cf02b22a341f887d910ba3b6476b8edd089225aa546c4cd168522ee52388bb112622c445685430b321ea20e1ca01038622c421388ac9403280421389f8950f159431c4a7384e609fc45049ed8012003c2d8854701b612d405e80bb06b612ec0b385ef049e0a0431c48e181e6151c35e88958b62151c06d84bb02ce) (ReplayFast.packedGroup 6 0x1514284850507da13340ff878b05d6146c06d84b9096e06ca222c009088e01e421386c9040e111449e8959118e2544096865f1f2e18147e04445888e081c3a587d91b7e36540f683a911c9109e1038a250a22144c175441b801217a41f780790fb223421d9c32b067d0e2e06d83b30a9611421bec5a303cd0cce2f982070bde0f7c18284eb06660ad434b83590dbd0d864188ee486ab0ae44cc89b10bb627ea087c9c306aa043a1a2c0130a96062c1a2435d922a032444f435593022634306898a868b15142a580090026056c15c87d90a92081c1018a6f0e9604a44a043438a8e12f406d433f8be617bc2d28b408517002400780c101da06743678eca849f003c076800901821dac0ce86cf0679060e2a4854b0d32062c7c240f7859e05aa055c5ef01ee02ac0b38547097a036c2d7833f0385045e48d89b3019e25f2055c0f7051602ac08b88e70752093a094c1831f52180c7c4411784a203dc055810d01fe17bc2a580db0b5a070c1a186470c7103e606d80af8b5a1a9a055c2070466094407b80f909da0d0c0818009015e17a41f680ab002617bc08b88f5128e252c1a28b5b0b5e036c2a285490a96056c4a8828d118e04a41e48fb2868b094407b80f909da0d0c081828b0c95045e07b84ed06860944081828b0c96094407b8103015602bc0098009040e17bc5ad85af01b615142a5815b068903e607b80f904a203dc05580af00b2004c0048207001e252407685ad01b615142a5815b11e6045c1a2c74b0c8a1f6208bc0090026056c2f483ed11ea25444638947129604a41e48fb31cda101c2488fac81f30a2c2f7841f022e12cc31c40f780b2003c07b825901ca03e42a380090a9601d42eb854911e61e041a28355172a0a321aac25b1cc90d1607c854b0a8e002403a88f30f0215241038e9b051a03e42eb8b94851b184445e40f781f2151c004854b00ea152402c800f11e603dc1a2828d055e184431680e706850d1607c854b0a8e002403a88f30f023a2207bc0f90a8e1524004854b00ea23cc02c800f08ce039c1a1893b122e0abc07b43438be6081c2f7856510f21c4419fc6470c690abe4c0898d0c2624ea146c94f127618b445e410f931622844c28a7309461a0c4d540f9821e191c02c8207001e17bc07c828904620e844d08167051903e607c810f06ba191c12880590be6004c0048207001e17bc8d782a70aca18e431b82ad02ce1b2c0a88077144a12b437080bb09ae3654356814d0c221e0464e8ec2854f039c0eec4930ee103e6087835d0c8e0944042889b0bc2255c255827f00b2244c35b893b019203e43af888703ba1b343658343128907760ee895c821f0944004800f0386036c08784b71ba2333a087c1c301b60164103800f0bde46bc08784ad051b039c54341ed8be617bc80f86de821f016400782510386002405d835b049e0a040728289076209b48d780db010a004c10385ef0d6e18e431b82ad02ce11f408782e7167214cc464818b035a053414689bf03da26e449280c913090a36489889b1276256c4a58957127a03241a2861b1439087628880da83db184407b41c38be617bc2d28acc8367081c119833f13a9067648b8929116203244c34191923a229c064897e820325140d788f481ef237473240a78bae0664209852c80b3040405380f70bde01647e94101814e040440580f70b6217cc004800f0bde12cc06d8113178a01640f88da503da143c1cf86df1b2a201444280c082eb278c5018553133a281430685948227036c2a5811282af1eec27184e721a9044e08a8113051e080a09ec2071211040605385b10be617bc0f88da506fa1b9a053c0f70b6200242f4800f0bde037c0ab85d70a8e0edc0ba813d0d96110422e80f701be17bc0078175027a1b2c22086cd02ae152c2a380a708ea16c400485e90bae0edc2a28207046604044a3894f12a225144a589550792109c3cd410182ae152c2a380a708ea03dc06f8175020204f40c885b1071628cc1ff85490a8a1f8c1ac8d950c8906461c5854b0a8a004c004815b02be072406982af19e104f605385b102ae05d41c58a330a96151407b80df0be6004c004800f0bde04f40ad828d015a37cc372413d82ae15142f985490bd219fc2a58547014e11d42d88175071628cc07b80df07fe213a053c5b102ae152c2eb80f701ba2b0c00480a723d604f4145820307520e9a053c1570a8a17cc2a485e9032219fc2d881750a8e00242eb83b70a9603dc06f8013001e17bc0ce83a908a20ae454687d906c21b64220813f10ba471c4b3896f12ea23e40538960833b055c2a285f30a9217a40c8867f0b6205d41c58a330a8e00242eb83b70a9614dc5618013040e1adc0e7815b054e06740d988cb12c625dc4b7897511f2258417a865d1b060b4410e41b382ae151400485490322004c2a581cf02b60a9c20d419d802600240ad82a70fb23dd20c8c19101ee037c2f781570a8e152c06e863911ce1a820c8c0f702ae151c2d880090bd2175c1db80df0bde003c0ba86cb08821b341c58a330a9615242a280dd158617cc00983b10752046409e8203061a057c3428a8d04761f647ba809b0d7614540c882d11f9615ac7e7419191fa06cc4d6417581ee037c06e8a3c82af03dc06e85b1131e036a07bc5b101ee152c06d817f001e2f14240866681fb1a4429940f78b6217cc2f780fd02ea)) (q (ReplayFast.packedGroup 6 0x464c64c4193801e01640048013027e01e4189806b054e056c2f985ef10ce064c36e8353065622bc1d183a68327081c3aa8175833208ca0adc0130012056c0b0830f19a104fe2a28398821f043c0934129822601d2093c079040e1fbc2134117a27e1f5a087c013001e016419f8079015600242f482070d6e1c443858a49010e036c29b85450a92152c2a383ef0316056c084810f022e0d1c11981290c66049c09f832f0a16125209fc23b0c060bea093c3a9057200242f483ef0d4a1234248813f0a621bf409381748253081c03c833f00b202ac388870b010e036c2a485e90a8e045c119854b0012004c2a2815b02120ae452483470316043c1f78537001e17cc2f786b71f0a18e419784d704d61b2c23a8175027e049e1aa81b3123223ec0d78992822f0cfc02c80ab00f21c44385808701b615140098a490a96062c004815b001e081c314862b01da049c0948116824f3c7c3018f18821f328403c4109851e0a4409340878012081c00785ef092e175c08083ab076219240848283051e021c31c80b90466059c256847d0092239c36785330dfa06640878ec910ba0d72080c5d7012f29240098207001e17bc650831303160c7c512853280f302ac02c85f3002600242f786b700f20ae4199809703260ad4668833706ae0d6437286df0e16021c145854b02a6036c080892b122624d448d89370a76163432d82f3049e071430789328203125c491824f02020dbc0fb831905e60cec13a827d0f4a25ca13ac1f704ea1cac5c083450c1e17121a2c90f035e274a127c6290c5612dc127433b922206bc4eb43198e3a1c7c50a428b83161d54228419380f2025c15c812306660f7c02c80130012081c00785ef07420bbc079830f06f2062c101828b063e0c640c98941069a23545538e9b0c063b0a0c9c1f701560dbc1a0894712722564463853f0e3e05a40c991e5068a0e741a4833b12b61b344a2434584f209bc4ab862b12750d0610382210b7605a490c88eb11b60b4c16788208633004c187818b12260c6448d431f82ce151c1a180db01ce12ec9444319861e230c490822100b616ea145c3a907420cac2134097857217bc2d685af067e0e2c31e83d106f6297a03cc5ef00f2059c04b85af067e070e1c580c18c7a0dec195409780f2151c0b380ab00b20024103800f0bde036c1a18497096a1d1425d83cf087a02f431a86390e22158489f86fd05ce1abc04b80c1036624944b589b113f627e44fe894b03ee0dbc1a0861d0fb906ce2f985e90c4221ac27c80d78bd63bc2060c91912c2228c4d2899b1332032c4d14097801202ac00780790686151c06d84b5017a17bc0b3843d079e38e46a4809712c2228c53d8998812f02ac03c83430a8e036c25a85ef001e059c21e84bb079e38e46a484130a02035c02c87450c7244fc10386af0ac21bf412c8009017a025c06040d78012003c05e896f116629ec4f9409781ae3bcc82790811e7603c400d844f012d035e33089268183081c21d8e8880f306cc03c83ab0762030437e81c301b6016400980090b9e15142a5834508a23652060c0790762175c3248a250d6a0c6203cc0790a962894377831900f203041d4854b073e0e2c06d81ff035a28940d986ef06f214ac20d816501560164103800f0bde12fc25b84b1054e09ac31e819d0516133436584ff01ae237472e40d79282251c4898959129e256c44d836d0a7e1c7c2c880d6851717cc00984d7029a0a2a18cc28d031b081c0c641ff801201dc4c181070e51030603c854b0bde030406987110632036c2d681fe86331c442f7842706f6066e31b816d896218f2060c1b300f20c642a58a2500b217cc2f786b707420bbc079819f03360de41d980db0a56030437e84cd0cd90306009800f065e02ac02c85f309ae365419584270d96111406084bf096e18ac14540c1801217a41f789f513de125c103800f11020a343e18463141e03043a5827d109217140b6875d10ae0cec18f8806888b002400784b1095a12cc14686cf01823bba213c5f30bde29aa1d9c165144a081c2f785ad0b5e146c31e85050fc609ac4a0891312b2257406283710d1e1c0a18cc54b144a0c641d080f306f20ecc29943798be62c0a18cc5ef0836034c2d685af03ff0cfc1bd863c80f306cc02c8013001217bc0c5831900f211442a2841b0b5a16bc19f838b0b7e18f203cc1b3063200240098059031617a41bc81ff07de034c1c5841b0a920d140f6807907fe142c24886330c5227aa03cc37903660c6406980590716004c0c5841b068a0d441af85e9001201e42eb81ff07de02ac10389f50c96283c3a5822110fe063c46d441b8be628948fe85328717070c1a9833e83db0d7c0f6431981e60c620ffc013001217a42a285090a0a28941f684cd03fe1e2c29981c31a5a0cfa1bcc5f30bde0e7c38883790a8a141426686fd0db90de61cf841a836717cc00980090bde06cc1cf83a10e220e041bc86370c7a0cfc37384b107160cd4223841b9b2a106a0d9c013001206cc2228fa3084e057a222c009040e01e45f88d0a884f15140d980130012081c7dd8159084e1404266844505ce0ea42f985ef0dfa19b20c6c18d20b108be25984ad096208ba222c78703c20d7c1954427884e17cc2f484f9088a1a5c0f6847186be1bf2222c5ef0a561b842e887ea83671b2400980090bd2081c2238079088a) (q (ReplayFast.packedGroup 6 0x27c449280cb115903e612480f8820324544b680cb113d03e62f7800f087a014c3c98eeb08d627c204bc115010f17bc07c80c1015e03140438079015601642f980090bd2081c00785ef0ba2025c68b86350ac21c441358729022e12d421e80bd020223bc2098415173a38e429981cf03321b3c274832b0d0a13340a54101822e12d410380c10ba2345c05780c500b2025c89f85ef0c6a1c44173856100f217cc00980090bd221cc093812d0a5e3adc0c58101025a03042e8800900f2345c08b84b5024e352405780c50bde18d43888729040e016404b856101561b3c004800f017a17bc21e857b0656052e77887930e9a2412096c0c10ba2002403c8d17022e12d40938d490156003c05780c50bde18d43888729017a10f41038059012e44fc1738561010e147c8c3892f039e1b3c4838ef11352088402a88a502d2225a093c41d196e38e208bc2070182174468b80af018a016404b913f0bde18d438882e70e52158403c80ab010e17cc00985e9001e0ffc0ff84c10a5614cc3e4832f1562062c23181ad0203052c0a68684818302bc04380ab02ce16b406d80090bd212b41f684b1096601dc23e8479022e002403b800f017a014c060800900ee003c05e8207128e226c2e0860501e2101c78040c1801217a41f6887f13ba29ec45440af810e02ac00485e9001e02bc0b385ad01b612cc25680bd00ee0fb423e8481018102be08080af022b12dc087c0db0b5e056419f40af8202021c02c800f0bde02bc68b80db096a12e41ff82a70f920a347aa86011ec504060438059001217a400785ef087a040450c82a7021e02bc68b863501b60d0c24b8a71020e040c1f6852b022a1f2409686cb024e24944fb81b5139104b603c85f30bd217bc3ca86e4824f01e405580590efe03cc44087c3024e187c06b4127922a25b44b3897112ea07dc2d0853f0f5104562f4800907da02ac2f7800f087a1b3408a862101ad045e49c887f12cd04562f4800907da17cc2f7894b10fe0f32087c00f00b204040768269054e12fc06d833f07160caa080c087040e17bc08080db067e02bc540837b1219040605585ef001e002410381011a2e18d431c8711227e158409e82e7017a20cc4b1833d039e1b3a080c00f001217a44c184bb097e0ffc1f680bd01833cbc4198f311cba10144b340978bde18e425f819c810f0164103800f0bde021c04b85ad01b606bc2588637050644fc11840a5864645ba04bc08700b217bc6a685ef0c6a18f4103800f035e045a043c0590026081c00785af0e221c2c51b80db010e0a0c319826b071a1d145388313031614ca043c5af01b6081c2f780870c7212ec25f89a10fad021e02c85af01b6252403c80ab0e1628dc3888013001217a4103800f02ce18a425984ad08f211f405e83ed0dc214cc0c58313010e092c06981990dee072c367809710ba3bac02980bf014a3b2a05fc025247102961038bcd0c42265a04bc96312be0d7419e4087801202ac00780bd0756073c1d5801300b228dc0c580ab00f2081c19581750d9e0eac1898009001e02f42f985e905662ce434284cd138e1d343b988f1036a23fa03cc0ab001217a400785ef00f2021c09182b9017e030408085af0e16025c06d83b1051e0a4405280b90c72059c25684790d9e0fb41b08ce5133a26643c9880c8203030405f807900b217bc093863d0b5a056a060c0bf00f201641418097024e05640ad4097817e01e402c85af0e221c2c04b40bf810e048c15c80790012081c2a2854b0a8e1f640608711020201d414780bf04d603fc0e540bf8156021c09182b90a8a152c08a8059021e040402487d9017e0cdc6ca411592c2232c096896e821f07dc0fd88c2820323cc03c40bf81821c2c03c87111492152c2a4808702460ae402c80bf123226444d388d312f60dbc0b4871f04de0daa05fc01300b2152c060870b00f21c44524818b010e048c15c85450fb2151c2a485370b9e175c0558009001e10dc03a8101065e142c0e58dbf0d4a02b418c860b017e235447688e311be0eec46740bf825a24ac4da89e313fe2624503836f02d2126c0678591017d0406147812305721f641038f850a6218a42488115046202b41d486fd10d623a4310812d13e503060438123057215142a587d902ba3652043c0870202057403c80590bde043c093815b0b5a03020aec39f03d9043e37e854b0a8a040404380790be6004c2f786df233e22d40ae4101810e01e402c8013001216bc388870b021e0ec41d48313061a040406d854502be3652087c70b00f216bc04380ab014a152c2a3810991ce23ca052c009040e003c2f780db1942192411983ab05060a3c31c8167095a11f447380bd0a660664272408780f2081c08780a5032606cc38880870a92151c19581090fd106ce02c8079021e02940c9815902b6151c2a48109040e06cc1d08230836701e402c810f02b2056c2a38193014a1524084820703d608c20cdc00900ea23ca0adc00f0bde036c0d7819b040e056a0d7c481117e0a9a0c9c0a5021e01e402c8207001e17bc2a58313010e326c15387f10c6e056e1bd8a2882b317bc2d681c2814b01e408788b50026002409f8159014a021e03c80ab00b216bc388870b010e036a052c00f001202ac03c831300d602e4009813f02b617a40c981af099a0cd43f88501079e345c05283ec835f17cc2f786dd06a6) (ReplayFast.packedGroup 6 0x9f61898dc284ef2d14413921b07460ba2131c4911a7508ee375832722f5083606a8d490a4607e40068245023a001c1198d3b16c20d4c3c3880507fa0faa0e6c54b101d035613b821520460a4c14480d5023a08340e6827d023e08541919229007a075414b823b0ef21e3c09281b684774abc13e420d85260a24106803d01aa09f408e81cd16e61f4c39d822f86462dcc0ea87d30f1e06dc3e68a95007a04920b7c1d50f1e06dc01e873b024b04940b7420d81aa130c10a926481ab0354117412b825605ba06ac0d5042a17fc81140d584fa085410682a904c60b5c11d80d524d5098e154820d090a0b5c11d80d504c50b661a98b6081ab121414982890646035414e82bf168a096415740d585260a240ea803d042a1f343e987590f1e035494b82590ab23e445a28233178e1e1a131c293051200f410a887d221a07541918262834b069467142d78552083410a82d70246048429483cb042a21f42fd848522190b5e10a81cd1ed6046c43e848520110abe01e929e8477119c106c20d04b202cc10a82190bc618e41488d732089083615782d7047620a416382db041a0a4c1448165042a09f494b82d91f210b6e41482c7042a02cc2f1800d05b615642b5844122090b6e1498289252e09f211dc165042a02cc2f1800d099615642208f9104760b661ff854705b23e141e792a485af0abc10a80b30bc6003416b82db200e441408d8441039a09f42ac83230482035c3db8eb522aa135426442db842a083480485290bf6443216bc2d7055d0b662e892a485af21f413e42af842a0abc1e5900a855f0a4c14482150166441c006824507fe0b5c13e865919620c8c16986bf057e090488a86f90f7230d43c782ae85af08543ab42af9f222c02155d1150a52402a149c29305530854059904485272b1413b821520450a2e50b849124b50a2610a8f2e850b30f4933427d842a40d213ac56b24cd073610a80b31f5a09d441f8fb8824f1c2c2f181e10f0e2cec18d825f1bee35cc09381cc84ef17fc11742758bf608ba127c60320a1092e0e980e4847715ac882413998f21db409c42338a4615ec0f0422f842a412a110c00d048908361ff85e3001a1104100843c83ff113c64141fb8706473a0f6c5ad1805002e25d800a83d700ac20881d10b920ffa0e8c62f1859070e1ba82a8836707dc155419d85ea0b720c9c0452459017e01b805e810f0d94043418d895e08ba053c5d1014d055e32c815682f301fc2b1417585f20b5a0b8c02d04190576208855e82b716dc44540bf824602fa0acc37706f904ce2da813282ab12dc22e414b89e60552096c65706cd03ee2a780fa824f0c545204117802a113208ac6151755044e0178a88821f193c861410984a20a24667406f897a01bc66c405f804a063c02f4101877e0c0207cc2c50786005c03a807f235502ae003800d01da039c055894d229d02be34c87ab0b6202b62a480da815700343a29158813b003413380ec812f169c7c54087852a0b6a03cc3870702062a02cc2070bd200242f98079010e173c2a285490a96151c34280ad00b2025c274817914b218b4135830d15060a3424882030f0226ea04bc059015a01e404385490bd2151c2eb854b09fa239c27688f30f0223cc04b405b8092015c02d84ed11e6226a02cc0ad00f217cc04385490bd2151433f86f70d0a02ac2e785470012175c1db854b0a6e004c00785ef00b2257c4c688cf13020c0c04e898508ba11942178085015e0acc09183f7114212a413b8de4815f26044678009061a080c49d82af00b63a2204ec0870a8e01644c0854b0a8a26242a485e90be601e434285cf0012175c1db82070792027452c830d04061f0449d409d810e151402c89890b16151c4c083c90a96233c2a4898d060601e432c81230726012402d88f31275016603c85f3010e15242f485450a961a142a38059061a042202cc087015602bc2ea826f01f2021c28885130012152c2e782030a9217a42f980790a8a19fc05585470a6e196402c85ef0c6e1b341ca8101051a251c4ac89570606129c04e4101840e0bac0e8805b154e0d0449040f9810e1444103851305d615242a380090a96173c10185d70c960a4c3c08adf1d120d2c1a68940815f021c2a480ad0a96175c02c8013001e02bc325829301ca182c19780f906f229b207cc3b10746021c10385d30183145417340af810e15242f485f300f21514342867f0a96016400982070bde18dc15687110d963cfc298818b060a0b9a056c0870b9e00242a580590bde02bc06080c5015a03e4101841f0c7103e60568059010e01e42a485e90be61514342867f0dee02bc2f7830d051e466406940ad8012021c2eb805900f2173c2a485e90be61514342867f0dee02bc06080c50226151c1db854b0026003c2f78259227e0a1409e81710d1a0acc388818306f2062c373813f065e15640df80ad01ae081c810886f20823f5c16c89b08183016404380790b9e15242f485f30a8a1a1405785470bae152c06040d7864620e412040c180120304101830d11cd0306103800f046603040768d33051a0ffc0c640c1840e08cc20f828d1e6d02be2a380090a96081c00780e700ea08cc3c080af033a3972057c2070a8e152411985d7012f34cc1468e88810f02ac02c80090bd2003c2f780af0182021c04b843d021e12fc25d80bd07fe0fb408080f901ae))))) (q (q (q (ReplayFast.packedGroup 6 0x43e17d849b021e32e46408c4b052a055a087c71d0cc231146598c6f05e2021c2cc85870fc21732051c11b023e02cc0038283021e19640a382230b5e028c295417b82f6305c60e865b183d05ee0bd82cd194d05ee32f8661195d051e0a3810f0cb21ac40cb811b023e059432c850701660054003800d0c66081c2d7852b0c6217d436a86c702f60aac3378157194e305c166c65d19510aae32c8507055643547b5832305463012155c56b1f5e1e64869417b995a329432d8caa821f065c08f80b305060e240698633021e1b841ff8071061e193c37b8680821f046c08f80b3000e00340e383c70b5e01c4295810f0cde43e20a3c147038e047c003800d0b5e14ac337818721ed051e18086590d620c2c0cb811f016600543198389042e081c14182590c62099c31585f50daa1b8408d811f02ca034c19b83ff02f601bc15581471f8a43ac89982a306462ca48974147859a3e7c7e58fc71ab20c8c34e8ab714b631ec61c8b8f18ea09fc0a342cd8166310c41787d516e63d0c87942ab80de034c19b80a306323dac15590d5054617ec12383231962302c5288c0d05ee0b3418e43198cb2141c43e856b02ae3d2453280cb17410c060cb811f01660a0c18085af0a563aec187c0a32216444c43e90d8861716dc133917c8603047c31983ff0dc1088e28283ee832f0e242d78716812306d45b4829516ed02362a180f5198208d4111819681130224515808d164d0226044809114c10bfe81c906300ca3f7217dcc8d1826198464842f9807e3b2a0b5c2d1064605aa174c059152108ce0138692845f1ccc39f88110ff63bea115c02f08b60faa088c5b1022108562a5883c840b0c3434641eb8a8e14b20f2c22b043102e605c80bb04860f820b7c4f509ee17e2093c15d03d502c6059845922da044c09380b10a8a103424180da824f02cc10284350659045601d80471cf9035624580da816702cc09380d5022a3f6c08f905703ca17dc82e90371f56418482c8015002617fc81285931549049e0f2811501aa17dc0068245024e41ec7f09065023e41bc92c903c824f003412281e5022a035410a812724da40e42fd85ff164210448108ac502de48a47378f2109c60074106c035101105be2949040824f049c08a816f041a17fc7ea420d824e047c174416f824e079409184c3024217ec2ff85292061049e006824503ca045406a85f7024e3f74834811f0a520a8c5b9906304661f2c2718664824f05bc006824501aa35240f28123022a17dc10a887d041a3f7c2ab92290a160be47f485fb03b6049c7f3420d823e14a42fd823283cb0454059800d1c62492491183f9048a48f42ff887d2005045608a82fb207a08bc006824520723dd408e903b0ad62b642fd85ff0f2241048108ac5041a3cb40f2904285f7048c117811502ca40f4090851d24e50ba62ff9028852f007473e422f9c660456059811520b2489c0598115045e415c82c81650bc600342fd905f052e330c5a28f3104b20c8c157824108ce1ee43c792970ab215ac2209054852f05bc06a80b30bee41742f182bf064637dc14e81a70f9e2cec3968296845f035405985f7022a41740b2816f0bc604747bc822f204a09941918b730f9e1ed4396824104b2209c5a28b3b05d20a5e37f870b0d824182117c0b323e6045606a85e31a9204542488a171a9a103c2d780da825717fc83f411581aa17dc08a812b20f617ec28e90868257045408e822f02de0a5c8fd82a302ca2f1406a85f718aa17942f184d3099e147417c82dd05f60c6c14d812b1fea298a17dc2ff08e21b92095c00105460a6c53187cd03aa2a540958b6a85f30c9c375856f0f090b7683f85fb21150a5e08a811d052e377c7bf4297822a0a5c79b85fb0a3a3cf214bc1d5054603542f1826502ca04545e285f718aa0c8c35f8b7316ca1f3c15d8b610f6a0eac1d4886d1ae60ba40d382ac845f059408a8bc501aa17dc62a84c3001a09148348f3307ea0a8c01e81d505ba08bc14b42dd82ca409c1678b630a3a0baa11dd1bd205104560068245022a08ec0ea82a99e6a09d643e8f32847704540ea8a62822b05945e2800d048a03542f285e304ea04546b983a307560cac11d82a9091e18a4934427582ca0484006824502de08ec1068233048e462211dc581054a0aec1918b8a846741d443e906a822b08cc0b28121178a003412280d51a9205bc2fb85e3022a18dc31c85b303f208ec15682dd02ca0bac09084670246003412283fd18922dd42a48b7d0c1a491461f9064847705942c082a5047609d45d082cf0e2a2de4172830b060a0c1c5d38b6d1696183c32f907a822b05945e2800d048a03540b785f7022a1604152823b059e2de416cc5d3250d08ee152902f047640ca13ac16505d60b745bc411582ca003412280d50bee17942f182a9022a18cc2bd8d40846705945e2800d048a09d416c82f9055a22ac11942f982ca0bac5bd82dd859e0b4c81842d981aa00341228275055204842f18265041a0b745cb85e50bc61b9c16c86dc85bb00341228275022a15ea13ac581054a2e920b7c16f207e490c059905b20f2003412290670bfe4ad20b7c0b320b605bc79c9079158a492a0b7c215246a40fc059905b001a2dcc19187cd0fa62a54416824520ce09d40b7923e85b7122406d42d78822285a154cd4907fe103c95242938a9611d2144c5ff2125) (ReplayFast.packedGroup 6 0x1194045c1f50b5e1aca044c1490e2e18e41d18d8e80e30c9407b4069890a089c01fc4850c2e10e400185a50311000e1108003090a016430b825707fe100401f859700d201c4044808b10ba02543dc87f9105a02641e988371da90266221844f08722fcc76d408b813213842008eed089e09240e0808a813301642cb80bf08020f543fa87f70f6a459404a8249098e3bb204ac0590b2e151c30b823d04b218e425d80928113022411080031f0101c612b8221090a04b403888348113095c02c8617007e3bc403482510b2e12141ff85470442000c7868095088620d421c85751eb2072c06d83430826022449684e11d7e3d7407881c11445022604484e120e1025612b8059007e3bc42cb822100063ed4034848507fe100478683d30fea1fec3a982c7013220cc0e08cbf012a031c0db8323207d026602c803f04ae165c11080031f6a12141ff840100d20f4c3fa8753228a3bc2034c48507fe016401f861704ae165c2a380690826024a034c48507fe01641e1803f0c2e193c2fa925b04ae09442cb85470442000c78684231b3212ec41a8439039618e431a855906fe1b2c67a806922223c247d88249014501a6335809900d209448e480351da23c7441980a3838215e41d740999ea228ec757409381b611942d28438807f12141ff85470c2e00fc36888f71a99022e011809907a501a675685fb1d6101365f487b8807f17e424283ff0c2e05140268439096a00fc6a6870f03e9013624283ff0a8e185c2ba8498807f12141ff84b504ae1192001c485009a3c3430b843d07fe10e42ba854701b612ec31a87110c721bd4001840d106a0f3c2978cf50786016436985f50d96024c13583b100fe15840e782e70316054c09b84851e1a185c21e83ff087215d42a380db097618d4388863904d60ec41e782e704da01fc2b081cf082608dc36580690db233d441a8ca3081a0d0c20085590d6e0ad432c80a3007e043c0ab8743028e022c1d7415785f23b8a0a3ca4b1462290c52682f7036500fe419803f006a39f2087caf515e62b2c57f8ae505e606ca051c0a320924724053cee700363a02051c3112392320c776844f20e1024e12f82df01a60ac433e845280d301a42b2404d8dea0164349804c8123397c12d8e9280df17fc756404d80de013400184850dea01c456083a480df013424283ff0a4a144c25a81f508450136242825707fe12d4208846480071bd4242806f073e0eac1d4800302be05842a5835106be01341ff8227096a23dc371404d890a152c30b8f0d087215d41ff80db0976104c1e786390c6a461c7d1826b0da6013410d400387520eac1cf84850c2e3c3426c854506620ffc038883508721d842ac84bb081a104c31c825904d608e410d82bf000640d46b79048800712141ff84011e1a09341ea87f50fee1fcc3da9165098e000c05180351d0d01c61ff83d900e101be37a806f090a185c1ff80910da20f643b040918dea01bc242854506620ffc2008fa509b2185c7868071106a10e43b085750976029c1e78f850c72096453f809106220f543fa87fb0fee1ed48b28093014720cc11e409386224aac04987831dc5024e26390be8123024c048904c8127435484f8f4f02d64452048c823047a092477340719b320ffa037c15f02c2152c19881ce80cf03fc049404d8d960134037806700e21a22043c303032901360438267009a085c26685d90316151453f836880df18cc10b804d04ce16a405180910cee0ffc037409184ce085c02680908147099c026821701460242033c0870c56099c0268633042e143c096830b03b6062c53f85e7040e19dc64d81ad0982019c00b808308b617e2051c283033208e2048c5d90315021e13386d70b52013410b82070bea19a41e2806f8bb235e40c5404d840e00540598197009a1b5c36985f4809b0c2c0cb86b7023e02cc00a800d02ca0a0c1c480d3066e18cc10b82070412398405185370c62099c3158ebb0bea1b54363854500e2043c0bd82ab009a01bc0438c17183a30645ff8b691836307c2c182f70b3a06cc0e2864119d9021e0068e610d6e0cdc0488ca51956310465682fd010e163444486f081230244878856b200101be1558c5f18c22e1c6028c3318ca318c63385830b3a0bc41b781c50de233b432090c6809b0aac0068e6102f614dc35b8337028e01bc2d081b50646055c0d8804d093a06ac2ad855d226101360268b1a83570aac19b8ced19022c7c61d8c7d05fa0d6c1b781ab04f22f920abcc6b18ee31cc2c68156836b02cc00390f120023d340e3846b21b2466c872406f855606d414a82cd0b32088c24e849b093e28fc0378b98859b2e9c5d48b7905fa1bc44448086852b0a545d0858d17510aae390871d0e3e3322111cced04460bf45d742958b06161c5d1422399da20ec5bf87df010d06d65c48b8b171e2e445c6858d0b321c7c0ab417b83ee378470e8e2b064615ac5c5414782f61c7c14a814703ee37841918b64828f06d40a3822319d90a5624e849b093e30440378a52844716342c38c20836b16842cc8b6c82f7308c6138b6f185e30ac2c6859903ee1c740abd1cd0de1043e2a2820902f6043c0d08238821f151429b811b023e05947e68547021e055c6138c0d036a2dba0abc1470cb6301c5b581b51841051e6078b71036a30a2087c0b3000e0fbc087865f0cba32d45d181b518e1)) (q (ReplayFast.packedGroup 6 0x81c11b878100ae016415d82071d461f1c74c40cda27e004c10380790316159417386950319015e01f807100de11f425784b3036602440198059057605ac02b82cf032a26b2037c071007e44fc0d98091001217a407e806919ea059c2d685c9021e033c0b588e711e613b43c08057069601bc604869a80e300fc03880fd00d20334087c5ad0132125207ec03f0b5a1bcc24a40cd80b20aec01f8071019a00cc1678089040e26b417585ad019f043c24a40cd807e06cc02c82bb011225fc4e7825b1e4a15bc7944071807e02442e885d7019a05ec51080fd00e1015e004807500b20aec009800f01120e440dc89c500ae229a038c091007e12cc00484af00ea12c40d9803300b20aec10388f30f020a341c88e9b1cca01c476240cd807e12c42f7863681971d6c0344091807e00cc02c82bb0be6004c00485e9040e0c8c06580cd036602444e784b3095e12b44e283ed1392033c3a688ff027a06442b08d95029a135c7a289cc827b016415d80330646033401f81b3139e032c04884b30962274c25785e9001212b41f689c9019e004c007891f0b3a1d3447f8585114e09fc39081fd092e17cc4d1896506b636540e7814d010a135c4e691db1f22136c7cc40cf807e032c04884b10bde36948be8636819b032c01f854b08f2036a065c5ad007d02462a580da80db016400785ef0ba215f48f0403f80660c8c01f80590576003c2f789cb00da10f4220809112fe085422b84b904a2229c4b280cd106502462f7800f00da110421e80590576272c01f82070ac217844b280910c6a12dc10a40918026003c02c82bb0012176448f85a9071204f42a588a7056e032c419406d827e004c0078059057600240cd891f139600fc2a5806d0b5e036c048897f019e152c06d80090bd217bc31c87f1096e12ec4a2898311ba0fb41ff8ac7138902462d78013001e002448f89cb00b244fc31581490712274c348813d071a275c0db88a680db00fc2a580590576273c4e58013001e00240cd891f0b4217cc2f789db147a0ddc89f81790c6a26b407d888f0f4201b404881a909ae05340d888fe81f7016415d89cf006617cc00982070e0e21c435c868b05a21a3c4ec8f8f13ae03ec26b406d82ca44fc103856100b20aec0ac80cb0362229c47f806d083e01ac5f88d94836f251406588dd0c1e01820cdcbc502fe00fe2f7803f02f6066c31e41ab80b216ac2bf419b8026081c2f78079147105ee02c80131b4a2aac0c54179840e17bc2b0913f075a18d201fc03f00b20aec0098009001e02240dc8179027e273a0bcc0590576272c009800f178a002448f817912fe033c2ac817b033626b40b487c71e49066e02c85ef09e105ee4e5897f019e01642f78f2902d213c44d641798ab2004c007805905762f14004891f02d626b40b48fe900b20aec3e38fdc82d7081c16c413f80b20e12048c06900b2160401982bb002600240078089139e247c048856f0ada40440388f56812302442b58f5f03aa4062048cf5b03aa4052044c323006501a602c858100660aec1038f8f0646273a01fc059001e17bc01f84410afa17bc0078069088100fe2f7800f088210f40048571007e036c3be81d709720ffc03a819b0f022b1c02c82bb1206271201fc5ef001e11042b8843d00b2175c2868088806706ac12c817902f6016400785ef0b4a15f4019842f007e03b40ad863c807f05ec0bc8033085e06ac02c85a50afa00fc26682590be6004c00485e90bde18e431e84b7042a20f40b58717073e0e8404882b5056619fc36d813e812306ac0098009038900ce2f9817900b216942be84cd002617a40048033035605ec00785ef087a059c0db80db0a96142c129809111e6239c1d4830d038b057c6ca81c481230024103820313de02420e2c7d9040e3e2412d8f1a836f003c2f78479087900fe0078549007e16942a480db04b217bc2178942835705e40bd80590576003c2f781ab0b4a071421e81cb0a920adc0db41cb8356016415d8179001e05ec2f781c5087a08044e289d7039620f425b89d30c1a40f20e5c17900b216942be82bb035625fc103850d0a1e052417589db135a1a3c82041c580b20aec0d581790b4a15f426689cd0be6004c2f48009006605ec103809702ce11e44e489c501b60f24285908d0c0a43420dbc25112ca321481f417982f6003c0bc8245036d05e60bd81b502f2016415d87bd040e15b43029092836f05ec0da817900b20aec0a390df0ada273a0dac5f30026003c2f7839a8367016472141ad801217a41f7899507e106ae1948178832b18140a3417b80b2081c810817b0b0215fc28b81898c0a40da0bdc17900b20aec3e3903882f30164103909b0bfe43fa0b5c6550aa215c426b415780fe2d7208cc617087211e416d40d588f6035201fc617087a10fc23c803e8153016433c4063851e12e405480630231054e277803e828f0c8c19490e8828b070440e40b1816200bc3494137881a0fa42568c2c821f148c10e40f18bee00bc0bc40c78cce04648a783a31b8d028e1948a13231e2c0204cc51301b5025673e86031d1d024e2ff904a8117008400d8e6680d316a4359403f8ae2036a001c03f0006121404583fe8007000c242861700d210f421c807f0ae20ffc2a3851d012612ec219408981123532034c48507fe145c28582b71b3100fe242803f00d245c403f83ff096a) (q (ReplayFast.packedGroup 6 0x1542f9806b00ae1c4c01f806f131e036c2a289cd0a6e26b44bf836d0d16031401980130012003c2f7863f04e618e424681b3139e135c03482cf0416251403888a701be0a3c48f859d03ce016c3ce80f3061a03d44eb80d9132501c601f806f00aa015c389898f01b61c5400780ef0a2a3d1a037c0590576015c31989cb0c56274c24e872100aa1c4c03589ad0d1600fc06280130012003c34889d705ee01bc48f80e703ee16841a189c50b1214fc42f886908de210c23984250aba15fc4e7406f80b20aec02a80570c661c4c00785ef0136056c294857d1af6032c4e7405780b20aec03589ad00aa1a2c01f85f30026002400785ef13b61a6438d805706e203cc4bf826104d2034c19b806f01ba044407188a70372272c31a870912d2251452382f5112209ec403406f80b20aec4ed805712fe01ac2f980550d3215244d683710d1600fc06280330026002400785ef123e0a9c0d785a301c2036c43889cb0a32223c6bd87a100d20b3c112406b80aa1a2c01f80c50066016415d80130012081c007806f071e0e5c03589d715562b0c4ed891f00ae168c4bf887104d2223444780f50f4205640b282e5034e0c2418289450372264c04682a30ef501be02c82bb00de2aac4ed406f80aa1a2c01f80c50066016415d80130012081c007871b00ae25fc134806b13ae2b0c48f81f70b460ddc438888d111e221c07a87a102b2059417282ef06120c143f281b913260a843bd406b8d2a015202bc6ff00aa1a2c01f8059057617bc12c8375131e18f424684930366036c4e7859b10e2223407a854900b20aec01f848d0366273c24980db092201543458013001217a400789d702ce152c1db850d138a06e47c88105080608d202ac0590576015402b8ac31359015e02c82bb00aa1c144ed85ef00ae18f401f848d0366273c2cd897f01be229c13881fd18a2263c06d853706ea18dc38d8033040e01ac16882c1041621c44a2888d112225a414880f5100e275c34f82a104620c344c9406b80b20aec02a870513b617bc02b863d007e12340d989cf0b3625fc06f88a704e2263c62880c503861a3c05689d680af01541c3805702ca16c40f7405780b20aec02a803f01c6272c06e88a7093e03140098009001e015c4f28a0d13c206e4079894513ae09ec29a405780b20aec02a803f01c6037400789ad00d6199c03780db00b20aec02a870513b60dc40098009001e05fc02b81b880df016415d80550e0a276c01f80e313960374453849f03fa167c2f786350e36031400784bb096e271421e89c90356273c3d4854102fe235a035c5b100ab016415d805513b6065c02c82bb00aa276c009800f0012247c01f897f01da03944a4848d092618a40a881b31aba1c5c4e98537139e26b41d083a304e6167402d81690a96235a02dc059057626b44bf8373007e031401980130012003c0f3879d0f3e33043e2825d0582082c4a2806b169e1b140dc40558026003c02c82bb0012247c01f80c5040e17bc37f85a306ee01bc02d89ad05d605940ac879f0f421f14447870700aa25fc07689490c6e12340d989cf0d722764323896504de097401f849301b6016415d848d0366273c248850f0eb50156009800f00b20aec004891f007e0314103806f00b626b4175816502b21e7466087a106ee1c6c0fb838104c20b9c5248181075203cc18289450372275c4c98543010e05d40a7805512ca23fc05088a680b7004c00780590576002448f83770b461bfc01f80c5006617bc169868f02b2275c3d0854901e6223c02d82a7035e038406d85a522e203ea037c013001e016415d8009123e0ddc2d1803f018a00cc1038871111e1e840ac816505d622744d6406d85661a1202dc00f01da2524236405782ca00cc02c82bb040e14dc28985150a1e15142a485470afa06b44eb89c5139e1a3c02b806d00b6446c2b6911480db44b42b6912480b70bd420284030591015e0ce90a5080a42ba01fc09100b20aec004800f002602240dc806d178a247c03889ad02d200fc0b389c50b5a015c2f9820708f2036c2a4806f12fe44fc31988e700b61a641a58e7080df016415d8089007e16b402b847901b615144e685490bd2059c00485c9001e09140488013037201b45e2891f00e226b40b489c50066081c037853112a606d416880971fd60f244e4406f93ae17cc34586990c52274c139806e80e3024402c82bb0012003c0098089037200fc0b389c50a8201b45e2891f0b5a015c1038aab02d60bac34a89db12fe1a2c4eb83750b460c0c23c887101b622342a280f5139a1a7c06c86590ea2159c4c9406f894e18341dc406d80ae00fc2d6806d08ee0262036c091007e16b400480c10406059c02b820700de12cc258806d0f0214843e4807880df00fc2d68091002601c40c581f1074601bc0bd85ef0c9618da060c03f0b5a02440098071031607c41d183a1194101c601f816700ae024400480710bae12cc258847700da01d429080c1060e29dc1d18a488183002403a82070f0246b403cc28d137501c601f85ad02ce01bc048817b00b20aec2f98013001217a42f780db0a2a15142a4863700e20ec4182830702be1a1468d8073141101c610382e70746192a037c057012200fc0098207227e11e403c848903e2036c060818a80af024401f807100de17448be80cd007e06cc048806f095e0024259807500e2) (ReplayFast.packedGroup 6 0x7ee12481e384ce330c246861703c631440fd4249958a090403182a519860afc11a82330652089e4268af1044e21f481f42458bfa44da120d0c920ad084e109903a83db0c940f6422d9c0641b20d1c02904fa45ac1168bef0346153422f423d864a0b543e987cf102a10ac1da905a846f20549574235a08621f48364233a0720d8c836407381fe009c03940e98bfa41fa031c2cb01021234133825301d2018c10c4227876a20a2112c4870102013c00480c68447006406580be8443417c123905a843b081c0098020842f148455242158072010c737404f80b602cc027421382ce418a108ceeb0492419a0a2cee900a60512037c06f01660fbc8cd85230e8d082e7b984e12045081e7bc801d1d05081601b81ec840700e401b8fd483df07bc748405180a239ba100c2971ee5064e1698192820b0b8c2e192150b96041471a41fd81fe3a120fcc1311c4d05e61938b00814f00640bc80a683ef00fc09c41f58f6e04bc8aa91b883e30c8c2b58e0283df00747c341eda45e006c39e41e78bee194427c41cf8076011473741cd9dd201e474141c98ab225e20e2c02f0195059e000823b038a109400083c102ce4abc42380b3158a0ba43c785291e6a0a9494b8fde82cf109400080831d0e059c0008e87003200747be88470a2214a40688d490a4607e470a41c5884a020c0008e872092007c0b3d2a3064600d439d8166825318243124127889602da04fc54b0251020e0199039039e07242088a17039200cc0e2802b082200041e0809f00ae0ffc05980170106409a04fceff0056104400083c1024e0ffc05980170107020c04f84d91d6a131a04fc02b08220fac04f81cd1441079615f81a683bf2e4c14d41cf8bfe00cc83241cb842608443f341c980664194823800105fe14a48c541c5806600048314191851243d2019c1910a22148c0194191838a063443e8190838b000442341b780463b8a000c51d000106a62b7832923a902b608e80ac807f00fc7b94001800206360bb8cba80032b140004167814a1f4c26240d184fa461a000c001000614748c44095a40e411a028c01d1ecd000628e8000807f0a8c8174001831a06a40b3803f000206dc0e18095038a06cc28f8323167a075413b825904821ecc3ac87af01a20b4c0288eb0838b093c04ac01f049a02520c6c51d031902fe41b80bf1c423b5a0e1d035003e39fa0c6c51f031906e640a90fa831b063458a41b79cba007c79741b59d26006c77c418d831a3f9c2fd8fe0836731a4811418d82ee06440c682dd036640c40da827704b2028e2b780a2836b10442858a2483670b4c0c74187864e061a0c6c18d03233d2c820418d831a0644169905082c307240b04191a0a6063e19282d50fa61e3c2b78b00831b0754191818d2116420c2b786a8831b0b4c66a85fb0ade41fa0c3c56f19a905de3018f04807f147401f8f050c0600fa07dc0d304be079201fc51d0366063c07d8177036a00fc28f850b0a2e00cc0c68187048e3c9a0c3c18d0cae06440c381b8831b17ec7b2417782ee06d401f851f0cae142c28b8033031a17ec880818721b506d69398177036a06a60548d49016606a40ef41b5815217ec4858f5282ef06dc01e8177057e2d1412c80a481f7063c07d81b51ec6091c7b041b5807e147c32b9079036a412a07dc18f0386142c07d41c38bf202a20dac187007a3f820c7c51d036a2c4c0c741b98bf63d4a0dac1b5007a063c0dbc5fb0a3e3f9a0dac1b3031e49cc2fd80ed211506ce28e8cba836317ec81841af88ce1d9202ec03700b904662778118815702cc05541ad89661d8a0d5c31307c906a62778ab8826f181409b40a78622029a0d3c11b0e49067625781ec83370a0c1024133896604ca0c1c5cf0305065e2eb81ae832b0e841704187830e08ba0c7c51f20fe3cdc0c78fe0832300f4947418f86520b0a0c6c18d1cbe00f4739418d806a00dc791418b88fe30b202ec18f00b906062b583231962214c5fa8cd482f7291414d84d90fa623641f8417980fa005a0bac03915b505b6302911e821f0efc087416b816602a20b4c6150e1605b415641678a16145c0194163888630c20aec56b23a1056e40484d907e2110c52a405782ba015a0accf79004a41120a8c6052245044e01781630225053e0e39044829b41140328fda8117022c725801d1da90526302800323e5008677480211ef104fe1e191a700f1021e0598086827b13241a781ba81ef0c8c07b402d805a032a09bc6031b5504661f18118821f00ac00b410584fa08e2080c5590e7103f61df8059013103ee6a48ab881f318543858d4281bf01f406f40f5880a0fea079c03515b503b619280e187ba2c948b740df805a005a046c3bf0bee023206cc6550e7214642bf40cf905646ea058c02d012d002600480b0819b00242cb40cb80121a4a060c00901f102b60048100814300248b140998012164a027c009009d025e004863a81230024162408d8012299a044c0090641021e004885a80f300246e6407180121e8a037c009232101ae004887a802f002400b4069801217d202dc02b082210c41ff40598012313a02bc02b0822074429183b680ab2fb4339403f8a2e142c2fb84f3026e036a019c0db14422b82009c0090465003e1eb87368013022401f80590576003c02a80570e2601bc4c780db0012274c31480ed0a2a026a004c0590576)))) (q (q (ReplayFast.packedGroup 6 0x11ac55f873518c2204c0d6878d22aa459452b81bb053a0a6c26480c90262163c178822d0672211207ac0c1016a00b407a81651d0a007491e8601020a41aa07ac03b016a00b46d7906d1fba0c9427d40b5807603c422c8617016a0af4244857c81c341ac7ee81a50325030607680f100760304016804102ba035a00bc0e1002d00ee078803b005a014e02981ae8077185401d40f1815a00b4078801b23f103c6901802c81db432401640d781da41b2043c0870025027e38580d70d66175c20b809e809732dc221804a81af0efc07e82e90f5614b42d692a4819b185c32b8117023101a632883c30bee185c03440ad805a02763fe92ae811311ac07a405588d61d92016c0ad013a40dc01690611e62033482c8055024602247ed83f901e1022682c80a320aa02242ac856d20ae04742fd905f0026195477487390046411202acf7900aa41542b7823d057e2d1412c924f03ea035a051c0a3164a063a02ac1590042015410e40cd813a3cc481b802d20c203b401e90591fb603ec066821720ae13740568027013a032c060814e81f70274798802d206e418405680ed007a3f6c82c811b01e3066404a8aa4819b3cc401e8fdb20b23de410b90570ada0512056c09d206e00b483083251d0621940768019003e006c10390451dd2033482b80ad023a10a403f905d20aa416c2b7823d18b20afc43b874110d9033604e903709ba030602a81c4813b0274000903b005a410c00190390ad23cb40418e7f0b020aec1948b2115b203cc3c88741038606f4509840d0192096452b8cd9043102760008003042609d4001802d0576027419380010b020a9410980c10a5221f48c440c1978a2e2c0ea92b0813b00040169077000608d204cc03109ea1ce42f283f0812b170c1718e3481134abc3c7817880f7004c02ac61701c100ee07081c4805b00b4796803b206e000c0418e7f006a40fc0418e7f206a40f420481c31a6e40e201dc02d206e000c81c800120760f0401d8d4905d2177469d405380b2014a016c09d005a3cc482a80550c9e01ec82b816b0c2a0164822905920b6088422485211fb600f459b822f1d0600640ac802309ee022415881611dd101ee82a805900f6416a044c1a304ca03ea03dd045046e452202ac09d00aa415c05485f9013a0f140169055044202647ed905b0cae3cc40ca850d0a3207cc32b832300f61ce427a80db0ab20f3c8ea822b1dd101ee0ea8323007a41747bc82b9118a2dcc5b287cd0fa60cac1a88a95252204945674055813a00b402a40538e16014a02ac4c320ba415482d822124761c2c8228053877e0ba49379260805b0274798809d005a0f0c30c80b323b22af2016c09d00f6416402985bd01e2004c82b90451d06093402a84e1005a3de2029d059019a4114774802320b6014c2279221255e1ec43fc85c702520f4a03dc61920ba02242de807f0026415c7418035012a4114126807a812b0714044c0c120ae022404a85f88183416482e8095208a137c774802300aa3a0c82e904509be130c1e18323029a026482f869d03be0a7c15188c51c4606640af85010bae15340604055806a015204ad05d20b2025419180530fa217ec15f905f165e194c8fe40959dd23a0c01a801b0e761f4c1918b73053a3de415f8031012904660548577023204b204ec001013a000c154409d8002000c109809d0006020c43e8173006a411c1268a7482e73a047428e8b049a091c2248e8f07ce14a401e8e6e8227412c0118eee813b000404e800304250276001887d20ca02748c540e18166003405a8459022610fa04ecd490c2a0f0428891d9144234ea04ac21b0b9606ac11c405d8b860b8c71d404da43a074c07c81d303b200a41338a2f23d2087c04a8173001a04747a3832301de02748428f8700ba3fa435280451dee0134917405d839e03840f780ed0e5e07f4748874f00b903867f4805101c105ce66182bf005205cc1e2807906460a743e785fd0f6a41e49178eee82e7074c8f48029078a073c0b980a70bfa03b483f417383a647a40e78cc3057e018c014806b03c60364045817303fb03b47c341738e6e1ddc07681731d21078e7f48fe31cde07b476f409599860afc8f4806304ce076401484c320da3f74192829d0fa61f3c3da8095001a0fd47a39221169207f4108409580c647a47ee8029078a078c8238a691d0a01e404a8cd283c7018c0358211047d074e01481af00022af20d7c6010bfa41f2031c1e300c500a65628028830f44240b390d4807706bc81c40298076415c014803b0166061c00a82e9048900ee01480b3002a061c174803b0e62005405982e9100500ee014803b19860afc0f1800d0302415201dc0b3030e00541748cc3057e078c006803a82c72054416810f8166001c57e856b02c500a6120802900c6061c087826703a507ee30a8aee83a7185457781afa07e091c820410f8ffe4372014c02900c6137201dc181191500a666182bf00c600a4008818124a900a666182bf0052005c03e83230fa221f4108402999860afc00c8005007600a40878181208e483c7bd403b99860afc191829d0fa60064002873b030200ec742418783f6089c12490772076418c04eccc3057e0b540c387d303a620540d7809c8467497c215417b8166001c0bd4227849207ec66182bf04a20ca40fd856d19860afc113823284a30034821818120d9) (ReplayFast.packedGroup 6 0x3a61e0813681b303fc23a8e3d002207a406c40e581fe0f141e08011033211d42a38aa30a5603662d680e680db17c42f380d900d903861e283bf0a0503761e0818881b317c42f3868506b219fa06bc3c50be20f0406780d1151614b40f58292819f0c5418b8072815f00b41e285f10782004407f86a501ca033c04dc09b015d03561e283bf0782482c302814d20ad0346184830700e5033e00883810706039204ec09d2415018e0318012819b42542fe908e819700fc81040258546009414c40b9a2ae058c3e940ad8006206a050d0a90bfa42f2046c109017901f600081672165008e07f802700fa15bc194808c803f00b400f80230399023605c81bf037620743c68243102608ca040c0311fba3d9c7f480811cdd021e08e80b3000e02b408f800d011e123412984d10ae21154050404781b6041c1534043808e010c0154005878a1854174870b011a498c28c84cd0a42143404381db000a12040b4819701ba199a064c55901d5031e2ff8605201d030630b848d027d02fe2b6878f105a07e40dd40b78a4608a403740b587022f0203fccb709e6116c03f83ee8143028406340ada2da13bc22c80d50ed2054c081815680a31bac02840ab8c0a2102051c039010300745e580cf102e1364666808081430fc41f784170ef9027e03484f3196e0fbc25a846080ff151c210405180a201fa04ec32503960c941ee820f22dd02662258de8812b008c0ff40898ff220540444091800205b2044c0230896102c5fc40878a1a076c24083cf094a0faa018c031077e00b402781770316098c17440818ad210aa03fc325245d00c6018804f8bfe181482c4031841202040c640098062121c048804f001201fc2d880aa810300b4291808700ff0efc0188081014201fa043c05502563ef456c85ff0e821f5481e8a13041e0b52042c001030d01fe368822480df00bc03740578002074202ac0010425014e0db9022809b000402b4041805240a201ec04d002500ee0e98012806b00040a040298052004a016c02d0026298a016c041005a004c11d402d8076004c02a802d00a600d481190250006409c7b9902d048e2164818803d00e314a47ea4035a04a000c7b9861500e240bc2718083006a2baa029c01300aa00ec812802d0006409c81985691ee6014c03f902322e620bc041803480ff000c813805d1cfa080407940538006409c81985691ee640bc2719267050a209441784670fe600d40c283ff20461dd438c40359cfa08045ed402d805a00ec0098055204a014c03d9025084a01fc8118083036639f401a873f0ff640b459f902a80ff0f042fb82e90095014e02a80130076409403d80550076004c812902f084a014c81184df010606cc1068e7c80a70154009803b204a00b41e08031204240ac191856b00fe3f540ea85fb143e1e5c39a903108861364233805305d101fe294818c805b0154009803b204a00b403d90331b0e10942b4807f2042020c19281b31cfa00d45e887371c3645bc39f83dd0fa621d48b2881705361b0c8dd83bb085501fe4258443016d00b602a801300764094016807b8006409a016c055002640cc2b4902f005a408c8bf8449205900b602a8013206615a4212902f007640941e3902101060c9473e8339006a204c3db8737085a10ac927823f031a006c234826f0a521efc7ea8329005901762fb805a80ab00ec8f981770a5217fc7f080f72079014e92d83ea80a3188c313404ba062091c81640418002004c93f803b80264812016c1d522f500ae7ef801780023f6a009c02d243a004c321802c8027004c016801700a2495200bc02d005603a2009c02d0c2e004c00b80ad035e195408b8019019617f408940138056012c02a80ad049a0094016803b19ee491c009403b802e0154056824d004600640e382230196019476f81991dde0254331402b805600b401d802d0c2a00ac32b81170152005c2de812d013a05bc05f402b808200ac00b802d00f64074012805320de3dfc0e380650c023f8402e907c80a717f40164041805600b400b8053203a01042fe906501123a2203dd0c902ba495202ac02d002e4072015c02b002e00b404e85fd035e021c0894053849a4072015c017005a17f40d7904b20de071c03281051fc1005e015801700a600b407485fd035e419429080a31fc1012e01685fd20ca41bc1ed907e802f00b402980170a4206ba00bc02b005a014c00b807b0082012c95785fd035e047427a878f1fc241fc32a84d70ab205e2029c02d005617f475a907f04aa41ba025c5fd255e3bbc5f48f7e805700b401580cd007706bc29081fb04b2495423585fd055e3f82015c02d00a6005c01683f3035e01ec015809e802f005c042803b005a012c2908c8b0c02422c028c23700a9012e0258085002e00ec016832300fe11ac02880d9035d01460f786ab00a101fe74280e1003a03647bd404b810a005c05a802f007600b43fe92250fa6205c06091d1179a012c02a85590886422404c807e8183010406b407f96e63e1a00bc3bf0c2e02d4017807f002d02d605a803b0a4206bc01640b5807600b404e80190116047427a83a50a960342042c02d010a00b401d80cd00b2195c054804124aa11ac05a85fd1d123f8400e832303aa3dfc0808734816b45440d7855924c5021607e81ae807703b401d80c101e2021401680b50b020aec152832301ea)) (q (ReplayFast.packedGroup 6 0x130c0148020805700142618028804317fc84780270bfe00cc7498037000a02cc2fd90990a46352456d81b5003a05c47c440058056482c01780270056008408e80011ef200140ac9298805f1814015c021005600f4010802b005e04748d2402f805e009c010802b008a02cc01a8e7d00b202a48194059805a009c0b2832700b2409c060808f03923b8a02cc327005a15bc4bc8078806b00bc01080350056003c81782a3003a2ff40134035805e008481180350056101400e8027008a00340168ee303820c8c052805f02860964077824a806b00ac202801d004e011408e8165000e003401680a52036017c12c824301de3d041cf8f46805f0084015803d00cd00ae0009037000202cc017802d0152018c661906120aa0afc011c56f04790086020802b0042008c01a8150804700c48244021903e009a002c1230002003c0028605118900160918001026e0164000802d010e0014302905500424184011820680b32404013402b80520642013c059004e00ac08f815100d200ac08f8027014201660018055004f01640348027005640ac29481b080b3009c001920b004e020c0158059023601847428f7b00720074294807280c300ac013800d005a060416885ff0a5241f202cc02700560164030811b0106030c0e3904702ea3a02030c003004d016603481c72045009e0138605038e01a402c9021200600b481183230b72023c771902d0ab248c48c7916880b3009c3028069204e00ac0e3811b0166001c8109003005a408c191856b02f600fc02c903300da01840ad81c1022a01e60118ee280e7482c059800702b60bb4835406d80da04bc09a813c80db0a6c0bd87d3017e41b2013c1c7208a01cc0368069004e00ac08d80ab20aa00b419180b3002a001c05c905f05d2418482d80a303523a0c0118ee880e701a4812406d80d2052481240698056047c014402b80d201cc03692090056402401a900c80574824039806d0056401c0008085010600a459e8e7502ea3f52015d209038e00aa034c0731fee071c7fe806880e701e403984c31faa00f4015407980e601de2618605005501ce03c807701660054174860500e501e67f3860300ef00a47ea407580620482039c06d0166001c7ed802b01060854040406d80da018c056406d8006031a034cffb00023fe2030c32903760b1c3c688291026043a02ec425010639f2024c041005f0004812400f805e003c7e4402f801e0004008c03d206d003e02e844300d2012432885f709e6000400780610122004401e9054801f17dc000800f005e01fa030c56f00c1003e03480490d6e003c08f851b0afe1d22007c06d03ce0124192807300920c9403681e70116017432885f709e6045404f80c9001d01ce0458001204a4a4c7ed406d8092000401e803b0a420c947ed8ee91d06081482d406780020332032d02b0bfa409202ec14b0b4a01a402e4061a1f63844409405d80921adc2bf814a8093012402c8001007a4182024c04900b2000432690b0809300040274005800a00b2023c00300f9009e905908e802348cc02e90a6801701e41e28029002a0efc2f880110bda0f0c013804700ca019c02480c500c218f431a8561050e09ac94383a1070e02d41bd818300da069c29382b300e621e40aa800b01b604340464073878a0f0c2c083c3078a0f047c789d10fda487c0a3406d80ca17c40308067078a00a402480c50bda18f431a8287250e0054135838703060dec02383c1078620648f781e103aa3e3c498406180da042c08685ed00ca018452e406d8bda01940308639077e0f0403684bb0a8e1062036c5ed00ca018431c83c50052009c92b80d51c8d018603387130e2a012406283c500520044013826b05060a0403a810b00ee02f42aa81d68093019c0328047078a00a400883c3009200b407f914701ce01b438580610c0e3e3c45c406d80da01948a38261002203fc07383c50052026c068817d046201ca04dc5ed00ca18d407f914704d200440738067078a00a42f886990222033c3eb807280c30f0c1e283c10e1618ac15d86071f1e274450581470bfa0182036c065228e09a400880ff01ce019c1e280290be20f0406b82e50135019e1e283c10a620194016914704d2098400880ff01ce17b406c81e90342067c069806700da1e2431a406d805a01948a380d9033e068400880ff01ce03940f48047078a00a4382806d0d5e036c134826101a61bdc03383c5077e17c42f383c3096a15ec28188010efe066c3434075878a00a4013838904d6042c1de4065805a019403a80dd03420772036c3c5077e03840368d830572032a03ac06500ea124c240851501b501d603283c100220f0c0138527033a125425984ad00ea02ec58e81991b29019603280af078a0f0429840dd81b2435a06ac077062601d2046c08d00ed019623383c50052009c12c80dd01aa011c1e28029077e0f0c0718065008207c48104065878a00a41e190b32122019419187e703ca2062071d09f213a07c484640dd878200441e183870266038c2da85651436125206ac3c10786037408680ff01aa125206ec027078600441e083c500520efc06a80dd17360a9a06ec561092a12b46ca80ba81ab124c01640cb8196267a023c0dd008e0f141e083c30b020aec191875b13a1011e074802d01aa004428a80eb0a4e05fc02340eb88ea0efc1e083cf0831) (q (ReplayFast.packedGroup 5 0xc032400b80020024002800b205e003c7c690a90546138c0069027002215645138b7320661f4c30c876f02761c0477e40118002002400790a9001640bc0028f8d09c64282006c001001600240078005205e3e34151800d2151003e005902f000a00fc001808300fa39f47b9818d0a52138c09c8fd4801b138c522400b800a3dcc00490250bee0634001805b00fa39f40019027003a0032002c0010052002c0078013002200140418603002e00e410a85291d1d005e0168a170802026404a9066800b002c009801101060f04002802d00aa009c0158eeb02ea392a009c00f001600b40138ee300f60004020805d024e026481982030a52012a008c0030015003e00780052045003e2ff80052095002e0278064800b002400280070062409416b802c80134814003c00100510016000802900620014016800900c900160058031204e001c0028ee31cfa0634294801b04062b6a006cadb006e01c2005c03100c9001e0008031008100160188005004e00b2002c007240a001c8124001803e000401d8521000a0042003c0070025001600f803d000a007c00b8001078a004c7748007001600bc8228e831ef200dc6618063057e0034012905c800b001400f801301f200ea002c01f00c60084011801f001e0c9400080130076411432a80050fa634aa007c001001e4174028905a8047000483040218002415200fc001240a4094000920523e5005e00b803d00ee494a006c02d001a330c133803d00760afc0268001206e41540119060801b130c328800f001a007c01a902700923f54022902c803f130c00683c50ca20004021860520aa007c010905a808b0114010400d801e40d481190471fb20c8c167800d04b2093c0078323209a0134829829d0ade1f4c3e783b50371013605481691a7616b42a840358366002c0294005800a022200fc005003d00be00280de805700140534027800a02c2010c005045d0056002809680170014005400d8fce482a003c06b000b001c01a8005038e00ac017802700b2020c8138e9515b200dc0d9873e800f017c0158035206200bc0598007001a174402b840d094230b2006c02b006a019c059802f009a0084013800d1cfa40b429180151dc601bc0b884d903ee3dca00ac027006e00ac01a8021016600540304067805e02cc026802b006a00840138015001a39f4016902d006e062c05b8ee300c307b4174903280bf17ec01a8005098600a48154059800600be01a802f000a130c0149024806b0014261802702ca01d400281c7012500be01592048043482c0108005098600a484a4021800a00840e39034804317f42ff8021005601ec8474021800a) (ReplayFast.packedGroup 2 0x100523f240038009000647cc0054003800a000c7de800a800b002c0028033005a003404e812b001e0f041748176801f00b41458176801b006400a808a80170194005800f001a409c00892752059002e00590228023003c00580050415003e0238064801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34903 : (runProg 6 (evenMask 217) (s34903,get4 s34903 0) p34903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h9 h13 h18 h21 h50 h51 h57 h67 h77 h82 h85 h89 h107 h110 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s34903 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R Z7350 u89 89),(R u1 Z3 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4634,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,Z5597,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6574,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,(R (R (R Z7558 u18 18) u82 82) u118 118),(R u65 Z233 65)⟩,⟨(R u96 Z1229 96),Z4926,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2013 119),Z5750,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2994,(R (R Z6796 u18 18) u82 82),Z2994,Z2994⟩⟩,⟨⟨Z382,Z4148,(R (R Z7725 u89 89) u118 118),Z382⟩,⟨(R u32 Z1431 32),Z5101,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2183 u110 110),Z6035,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3224,(R Z6965 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u107 Z548 107),Z4382,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u96 Z1603 96),Z5257,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6276 u118 118),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3436,(R (R (R Z7210 u18 18) u82 82) u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R (R (R Z7490 u18 18) u82 82) u89 89),(R u1 Z40 1)⟩,⟨Z999,Z4751,Z999,Z999⟩,⟨(R Z1869 u116 116),Z5633,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2754,Z6624,Z2754,Z2754⟩⟩,⟨⟨Z281,Z3994,(R Z7591 u116 116),Z281⟩,⟨Z1314,Z4968,Z1314,Z1314⟩,⟨(R u48 Z2041 48),Z5815,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3077,Z6816,Z3077,Z3077⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4214,Z7775,(R (R Z455 u77 77) u89 89)⟩,⟨(R u13 Z1482 13),Z5147,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u107 Z2231 107),Z6102,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7054 u18 18) u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z600,Z4450,Z600,Z600⟩,⟨(R u96 Z1644 96),Z5293,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R (R Z6376 u18 18) u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3465,(R Z7241 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R (R (R Z7520 u18 18) u82 82) u89 89),(R u1 Z101 1)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4782,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1923,Z5682,Z1923,Z1923⟩,⟨Z2859,(R Z6684 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z298,Z4050,Z7615,Z298⟩,⟨Z1362,Z5031,Z1362,Z1362⟩,⟨Z2079,Z5865,Z2079,Z2079⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6869 u116 116) u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z489,Z4266,Z489,Z489⟩,⟨(R u32 Z1530 32),Z5195,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),(R Z6148 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3328,(R Z7101 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u13 Z676 13),Z4510,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5368,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2460 48),Z6422,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3531,Z7262,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z178,Z3859,(R (R Z7538 u18 18) u82 82),Z178⟩,⟨(R u119 Z1184 119),Z4869,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5727,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2965,Z6740,Z2965,Z2965⟩⟩,⟨⟨Z336,Z4090,(R (R Z7699 u89 89) u116 116),Z336⟩,⟨Z1404,Z5071,Z1404,Z1404⟩,⟨Z2145,Z5962,Z2145,Z2145⟩,⟨Z3154,Z6929,Z3154,Z3154⟩⟩,⟨⟨Z510,Z4318,Z510,Z510⟩,⟨Z1570,Z5230,Z1570,Z1570⟩,⟨Z2307,Z6222,Z2307,Z2307⟩,⟨Z3393,(R (R Z7158 u116 116) u118 118),Z3393,Z3393⟩⟩,⟨⟨Z741,Z4558,Z741,Z741⟩,⟨Z1754,Z5459,Z1754,Z1754⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z6521 u89 89),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3579,(R (R (R Z7314 u18 18) u82 82) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,Z7354,(R u65 Z22 65)⟩,⟨Z936,Z4694,Z936,Z936⟩,⟨Z1834,Z5603,Z1834,Z1834⟩,⟨(R u51 Z2634 51),Z6590,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z261,Z3881,(R (R Z7565 u18 18) u82 82),Z261⟩,⟨(R u96 Z1238 96),Z4930,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2017 119),Z5758,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2998,(R (R (R Z6800 u18 18) u82 82) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z389,Z4164,Z7741,Z389⟩,⟨(R u96 Z1445 96),Z5120,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2188 u110 110),(R (R Z6046 u18 18) u82 82),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3236 u55 55),Z6994,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u107 Z557 107),Z4394,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 Z1607 96),Z5261,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),(R (R Z6350 u18 18) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3443,(R Z7216 u89 89),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R (R Z7494 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R Z1015 u18 18),Z4758,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5645,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2821 119),(R Z6636 u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z286,Z4010,Z7598,Z286⟩,⟨Z1330,Z5001,Z1330,Z1330⟩,⟨(R u48 Z2048 48),Z5821,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3088,(R (R Z6833 u89 89) u116 116),Z3088,Z3088⟩⟩,⟨⟨Z472,Z4222,(R Z7784 u116 116),Z472⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5160,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨(R u107 Z2235 107),(R (R Z6114 u18 18) u82 82),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7067,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z614,Z4462,Z614,Z614⟩,⟨(R u96 Z1648 96),Z5305,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z6382 u18 18) u82 82) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3508,(R Z7246 u89 89),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z141,Z3810,(R (R Z7524 u18 18) u82 82),Z141⟩,⟨(R u21 Z1105 21),Z4806,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1930,Z5704,Z1930,Z1930⟩,⟨(R u119 Z2876 119),Z6714,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z308,Z4060,(R Z7620 u116 116),Z308⟩,⟨Z1371,Z5057,Z1371,Z1371⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5869,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3133,Z6884,Z3133,Z3133⟩⟩,⟨⟨Z496,Z4276,Z496,Z496⟩,⟨(R u32 Z1534 32),Z5201,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6168,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3337,(R Z7118 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z714,Z4518,Z714,Z714⟩,⟨Z1723,Z5373,Z1723,Z1723⟩,⟨(R u48 Z2465 48),(R Z6430 u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3543,(R Z7267 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z183,Z3863,(R (R Z7543 u18 18) u82 82),Z183⟩,⟨(R u119 Z1194 119),Z4903,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1981,Z5731,Z1981,Z1981⟩,⟨Z2978,Z6751,Z2978,Z2978⟩⟩,⟨⟨(R Z349 u67 67),Z4106,(R Z7704 u89 89),(R Z349 u67 67)⟩,⟨(R Z1409 u89 89),Z5076,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2158,(R Z5986 u89 89),Z2158,Z2158⟩,⟨Z3158,(R (R Z6950 u18 18) u82 82),Z3158,Z3158⟩⟩,⟨⟨Z518,Z4332,Z518,Z518⟩,⟨(R u32 Z1575 32),Z5239,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2312,(R (R Z6237 u18 18) u82 82),Z2312,Z2312⟩,⟨Z3399,Z7175,Z3399,Z3399⟩⟩,⟨⟨Z768,Z4574,Z768,Z768⟩,⟨Z1759,Z5480,Z1759,Z1759⟩,⟨(R u113 Z2510 113),(R Z6532 u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3616,(R (R Z7319 u18 18) u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3665,Z7370,(R u65 Z30 65)⟩,⟨(R u51 Z955 51),Z4718,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1848,Z5613,Z1848,Z1848⟩,⟨Z2647,Z6600,Z2647,Z2647⟩⟩,⟨⟨Z267,Z3886,(R Z7580 u89 89),Z267⟩,⟨(R u96 Z1245 96),Z4935,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2022 119),Z5786,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u107 Z3031 107),(R (R Z6805 u18 18) u82 82),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z400,Z4178,(R Z7749 u118 118),Z400⟩,⟨(R u96 Z1452 96),Z5137,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u107 Z2223 107),Z6065,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u119 Z3252 119),(R Z7024 u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z587,Z4422,Z587,Z587⟩,⟨(R u32 Z1630 32),Z5266,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2362 48),(R (R Z6361 u18 18) u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3449,Z7220,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R (R Z7499 u18 18) u82 82),(R u65 Z70 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4769,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1901,Z5652,Z1901,Z1901⟩,⟨(R u119 Z2828 119),Z6652,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z290,Z4018,Z7604,Z290⟩,⟨Z1352,Z5005,Z1352,Z1352⟩,⟨(R u112 Z2064 112),Z5837,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3101,Z6846,Z3101,Z3101⟩⟩,⟨⟨Z477,Z4236,Z7800,Z477⟩,⟨(R (R Z1516 u77 77) u85 85),Z5176,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u107 Z2239 107),(R Z6126 u89 89),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3320,(R (R Z7086 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u13 Z622 13),Z4478,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1652 96),Z5312,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 (R u107 Z2434 107) 112),(R (R Z6398 u18 18) u82 82),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,⟨Z3517,Z7250,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z153,Z3829,(R (R Z7529 u18 18) u82 82),Z153⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4827,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1948,Z5708,Z1948,Z1948⟩,⟨(R u113 Z2927 113),Z6721,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z321 u5 5),Z4068,(R Z7688 u89 89),(R Z321 u5 5)⟩,⟨Z1375,Z5062,Z1375,Z1375⟩,⟨Z2116,Z5883,Z2116,Z2116⟩,⟨Z3141,Z6891,Z3141,Z3141⟩⟩,⟨⟨Z500,Z4286,Z500,Z500⟩,⟨(R u96 Z1548 96),Z5211,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),Z6184,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3373,(R Z7132 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R Z723 u110 110),Z4536,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5411,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z6446,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3559,(R (R Z7278 u116 116) u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z187,Z3869,(R (R (R Z7547 u18 18) u82 82) u118 118),Z187⟩,⟨(R u32 Z1209 32),Z4910,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1999,Z5736,Z1999,Z1999⟩,⟨Z2984,Z6766,Z2984,Z2984⟩⟩,⟨⟨Z354,Z4122,(R Z7709 u89 89),Z354⟩,⟨(R u32 Z1414 32),Z5087,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2165,Z5996,Z2165,Z2165⟩,⟨Z3181,(R (R (R Z6954 u18 18) u82 82) u118 118),Z3181,Z3181⟩⟩,⟨⟨(R (R Z535 u9 9) u43 43),Z4350,(R (R Z535 u9 9) u43 43),(R (R Z535 u9 9) u43 43)⟩,⟨(R u32 Z1579 32),Z5245,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,(R Z6252 u89 89),Z2332,Z2332⟩,⟨Z3422,Z7187,Z3422,Z3422⟩⟩,⟨⟨(R Z774 u77 77),Z4590,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1763,Z5505,Z1763,Z1763⟩,⟨(R u113 Z2518 113),(R Z6546 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3620,(R Z7327 u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3672,Z7382,Z35⟩,⟨(R (R Z985 u67 67) u115 115),Z4732,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1865 u116 116),Z5627,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2724 113),(R Z6610 u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z272 u5 5),Z3984,(R Z7586 u89 89),(R Z272 u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4940,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z5810,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3047 u115 115),Z6810,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z405,Z4202,(R Z7756 u116 116),Z405⟩,⟨Z1463,Z5143,Z1463,Z1463⟩,⟨(R u107 Z2227 107),(R Z6080 u116 116),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3264,Z7040,Z3264,Z3264⟩⟩,⟨⟨Z593,Z4434,Z593,Z593⟩,⟨(R u32 Z1637 32),Z5273,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2403 48),(R (R Z6368 u18 18) u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3456,Z7225,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R (R (R Z7514 u18 18) u82 82) u89 89),(R u1 Z91 1)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4775,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1918,Z5660,Z1918,Z1918⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6668 u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z294,Z4032,Z7610,Z294⟩,⟨(R (R Z1357 u82 82) u89 89),Z5012,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 Z2071 112),Z5850,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3108,Z6861,Z3108,Z3108⟩⟩,⟨⟨(R Z483 u9 9),Z4254,(R Z7840 u116 116),(R Z483 u9 9)⟩,⟨(R u32 Z1520 32),Z5186,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),Z6133,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3324,(R (R (R Z7090 u18 18) u82 82) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4496,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u96 Z1656 96),Z5342,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),Z6416,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3524,Z7255,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3842,(R (R (R Z7533 u18 18) u82 82) u116 116),Z160⟩,⟨Z1148,Z4855,Z1148,Z1148⟩,⟨Z1957,Z5720,Z1957,Z1957⟩,⟨Z2946,Z6729,Z2946,Z2946⟩⟩,⟨⟨Z329,Z4080,(R Z7694 u89 89),Z329⟩,⟨Z1380,Z5066,Z1380,Z1380⟩,⟨Z2136,Z5942,Z2136,Z2136⟩,⟨Z3147,Z6909,Z3147,Z3147⟩⟩,⟨⟨Z506,Z4302,Z506,Z506⟩,⟨(R u96 Z1558 96),Z5215,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,Z6203,Z2295,Z2295⟩,⟨Z3384,(R Z7146 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u13 Z737 13),Z4546,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1749,Z5436,Z1749,Z1749⟩,⟨(R u112 Z2482 112),(R Z6500 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3566,(R (R Z7310 u18 18) u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3873,(R (R (R (R Z7552 u18 18) u82 82) u116 116) u118 118),(R Z191 u67 67)⟩,⟨(R u32 Z1216 32),Z4922,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2006 119),Z5746,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2990,Z6777,Z2990,Z2990⟩⟩,⟨⟨Z377,Z4130,(R Z7715 u89 89),Z377⟩,⟨(R u32 Z1424 32),Z5093,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,Z6018,Z2176,Z2176⟩,⟨(R Z3206 u118 118),(R Z6960 u89 89),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z541,Z4366,Z541,Z541⟩,⟨(R u96 Z1599 96),Z5253,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2342 u110 110),Z6264,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3428,(R (R Z7206 u18 18) u82 82),Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4606,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u51 Z1775 51),Z5537,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R (R (R Z2574 u82 82) u116 116) u118 118),Z6558,(R (R (R Z2574 u82 82) u116 116) u118 118),(R (R (R Z2574 u82 82) u116 116) u118 118)⟩,⟨Z3639,(R Z7344 u89 89),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3649,(R Z7351 u89 89),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4658,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,Z5598,Z1821,Z1821⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6576,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3878,(R (R (R Z7559 u18 18) u82 82) u118 118),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1232 96),Z4927,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z5751,Z2014,Z2014⟩,⟨Z2995,(R (R Z6797 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨Z383,Z4150,(R (R Z7726 u89 89) u118 118),Z383⟩,⟨(R u32 Z1432 32),Z5104,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2184 u110 110),Z6037,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3233 u55 55),(R Z6966 u118 118),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z550,Z4384,Z550,Z550⟩,⟨(R u96 Z1604 96),Z5258,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),Z6284,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3437,(R (R Z7212 u18 18) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R (R Z7491 u18 18) u82 82),(R u1 Z42 1)⟩,⟨Z1008,Z4753,Z1008,Z1008⟩,⟨(R Z1870 u116 116),Z5635,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6628,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z282,Z3998,Z7594,Z282⟩,⟨Z1317,Z4974,Z1317,Z1317⟩,⟨(R u48 Z2044 48),Z5816,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3078,Z6817,Z3078,Z3078⟩⟩,⟨⟨Z459,Z4216,(R Z7776 u116 116),Z459⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5150,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨(R u107 Z2232 107),Z6105,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7057 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z605,Z4452,Z605,Z605⟩,⟨(R u96 Z1645 96),Z5296,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6378 u18 18) u82 82) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3467,(R (R Z7242 u89 89) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R (R (R Z7521 u18 18) u82 82) u89 89),(R u1 Z102 1)⟩,⟨Z1095,Z4801,Z1095,Z1095⟩,⟨Z1924,Z5686,Z1924,Z1924⟩,⟨(R Z2864 u55 55),(R Z6686 u118 118),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z299,Z4054,Z7616,Z299⟩,⟨Z1363,Z5048,Z1363,Z1363⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6872 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z491,Z4268,Z491,Z491⟩,⟨(R u32 Z1531 32),Z5196,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),(R Z6152 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3331,(R Z7102 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R u13 Z678 13),Z4512,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5369,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2461 48),(R Z6425 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3533,Z7263,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z179,Z3860,(R (R Z7539 u18 18) u82 82),Z179⟩,⟨Z1191,Z4875,Z1191,Z1191⟩,⟨(R (R Z1975 u110 110) u118 118),Z5728,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6741,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z346,Z4094,(R (R Z7700 u89 89) u118 118),Z346⟩,⟨Z1406,Z5072,Z1406,Z1406⟩,⟨Z2146,Z5964,Z2146,Z2146⟩,⟨Z3155,(R (R Z6946 u18 18) u82 82),Z3155,Z3155⟩⟩,⟨⟨Z511,Z4322,Z511,Z511⟩,⟨Z1572,Z5235,Z1572,Z1572⟩,⟨(R u13 Z2308 13),Z6224,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3394,(R Z7161 u116 116),Z3394,Z3394⟩⟩,⟨⟨Z743,Z4562,Z743,Z743⟩,⟨Z1755,Z5460,Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z6526 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3613,(R (R (R Z7315 u18 18) u82 82) u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,Z7355,(R u65 Z23 65)⟩,⟨Z941,Z4696,Z941,Z941⟩,⟨Z1844,Z5604,Z1844,Z1844⟩,⟨(R u51 Z2636 51),Z6594,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z262,Z3882,(R (R Z7566 u18 18) u82 82),Z262⟩,⟨(R u96 Z1241 96),Z4932,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,Z5760,Z2018,Z2018⟩,⟨Z2999,(R (R (R Z6801 u18 18) u82 82) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z391,Z4170,Z7745,Z391⟩,⟨(R u96 Z1446 96),Z5122,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u107 Z2217 107),(R (R Z6048 u18 18) u82 82),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u119 Z3248 119),(R Z6996 u118 118),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z559 u67 67),Z4406,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1608 96),Z5263,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z6357 u18 18) u82 82) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3445,Z7217,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R (R (R Z7495 u18 18) u82 82) u116 116),(R u65 Z65 65)⟩,⟨Z1021,Z4761,Z1021,Z1021⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5647,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2822 119),Z6641,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z287,Z4012,(R Z7599 u116 116),Z287⟩,⟨(R Z1332 u18 18),Z5002,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R u48 Z2050 48),Z5829,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3094,(R Z6837 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z474,Z4226,(R Z7785 u116 116),Z474⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5163,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2236 107),Z6118,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3317,(R (R Z7082 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z616,Z4466,Z616,Z616⟩,⟨(R u96 Z1649 96),Z5306,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z6384 u18 18) u82 82) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3509,(R Z7247 u89 89),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z146,Z3823,(R (R (R Z7525 u18 18) u82 82) u116 116),Z146⟩,⟨(R Z1121 u18 18),Z4810,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1931,Z5705,Z1931,Z1931⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z6717 u18 18) u82 82),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z309,Z4062,(R Z7621 u116 116),Z309⟩,⟨Z1372,Z5058,Z1372,Z1372⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),Z5870,(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57)⟩,⟨Z3134,(R (R Z6887 u18 18) u82 82),Z3134,Z3134⟩⟩,⟨⟨Z497,Z4278,Z497,Z497⟩,⟨(R u32 Z1535 32),Z5203,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R (R Z6178 u18 18) u82 82),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3339,(R (R Z7123 u89 89) u118 118),Z3339,Z3339⟩⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4522,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨Z1725,Z5381,Z1725,Z1725⟩,⟨(R u48 Z2466 48),(R Z6432 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3553,Z7270,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z184,Z3864,(R (R Z7544 u18 18) u82 82),Z184⟩,⟨(R Z1195 u85 85),Z4904,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1990,Z5733,Z1990,Z1990⟩,⟨Z2979,(R Z6753 u89 89),Z2979,Z2979⟩⟩,⟨⟨(R Z351 u67 67),Z4110,(R Z7705 u89 89),(R Z351 u67 67)⟩,⟨(R Z1410 u89 89),Z5077,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2159,Z5990,Z2159,Z2159⟩,⟨Z3163,(R (R Z6951 u18 18) u82 82),Z3163,Z3163⟩⟩,⟨⟨Z529,Z4334,Z529,Z529⟩,⟨(R u32 Z1576 32),Z5240,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u13 Z2313 13),(R (R Z6238 u18 18) u82 82),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3412,Z7178,Z3412,Z3412⟩⟩,⟨⟨(R Z771 u77 77),Z4578,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1760,Z5492,Z1760,Z1760⟩,⟨(R u113 Z2515 113),Z6534,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,Z7322,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3666,(R Z7372 u118 118),(R u65 Z31 65)⟩,⟨(R u51 Z956 51),Z4720,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1851,Z5614,Z1851,Z1851⟩,⟨Z2648,Z6604,Z2648,Z2648⟩⟩,⟨⟨(R Z268 u5 5),Z3974,(R Z7581 u89 89),(R Z268 u5 5)⟩,⟨(R u96 Z1247 96),Z4936,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2023 119),Z5788,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3032,(R Z6807 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z401,Z4190,Z7751,Z401⟩,⟨(R u96 Z1456 96),Z5138,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u107 Z2224 107),Z6066,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u119 Z3254 119),(R Z7028 u118 118),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z588,Z4426,Z588,Z588⟩,⟨(R u32 Z1631 32),Z5267,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2363 48),(R (R Z6362 u18 18) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,(R Z7221 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3710,(R (R Z7500 u18 18) u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4771,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1907,Z5655,Z1907,Z1907⟩,⟨(R u119 Z2833 119),(R (R Z6656 u116 116) u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z291,Z4022,Z7605,Z291⟩,⟨(R (R Z1354 u82 82) u89 89),Z5007,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2065 112),Z5844,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3103 u116 116),(R Z6850 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z478,Z4238,Z7801,Z478⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5183,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2240 107),(R Z6128 u89 89),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3321,(R (R Z7087 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u13 Z628 13),Z4482,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1653 96),Z5316,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R (R Z6400 u18 18) u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3519,(R Z7251 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z154,Z3830,(R (R Z7530 u18 18) u82 82),Z154⟩,⟨(R (R Z1145 u85 85) u118 118),Z4834,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1950,Z5713,Z1950,Z1950⟩,⟨(R u113 Z2930 113),Z6723,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z322 u5 5),Z4070,(R Z7689 u89 89),(R Z322 u5 5)⟩,⟨Z1376,Z5063,Z1376,Z1376⟩,⟨(R u107 Z2122 107),Z5887,(R u107 Z2122 107),(R u107 Z2122 107)⟩,⟨Z3143,Z6899,Z3143,Z3143⟩⟩,⟨⟨Z501,Z4288,Z501,Z501⟩,⟨(R u96 Z1549 96),Z5212,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),Z6194,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3375,Z7135,Z3375,Z3375⟩⟩,⟨⟨Z724,Z4538,Z724,Z724⟩,⟨(R (R Z1735 u33 33) u50 50),Z5414,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z6494 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3560,(R Z7282 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3870,(R (R Z7549 u18 18) u82 82),(R Z188 u67 67)⟩,⟨(R u32 Z1210 32),Z4911,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2001 u55 55),Z5743,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2985,(R Z6768 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z359,Z4124,(R Z7710 u89 89),Z359⟩,⟨(R u32 Z1418 32),Z5090,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2170,(R Z6006 u116 116),Z2170,Z2170⟩,⟨Z3182,(R (R Z6956 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R (R Z536 u9 9) u43 43),Z4354,(R (R Z536 u9 9) u43 43),(R (R Z536 u9 9) u43 43)⟩,⟨(R u32 Z1580 32),Z5247,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,Z6256,Z2333,Z2333⟩,⟨Z3424,(R (R Z7202 u18 18) u82 82),Z3424,Z3424⟩⟩,⟨⟨Z775,Z4594,Z775,Z775⟩,⟨Z1765,Z5507,Z1765,Z1765⟩,⟨(R u113 Z2519 113),(R Z6548 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3632,Z7330,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3675,(R (R Z7383 u116 116) u118 118),(R u1 Z36 1)⟩,⟨(R (R Z986 u67 67) u115 115),Z4733,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1866,Z5628,Z1866,Z1866⟩,⟨Z2748,(R Z6612 u118 118),Z2748,Z2748⟩⟩,⟨⟨Z275,Z3986,(R Z7587 u89 89),Z275⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4944,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5811,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3052,(R Z6812 u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z434 65),Z4206,Z7768,(R u65 Z434 65)⟩,⟨Z1466,Z5144,Z1466,Z1466⟩,⟨(R u107 Z2228 107),(R Z6084 u118 118),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7042 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z594,Z4438,Z594,Z594⟩,⟨(R u32 Z1639 32),Z5274,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2404 48),(R (R Z6369 u18 18) u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3460,Z7226,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R (R (R Z7515 u18 18) u82 82) u89 89),(R u1 Z92 1)⟩,⟨(R u21 Z1044 21),Z4777,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1919,Z5661,Z1919,Z1919⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6670 u116 116),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z295,Z4038,Z7611,Z295⟩,⟨(R (R Z1358 u82 82) u89 89),Z5014,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 Z2073 112),Z5852,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3109,Z6862,Z3109,Z3109⟩⟩,⟨⟨(R Z484 u9 9),Z4258,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1521 32),Z5189,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),Z6140,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3325,(R (R Z7092 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4498,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1657 96),Z5345,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z6417,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3525,Z7257,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z161,Z3849,(R (R (R Z7534 u18 18) u82 82) u118 118),Z161⟩,⟨(R u21 Z1160 21),Z4856,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1963,Z5721,Z1963,Z1963⟩,⟨Z2958,Z6732,Z2958,Z2958⟩⟩,⟨⟨Z330,Z4082,(R Z7695 u89 89),Z330⟩,⟨Z1381,Z5068,Z1381,Z1381⟩,⟨Z2138,Z5954,Z2138,Z2138⟩,⟨Z3151,Z6910,Z3151,Z3151⟩⟩,⟨⟨Z507,Z4306,Z507,Z507⟩,⟨(R u96 Z1559 96),Z5217,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u13 Z2302 13),(R Z6210 u116 116),(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3385,Z7151,Z3385,Z3385⟩⟩,⟨⟨(R u13 Z738 13),Z4550,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1750,Z5453,Z1750,Z1750⟩,⟨(R u112 Z2483 112),(R Z6504 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3569,(R (R Z7311 u18 18) u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3874,(R (R (R Z7554 u18 18) u82 82) u116 116),(R Z192 u67 67)⟩,⟨(R u32 Z1218 32),Z4923,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,Z5747,Z2007,Z2007⟩,⟨Z2991,Z6778,Z2991,Z2991⟩⟩,⟨⟨Z378,Z4138,(R Z7716 u89 89),Z378⟩,⟨(R u32 Z1425 32),Z5095,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2177,Z6026,Z2177,Z2177⟩,⟨(R (R Z3208 u110 110) u118 118),Z6961,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R u107 Z542 107),Z4370,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u96 Z1600 96),Z5254,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2343 u77 77) u110 110),(R Z6270 u116 116),(R (R Z2343 u77 77) u110 110),(R (R Z2343 u77 77) u110 110)⟩,⟨Z3432,(R (R Z7207 u18 18) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4610,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1787 u33 33) u43 43),Z5538,(R (R Z1787 u33 33) u43 43),(R (R Z1787 u33 33) u43 43)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6562,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3641,(R Z7346 u89 89),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7352 u89 89),(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4662,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,Z5600,Z1822,Z1822⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6578 u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z247,Z3879,(R (R (R Z7560 u18 18) u82 82) u118 118),Z247⟩,⟨(R u96 Z1235 96),Z4928,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2015 119),Z5752,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2996,(R (R Z6798 u18 18) u82 82),Z2996,Z2996⟩⟩,⟨⟨Z385,Z4154,Z7733,Z385⟩,⟨(R u96 Z1440 96),Z5105,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2185 u110 110),Z6038,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3234,Z6968,Z3234,Z3234⟩⟩,⟨⟨(R u107 Z551 107),Z4386,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1605 96),Z5259,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z6290,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3439,(R (R Z7213 u18 18) u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3697,(R (R Z7492 u18 18) u82 82),(R u1 Z44 1)⟩,⟨(R Z1010 u18 18),Z4755,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6630 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z283,Z4002,Z7595,Z283⟩,⟨(R Z1328 u18 18),Z4981,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u48 Z2045 48),Z5818,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3081,(R Z6829 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z470,Z4218,Z7780,Z470⟩,⟨(R u21 Z1484 21),Z5156,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u107 Z2233 107),Z6108,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7060,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z612,Z4454,Z612,Z612⟩,⟨(R u96 Z1646 96),Z5303,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 (R u107 Z2428 107) 112),(R (R (R Z6380 u18 18) u82 82) u116 116),(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨Z3503,(R (R Z7243 u89 89) u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R (R Z7522 u18 18) u82 82),(R u1 Z103 1)⟩,⟨(R u21 Z1098 21),Z4802,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1927,Z5690,Z1927,Z1927⟩,⟨(R Z2865 u55 55),Z6706,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z300,Z4056,Z7617,Z300⟩,⟨Z1364,Z5053,Z1364,Z1364⟩,⟨(R (R (R Z2105 u9 9) u33 33) u43 43),Z5867,(R (R (R Z2105 u9 9) u33 33) u43 43),(R (R (R Z2105 u9 9) u33 33) u43 43)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6873 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z492,Z4270,Z492,Z492⟩,⟨(R u32 Z1532 32),Z5197,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6158,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3333,Z7104,Z3333,Z3333⟩⟩,⟨⟨(R u13 Z680 13),Z4514,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5371,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2462 48),(R Z6426 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3540,Z7265,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z180,Z3861,(R (R (R Z7540 u18 18) u82 82) u116 116),Z180⟩,⟨(R u119 Z1192 119),Z4884,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5729,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6742 u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z347 u67 67),Z4096,(R Z7702 u89 89),(R Z347 u67 67)⟩,⟨(R Z1407 u89 89),Z5073,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2153,Z5968,Z2153,Z2153⟩,⟨Z3156,(R (R (R Z6948 u18 18) u82 82) u89 89),Z3156,Z3156⟩⟩,⟨⟨Z512,Z4326,Z512,Z512⟩,⟨(R u32 Z1573 32),Z5236,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u13 Z2310 13),Z6226,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3395,(R Z7165 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z744,Z4564,Z744,Z744⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z6528 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3614,(R (R Z7317 u18 18) u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,Z7362,(R u65 Z28 65)⟩,⟨(R u51 Z943 51),Z4710,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1845,Z5605,Z1845,Z1845⟩,⟨Z2645,Z6596,Z2645,Z2645⟩⟩,⟨⟨Z263,Z3883,(R Z7578 u89 89),Z263⟩,⟨(R u96 Z1242 96),Z4933,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2019 119),Z5771,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u51 Z3004 51),(R (R Z6803 u18 18) u82 82),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z392,Z4172,Z7746,Z392⟩,⟨(R u96 Z1450 96),Z5126,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u107 Z2218 107),Z6050,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨Z3249,(R Z7004 u118 118),Z3249,Z3249⟩⟩,⟨⟨Z565,Z4410,Z565,Z565⟩,⟨(R u32 Z1628 32),Z5264,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z6358 u18 18) u82 82) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3446,Z7218,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3704,(R (R (R Z7496 u18 18) u82 82) u118 118),(R u65 Z66 65)⟩,⟨Z1023,Z4763,Z1023,Z1023⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5649,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2823 119),Z6646,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z288,Z4014,Z7602,Z288⟩,⟨(R Z1333 u18 18),Z5003,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u112 Z2058 112),Z5830,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3099 u116 116),(R Z6842 u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z475,Z4228,Z7796,Z475⟩,⟨(R (R Z1514 u85 85) u89 89),Z5164,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u107 Z2237 107),Z6120,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3318,(R (R (R Z7084 u18 18) u82 82) u89 89),Z3318,Z3318⟩⟩,⟨⟨Z617,Z4470,Z617,Z617⟩,⟨(R u96 Z1650 96),Z5309,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 (R u107 Z2432 107) 112),(R (R Z6390 u18 18) u82 82),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨Z3510,Z7248,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z148,Z3827,(R (R (R Z7526 u18 18) u82 82) u118 118),Z148⟩,⟨(R (R Z1142 u82 82) u85 85),Z4811,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1934,Z5706,Z1934,Z1934⟩,⟨(R u113 Z2921 113),Z6718,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z310,Z4064,(R Z7622 u116 116),Z310⟩,⟨Z1373,Z5059,Z1373,Z1373⟩,⟨(R u107 Z2110 107),Z5871,(R u107 Z2110 107),(R u107 Z2110 107)⟩,⟨Z3135,Z6888,Z3135,Z3135⟩⟩,⟨⟨Z498,Z4280,Z498,Z498⟩,⟨(R u96 Z1546 96),Z5205,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),(R (R Z6180 u18 18) u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3341,(R Z7125 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4526,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1727,Z5389,Z1727,Z1727⟩,⟨(R u48 Z2471 48),Z6438,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3555,Z7271,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z185,Z3866,(R (R Z7545 u18 18) u82 82),Z185⟩,⟨Z1201,Z4906,Z1201,Z1201⟩,⟨Z1992,Z5734,Z1992,Z1992⟩,⟨Z2982,Z6754,Z2982,Z2982⟩⟩,⟨⟨(R Z352 u67 67),Z4114,(R (R Z7706 u89 89) u116 116),(R Z352 u67 67)⟩,⟨(R Z1412 u89 89),Z5078,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2162,Z5992,Z2162,Z2162⟩,⟨Z3165,(R (R Z6952 u18 18) u82 82),Z3165,Z3165⟩⟩,⟨⟨(R Z533 u9 9),Z4338,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1577 32),Z5242,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u13 Z2314 13),(R (R Z6240 u18 18) u82 82),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3417,Z7185,Z3417,Z3417⟩⟩,⟨⟨(R Z772 u77 77),Z4582,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1761,Z5493,Z1761,Z1761⟩,⟨(R u113 Z2516 113),Z6536,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3618,Z7323,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,Z7376,(R u65 Z32 65)⟩,⟨(R Z957 u17 17),Z4722,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1857,Z5624,Z1857,Z1857⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6606 u116 116),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨(R Z269 u5 5),Z3978,(R (R Z7582 u89 89) u116 116),(R Z269 u5 5)⟩,⟨Z1255,Z4938,Z1255,Z1255⟩,⟨Z2025,Z5800,Z2025,Z2025⟩,⟨(R u107 Z3035 107),Z6808,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z403,Z4194,Z7752,Z403⟩,⟨(R u96 Z1457 96),Z5140,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u107 Z2225 107),Z6070,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u119 Z3255 119),(R Z7029 u118 118),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z590,Z4430,Z590,Z590⟩,⟨(R u32 Z1634 32),Z5270,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2364 48),(R (R Z6364 u18 18) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3454,(R Z7222 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R (R (R Z7512 u18 18) u82 82) u89 89),(R u1 Z89 1)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4773,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1911,Z5658,Z1911,Z1911⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z6664 u116 116),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z292,Z4024,(R Z7606 u116 116),Z292⟩,⟨(R (R Z1355 u82 82) u89 89),Z5008,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2067 112),Z5845,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3104 u116 116),(R Z6857 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z479,Z4242,(R Z7811 u118 118),Z479⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5184,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2241 107),Z6130,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3322,(R (R Z7088 u18 18) u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u13 Z634 13),Z4486,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1654 96),Z5328,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z6413,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3521,(R Z7252 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3831,(R (R Z7531 u18 18) u82 82),Z158⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4848,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1951,Z5715,Z1951,Z1951⟩,⟨(R u113 Z2933 113),(R Z6725 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z326 u5 5),Z4074,(R Z7690 u89 89),(R Z326 u5 5)⟩,⟨Z1377,Z5064,Z1377,Z1377⟩,⟨(R u107 Z2125 107),(R Z5930 u116 116),(R u107 Z2125 107),(R u107 Z2125 107)⟩,⟨Z3144,(R (R Z6903 u18 18) u82 82),Z3144,Z3144⟩⟩,⟨⟨Z503,Z4294,Z503,Z503⟩,⟨(R u96 Z1556 96),Z5213,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),Z6198,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3378,(R Z7139 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u13 Z735 13),Z4540,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5417,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z6497 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3561,(R (R Z7307 u18 18) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3871,(R (R Z7550 u18 18) u82 82),(R Z189 u67 67)⟩,⟨(R u32 Z1212 32),Z4916,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2002 u55 55),Z5744,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2988,Z6769,Z2988,Z2988⟩⟩,⟨⟨Z360,Z4126,(R (R Z7712 u89 89) u116 116),Z360⟩,⟨(R u32 Z1419 32),Z5091,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,(R Z6008 u116 116),Z2171,Z2171⟩,⟨Z3184,(R (R Z6957 u18 18) u82 82),Z3184,Z3184⟩⟩,⟨⟨(R Z537 u43 43),Z4358,(R Z537 u43 43),(R Z537 u43 43)⟩,⟨(R u32 Z1581 32),Z5248,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,Z6260,Z2335,Z2335⟩,⟨Z3425,(R (R (R Z7204 u18 18) u82 82) u89 89),Z3425,Z3425⟩⟩,⟨⟨Z777,Z4596,Z777,Z777⟩,⟨(R u51 Z1771 51),Z5508,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z6550 u118 118),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3635,Z7331,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3677,(R Z7385 u116 116),(R u1 Z37 1)⟩,⟨(R (R Z988 u67 67) u115 115),Z4734,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1867 u116 116),Z5629,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2749,Z6617,Z2749,Z2749⟩⟩,⟨⟨Z276,Z3988,Z7589,Z276⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4945,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5813,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3054,(R Z6813 u118 118),Z3054,Z3054⟩⟩,⟨⟨(R u65 Z441 65),Z4210,Z7769,(R u65 Z441 65)⟩,⟨(R u13 Z1476 13),Z5145,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u107 Z2229 107),Z6090,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7043,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z595,Z4442,Z595,Z595⟩,⟨(R u32 Z1642 32),Z5280,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),(R (R Z6370 u18 18) u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3463,(R Z7238 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R (R (R (R Z7516 u18 18) u82 82) u89 89) u116 116),(R u1 Z99 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4779,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1920,Z5671,Z1920,Z1920⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6672 u116 116),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z296,Z4042,(R Z7612 u116 116),Z296⟩,⟨(R Z1359 u82 82),Z5016,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u112 Z2074 112),Z5863,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3115,(R Z6863 u116 116),Z3115,Z3115⟩⟩,⟨⟨Z486,Z4262,Z486,Z486⟩,⟨(R u32 Z1522 32),Z5191,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z6142,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3326,(R (R Z7093 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4502,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1658 96),Z5360,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),Z6418,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3528,(R Z7259 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z162,Z3854,(R (R Z7536 u18 18) u82 82),Z162⟩,⟨(R Z1173 u55 55),Z4861,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5724,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2959,(R (R Z6734 u18 18) u82 82),Z2959,Z2959⟩⟩,⟨⟨Z334,Z4084,(R Z7697 u89 89),Z334⟩,⟨Z1385,Z5069,Z1385,Z1385⟩,⟨Z2141,Z5955,Z2141,Z2141⟩,⟨Z3152,(R Z6912 u118 118),Z3152,Z3152⟩⟩,⟨⟨Z508,Z4310,Z508,Z508⟩,⟨(R u96 Z1560 96),Z5221,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u13 Z2304 13),(R Z6212 u116 116),(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3388,(R Z7153 u118 118),Z3388,Z3388⟩⟩,⟨⟨(R u13 Z739 13),Z4554,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1752,Z5454,Z1752,Z1752⟩,⟨(R u112 Z2484 112),(R (R Z6514 u89 89) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3572,(R (R Z7312 u18 18) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3875,(R (R (R Z7555 u18 18) u82 82) u116 116),(R u65 Z221 65)⟩,⟨(R u32 Z1219 32),Z4924,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2009 119),Z5748,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2992,(R (R Z6793 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z379,Z4142,(R (R (R Z7718 u89 89) u116 116) u118 118),Z379⟩,⟨(R u32 Z1426 32),Z5098,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2178,Z6030,Z2178,Z2178⟩,⟨(R (R Z3210 u110 110) u118 118),Z6962,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z544,Z4374,Z544,Z544⟩,⟨(R u96 Z1601 96),Z5255,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6272 u116 116),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3433,(R (R Z7208 u18 18) u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4614,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u107 Z1796 107),Z5583,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6570,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3644,(R (R Z7347 u89 89) u116 116),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3656,Z7353,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4666,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,Z5601,Z1828,Z1828⟩,⟨(R u51 Z2633 51),(R Z6580 u116 116),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z259,Z3880,(R (R Z7564 u18 18) u82 82),Z259⟩,⟨(R u96 Z1236 96),Z4929,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z5757,Z2016,Z2016⟩,⟨Z2997,(R (R Z6799 u18 18) u82 82),Z2997,Z2997⟩⟩,⟨⟨Z386,Z4162,Z7734,Z386⟩,⟨(R u96 Z1444 96),Z5116,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2187 u110 110),(R (R Z6045 u18 18) u82 82),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3235 u55 55),(R (R Z6987 u89 89) u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u107 Z554 107),Z4390,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 Z1606 96),Z5260,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),(R (R Z6349 u18 18) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3441,(R (R Z7214 u18 18) u82 82),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3699,(R (R Z7493 u18 18) u82 82),(R u65 Z62 65)⟩,⟨Z1014,Z4757,Z1014,Z1014⟩,⟨Z1873,Z5644,Z1873,Z1873⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6632 u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z284,Z4006,Z7597,Z284⟩,⟨(R Z1329 u18 18),Z4986,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u48 Z2047 48),Z5820,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3082,(R Z6830 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z471,Z4220,Z7781,Z471⟩,⟨(R u13 Z1485 13),Z5158,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u107 Z2234 107),(R (R Z6113 u18 18) u82 82),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7066,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z613,Z4458,Z613,Z613⟩,⟨(R u96 Z1647 96),Z5304,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z6381 u18 18) u82 82) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3505,(R Z7245 u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R (R Z7523 u18 18) u82 82),(R u1 Z104 1)⟩,⟨(R u21 Z1099 21),Z4803,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1929,Z5692,Z1929,Z1929⟩,⟨Z2866,Z6712,Z2866,Z2866⟩⟩,⟨⟨Z305,Z4058,(R (R Z7618 u116 116) u118 118),Z305⟩,⟨Z1368,Z5056,Z1368,Z1368⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),Z5868,(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57)⟩,⟨Z3132,(R Z6877 u118 118),Z3132,Z3132⟩⟩,⟨⟨Z495,Z4274,Z495,Z495⟩,⟨(R u32 Z1533 32),Z5198,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6166,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3335,Z7105,Z3335,Z3335⟩⟩,⟨⟨Z697,Z4516,Z697,Z697⟩,⟨Z1712,Z5372,Z1712,Z1712⟩,⟨(R u48 Z2463 48),(R Z6427 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3542,(R Z7266 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z181,Z3862,(R (R (R Z7541 u18 18) u82 82) u118 118),Z181⟩,⟨(R u119 Z1193 119),Z4900,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1977,Z5730,Z1977,Z1977⟩,⟨Z2973,(R (R Z6750 u18 18) u82 82),Z2973,Z2973⟩⟩,⟨⟨(R Z348 u67 67),Z4102,(R Z7703 u89 89),(R Z348 u67 67)⟩,⟨(R Z1408 u89 89),Z5075,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2156,(R (R Z5974 u18 18) u82 82),Z2156,Z2156⟩,⟨Z3157,(R (R Z6949 u18 18) u82 82),Z3157,Z3157⟩⟩,⟨⟨Z517,Z4330,Z517,Z517⟩,⟨(R u32 Z1574 32),Z5237,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u13 Z2311 13),Z6230,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3397,(R (R Z7174 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z749,Z4570,Z749,Z749⟩,⟨Z1758,Z5463,Z1758,Z1758⟩,⟨(R u113 Z2509 113),(R Z6530 u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3615,(R (R Z7318 u18 18) u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3663,(R Z7364 u116 116),(R u65 Z29 65)⟩,⟨(R u51 Z954 51),Z4714,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1846,Z5606,Z1846,Z1846⟩,⟨Z2646,Z6598,Z2646,Z2646⟩⟩,⟨⟨Z264,Z3885,(R Z7579 u89 89),Z264⟩,⟨(R u96 Z1244 96),Z4934,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2020 119),Z5785,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3006,(R (R Z6804 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨Z398,Z4174,Z7747,Z398⟩,⟨(R u96 Z1451 96),Z5127,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u107 Z2219 107),(R Z6058 u89 89),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u119 Z3251 119),(R Z7010 u116 116),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z567,Z4414,Z567,Z567⟩,⟨(R u32 Z1629 32),Z5265,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z6360 u18 18) u82 82) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3447,Z7219,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,(R (R Z7498 u18 18) u82 82),(R u65 Z68 65)⟩,⟨(R Z1036 u82 82),Z4767,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1899,Z5650,Z1899,Z1899⟩,⟨(R u119 Z2827 119),Z6648,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z289,Z4016,Z7603,Z289⟩,⟨Z1349,Z5004,Z1349,Z1349⟩,⟨(R u112 Z2061 112),Z5835,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3100 u116 116),(R Z6843 u118 118),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z476,Z4234,(R Z7797 u116 116),Z476⟩,⟨(R (R Z1515 u77 77) u89 89),Z5173,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u107 Z2238 107),(R Z6125 u89 89),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3319,(R (R Z7085 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u13 Z621 13),Z4474,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1651 96),Z5310,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 (R u107 Z2433 107) 112),(R (R Z6394 u18 18) u82 82),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3515,Z7249,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z152,Z3828,(R (R Z7528 u18 18) u82 82),Z152⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4812,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1943,Z5707,Z1943,Z1943⟩,⟨(R u113 Z2924 113),(R Z6720 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z320,Z4066,Z7631,Z320⟩,⟨Z1374,Z5060,Z1374,Z1374⟩,⟨(R u107 Z2113 107),Z5872,(R u107 Z2113 107),(R u107 Z2113 107)⟩,⟨Z3138,(R Z6890 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z499,Z4282,Z499,Z499⟩,⟨(R u96 Z1547 96),Z5206,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),Z6182,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3352,Z7130,Z3352,Z3352⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4534,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1730,Z5410,Z1730,Z1730⟩,⟨(R u112 Z2473 112),Z6442,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3557,Z7276,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z186,Z3868,(R (R (R Z7546 u18 18) u82 82) u116 116),Z186⟩,⟨(R u32 Z1203 32),Z4908,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1998 u55 55),Z5735,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2983,(R (R Z6765 u18 18) u82 82),Z2983,Z2983⟩⟩,⟨⟨Z353,Z4118,(R (R Z7707 u89 89) u118 118),Z353⟩,⟨Z1413,Z5083,Z1413,Z1413⟩,⟨Z2164,Z5994,Z2164,Z2164⟩,⟨Z3180,(R (R (R Z6953 u18 18) u82 82) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R (R Z534 u9 9) u43 43),Z4342,(R (R Z534 u9 9) u43 43),(R (R Z534 u9 9) u43 43)⟩,⟨(R u32 Z1578 32),Z5244,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u13 Z2315 13),Z6244,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3418,Z7186,Z3418,Z3418⟩⟩,⟨⟨(R Z773 u77 77),Z4586,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1762,Z5502,Z1762,Z1762⟩,⟨(R u113 Z2517 113),Z6538,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3619,(R Z7326 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3670,(R Z7378 u118 118),(R (R u65 Z34 65) u67 67)⟩,⟨Z967,Z4730,Z967,Z967⟩,⟨Z1859,Z5625,Z1859,Z1859⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6608 u116 116),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R Z270 u5 5),Z3982,(R (R Z7583 u89 89) u118 118),(R Z270 u5 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4939,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2030,Z5801,Z2030,Z2030⟩,⟨(R u107 Z3044 107),Z6809,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z404,Z4198,Z7753,Z404⟩,⟨(R u96 Z1458 96),Z5141,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u107 Z2226 107),(R Z6079 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3260,(R Z7030 u118 118),Z3260,Z3260⟩⟩,⟨⟨Z591,Z4432,Z591,Z591⟩,⟨(R u32 Z1636 32),Z5272,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2401,(R (R Z6366 u18 18) u82 82),Z2401,Z2401⟩,⟨Z3455,Z7224,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R (R (R Z7513 u18 18) u82 82) u89 89),(R u1 Z90 1)⟩,⟨(R Z1040 u116 116),Z4774,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1912,Z5659,Z1912,Z1912⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6666 u116 116),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z293,Z4030,Z7609,Z293⟩,⟨(R Z1356 u89 89),Z5009,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2070 112),Z5849,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3105,(R Z6858 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R Z481 u9 9),Z4246,(R Z7821 u116 116),(R Z481 u9 9)⟩,⟨Z1519,Z5185,Z1519,Z1519⟩,⟨Z2242,Z6132,Z2242,Z2242⟩,⟨Z3323,(R (R (R Z7089 u18 18) u82 82) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4494,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u96 Z1655 96),Z5340,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z6414,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3522,Z7254,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z159,Z3832,(R (R Z7532 u18 18) u82 82),Z159⟩,⟨(R (R Z1147 u82 82) u118 118),Z4854,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1954,Z5716,Z1954,Z1954⟩,⟨(R u113 Z2936 113),(R Z6726 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z328,Z4078,(R (R Z7691 u89 89) u116 116),Z328⟩,⟨Z1379,Z5065,Z1379,Z1379⟩,⟨Z2134,(R Z5934 u118 118),Z2134,Z2134⟩,⟨Z3145,Z6907,Z3145,Z3145⟩⟩,⟨⟨Z504,Z4298,Z504,Z504⟩,⟨(R u96 Z1557 96),Z5214,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),Z6202,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3380,Z7145,Z3380,Z3380⟩⟩,⟨⟨(R u13 Z736 13),Z4542,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5432,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R Z6498 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3564,(R (R (R Z7309 u18 18) u82 82) u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3872,(R (R Z7551 u18 18) u82 82),(R Z190 u67 67)⟩,⟨(R u32 Z1215 32),Z4921,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,Z5745,Z2004,Z2004⟩,⟨Z2989,Z6771,Z2989,Z2989⟩⟩,⟨⟨Z375,Z4128,(R (R Z7713 u89 89) u118 118),Z375⟩,⟨(R u32 Z1420 32),Z5092,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2172,(R Z6012 u118 118),Z2172,Z2172⟩,⟨Z3191,(R (R Z6958 u18 18) u82 82),Z3191,Z3191⟩⟩,⟨⟨(R (R Z538 u9 9) u43 43),Z4362,(R (R Z538 u9 9) u43 43),(R (R Z538 u9 9) u43 43)⟩,⟨(R u32 Z1582 32),Z5250,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z6261,Z2338,Z2338⟩,⟨Z3427,(R (R Z7205 u18 18) u82 82),Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4602,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1772,Z5511,Z1772,Z1772⟩,⟨(R u113 Z2556 113),(R Z6552 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3637,(R Z7343 u89 89),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3680,(R Z7387 u116 116),(R u1 Z39 1)⟩,⟨Z989,Z4741,Z989,Z989⟩,⟨(R Z1868 u116 116),Z5630,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2750,Z6618,Z2750,Z2750⟩⟩,⟨⟨Z277,Z3990,Z7590,Z277⟩,⟨Z1307,Z4955,Z1307,Z1307⟩,⟨(R u48 Z2039 48),Z5814,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3075,Z6815,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z447 65),Z4212,(R Z7770 u116 116),(R u65 Z447 65)⟩,⟨(R u13 Z1478 13),Z5146,(R u13 Z1478 13),(R u13 Z1478 13)⟩,⟨(R u107 Z2230 107),Z6098,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7051,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z599,Z4444,Z599,Z599⟩,⟨(R u96 Z1643 96),Z5287,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),(R (R Z6374 u18 18) u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3464,(R Z7240 u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R (R (R (R Z7517 u18 18) u82 82) u89 89) u118 118),(R u1 Z100 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4780,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1922,Z5679,Z1922,Z1922⟩,⟨Z2840,(R Z6680 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z297,Z4046,(R Z7613 u118 118),Z297⟩,⟨Z1360,Z5028,Z1360,Z1360⟩,⟨(R u112 Z2076 112),Z5864,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3121,(R Z6864 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z488,Z4264,Z488,Z488⟩,⟨(R u32 Z1523 32),Z5192,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),(R Z6146 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3327,Z7099,Z3327,Z3327⟩⟩,⟨⟨Z671,Z4506,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5362,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2459 48),Z6420,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3530,(R Z7260 u118 118),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z163,Z3858,(R (R Z7537 u18 18) u82 82),Z163⟩,⟨(R u119 Z1181 119),Z4863,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1972 u110 110),Z5725,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2962,(R Z6737 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z335,Z4086,(R Z7698 u89 89),Z335⟩,⟨Z1394,Z5070,Z1394,Z1394⟩,⟨Z2144,Z5958,Z2144,Z2144⟩,⟨Z3153,(R (R Z6918 u18 18) u82 82),Z3153,Z3153⟩⟩,⟨⟨Z509,Z4314,Z509,Z509⟩,⟨(R u96 Z1561 96),Z5225,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u13 Z2305 13),(R Z6213 u118 118),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3392,Z7157,Z3392,Z3392⟩⟩,⟨⟨(R u13 Z740 13),Z4556,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1753,Z5455,Z1753,Z1753⟩,⟨(R u112 Z2485 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3575,(R (R Z7313 u18 18) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3876,(R (R (R Z7556 u18 18) u82 82) u116 116),(R u65 Z227 65)⟩,⟨(R u32 Z1221 32),Z4925,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2010,Z5749,Z2010,Z2010⟩,⟨Z2993,(R (R (R Z6795 u18 18) u82 82) u89 89),Z2993,Z2993⟩⟩,⟨⟨Z380,Z4146,(R (R Z7722 u89 89) u116 116),Z380⟩,⟨(R u32 Z1430 32),Z5100,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2182,Z6034,Z2182,Z2182⟩,⟨Z3211,Z6963,Z3211,Z3211⟩⟩,⟨⟨(R u107 Z545 107),Z4378,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 Z1602 96),Z5256,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6273 u118 118),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3434,(R (R (R Z7209 u18 18) u82 82) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4622,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5590,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6572,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3645,(R (R Z7348 u89 89) u118 118),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34903 ok34903)
