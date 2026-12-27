import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s29983 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 7583703057) (lf 9150566931048665137180) (lf 7583703057) (lf 7583703057)) (node (lf 133605361377491) (lf 725162012505718792) (lf 133605361377491) (lf 133605361377491)) (node (lf 134706483601589) (lf 9076743914961557405704) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13892968591) (lf 981868287690825752) (lf 13892968591) (lf 13892968591)) (node (lf 16711622839) (lf 7379472340983537303592) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 141297310679060) (lf 5973286937) (lf 5973286937)) (node (lf 67627146502203) (lf 882796790993436692) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 10404369013426501148682) (lf 1135024762163740707) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564857) (lf 8855401021365870575662) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 1107975679092113444) (lf 8523603999) (lf 8523603999)) (node (lf 3293449) (lf 7748515307749944885286) (lf 3293449) (lf 3293449))) (node (node (lf 1324087980348203042) (lf 6715425574329711493144) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 128107132035269) (lf 9298122885732774887482) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 15570108449) (lf 136905372803303) (lf 136905372803303)) (lf 3391803))) (node (node (node (lf 40134926016521) (lf 3277175) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538661834789) (lf 6641611579735509680158) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135043605) (lf 1157540562082611208) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 127552744914956) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674638256168252850312) (lf 810734798842003486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845889723) (lf 7379535391378320605224) (lf 16845889723) (lf 16845889723)) (node (lf 52232909905947) (lf 137449758998548) (lf 52232909905947) (lf 52232909905947)) (node (lf 14020102025499227619420) (lf 16509747220) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85837127663781805736230924) (lf 7379409277394614468624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 7822320306140008218676) (lf 581699) (lf 581699)) (node (lf 1056857) (lf 1098969579348983846) (lf 1056857) (lf 1056857)) (node (lf 3326229) (lf 14093533234) (lf 3326229) (lf 3326229))) (node (node (lf 89464347826477860678565896) (lf 6346391615862070296604) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912724033677) (lf 9298239987019668127816) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007723) (lf 1099005863232700520) (lf 1007723) (lf 1007723)) (lf 3211591))) (node (node (node (lf 24740152582155) (lf 3416479) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339772698647) (lf 7896026205547059920926) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641470535) (lf 88520081686540) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310192311) (lf 9224110705267177717774) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1252047979033067543) (lf 819750794189783086) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058221) (lf 9150548923247225389096) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051418) (lf 1157560354231730198) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1153061709118619838) (lf 9002956946363166375958) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 8191075032088930599054) (lf 9371756716550672252944) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 8855337975369133785142) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 134151224066098) (lf 1712289) (lf 1712289)) (node (lf 3490077) (lf 134153707094086) (lf 3490077) (lf 3490077))) (node (node (lf 1523884) (lf 6862945485923151052828) (lf 1523884) (lf 1523884)) (node (lf 114363102445710) (lf 9372026966613175435342) (lf 114363102445710) (lf 114363102445710)) (node (lf 8523751503) (lf 675614712372822024) (lf 8523751503) (lf 8523751503)) (lf 3227987))) (node (node (node (lf 25840603766799) (lf 963849490866397200) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107986675685179542) (lf 8043681222930297585694) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 118211661586583) (lf 1157516373229092878) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 8560235084195285319694) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 972878685320454294) (lf 1144014369366499382) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325087) (lf 9150404811357684154414) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 1157560354500165658) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 11006263332) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 7895909108658213191704) (lf 1351717) (lf 1351717)) (node (lf 1035945575865450695) (lf 9150666024534118629430) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16443547813) (lf 1157560357318737988) (lf 16443547813) (lf 16443547813)) (lf 3506473)) (node (node (lf 1433647) (lf 7379535384781250838556) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 9298276037806919712880) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011328954544) (lf 747672308289945608) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3473761)))) (node (node (node (node (lf 1368201) (lf 3408241) (lf 1368201) (lf 1368201)) (node (lf 16174686383) (lf 9372080982320913285148) (lf 16174686383) (lf 16174686383)) (node (lf 133055538430163) (lf 747686057956655112) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905641074869) (lf 1044912086343385100) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 26939175854089) (lf 1143997876692082712) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416524441) (lf 9150368779262130241576) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 10804936724) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140411) (lf 1098969576328445972) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 102265185861787) (lf 1144034160575987779) (lf 102265185861787) (lf 102265185861787)) (node (lf 1548473) (lf 9150566940944269787182) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 882796797234806822) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 9076689888258703278118) (lf 3211535) (lf 3211535))) (node (node (lf 15503532199) (lf 7600878297068635340824) (lf 15503532199) (lf 15503532199)) (node (lf 128106595131529) (lf 9298140900131284402234) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 16375881844) (lf 136904835899593) (lf 136904835899593)) (lf 3408193))) (node (node (node (lf 1188989886728896521) (lf 3408249) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64324987297813) (lf 8043564129339985739806) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785989) (lf 1157559253780561928) (lf 121510330785989) (lf 121510330785989)) (node (lf 1684415537855774774) (lf 9076743917160580661260) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 46732801155093) (lf 981871586225709086) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124077) (lf 9150422822457658785832) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955625000986) (lf 88520752775190) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 14020102025498824769596) (lf 91269531746326) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1302559) (lf 6641584550441164013584) (lf 1302559) (lf 1302559)) (node (lf 1459208065542299714) (lf 7822347327737772490804) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1827033) (lf 1157562554328760358) (lf 1827033) (lf 1827033)) (node (lf 3293463) (lf 16778215474) (lf 3293463) (lf 3293463))) (node (node (lf 128105521160357) (lf 6862900449926877265948) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758931085) (lf 9371900864724097204300) (lf 13758931085) (lf 13758931085)) (node (lf 16174915757) (lf 1157560360539963508) (lf 16174915757) (lf 16174915757)) (lf 3375433))) (node (node (node (lf 9887797121270329483274) (lf 3539325) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 30239992635415) (lf 7379535385880762466334) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 1157540562351046668) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957968232630) (lf 945833992576712718) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12282224791) (lf 900818886352986164) (lf 12282224791) (lf 12282224791)) (node (lf 4228341815) (lf 9372080988917983051816) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 747686059164614682) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 107762474844186) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 9371765723749927010320) (lf 1318945) (lf 1318945)) (node (lf 1468220762355195970) (lf 8855364996966898057270) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1892581) (lf 141304022384690) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 9002956972751445442630) (lf 3178789) (lf 3178789))) (node (node (lf 1351112876781576204) (lf 8043555121041219354652) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1712209) (lf 9372026969911710318676) (lf 1712209) (lf 1712209)) (node (lf 7181295663) (lf 9126969352) (lf 7181295663) (lf 7181295663)) (lf 3391829))) (node (node (node (lf 43432789794827) (lf 702645109250031640) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825655849) (lf 9150512888952648220702) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571270) (lf 891801246435426318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302006923448) (lf 10066509844) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 17044376608779) (lf 1117002666804314179) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819226783) (lf 7600959373956556062766) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 141298250432548) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 108862657576996) (lf 3293443) (lf 3293443))) (node (node (lf 1315079681179164706) (lf 6862900447727854010392) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 57729259987013) (lf 9372080996614564446262) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 13288874054) (lf 15638257831) (lf 15638257831)) (lf 3457325)) (node (node (lf 11879702671) (lf 8043618171436002656284) (lf 11879702671) (lf 11879702671)) (node (lf 16174948553) (lf 88519813898248) (lf 16174948553) (lf 16174948553)) (node (lf 16846348531) (lf 891787497708077064) (lf 16846348531) (lf 16846348531)) (lf 3162467)))) (node (node (node (node (lf 1630351) (lf 3506545) (lf 1630351) (lf 1630351)) (node (lf 16174686377) (lf 7379454321087469649950) (lf 16174686377) (lf 16174686377)) (node (lf 48933972369429) (lf 882794046778015752) (lf 48933972369429) (lf 48933972369429)) (node (lf 9298276040563618382004) (lf 9224110704167666089996) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 82209907429036952849072140) (lf 837755297094647836) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67624059232307) (lf 7822230227550390878248) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711885013) (lf 1318932) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663513306) (lf 13288128532) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 119859250970779) (lf 6420151563962208682000) (lf 119859250970779) (lf 119859250970779)) (node (lf 1515697) (lf 9298276001523035996206) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 11140382753) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 134151559610406) (lf 3440913) (lf 3440913))) (node (node (lf 26940786663461) (lf 8043618169236979400728) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 9372080998813587701818) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 17249026170) (lf 132506789159081) (lf 132506789159081)) (lf 3522881))) (node (node (node (lf 13490266249) (lf 3506553) (lf 13490266249) (lf 13490266249)) (node (lf 1098981675520925860) (lf 7600869293167915466782) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206597) (lf 725157614727577612) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672231) (lf 9529622542) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1243039680132513813) (lf 900812289283219496) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094074909) (lf 8043681228427855724584) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 17248206870) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980549853) (lf 9002893895968383074326) (lf 16980549853) (lf 16980549853))) (node (node (lf 34636696870927) (lf 7895963147455695224848) (lf 34636696870927) (lf 34636696870927)) (node (lf 125907840344261) (lf 9372026952319524274228) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810649) (lf 409633) (lf 1810649) (lf 1810649)) (node (lf 3424537) (lf 127556503011396) (lf 3424537) (lf 3424537))) (node (node (lf 8560118009301034123428) (lf 7822131141761518780444) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6375989319) (lf 8043744299713359953998) (lf 6375989319) (lf 6375989319)) (node (lf 138554573095116) (lf 76974940848136) (lf 138554573095116) (lf 138554573095116)) (lf 3490121))) (node (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 7896044219945569435678) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 1125988426924900364) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2039929) (lf 7748524301755060109326) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 963869282075697204) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 9372026947921477763116) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 10805788698) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 134150754304026) (lf 1056881) (lf 1056881))) (node (node (lf 270353) (lf 9150512881256066826256) (lf 270353) (lf 270353)) (node (lf 13893181639) (lf 9371900852629469298742) (lf 13893181639) (lf 13893181639)) (node (lf 1908965) (lf 13154656324) (lf 1908965) (lf 1908965)) (node (lf 3326245) (lf 137453047332946) (lf 3326245) (lf 3326245))) (node (node (lf 11611185293) (lf 6862999529118679597084) (lf 11611185293) (lf 11611185293)) (node (lf 5436448841) (lf 9371927891819419615318) (lf 5436448841) (lf 5436448841)) (node (lf 13503584177088205799470) (lf 1125974681820758024) (lf 13503584177088205799470) (lf 13503584177088205799470)) (lf 3211609))) (node (node (node (lf 9961593105864873598986) (lf 810731500307120152) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825639449) (lf 8043744273325080887326) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 17248141326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827377979483) (lf 10334978068) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738724379) (lf 1144026463994478659) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 9371846805035894243374) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 11006910500) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 127554355527716) (lf 3416479) (lf 3416479))) (node (node (lf 125355869667493) (lf 8043492068447412797464) (lf 125355869667493) (lf 125355869667493)) (node (lf 99135754527527676485877828) (lf 8043699252721969889338) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 1044943976006484038) (lf 1908841) (lf 1908841)) (lf 3195187)) (node (node (lf 3288719405) (lf 9371783744745506291740) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 134151224172660) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 7748524298456525225992) (lf 68727597867093) (lf 68727597867093)) (lf 3309923)))) (node (node (node (node (lf 891803995751956616) (lf 3309941) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 1378131176279400482) (lf 9371702681051725103134) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 46734814781461) (lf 9127075848) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 107761535320076) (lf 2023543) (lf 2023543))) (node (node (lf 97316510998665) (lf 1116978477548462108) (lf 97316510998665) (lf 97316510998665)) (node (lf 11585104751533025091610) (lf 7896026211044618059816) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711884953) (lf 141302814277652) (lf 16711884953) (lf 16711884953)) (node (lf 1144052310303523002) (lf 1107994367903711252) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 33537051025421) (lf 6862891436130552741904) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105521) (lf 7896026217641687826484) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 945847192018108454) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 13153894450) (lf 3178773) (lf 3178773))) (node (node (lf 57727112241161) (lf 8043744270026546003992) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495245659191222340) (lf 9298086864632337252424) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 8855486620552901755048) (lf 1157559258746617938) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260741))) (node (node (node (lf 1812045835) (lf 3244411) (lf 1812045835) (lf 1812045835)) (node (lf 1098981675520925860) (lf 9371756724247253647390) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716100) (lf 725164211797442572) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775308983) (lf 82472901722126) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447000599) (lf 1080956277062393896) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 8855364989270316662824) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855771) (lf 1157552657650221078) (lf 138003407855771) (lf 138003407855771)) (node (lf 8523800671) (lf 127553416003606) (lf 8523800671) (lf 8523800671))) (node (node (lf 86441664369572614550798350) (lf 7379481334988652527632) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 116561924391109) (lf 8043618185729653817398) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 115459526115378) (lf 1777873) (lf 1777873)) (node (lf 3277083) (lf 8560235113882099269700) (lf 3277083) (lf 3277083))) (node (node (lf 8560118009301034107016) (lf 9150296715071022415900) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858267791) (lf 9371909873022863589454) (lf 114912858267791) (lf 114912858267791)) (node (lf 138553767592108) (lf 5682236760618164142088) (lf 138553767592108) (lf 138553767592108)) (lf 3490125))) (node (node (node (lf 918828892453732493) (lf 711647910458277904) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135801968320663) (lf 9297996769550045495326) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 1157507577135939598) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950812216) (lf 127552879132686) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210772) (lf 1144013269854871604) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341871) (lf 7600878309163263246382) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 1044923634571608090) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 91270471270436) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 9372080975723843518480) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 9298122883533751631926) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007269) (lf 1157552660737228868) (lf 2007269) (lf 2007269)) (node (lf 3260711) (lf 135256305746036) (lf 3260711) (lf 3260711))) (node (node (lf 1417357) (lf 7896026204447548293148) (lf 1417357) (lf 1417357)) (node (lf 7583965201) (lf 9372081014206750490710) (lf 7583965201) (lf 7583965201)) (node (lf 7584161873) (lf 6125057697579801018376) (lf 7584161873) (lf 7584161873)) (lf 3318163))) (node (node (node (lf 96217938927759) (lf 918817891968114712) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639513) (lf 9371927861033094037534) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 1157559254183215118) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 11006148628) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738707979) (lf 1144027563506122819) (lf 50031738707979) (lf 50031738707979)) (node (lf 466993) (lf 9150512897748741242926) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 1044925284308811812) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 9002956954059747770404) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 7379454317788934766616) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614661) (lf 9298086856935755857978) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 14093533217) (lf 66527500509225) (lf 66527500509225)) (lf 3391797)) (node (node (lf 3288702993) (lf 8043735265026314502172) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846519874) (lf 725157614459142152) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1675405039931916340) (lf 135249057988616) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3309929))))) (node (node (node (node (node (lf 141841429446666) (lf 3309935) (lf 141841429446666) (lf 141841429446666)) (node (lf 11879702701) (lf 9298140883638609985564) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970954121427) (lf 1157507576733286408) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104933028053) (lf 78074720927756) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927837191354318991) (lf 1080947480969371672) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622761) (lf 7379481348182792060968) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 90170758299668) (lf 8120901657) (lf 8120901657)) (node (lf 13946297033705294348346) (lf 11140382740) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 102815008792731) (lf 1144031961552699427) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564849) (lf 9150548926545760272430) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 1157560355171254308) (lf 14967070935) (lf 14967070935)) (node (lf 3358987) (lf 9002893904764476096550) (lf 3358987) (lf 3358987))) (node (node (lf 100617059377319) (lf 7600869289869380583448) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455598217) (lf 9371909862027747311674) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 15570575464) (lf 132506789404873) (lf 132506789404873)) (lf 3506491))) (node (node (node (lf 40134926082057) (lf 3309943) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 6715398556030482104350) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 1044923633363648520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684415537923154006) (lf 134149814779916) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7674638256168252833928) (lf 819741998096760862) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16845856923) (lf 7600896320263237877800) (lf 16845856923) (lf 16845856923)) (node (lf 67626341195803) (lf 738678859641421846) (lf 67626341195803) (lf 67626341195803)) (node (lf 14020102025499227619388) (lf 16778215444) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 990879889489084556) (lf 8043492064049366286352) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 680003) (lf 7896107282434980642868) (lf 680003) (lf 680003)) (node (lf 1056849) (lf 1157559255793827878) (lf 1056849) (lf 1056849)) (node (lf 3162391) (lf 15570108466) (lf 3162391) (lf 3162391))) (node (node (lf 92919941079177) (lf 6420178592157042720796) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432077) (lf 9372026963314640552008) (lf 14027432077) (lf 14027432077)) (node (lf 16980517093) (lf 1157559260223012968) (lf 16980517093) (lf 16980517093)) (lf 3260743))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638307680295) (lf 8043600158137004769310) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470487) (lf 891801246301208588) (lf 52232641470487) (lf 52232641470487)) (node (lf 135805189939383) (lf 91268994875406) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1252047979033116695) (lf 963865983540813870) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091061) (lf 9298239969427482083368) (lf 16980091061) (lf 16980091061)) (node (lf 1126020867820241050) (lf 1125988427595989014) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445881521099733975230) (lf 90170288537626) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843104918) (lf 7379517363785671557136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 47834058006599) (lf 9150485880549023481910) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 141303619682354) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359007) (lf 135253218738246) (lf 3359007) (lf 3359007))) (node (node (lf 1523886) (lf 7379454319987958022172) (lf 1523886) (lf 1523886)) (node (lf 122059751022734) (lf 9372062995410194464846) (lf 122059751022734) (lf 122059751022734)) (node (lf 8523751471) (lf 738665108095533064) (lf 8523751471) (lf 8523751471)) (lf 3277139))) (node (node (node (lf 43432789811215) (lf 1080943082922860560) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653869361651826838) (lf 8043699237328807100446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 88520215904270) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641238713) (lf 9002956941965119864846) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7969822190145161576584) (lf 981886979388497978) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325179) (lf 9297978763947629002798) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 747687708901818404) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 107763145932836) (lf 3227907) (lf 3227907))) (node (node (lf 29140078370853) (lf 8043483061248158040088) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 9298239977124063477814) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1126007669787672644) (lf 15369543845) (lf 15369543845)) (lf 3522857)) (node (node (lf 3288719399) (lf 7527109337371195686940) (lf 3288719399) (lf 3288719399)) (node (lf 14027432137) (lf 9372063014101892137072) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 91268592222216) (lf 16577896691) (lf 16577896691)) (lf 3490145)))) (node (node (node (node (lf 1630345) (lf 3441009) (lf 1630345) (lf 1630345)) (node (lf 11879686313) (lf 6641584558137745408030) (lf 11879686313) (lf 11879686313)) (node (lf 133055538446547) (lf 1157516372826439688) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104664330421) (lf 82472767504396) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361882121) (lf 711654507528044572) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622825) (lf 9371729708147047514152) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 107762944606228) (lf 16711885015) (lf 16711885015)) (node (lf 139105067229371) (lf 108856349179924) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 119857371906203) (lf 1117024657037197379) (lf 119857371906203) (lf 119857371906203)) (node (lf 1548465) (lf 9150666020136072118318) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 1157532867514368038) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 9224263840848648126502) (lf 3244303) (lf 3244303))) (node (node (lf 12282355879) (lf 7896026202248525037592) (lf 12282355879) (lf 12282355879)) (node (lf 8560262142083443769540) (lf 9371927876426256826426) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 17248977012) (lf 128108474212521) (lf 128108474212521)) (lf 3440961))) (node (node (node (lf 1188989886728962057) (lf 3424633) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 93091568025198314593222676) (lf 9371729702649489375262) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206611) (lf 1107974028146950152) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672243) (lf 675618010907705358) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1243022086335823893) (lf 1116979577060089886) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094124061) (lf 7600959370658021179432) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357961242) (lf 141297310908438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599029) (lf 10066739222) (lf 16980599029) (lf 16980599029))) (node (node (lf 17044242358287) (lf 6715371526736136437776) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463588810818) (lf 8855364995867386429492) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1827025) (lf 107762944606258) (lf 1827025) (lf 1827025)) (node (lf 3326231) (lf 108864805060676) (lf 3326231) (lf 3326231))) (node (node (lf 128104447385737) (lf 7379409283991684235292) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989720716) (lf 9372026965513663807564) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16980418765) (lf 1157562559563251828) (lf 16980418765) (lf 16980418765)) (lf 3408201))) (node (node (node (lf 9887797121271134789642) (lf 3359103) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 65424633258023) (lf 7527109338470707314718) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907479) (lf 1044923633632083980) (lf 65427317907479) (lf 65427317907479)) (node (lf 9150697582724241866934) (lf 1098956382189010958) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429708439) (lf 918833285130903604) (lf 14429708439) (lf 14429708439)) (node (lf 4228341807) (lf 9371729710346070769708) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 88521021210650) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 108861986488346) (lf 1056895) (lf 1056895))) (node (node (lf 270367) (lf 8043618164838932889616) (lf 270367) (lf 270367)) (node (lf 1468220762757849154) (lf 9150512902146787754038) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1990885) (lf 891820489163980868) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 127557442535506) (lf 3195173) (lf 3195173))) (node (node (lf 11068316686594672459788) (lf 9297933718055750565916) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465229) (lf 9372062998708729348180) (lf 5436465229) (lf 5436465229)) (node (lf 8523472943) (lf 945830694041583624) (lf 8523472943) (lf 8523472943)) (lf 3424597))) (node (node (node (lf 43433863536651) (lf 711652308504789016) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825655833) (lf 9371873817837565493278) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 9529729038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854496202495295672) (lf 945838390622994452) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 32437673631771) (lf 1144024264971190339) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 8855337970971087274030) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 882795697723179044) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 7748524313849688014884) (lf 3318163) (lf 3318163))) (node (node (lf 1315079681447600162) (lf 7379409281792660979736) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 40136939708425) (lf 8043681238323460374586) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 13288611910) (lf 16577781959) (lf 16577781959)) (lf 3506477)) (node (node (lf 11745419407) (lf 8855274910680699322396) (lf 11745419407) (lf 11745419407)) (node (lf 14027399313) (lf 88520082333708) (lf 14027399313) (lf 14027399313)) (node (lf 16577880275) (lf 9127215112) (lf 16577880275) (lf 16577880275)) (lf 3195235)))) (node (node (node (node (lf 1368215) (lf 3539313) (lf 1368215) (lf 1368215)) (node (lf 16174686353) (lf 7600815249972386922526) (lf 16174686353) (lf 16174686353)) (node (lf 64327672045651) (lf 1157532865501102088) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150688575524852891828) (lf 91268860657676) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 82209907429036952849072136) (lf 927827290380328988) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67624193450035) (lf 9297969753449839362088) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564368537) (lf 1056788) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663513274) (lf 945864778902454292) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 15944730714125) (lf 7895891089861657165840) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515681) (lf 9372062977818008420398) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 11141390374) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 135251071254566) (lf 3457297) (lf 3457297))) (node (node (lf 31338833174565) (lf 7896107267041817853976) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 9371864833728054919240) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 1044950573076250706) (lf 136904835670185) (lf 136904835670185)) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (node (lf 134153036562613) (lf 7822230222052832739358) (lf 134153036562613) (lf 134153036562613)) (node (lf 9003002018649834406084) (lf 141296639574028) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672215) (lf 945833992576466958) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1237015) (lf 918826688061136936) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 8855337967672552390696) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139035) (lf 945844442500841494) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345000124) (lf 108861718052886) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52228882915343) (lf 9371702673355143708688) (lf 52228882915343) (lf 52228882915343)) (node (lf 125908377215173) (lf 9372062981116543303732) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810641) (lf 1318962) (lf 1810641) (lf 1810641)) (node (lf 3490073) (lf 134153572876356) (lf 3490073) (lf 3490073))) (node (node (lf 8560081976655523119240) (lf 7895918118056491204636) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302181903) (lf 8855401038958056620110) (lf 5302181903) (lf 5302181903)) (node (lf 138554573095084) (lf 7748263089678137262088) (lf 138554573095084) (lf 138554573095084)) (lf 3375437))) (node (node (node (lf 94568470151309) (lf 684626310546522128) (lf 94568470151309) (lf 94568470151309)) (node (lf 93694038668630720082395158) (lf 8043618172535514284062) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 88520215658510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393833) (lf 9002902898769591320590) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13745439023113) (lf 981883680853614644) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309023) (lf 9372080991117006307372) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 10335821850) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 135250265948186) (lf 2105599) (lf 2105599))) (node (node (lf 1319071) (lf 9371873810140984098832) (lf 1319071) (lf 1319071)) (node (lf 127008023060679) (lf 8043744286519220420662) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 13154394180) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 134155988795496) (lf 3162407) (lf 3162407))) (node (node (lf 1417381) (lf 7822230220953321111580) (lf 1417381) (lf 1417381)) (node (lf 5436448785) (lf 9150666042126304673878) (lf 5436448785) (lf 5436448785)) (node (lf 1648386740366983214) (lf 82472499068936) (lf 1648386740366983214) (lf 1648386740366983214)) (lf 3359067))) (node (node (node (lf 10671497359) (lf 819738699561877528) (lf 10671497359) (lf 10671497359)) (node (lf 8120639541) (lf 8855419026968287068190) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 945844441963970574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827377979451) (lf 747687700647411732) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 32437673615371) (lf 963883575726948419) (lf 32437673615371) (lf 32437673615371)) (node (lf 516145) (lf 7896134300734210031662) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 17248321572) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 134151425392676) (lf 3449251) (lf 3449251))) (node (node (lf 125356406538405) (lf 6420223625954293252120) (lf 125356406538405) (lf 125356406538405)) (node (lf 99135164195684672269221896) (lf 7896134307331279798330) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 1157552660871446598) (lf 66528037642313) (lf 66528037642313)) (lf 3277107)) (node (node (lf 3288719377) (lf 8043681221830785957916) (lf 3288719377) (lf 3288719377)) (node (lf 12470404365078758056002) (lf 137449759055994) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 68727597867061) (lf 115457848393736) (lf 68727597867061) (lf 68727597867061)) (lf 3342691)))) (node (node (node (node (lf 1122313) (lf 3342709) (lf 1122313) (lf 1122313)) (node (lf 1378133375302656034) (lf 6862963501421172195358) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 64327135158293) (lf 10805641224) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511255) (lf 108861046964236) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6493974569610265067656) (lf 1134992876326379548) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107355) (lf 8855256902879259574312) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 134151224066068) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 14093533204) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069837) (lf 8043483056850111528976) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105505) (lf 9371765743541136310324) (lf 2105505) (lf 2105505)) (node (lf 778321) (lf 1157540564095877158) (lf 778321) (lf 778321)) (node (lf 3195157) (lf 13288128562) (lf 3195157) (lf 3195157))) (node (node (lf 26940786647049) (lf 9372026936926361485336) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495245659191222284) (lf 9371873840927309676616) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9150634525732254580904) (lf 1108000967859552338) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293509))) (node (node (node (lf 1812062219) (lf 3342715) (lf 1812062219) (lf 1812062219)) (node (lf 1499191) (lf 6863008537417445982238) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 738678858970333196) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 84671925010446) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447049751) (lf 1116985074618228776) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107381) (lf 9150512894450206359592) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967399051474) (lf 1098966829831716886) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 115457138711704186634616894) (lf 134150485868566) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550765582) (lf 7600842263873569800208) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125358017413317) (lf 8855274924974350483510) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105561) (lf 141301337702450) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 9002956971651933814852) (lf 3391773) (lf 3391773))) (node (node (lf 12550791341) (lf 9297870667660967264284) (lf 12550791341) (lf 12550791341)) (node (lf 122609439662223) (lf 9298140911126400680014) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751531) (lf 639585917232857096) (lf 8523751531) (lf 8523751531)) (lf 3359055))) (node (node (node (lf 112161730035853) (lf 756683906732064784) (lf 112161730035853) (lf 112161730035853)) (node (lf 855785096552431766) (lf 9371783745845017919518) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804653068499) (lf 725164211931660302) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445145505848) (lf 134149948997646) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210760) (lf 963870381587324982) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 7822239238048180518958) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 1157552657918656538) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 7748380198661611896868) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 5829873772398985314328) (lf 303139) (lf 303139)) (node (lf 14430101703) (lf 9371909859828724056118) (lf 14430101703) (lf 14430101703)) (node (lf 1876165) (lf 1098986072023400516) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 137455329034356) (lf 3309863) (lf 3309863))) (node (node (lf 11879686309) (lf 8043600157037493141532) (lf 11879686309) (lf 11879686309)) (node (lf 14027448525) (lf 9298239996915272777818) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161131920359472) (lf 90169080578056) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3375457))) (node (node (node (lf 113810124972175) (lf 927825091357073432) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639157) (lf 9372026940224896368670) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 1107974028549603342) (lf 8120901717) (lf 8120901717)) (node (lf 69827243630683) (lf 945846087204503572) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 10404224882845128286218) (lf 1144030862041055299) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1056825) (lf 9298086850338686091310) (lf 1056825) (lf 1056825)) (node (lf 8523604055) (lf 1157552658589745188) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 9224317882944665042980) (lf 3383707) (lf 3383707))) (node (node (lf 10846928735012546469922) (lf 7895963151853741735960) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 119310502125765) (lf 9371873833230728282170) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361844068098120) (lf 14094180434) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3359031)) (node (node (lf 7583703085) (lf 8043744272225569259548) (lf 7583703085) (lf 7583703085)) (node (lf 120410953392339) (lf 1157503178686709768) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407238955171892) (lf 137448081276936) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3342697))))) (node (node (node (node (node (lf 1171593) (lf 3342703) (lf 1171593) (lf 1171593)) (node (lf 11879702697) (lf 9371927859933582409756) (lf 11879702697) (lf 11879702697)) (node (lf 119861130461395) (lf 725164211529007112) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104933028021) (lf 9395404812) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 1116976278525206552) (lf 1187857) (lf 1187857)) (node (lf 12416622745) (lf 7600842277067709333544) (lf 12416622745) (lf 12416622745)) (node (lf 103972048106303450790821912) (lf 91270269943828) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13946306040904549089338) (lf 945847186716147732) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 120407194837147) (lf 1144031961552699459) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564833) (lf 9371909855430677545006) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 91270270042150) (lf 14967070927) (lf 14967070927)) (node (lf 3195149) (lf 108862791794726) (lf 3195149) (lf 3195149))) (node (node (lf 11745435815) (lf 7896017195049270280216) (lf 11745435815) (lf 11745435815)) (node (lf 128107668906181) (lf 8855419042361449857082) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404841) (lf 15570313320) (lf 132506789404841) (lf 132506789404841)) (lf 3350935))) (node (node (node (lf 1188972293469110281) (lf 3342711) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 64324987412517) (lf 6862972508620426952734) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400518164) (lf 1157552656710696968) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684415537923153974) (lf 135249326424076) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 29139004497941) (lf 837756396606275614) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004373065261210) (lf 8043618178033072422952) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694811) (lf 747686058896179222) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658288700) (lf 84672461881366) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282853224602) (lf 9371657637358869921808) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1613893) (lf 9298059832039456702516) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 1107976778603741222) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211543) (lf 16375513138) (lf 3211543) (lf 3211543))) (node (node (lf 128104447402149) (lf 6641539521041959993372) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832738501) (lf 9372062992111659581512) (lf 14832738501) (lf 14832738501)) (node (lf 16980517069) (lf 1157560359734657128) (lf 16980517069) (lf 16980517069)) (lf 3293511))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307680279) (lf 9150404802561591132190) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426781003847) (lf 10805673996) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363734) (lf 9002758783581515202574) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 118208171548823) (lf 1116988373153112110) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091053) (lf 9372026945722454507560) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967331868826) (lf 1157562553255018518) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153061709118423230) (lf 91269800181786) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 8191210140627843104910) (lf 7896026197850478526480) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12027664488512367419458) (lf 9371846809433940754486) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 876611) (lf 135250735710258) (lf 876611) (lf 876611)) (node (lf 3408159) (lf 137452242026566) (lf 3408159) (lf 3408159))) (node (node (lf 1417261) (lf 8043537106642709839900) (lf 1417261) (lf 1417261)) (node (lf 999913480378695822) (lf 9372081009808703979598) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7583948847) (lf 747672307484491784) (lf 7583948847) (lf 7583948847)) (lf 3293523))) (node (node (node (lf 43433863553039) (lf 1116971880478695440) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974220062870) (lf 7896134291938117009438) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976533143) (lf 141296774037518) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812360920) (lf 882787994900283412) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972878685320454280) (lf 963880277192015939) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292319) (lf 9371765740242601426990) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 1157516374705487908) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 7748515306650433257508) (lf 3260675) (lf 3260675))) (node (node (lf 10773132750418941878306) (lf 6198817661073102192664) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 44535120453701) (lf 9372026953419035902006) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 1157562556342026308) (lf 16577798375) (lf 16577798375)) (lf 3391789)) (node (node (lf 3154436111) (lf 7600896313666168111132) (lf 3154436111) (lf 3154436111)) (node (lf 16174948557) (lf 9372081028500401651824) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 7748380183268449107976) (lf 16846332147) (lf 16846332147)) (lf 3514795)))) (node (node (node (node (lf 1237135) (lf 3457393) (lf 1237135) (lf 1237135)) (node (lf 16174686381) (lf 6715371534432717832222) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 88519813251080) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 84671790792716) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44533509398537) (lf 783712101566103580) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622809) (lf 6715425583125804515368) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 108862456250388) (lf 14564384921) (lf 14564384921)) (node (lf 139105067032763) (lf 409620) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 981886983952629915) (lf 1144046255204073539) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548449) (lf 9298239972726016966702) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 891803996489564198) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 115459861659686) (lf 3375377) (lf 3375377))) (node (node (lf 127005875364007) (lf 9150404799263056248856) (lf 127005875364007) (lf 127005875364007)) (node (lf 7969930299079227113608) (lf 9150666026733141884986) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 16510099574) (lf 136905372803273) (lf 136905372803273)) (lf 3473729))) (node (node (node (lf 11342585993) (lf 3449251) (lf 11342585993) (lf 11342585993)) (node (lf 134702591025317) (lf 6715425577628246376478) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1157560353292206088) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775538391) (lf 78068681179150) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1243039678521868309) (lf 783718698635870248) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8389107771) (lf 7822320299542938452008) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844770185242) (lf 1157533965952270358) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 139105067245789) (lf 107762206408726) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 34636696870935) (lf 7379454313390888255504) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463857246274) (lf 9150548929844295155764) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2105567) (lf 141300398063666) (lf 2105567) (lf 2105567)) (node (lf 3375385) (lf 7748524331441874059332) (lf 3375385) (lf 3375385))) (node (node (lf 128105521160329) (lf 7526983236581629083676) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 9372062994310682837068) (lf 1695823) (lf 1695823)) (node (lf 16980418733) (lf 1126035157578367094) (lf 16980418733) (lf 16980418733)) (lf 3424585))) (node (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258007) (lf 7600896314765679738910) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 1157559254048997388) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957162926262) (lf 107761669537806) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14429905047) (lf 927840484519862324) (lf 14429905047) (lf 14429905047)) (node (lf 4228341791) (lf 9150404810258172526636) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 891801247240732698) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 115459056353306) (lf 1056893) (lf 1056893))) (node (node (lf 270365) (lf 7600959357463881646096) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 9371873831031705026614) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 1157533969039278148) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 134154512400466) (lf 3260709) (lf 3260709))) (node (node (lf 11879686309) (lf 6862972507520915324956) (lf 11879686309) (lf 11879686309)) (node (lf 5436465225) (lf 9372081013107238862932) (lf 5436465225) (lf 5436465225)) (node (lf 1648386740367212622) (lf 1044909887320129544) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3359063))) (node (node (node (lf 43433863667727) (lf 756688304778575896) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639543) (lf 8043735266125826129950) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 10805690382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 1098960780235292692) (lf 2056315) (lf 2056315))) (node (node (lf 50029859676187) (lf 1117004865827602499) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 9150485876150976970798) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 11006148641) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 9002902910864219226148) (lf 3326211) (lf 3326211))) (node (node (lf 99517413531813) (lf 7600770210677578252312) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 8855337977568157040698) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 17248600134) (lf 16577781927) (lf 16577781927)) (lf 3522861)) (node (node (lf 12819226767) (lf 9150422815860589019164) (lf 12819226767) (lf 12819226767)) (node (lf 16174948497) (lf 88520753422358) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 107761266884616) (lf 16846315731) (lf 16846315731)) (lf 3228003)))) (node (node (node (node (lf 1630359) (lf 3178869) (lf 1630359) (lf 1630359)) (node (lf 32439284441139) (lf 7895963155152276619294) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 891801246032773128) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298262528114529304756) (lf 9395650572) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 82209907429036952849055752) (lf 963856087936163868) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67624193450011) (lf 7379517376979811090472) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885001) (lf 115459526115348) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663316666) (lf 1044943972181000212) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 33537051025429) (lf 8043465042451602014224) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105529) (lf 9372080992216517935150) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 11141128230) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 137450094542886) (lf 3490065) (lf 3490065))) (node (node (lf 22542605918217) (lf 7896134288639582126104) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 8855365006862502707272) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 1157552661676752978) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178821))) (node (node (node (lf 900812294652559497) (lf 3187075) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134152768102564) (lf 7896017198347805163550) (lf 134152768102564) (lf 134152768102564)) (node (lf 990910679573217476) (lf 725162012774154252) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204444672183) (lf 1044913185855012878) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30238650343447) (lf 927833887450095656) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 9371846801737359360040) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356819) (lf 1157540563022135318) (lf 138003676356819) (lf 138003676356819)) (node (lf 2089087) (lf 7748524306153106620438) (lf 2089087) (lf 2089087))) (node (node (lf 52231030431771) (lf 9371720687753653223440) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377247941) (lf 9372080995515052818484) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105565) (lf 1056818) (lf 2105565) (lf 2105565)) (node (lf 3522841) (lf 135253084520516) (lf 3522841) (lf 3522841))) (node (node (lf 8560118005452542083208) (lf 8043492070646436053020) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6375989263) (lf 9150548944137946316878) (lf 6375989263) (lf 6375989263)) (node (lf 131956697825452) (lf 639585915219591176) (lf 131956697825452) (lf 131956697825452)) (lf 3391821))) (node (node (node (lf 112160656195725) (lf 684626312694005776) (lf 112160656195725) (lf 112160656195725)) (node (lf 93696104730989123407757334) (lf 8855274911780210950174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 141296773791758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393817) (lf 9076689875064563744782) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 48929945346069) (lf 1080962874132160564) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341879) (lf 9371756733043346669614) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 17248239642) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 137449289236506) (lf 2105597) (lf 2105597))) (node (node (lf 1319069) (lf 9372026932528314974224) (lf 1319069) (lf 1319069)) (node (lf 14430052551) (lf 8855401025763917086774) (lf 14430052551) (lf 14430052551)) (node (lf 15638241477) (lf 945863684692525124) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 135255500439656) (lf 3211559) (lf 3211559))) (node (node (lf 12684992653) (lf 8043591149838238384156) (lf 12684992653) (lf 12684992653)) (node (lf 7583965257) (lf 9372026971011221946454) (lf 7583965257) (lf 7583965257)) (node (lf 1648386739964330030) (lf 7748308125674411048968) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3391835))) (node (node (node (lf 11745239183) (lf 837753098071392280) (lf 11745239183) (lf 11745239183)) (node (lf 3825541145) (lf 9150566932148176764958) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 1044923633766301710) (lf 5973401685) (lf 5973401685)) (node (lf 68727732002907) (lf 882795691481792532) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 50029859659787) (lf 1117005965339246659) (lf 50029859659787) (lf 50029859659787)) (node (lf 499769) (lf 8043708253324154880046) (lf 499769) (lf 499769)) (node (lf 8523604059) (lf 945846092506480676) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 135250937036836) (lf 3482023) (lf 3482023))) (node (node (lf 125356406571173) (lf 6641584554839210524696) (lf 125356406571173) (lf 125356406571173)) (node (lf 99135754527527676485877768) (lf 8043708259921224646714) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 1157560357452955718) (lf 66528037642281) (lf 66528037642281)) (lf 3309875)) (node (node (lf 7583703087) (lf 8043699236229295472668) (lf 7583703087) (lf 7583703087)) (node (lf 1522263958689046594) (lf 725156514947497992) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528305913909) (lf 127552476479496) (lf 66528305913909) (lf 66528305913909)) (lf 3178857)))) (node (node (node (node (lf 22541666230281) (lf 3211639) (lf 22541666230281) (lf 22541666230281)) (node (lf 1378133375436873762) (lf 8043555122140730982430) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 64327403610181) (lf 9127862280) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827109511223) (lf 7748524300655548481548) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674566190327676371080) (lf 1144000075715338268) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16845873339) (lf 9150404808059149271080) (lf 16845873339) (lf 16845873339)) (node (lf 51133398278171) (lf 141303619682324) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084797) (lf 15570108436) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51129237020685) (lf 6641539514444890226704) (lf 51129237020685) (lf 51129237020685)) (node (lf 9445588753034933305504) (lf 7822257255745224917044) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761945) (lf 1044926383820439590) (lf 761945) (lf 761945)) (node (lf 3277077) (lf 945864778902454322) (lf 3277077) (lf 3277077))) (node (node (lf 57727112224777) (lf 9372080980121890029592) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493409292) (lf 8855401035659521736776) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9150666052579047833768) (lf 1157560358258262098) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342661))) (node (node (node (lf 1197971795471335435) (lf 3375485) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 31339772796967) (lf 7379517371482252951582) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 1157515273583230988) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310323415) (lf 6125057700878335901710) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1252030385236410391) (lf 1144006672785104936) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107357) (lf 9298086847040151207976) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867162) (lf 1157559254720086038) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140204578889919) (lf 135249997512726) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 87421577519247) (lf 6715425569931664982032) (lf 87421577519247) (lf 87421577519247)) (node (lf 125358554284229) (lf 9297996782744185028662) (lf 125358554284229) (lf 125358554284229)) (node (lf 1777825) (lf 127554154201138) (lf 1777825) (lf 1777825)) (node (lf 3440925) (lf 115462009143366) (lf 3440925) (lf 3440925))) (node (node (lf 12483674284) (lf 9371657643955939688476) (lf 12483674284) (lf 12483674284)) (node (lf 122059751022790) (lf 9371927887421373104206) (lf 122059751022790) (lf 122059751022790)) (node (lf 7584178255) (lf 78074452492296) (lf 7584178255) (lf 7584178255)) (lf 3162451))) (node (node (node (lf 1171471) (lf 819734301515366416) (lf 1171471) (lf 1171471)) (node (lf 1107989974287311014) (lf 7600959365160463040542) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122609976631447) (lf 738678859104550926) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955257345633878072) (lf 135249460641806) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107194376) (lf 1080963973643788342) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 7896026214343152943150) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 1098966830100152346) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 9002758795676143108132) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 6715317487938654404632) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 8855419040162426601526) (lf 15503843527) (lf 15503843527)) (node (lf 1876133) (lf 1157559257807093828) (lf 1876133) (lf 1876133)) (node (lf 3326247) (lf 137455463252086) (lf 3326247) (lf 3326247))) (node (node (lf 11879686285) (lf 9150404801462079504412) (lf 11879686285) (lf 11879686285)) (node (lf 14027448521) (lf 9372026973210245202010) (lf 14027448521) (lf 14027448521)) (node (lf 16175145169) (lf 7748371176069194350600) (lf 16175145169) (lf 16175145169)) (lf 3408225))) (node (node (node (lf 11745353871) (lf 954846689523949592) (lf 11745353871) (lf 11745353871)) (node (lf 12416639145) (lf 9372062969021915398174) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 1157560353694859278) (lf 5973385241) (lf 5973385241)) (node (lf 69827243630651) (lf 1044925280483049492) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10404368998033204142090) (lf 1080981565829988419) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 96718788214909369626001440) (lf 9371873826633658515502) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 1098968479837356068) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 11140481062) (lf 3178761) (lf 3178761))) (node (node (lf 1324083581899038754) (lf 7379481339386699038744) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128106595147973) (lf 8043735281518988918842) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621357445551554600) (lf 14093918290) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3522871)) (node (node (lf 3288670225) (lf 9371909845535072895004) (lf 3288670225) (lf 3288670225)) (node (lf 133605092925651) (lf 88519813005320) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028083) (lf 8560235080896750436360) (lf 139104933028083) (lf 139104933028083)) (lf 3211631))))) (node (node (node (node (node (lf 1237129) (lf 3375473) (lf 1237129) (lf 1237129)) (node (lf 11879702673) (lf 9372026939125384740892) (lf 11879702673) (lf 11879702673)) (node (lf 133055269994707) (lf 738678858701897736) (lf 133055269994707) (lf 133055269994707)) (node (lf 136905641205973) (lf 945832893064839180) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9346855575561) (lf 1134990677303123992) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622837) (lf 8855220874082240544808) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 141298384551956) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140467) (lf 1044926379994693652) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 120409073901723) (lf 1117012562409111619) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 8855419035764380090414) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 141298384650278) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 9002902911963730853926) (lf 3244301) (lf 3244301))) (node (node (lf 127005338443943) (lf 7379517368183718068248) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502109321) (lf 9150566947541339553850) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 17248878696) (lf 128108608430249) (lf 128108608430249)) (lf 3375425))) (node (node (node (lf 1188989885655154697) (lf 3375481) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 64324987412501) (lf 7379481342685233922078) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530437) (lf 1098966828892192776) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684412239320891446) (lf 137448349712396) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46731190542357) (lf 963857187447791646) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 8855274917277769089064) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185298) (lf 1157516373765963798) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 14020102025499227422780) (lf 90170020102166) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 990895282853224588) (lf 6420223621556246741008) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 11953868503918762827842) (lf 9371864822732938641460) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1827037) (lf 1157560355305472038) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 16509747250) (lf 3277079) (lf 3277079))) (node (node (lf 128104447402121) (lf 6715326497336932417564) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793800333) (lf 9372081006510169096264) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517037) (lf 1157562558757945448) (lf 16980517037) (lf 16980517037)) (lf 3342663))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170161715) (lf 9371765731446508404766) (lf 65425170161715) (lf 65425170161715)) (node (lf 47834326425623) (lf 945844441829752844) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968363702) (lf 9529868302) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118209782161559) (lf 819754092724666420) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 9372062974519473537064) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 738678859909857306) (lf 6241869909) (lf 6241869909)) (node (lf 1153061708849987774) (lf 10335174682) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8191210140627843072142) (lf 9150404794865009737744) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1468216364308684866) (lf 7896134305132256542774) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 194620672196642) (lf 141303753916466) (lf 194620672196642) (lf 194620672196642)) (node (lf 3490079) (lf 8560235114981610897478) (lf 3490079) (lf 3490079))) (node (node (lf 11068316686594672459788) (lf 6862963500321660567580) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122059683840142) (lf 9371909876321398472788) (lf 122059683840142) (lf 122059683840142)) (node (lf 8523702351) (lf 891787497707831304) (lf 8523702351) (lf 8523702351)) (lf 3342675))) (node (node (node (lf 25840603750411) (lf 1143993478645571600) (lf 25840603750411) (lf 25840603750411)) (node (lf 1515577) (lf 8043708244528061857822) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 882794047180668942) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 891795194289242132) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269787) (lf 1080973869248479299) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 8043618181331607306286) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 90170758414372) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 9002893903664964468772) (lf 3285391) (lf 3285391))) (node (node (lf 1315075283132653602) (lf 6641539518842936737816) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 48933166964805) (lf 9372062982216054931510) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 13288128545) (lf 15638257863) (lf 15638257863)) (lf 3440941)) (node (node (lf 11879702695) (lf 7822257242551085383708) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 9372081032898448162936) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 9002758780282980319240) (lf 16443662547) (lf 16443662547)) (lf 3539297)))) (node (node (node (node (lf 1368207) (lf 3482023) (lf 1368207) (lf 1368207)) (node (lf 11879653521) (lf 6862945487022662680606) (lf 11879653521) (lf 11879653521)) (node (lf 64327403610195) (lf 141296371384328) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298276040563618513076) (lf 90169349013516) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 82208726765350394861289480) (lf 810733699330375708) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1531963) (lf 7600869298665473605672) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 270356) (lf 14564368585) (lf 14564368585)) (node (lf 140204578660539) (lf 13153894420) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119859250954395) (lf 1144050653250650179) (lf 119859250954395) (lf 119859250954395)) (node (lf 2105533) (lf 9372026949020989390894) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 1157533967026012198) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 127554489745446) (lf 3408145) (lf 3408145))) (node (node (lf 1384489) (lf 9371765728147973521432) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 9372026955618059157562) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 17248993398) (lf 136905372803241) (lf 136905372803241)) (lf 3506497))) (node (node (node (lf 13490069641) (lf 3473785) (lf 13490069641) (lf 13490069641)) (node (lf 103366442524836) (lf 6862999530218191224862) (lf 103366442524836) (lf 103366442524836)) (node (lf 134704738771141) (lf 1125988426656464904) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775538359) (lf 882783596853755918) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1243039680132481045) (lf 810740296400142376) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094074925) (lf 7896107275837910876200) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 10805755926) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599005) (lf 7748515298953851863062) (lf 16980599005) (lf 16980599005))) (node (node (lf 52228882915351) (lf 7600815242275805528080) (lf 52228882915351) (lf 52228882915351)) (node (lf 117111747322053) (lf 9150666023434607001652) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826977) (lf 141300532297778) (lf 1826977) (lf 1826977)) (node (lf 3408153) (lf 115461874925636) (lf 3408153) (lf 3408153))) (node (node (lf 6789194545579406164104) (lf 7600770212876601507868) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465223) (lf 9372081008709192351820) (lf 5436465223) (lf 5436465223)) (node (lf 16980222125) (lf 1157562559697469558) (lf 16980222125) (lf 16980222125)) (lf 3457353))) (node (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307581975) (lf 7822257243650597011486) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1107974028415385612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372058511608756486326) (lf 108861181181966) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870386419859607) (lf 954862082686738484) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341883) (lf 8043618180232095678508) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 10335035418) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 127553684439066) (lf 1056889) (lf 1056889))) (node (node (lf 270361) (lf 8043681215233716191248) (lf 270361) (lf 270361)) (node (lf 127007486189767) (lf 8855392018564662329398) (lf 127007486189767) (lf 127007486189767)) (node (lf 16242229476) (lf 13153894433) (lf 16242229476) (lf 16242229476)) (node (lf 3309861) (lf 135254024044626) (lf 3309861) (lf 3309861))) (node (node (lf 1450157) (lf 8043564128240474112028) (lf 1450157) (lf 1450157)) (node (lf 5436465169) (lf 9298140915524447191126) (lf 5436465169) (lf 5436465169)) (node (lf 1648379043382935598) (lf 1107960283042840584) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3424599))) (node (node (node (lf 9961593105863934074890) (lf 783709902542848024) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825639465) (lf 9371900839435329765406) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 9530515470) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827377979499) (lf 1107967979624251412) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 50029725442059) (lf 1144026463994478627) (lf 50029725442059) (lf 50029725442059)) (node (lf 516157) (lf 9298059828740921819182) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 11007172644) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 115459727441956) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 7895918115857467949080) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 9150485882748046737466) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1157540566243360838) (lf 15503777959) (lf 15503777959)) (lf 3162419)) (node (node (lf 855780697969049742) (lf 9297996768450533867548) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1728595) (lf 141300532297761) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 108860778528776) (lf 2007157) (lf 2007157)) (lf 3260771)))) (node (node (node (node (lf 1630375) (lf 3277173) (lf 1630375) (lf 1630375)) (node (lf 11289668611578937106466) (lf 8043537107742221467678) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 64327135158341) (lf 1157533965012746248) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040562678857908) (lf 945832893065084940) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 79724190736521) (lf 981870486714081308) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924949019) (lf 7600878305864728363048) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564270233) (lf 127554154201108) (lf 14564270233) (lf 14564270233)) (node (lf 1135045111048782010) (lf 1098987168514752532) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 51129237069845) (lf 5829873768000938803216) (lf 51129237069845) (lf 51129237069845)) (node (lf 1450145) (lf 7600878312461798129716) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 17248337958) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 9002956955159259398182) (lf 3522833) (lf 3522833))) (node (node (lf 57727112241189) (lf 8043708241229526974488) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 9150512912042392404040) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 1098993768604794962) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195205))) (node (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 134153036538020) (lf 8043591150937750011934) (lf 134153036538020) (lf 134153036538020)) (node (lf 1098999269854716114) (lf 1157507577001721868) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775440055) (lf 1098956382188765198) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47830836387863) (lf 963862685005930536) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107757) (lf 7896134297435675148328) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066907) (lf 1044923634303172630) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523833463) (lf 115458787917846) (lf 8523833463) (lf 8523833463))) (node (node (lf 52228882882575) (lf 6715398548333900709904) (lf 52228882882575) (lf 52228882882575)) (node (lf 1026937276964864197) (lf 7896044233139708969014) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810593) (lf 2105394) (lf 1810593) (lf 1810593)) (node (lf 3244315) (lf 137452107808836) (lf 3244315) (lf 3244315))) (node (node (lf 8560118009301034123400) (lf 8855148809891132719132) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12322848423588720590862) (lf 9298122896727891165262) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 138554572898476) (lf 5534662808028219293704) (lf 138554572898476) (lf 138554572898476)) (lf 3457357))) (node (node (node (lf 112161729937549) (lf 702640711203520528) (lf 112161729937549) (lf 112161729937549)) (node (lf 135802505322647) (lf 9150422816960100646942) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 725162012908371982) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 115458251046926) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48929945329673) (lf 1116991671687995444) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228243487) (lf 7379517380278345973806) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 945844442769276954) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 9003056027753991962650) (lf 2105593) (lf 2105593))) (node (node (lf 1319065) (lf 9372062961325334003728) (lf 1319065) (lf 1319065)) (node (lf 15503794375) (lf 9150548930943806783542) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 1044942876494856260) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 137454523727976) (lf 3227943) (lf 3227943))) (node (node (lf 1548461) (lf 6863008536317934354460) (lf 1548461) (lf 1548461)) (node (lf 5436416017) (lf 9372062999808240975958) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 84671522357256) (lf 1974385) (lf 1974385)) (lf 3490139))) (node (node (node (lf 13892722831) (lf 900803493190197272) (lf 13892722831) (lf 13892722831)) (node (lf 8120639529) (lf 9298140884738121613342) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 1098966829294845966) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002875) (lf 891802890870751252) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 50031738740763) (lf 1144027563506122787) (lf 50031738740763) (lf 50031738740763)) (node (lf 499761) (lf 8855364992568851546158) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 1157540563961659428) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 137449960325156) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 6715371531134182948888) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 9150512904345811009594) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 1157562556476244038) (lf 62129453998121) (lf 62129453998121)) (lf 3326259)) (node (node (lf 3288703017) (lf 8043708243428550230044) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157712302146) (lf 1157502079175065608) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1675407239156768852) (lf 134149546344456) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3211625)))) (node (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 945844441561317384) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440148023) (lf 115458116829196) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252850316) (lf 783713201077731358) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325083) (lf 9371765736944066543656) (lf 12819325083) (lf 12819325083)) (node (lf 67626206978075) (lf 135250735710228) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329235005) (lf 16375513108) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 6862900443329807499280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 8043618184630142189620) (lf 565315) (lf 565315)) (node (lf 761937) (lf 1157552658723962918) (lf 761937) (lf 761937)) (node (lf 3293461) (lf 1098987168514752562) (lf 3293461) (lf 3293461))) (node (node (lf 89464347826477860678582280) (lf 6198817663272125448220) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027432133) (lf 9150548940839411433544) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052578913616040) (lf 1157562557281550418) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162439))) (node (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 31339772796951) (lf 7600878300367170224158) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587159) (lf 747686058225090572) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310323383) (lf 90169483231246) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1252047977422454807) (lf 810743594935025710) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091067) (lf 8855401018067335692328) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 1107974029086474262) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153061709118619870) (lf 137449020801046) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 7010483411371519295630) (lf 7822230214356251344912) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125358554316997) (lf 7896107283534492270646) (lf 125358554316997) (lf 125358554316997)) (node (lf 2105553) (lf 141302814277682) (lf 2105553) (lf 2105553)) (node (lf 3473693) (lf 127556637229126) (lf 3473693) (lf 3473693))) (node (node (lf 1425580) (lf 6641584557038233780252) (lf 1425580) (lf 1425580)) (node (lf 999913480378695822) (lf 9150666037728258162766) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7584178223) (lf 7748272096877392019464) (lf 7584178223) (lf 7584178223)) (lf 3195219))) (node (node (node (lf 43431850270731) (lf 900799095143686160) (lf 43431850270731) (lf 43431850270731)) (node (lf 1107989974287310998) (lf 7896107270340352737310) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116164807) (lf 747686058359308302) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 137448483930126) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972865490711134344) (lf 1116992771199623222) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819325103) (lf 8855256906177794457646) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 1107974029354909722) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 891802890870865956) (lf 3195139) (lf 3195139))) (node (node (lf 417827) (lf 6862891440528599253016) (lf 417827) (lf 417827)) (node (lf 15503909063) (lf 9298140897932261146678) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 1107993271278157892) (lf 16443547845) (lf 16443547845)) (node (lf 3424553) (lf 9003056058540317540434) (lf 3424553) (lf 3424553))) (node (node (lf 11611185293) (lf 9371765730346996776988) (lf 11611185293) (lf 11611185293)) (node (lf 16174948559) (lf 9372081016405773746266) (lf 16174948559) (lf 16174948559)) (node (lf 16175145137) (lf 9224110701968642834440) (lf 16175145137) (lf 16175145137)) (lf 3440993))) (node (node (node (lf 13892837519) (lf 963853888912908312) (lf 13892837519) (lf 13892837519)) (node (lf 12416639129) (lf 9372080983420424912926) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 1157562552718147598) (lf 8120901705) (lf 8120901705)) (node (lf 69827243499579) (lf 1098968476816801812) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10404369013426501156891) (lf 1117010363385823299) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564861) (lf 9371900848231422787630) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 1157559255659610148) (lf 6375989279) (lf 6375989279)) (node (lf 3211529) (lf 107763280150566) (lf 3211529) (lf 3211529))) (node (node (lf 1324087979945549858) (lf 7600842268271616311320) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 110514274869385) (lf 8043744288718243676218) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361843598065704) (lf 17248698450) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3359035)) (node (node (lf 7583703081) (lf 8855419025868775440412) (lf 7583703081) (lf 7583703081)) (node (lf 133605361361107) (lf 141296371138568) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576181) (lf 9002956938666584981512) (lf 139104664576181) (lf 139104664576181)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p29983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcbc1c5502d8da61b5c5b386d516d21b645b28575153e0c5481a85b31fea2c6c2f98d431f721b4c36b8b670daa2da458d85f3205940d636986d716ce1b545b48315061e15741188b1b0be6350c816d02d19fd366636986d916ca1b5c5b38573168a1b5481d8d990b6616c482083a9065e1b543698b690dae2d9c5a885f12069410636986d916ca1b5c5b38575153e0c541879041207b05b411c4d99a0761b4c36b8b670daa2da429d85350ab610cc5a885f11b3240f46ae47358df21cd2820c6d30dae2d9c36a8b69163617cc6cc853b0a6a10cc6ae8b51207b106464e503b8db21b542ac85b3207a40ea81fc6d70daa0c6418a854f0c1e15bc0b681b0a07714ec29a84350da61b5c5b386d916ca15d454f86d5062a0c3c81d503d8db21b542ac85b10b661b4c5b286d716ce15cc5a28575153e0c54187832f2077185c81cc16d045d1e562a38795206f20d43f450358da60c3c29a831b024e277c64e83152066263c0528233163540ce29d831b062a038400380e4a063049c4ef4c7998f21b4c29f831b063230a40508087129140be18783070dc20a92816c22319391f0e1fc86e580061f0c40086e4a05700a47edc7530dfb20d437e475d8eba3f6c1a4502984923ea2813c22902d5409636c86d50b61408e36985110a8540862c7866aa03f082c0b681ae9397407c15682a91395407e4e382b713dd4076804878aa01f0f8c8075007a00e048280dc52d078940660aa8124a02f297425e50158bca153a807c32f07194036282900f2019404e296852f0639404619784e30755403e26d84dd067d1e263c482fca01b0f74806854294bb101420385ed0981289e52e806500c6289a52eca5d00c22ba27f5c6491fd6191c2f5835508d540361bd83be8c9319242a6864ca0171be43f34faf8306096a392cfaf0e494026379882aa00f149439d88410fb9401642087648f9321043e447e38dee1f8c2925003856e1ee626a81cb073a1dac3f287b88ed31da44078844909721344255001906e1c927ffc1b7002e0e4a7fec1010f821cde40f87369ff7155419e4c3d8b2619aa61dcc3d18760c727fcc1571fda14ec18e4ff78bd2153a7fac16d058208c27f9c5690a9d3fc62a8854e990f0cbc1ca4c85990a321c18e4fef82a6055c4b24fed82ae038a09fc15305c204fa7f5c56d0ad600625a6cb4d0ea93fa60388fab8eae207c385477f909a1dfa5efc2fd101a203c3c648398f82207c41c4b9186fa0d82554c1d100a52a9e2b0854e8f9b21343e647bb909a1eea550cfb502f91c9e3f585468d031d6433bc8010e4d19be36a86d30cde19dc33e868117bd19ee36c86d715522a842b98aa68ceb17ac7d5466f8daa1b4c3378b8b0cea2e42337c67b0cde2e227f3c7d90f491bbe3ae83f90dde1f1a7f2cf950ea53f8e37187369fa31b6436b8fd09fc31bbc3ae4fdf8eba3f761a58fdb8dde1e9a7ecc3231f3d1c2641b87089f5305747d481809f4b05741258fa51f393f5e190815d0db21b5c2ca859706c6063c1a3817d0ee71e943ec875a8dcf1dcc3738fd58dca000a7e9c6d90dae15dc2bc8b609f8f0c8c7e34fd18aee15e45e94fc7888a3e7e1a583f919ef1e845a6c8370f7d1b8636a86d31f8e1a54348854b0bca17a42f686e08f8b0cb436ec7950dba1b6e36d80028dd71e5441a876e8dc30a3c0ae86e11a7636646ce8f9d0ede1b743a486d90daa16cc7dc81c519ee08940b546e1851e057437087c50dd61dd45a68f9f1a6e3e760ae8f9c9f3f351c7c68fb91a052d360ae8f9f1a851b863708d370496363a370c323051e0c1c0bb831504ba05746c78b4d07ea0c8c69b8d8b0db21b5410e87710dc2207431486270be23e2c2dd8b629f9f10dc5a84b4d8db21b543698fcf1f6e186c5b28b4d0b8a3eec5724fcf8a7e14b41de8fcd80220f0a3a8c6ef0ea10fde19183f69f973dfc3de4fc9862a0c3c1194fb98db21b547dc4f7780063ddc0b54719906a1c627e3c5350a5a3e6425e4fc583a605c25a4c5cb0b862d227d6c15d1f593f0e19185f30be2086c7d883f69f831f643e24fbf84662cd23f7c54707ee1fbc7dec8010f853eee0dd85b29f73074c2d94fb78db21b5c3698b6716c217045a54fb58a8e1d5441b87ea9f670c8c1fc821d1f631f143ec87749f5b07940c04f9982ee1b5436985ed0d260a3c7cc854f1f563eb469b4faf906e1dc27d6c15d1b1e092c10e87710dc215742a887551f0605fa7c5c5471f1608727d5c6d70da60c5418386450c8e118c12d4f999a6e17b436a86d31f321a4a7d4c7550dc21dc410e4fa7822602c27d2c1811f473d943b8421984321dc4370875502fd3e861248cc09f3f36a47cec24b04393e6e3f785469f331524147815d0db21b542d981c503a633cc7c88d8b044a3e340b58f978ede3e5641a87489f273e347c585469f231b5c36a8315061e08bc3074f8f83b216ca7c6c22504353e2e3f78f8990021dca371c81f0dc53e1e3108b129f0b187c5e14f8399e6065c6c34f818dc6000a7bfc8350f293df636b86d308be19127bdc1811edf3dbc3aa4f798a8e1fc4374c6eb0dd2000a7bbc749106a1b6a7bac11300953dce1a58f718f423dbe37086df8dbe000a7b6c54706963dae3f58f69906e1e823f6c7ed0a8d3d9e40f87ec9ecb20dc3aa4b2f8db21b5c2bc8577165d3d8e0ae8180842f057c10b4f6182be08621f9c32307e5) (q (ReplayFast.packedGroup 6 0x18a4565c771103b20dc40e4a7d82b6057c67444678dae1b4c18a830704b609742f1856b08ce191210cc15d0431255e34e836f12ad29be2bc8ac4947315840b94a2b8aea2ad250fc6d50da61b5c5f386d917ca14fc29d8395174e15cc00f8c2480ef1b5c36a86d317ce187c5ec407580ea01dc50ccb150b8a2f124fec319062a0c3c183800900263fe24abc36b1ae5250636c86d700f21b4c5f1899b158a2e8c2bc8023184924d66a38fa11a4d24ce32e8779108220a2492c315061e08ba477c389067520be124804e8e2f1be438b480b803a30921a2c3450fd33dac2a347af801a028239dc53f0a760c6418a80311ffd1a7e15186e08c2f155c36c86d70ad206942cb46018496013a193c7e90a8d05be2ce8617043e1b5436c85b7038a1b4c47788f10dae2eb45d78bab0a7e14ec29a816f0be22ea430090250a92152c2a8855b08661a7c329857317260e2c7be8d61064e340a34fccfb189a3562300c6d50db2074c2db416f8c2e1b5436c85b70da623bc47886d7175a2eac300816f0b61185e36a86d90b6e1b4c47788f10dae2eb45d78bab164e16742f981d30c031b5436c85b7038a33fc81285510ab6368c6ae85730aea0ca457281668b3f07642db459d8db21b542ac85b083eb1cec420872e83bf1bd4406407b8bde08e203cc59f0a921672026c0b3009e02d403d826b0db21b5c36a86d30d9214d418d830f00f217bc0ef8a7f14f629f42b98b1b0cba26f441581270de6202c2ed81fb0402287c026892483bf01e4059804f017214b418d8307028e077c0fa86010c2d1a7660b8c1306d2309230bc04f0dae1b4c30b86470ada001460782491815185e002800f181e302c1258c2c8c2319741bb882f0957203c3d741f586c602cc02786d90dae1b54369853b0a5a1564307854d0bc6179c2ca846d17aa2f5c2b98d3f049a36920efc5ef009e02e4059826b0dae1b540fa81df03ff185c2a5861083eb1b6436b86d50da61b240538bc9179a2f2c2b98b1a83bf0c54187822f0db21b5c36a86d30a7614d4296831b061e158430685e30bce11b44fe812703be16ca03cc0b3009e02d403d80b90a5a0c6c183807903fe07d40a341ff86c61b6436b86d50da60c541878a7f14f629f453785730be202a46148da3147215442cf81ab047107d618a830f0466013c05980b5017201ec03c81f504d61b5c36981ff179602a459941ff86c602cc02786d30d9214ec296857303fe1a742ed880b0de61eb4415837706ea196c21083410c3211c45e341ff8db21b5c6d185510b2a15946d4824d1a8507d636c86d70daa1b4c5f28be3179217c40028c2880f71b64369852d06360c1c1ea83d7079a29ec4aa8bc100f6051a03cc53b0a6a10e421b826b0db21b4c29f852d06360c6418384ab00f2051c53d81ff04022864492802d014101e636c86d300f229ec0fa8201145601d449240798a7614d421c83250db21b5c3698b6706ee1ebc37a882f0d3e2f8c0fa8201162601e44ab469f8a7614b436c86d30d92197432d86190d3a2f5400884708d3b1b5436981f503f607fc100869d0be6256403c8b148d3b1b4c18a830f0d3a01e44a08935207a24ca34ec6d3062a0c3c56a8acb207a2a2a255c3250a5a0c6c183869d0956051a34ec6d90dae1b4c3648a7b14fa15cc1bb85db0f5a20b440544ab80ba0fbc192826b029e1b6436b86d50da61b24296831b060e050c0738b6706ee1ea43d687af0df61bcc37a87d30e22202c41780930bb625545f28be317aa2d4403d865d07f61a7434f8bc117ba13cc2554b678db21b4c2b88c790ae615e45b38ac498f315c436c86d70da62f8c2bb8ac716cf003c5b2c319062a00140db4b5180ba09ac0a786d90da61b24388878b01260bf44aa82d100f22c3a5a2c377064a10e23b1c6f90ec52a7e0d5817093bf0cbc21c40519efe1e7a027c6d30dae2d9c36a8b690a7614d46cc804f0ab615442ac8da30be210e45a8404f8da61b5c5b386d90daa14ec29a85b1009e014423d847f16a22d141978434931f08041ec85da84ef0acc3544051809e1b6436a85b10b661b4c29a831b061e31e413b89df00a2049a13bcd990da61b5c5b386d916ca1b545b486c90a760c6c18a84d905721aa458d883f05f209dc13c86f1153e263c40480e50bb600cc1ea8b4498f31b4c36b8b670daa2da429d85350bde17c47e74b1b8572136432e86a9129320a40f1c841107d013e36c86d50b6216cc6cc86d30dae2d9c5b28b690d9214d418d830f03c62a7c13b81ff163631e432e882910561bc4379883f1016176c28f83d90d52252415c804f206131e636986d716ce120c819898e96371b5436986d716ce2da418a830f0bde17cc58d8fb904713136626832c864f0c9c626c79d0ea205aa0f1c6d90daa16cc36b8315061e078c2f390390c1d2b963a7879b8fb21e6a0f1c6d3189a1b6436a85b3062a0c3c0f1903d1635078e36986d716ce2d1423f86d916ca0f5436a8d9916d21b2418c83070be609cc6d1865d0b2a15a44158d230de6202c2ed81e304022b944a4807503dd313636c86d50b6216cc36986d716ce2da418a902d1fea2c6c2f986d90daa16cc18c83151f720764626803118f2003c0d7502d8dae1b5429f853b0bce18342a7832f0b0e40fc1c54d998da61b5c5b386d916ca1b5429f853b0ae215d42b98a9f168a366481685590bce16cc2d8860d207e) (ReplayFast.packedGroup 6 0x1b545f2807b01660ae426c853b06360c5431d847b029a09e4053811f81ba07d408f46f5862a0c1c12d856d04bd190e03d80b3175508ae115863b81c2266a115c6d30db20c1c296807b01660c6c0a18a7b0daa2f9436b8be30d9214ec29a848304f202dc05a8bd5009e0fec23684bf0c32190c31d866d0a9e08ac2f785f308662cc42b1892484570ae426c86a51292196203dc6d50da61b645f282b909b21b5c5f186c9062a0c3c37a86f1107e08ac13b86a900f62cc237bc563067908ae36986d904561bec59880a50ded08ae0b086f50de21de436a86d30db22f9415c86d717c608ac59886fb8df617bc7e4422b8be609cc11546fb8db21b4c37a86f1107e1b545f282b909b21b2435446f58daa1b4c36c8be50572053403986d717c61b2429f853b0a6a0c6c18c872f10521bd459890331336120c13c80db01b2006c05380a31792255400e801f158a2e8c389816102da2b440218731072a1bec21c473183f20c94197816f07a61ee2389c6c906320c54187823903721bee2f785710cb91bd636986d70db22f8c39786f50def40cc4cd46f584e6053424180a501b1146e0a784d9014a255a27fc1d102e10d6e0a78b2685a31b5c36a842d0bce18320e3c82d0e6104963c582fc820730a40698c9c810315542ca407fa03a0bf2039c6d30db240cc4cd807f0102003465886d30db201fc819899b010201cc53d800f001a0c54183877c81031b4c36b86d917c614fc296831b06320c5418380a1000e0024017802d028e28ac03c8a7b0efa32e203fc6d30db20c6418389550dee01fc00d8005000e002c004803117460f5c0408571020607bc58741038da61b6429683070636051c53d86d717c640cc4cd82790906053c01f86c903e6018404a8c590e222f1c37986191056196a040c6d30db2255437b807f00622e8c1eb800900360c6418a81b102c21b4c36c90331336053c01f86d517ca074456882b703f2071c04a876510821c3a03fc6f70da61b644aa903313360d6c03f8ba3003e02045fd8c170db21b4c29f852d078a0ecc5e040818db21b5c18c8315001a003c5b28c03035e2f1c2ab85650b2901fe37b81030da61b644aa86d717c640cc4cd82790906053c36a8be50d9214d418d8315061e1cec2b88b8f00ba0034007807f17820f3c1688b0f00fa29ec27f808105e607e4568901f166217cc052865d140e209c09286fb01ce2cca040c6d30dae1b645f19033133609e4241814f007e1b2418a830701221c4437a86f305a60202168c6d30dae1b645f19033133609e4241814f007e1b2418a830703e6024438886f50de60b44040c82b009e196c30c826280ff2e3c007805d0dee1cec2b886d30db240cc4cd895506b6040c36b8be304f2120c0a7803f0daa2f94364853b00fe020453d8b0f05ae07cc37a8091011e146c1e980d302de04ec807874317921bec2f888270cb91bd636986d70db22f8c13c8483029e1b545f286c9062a1c4438986f30dea20ac3c6865d05fa17cc15b8b31203e2b425c7c6d30db240cc4cd89550dee0d6c29f901b0dee1b4c36c89551782277c587806518e1277e18c8307126706140f7435b8db21b4c36b852d06360c6418a8307002a004400b8147036e06bc53d85670aae0d6c2ca8bd506a202dc5e0806318b11bde36986d912aa40cc4cd814f007e2b1400e81fd0dee250449986f30e22025404783cf00ba2f041a88bac926707f400e86d30dae1b645f182790906053c364853f0a761cc43af882b01b602cc49983930ae2067c32d81770c322f1a499c6d90da614b418d830706a200445e08bfb028e018c53d46f78da61b644aa8ac503fa40cc4cd801d0dae2f8c13c8483029e00fc296831b062a0c1c0028007001600240a38a7b0dee025438886f30e62036c3bec0b504b6013a37bc6d30db214fc3be41038da61b644aa810312660f3c1eb8bc117460d4429f852d0779040e36986d70db22f8c819899b04f2120c0a786c906320c540f981fd03f22c3c5628ad1030a040c06e8bff0e66001c00586f7190220c40e88bc7036218642b8865a92671b4c36c89550dae2f8c819899b04f2120c01f86d517ca14ec29a8319062a2f5c00d801f003a2e8c562873b0ae22e3c0d7810315a2015c49985ef0be2277c5e449338daa1b4c36c8be5056e058436b8be32066266c13c8483007e1b2432e88290de21d940e3410380360c5418c86d30db200745628b8f035e058400f8ba30e7615c436b8be304f2120c36a8be50d92040c80f8b310be624cc1154b8f8db21b4c296831b060e003c009818518aa051c587806114f5040e36a86d30db22f9429a831b062a0c3c15c82b3055a281c5988b8f024a407c081800f030a29ec62a8061161d2f5e0a780dd012a2f2e398882d0e212f1e36c86d30a7614b418a830708e2098c5ea80b9009d0d6e36c86d30a7e0c6c18c835b00160d545e080a11746255400f806317f52eb636986d90a7e0c6418d80a112aa1df629683cf077e2f0237cc83304aa1be43be477b909a1dea5d5c31b062a14ec0704a6f8fca1cca063c0c71fd9255e15c812084ef17cc13b469d92ae1a746a6836d1ab120be6a18d23062a0c1c65e825b105d28ae36c86d3145615cc5374a2b8db21b4c5158ba2901715d44054ba98a4a02445a887e0972714945b3c731105a1f7a5a8c6f50e252cce3a18138964f03740fa812095ab))) (q (q (ReplayFast.packedGroup 6 0x10c5eb47798a0e1b1a1c8cae11f0e2c0a109c3ed042602821c7c38f0a720e423b2c3db077d1d761f184dd0a85182e30584e50d651d0e36a82870c0a199a093c155024d1d0615c86a68e7717a42c347338aaa23ba398c55b06751c562ad833e8e27122428583dd0a85040e188830102051bee0a682b500860482364c22504523a2a0ffc0031fc603ea071c279090614945b380d880eb1234070402f805e001403a8315061e1b4c36a853b01c614d421c8bcd0dae2f9c0ff86d30daa0c6c18a853b01ca267403a802f18523274069800d1979190e2f4869281c700bc03a86d50da60c6c29d8315061e0014007800d01c62674119882f0c862cd41138cab01a6303a34ec75d02fd190e36986d506360c54017800d0a760014071899d001e190c30885710dae2f9c296830704b62da434e80b917b211ac23885650ce91a762418279029e1b2406c8cab194e1ccc12587e51062196a321c6430d3a1b5436986d717ce013429f853b0ae615d45d38ac900620e4a379c55b06791bc60f581c28d3b0044017464380ea368c36a86d3062a0c3c64c82331a7e089c59a46118db21b5c2b3808186fa020209bc56b026d0f562ae8fb883ff17d47df41378bd63df203bc0a709a60d6a017c52d060e00bc004800b0a7e0c641e281ef00ed00be36a86d3005e2e9c18d853f0a7614b418c8315060e02844ac8137002e00540718147133a29fc00f8bfb00c207bc58a4137809a1b5436986d717ce00bc5d385731b0e14fc18c802f0db21b5c296830700f20f1449980778daa1b4c5e28643009900be01786d30daa01dc5e240a38fca1c5203bc6d50da6013436b853b0a5a0c6418385c5162a07bc4fe818b0026002400b899d16d23fac03b40758daa1b4c36b8be7009a1b242f783d50ae240cc4ce814f04f2120c32e882b105a1c44051803f00ea00b44ac820107b2025400f801d174e2b240178bc513be190a017c53f0a5a0d441e2402d8db21b5c18d853f06320284017802d00f101d6051803f0daa1b4c36b8be70bde40cc4ce827907aa15c436484830cba20ac4168711029e013402e811d00ea256208ec20107b20242051c6d50da61b5c5f385ef2066267413c83d50ae21b24241865d105620b4388814f009a0c6c29d8535062a0c3c0938a090146256410083d90c22047402e8011001e02440498043008a007c00e8ad3175e2e9c564901f201e07fa08ec04d0da61b5405189592066267429f852d06320c1c08e8137002a004c1e281ef1431190e2e28b14826f04dc0438c5501a6316209bcc3301a630da08ec6d30daa028c4ac8611009a0f6418785350636049c50486d717ce17bc819899d04f20f542b886c90906197441887e50e6620ac41687df029e14b41838bfb17ee2ffc06d811d016614940a3813714fd184602682010d921b5436986d717ce17bc819899d04f20f542b884830cba20ac41683d90e22053c18d853f0a5a0c64183801b0016002400380050126051c1e281ef14fe2f140368b1481470c6c29f83190146001404f407788e201da1eac31b0daa1b4c36b8be7009a14b418a8307206626741ea8009000e00140a38a7f0c222e9c2b98cb9016a096c5b4461187aa001c00586d50da61b5c5f3804d0a7e14ec296838b006207d4564846b0aea190a1eac6d30daa40cc4ce86d717ce013418d853f0a760c641ea8ba70e760e4c5648011101602844ac43d58da61b54819899d0c220c9436b8be704f217bc02686c9063614fc18c857307aa326400f80d312b21ebc65c46118daa1b4c18d853f0a760c641ca8a1f174e256434e801101410f561ea857308fe1842321cd731b2a32e42238bd88c77179c7c8459d8bc6154c2c3c5650a9d112e2c3854e85a313644ab844b0d5107d62af82d080ef1b54369807703ea2f62225c84708471f943a0422b8bc6153a0fac0b9198105be2af854e823f15642a7407b80f628144f880f7137901ee03d8a5b01da2e2a081c56f03dd022e5ef85da80f703c40758a7880e7347c6d2824b1a7d013636c86d30a6a0c6c1878073009a049c503404d80e61b4c36c853f06360c6418a830f060e01ec059804d01463fe44aa899b011605bc0228bf701a630ca045c6d30dae1b645f18319060e0c3c18a807b016601347fc899b0a7e0c6c03980a312aa1b545f2808b020617c42f98bc9166240445d18941003e2fdc021903d15a1040e04586d30db20c64183830f062a01ec059804d1ff2040c4cd408b8a7e01cc29a83ab0ab61b4c36b86d917c60c64183830f062a01ec059804d1ff2266c13c84830636028c4aa86d517ca0ae426c814d0d9214ec29685ef05a21aa441f86f10fba20a432c861908da2f54224844b189230840458524809b01ec05986d50da61b645f282b909b201cc36b8be30d9214fc18a8307003607d45e4822b0c86266c2418279023e108c2f7859d02de40445d1804d0d5220fc37888290cb2186400482628b3b0e5c2ce84238daa1b4c36c8be509b20ae400d81f5179208ac321899b0dae2f8c2418279023e02947e48b30823f053408f422b80f602cc36c86d30a7614b418d8315060e039c0a18a7b01da08ac5ee41f580f602cc36a86d30db22f9415c84d90dae2f8c364853b0a6a14b418d8315060e17c423d81f501ce050c53d80ed17ba130425e866d07de1a9442186f30f96108c053863a83eb1b4c36b86d917c6) (ReplayFast.packedGroup 6 0x347c6d281e515fa1adc34f8da6831b2b0436c86d7031a25621acc17900ba15bc183831903de15ac2b38315069e0d644a48d1f1b4a0794187c25d0721061e29686d30a9a1b545978186831b266c47b8956830f14b429f817900ba0c3c1e2856d0ad227c40e18187031a2ccc4fe8a2b167624944ac85c1109d063618789f10386063429d852d0ada11a429a84bb157d2bd636c86d70daa1b4c5b98bb317722ed45db8ab70aea19cc6d34abf8a5a14fc0bc805d078a1b5c36987a5166236bc53dcabf177127c6187856d13e2004c51549f18a921b6436a8fbb0a7614b4187856d08d214fc0bc805d078a2cc44aa430f8da61b5c57a8a7b0876192411d817900ba0c1c18c81ef03860a3c187856516762cf4580867b13e2347a580caf50aca0c3c59e8b3b160a05e253dc17900ba0c1c18c81ef0386153436a86d314f61a44151849b205e343c68d8b011fb129ee0bc805d060e0c6457a81ef0a5a14fc1e2830f0aca1b543698b3b167a2d0433d8d731b4e365419083b315fa29ec57d467b8dae19ea5a0c1790aca2c160f2805d060e0c640f7852d0a7e0f1436c86d71a3e2c045608959133623de2e188f693371b6436b899a95eb05e402e8307063207bc296853f078a1b543698535160a28645518aaf13fa0ecc0f28afd15f619c425d8af4960b05e402e8307063207bc0e182a3160a40bc5804aa380ba0c1c18c81ef0a5a14fc1e2853b08d228641d98954909f249436b86d5109e19cc551857516ed27f66bb89fd1b5d2abe5578d26967b0c6418a8007036d2cee29f853b166b001c1c94b339ae636942228d94960b153436a86d30d220a8c24d902f1a1e2ccc6934b018766343a544cb010b822c1233dc67b15362a242b98a82955f343c2228d1a92931b5c4a48aae96673f1c68d4b31876635b24fec4451b3d252636b89fd1fa225220bccc71001e05e2597c693054614d425e8690964f057c10e4abd86420d1a557c9fd173e15d4557474982d6151c81b874882f3153436a86d3157a05e42b58011143d2c9610f860e962b1adc02789591a3e094465c4b039afe129466a48ef91de20fc5814b0f8d6e363a581c6d5009e23bc3398b5e95db1b6436a804d17b619cc5c241798a9a1b543698179157b1a4c15186e11a2d213e55e857717311f5e25386bb0fae1f944274ad386423f7c7b14ac18db21b4c3dc4ab98daa1b4c5db8bb90ce22ec23d2c6d50da61e9441f8b830ce22e02549c81f0ffd29fe02785c116a924ce7b2879691ef15e45df47a58daa1b4c4998b7e82f331c45698179001a0c3a37ac15f1f1518ee18a8aea861f1b5c369853b0a5a2b020bcc5650dae1b4c0bc8d0f1ae634bc37a8b6511ee19244ef8463049232b20bcc5650a921b6436b86d50da62d9447b86f50c9210ec2318b030f4a05e468f8d0712b22ae4187828f0c763eec33dc6d90dae29fa31dcd0702be0c842a485c106961e841ea88370c7633943b88f8d1a450c3e5b288f71a3e256468385490daa0c54187867b042a19cc1ea863b04622c945978a929573057c2d0843b0642209c7b64179887623dc5b285490db21b5455c8d3f12b205e45878fbb12b21b6436b81bf15da29fa587c95903822bb44924ab9849232c20bcc6d90a7e14b441381790b860ef455c47a588760c844ef8d1f1a7e05743d2828f1f5208744138b0b9fba1dda581cd291b4e2ba44ef46f5801a1bd2579c29719b52bb60ae81c5064217041a5879f07aa20d46748749032e059a33dc6d716ca23dc33d89250aee15d45b74aeb87aa06c2574cd49049233123d2c04f0876070c0f083210db21b540ae81810eb61f643d2834b0b822cec5b186731b212b7614b902895a731c4568c307062a09740068935009e363c35b8d90959319cc7d44a19860e0c5412e8d771aea343c50c8d2e9543092c69b4a9d852e3ea2515ca2b154235d2515ca2b1539281e5038648958b1b645624ac78b862efa4aac6d90da625545794ac59f522d240274a1f943e31fa561c1e11f512b0637a846b0c912afe5a3861d17692aee36c86d717a618745aa4aa19ade11246564a2b888a113465a49fd8db228aa49ac9fd194e24d41268d06924b256436c86d7124a19cc33d8b8d0af22db2492c6d90dae1b544924a9d9b3a111c6604a2b957e3f445ce49598dae1b4c0268a2b12b215dc5d24a9b8aea15dc5764a7f96162a1c2bc8aea94f719c47cf4a1f860e0c5412e8c6118fa319450cc6b70c01282609e8110940f08ec7c54a0586423dca4efc6d90dae277c7e98b410aea2d0a4fec9350496094465540739a3e01cc4f8cfa91a7d277e36c86d715362a742b98a94937b3ed40bf499d9b1e35b4369853b0a5a00346588471089a2c124cdcab9157615cc55549598dae1b4c5158ac68bab1adc2ea43918dae1b4c1c849578db21b5c57c8af70ae62ba24aacbb90b862eca1c8c39112aa187430d8adc92ab1b4c36b8391009e187c58247fd906e1ff24a6c315060e0974039804e929315cc5604941849634ea499cbcf0ce62f423f9c7f30a8d24965f08ac30af22e8247bc53f0a7600141c948ef8daa013c59c8671167920fe33f8679005d20be4158bbd0ce62eea415c6d50da62dd45bd867116f1209e2e585c50099202e0ae8aa08f9723dc2a347b995d22e6c2e18b948e17289c4a646e3825601c400186e30e151ebe0a680a704ea03723bec01f03f2)) (q (ReplayFast.packedGroup 6 0x8760af823b043919d6199807283d719d46c885350a5a12ec29d846903d51d261ec85250fc2203c406898e8ceb06040398a1f15460ecc55781e5104106060078d91060e0c5412e8d170302363a0c5c28f030f07140e040739ada01cc0c386d70da600b42f586450876191c11d83210316190c33a828f001e1e041a587a1106e1dc45938d36831701cc0c385eb005a19d400786d70da6191421d87811b221684190834b0f4220dc3f583d514fa151a039c18700e600b436b86d50da614ec296818b0bd2190c34886470c8a0a3c24d823b087611ac12c8d071a360d4e0af8fb2831714ec296818b06a6004c2354353830e062c1a986d30dae192412c852d0a7e0f1429a84bb0f021d24147863b1b3e331422388ef12a91d2611d83210e92367c6a48cc502be111c4a0474984760c842d086f506421b543698d3b1956111c7cf834b0f4220dc3f58547120219c44814353801e062e0398d16830f20ac039802d0daa1b4c29f853b0a5a0ef468b818b001e1e046c885ed0a9e1a4425c8d8f030e004c23841878a6a14b452e81871b0e20fc36c86d706a620bc0c1895512ae186c563418b80e620ac68b853f0a5a0ef429d8469001e1e044a487490546070c0c589508e93363c415853f0a5a0ef40398d17001e1e044a486d30daa14d425e86910a961a5429d84690e921b6436a8fbb12a9254e296853b08d20c54183825f12a320fc6c749498a7614b423486d90dae36bc6d389fd107e2ed44aa8bb30aea060c55b48ef83062bd241fc9490dae1b4c53d482f8dae1b4c0268bc30ae62e6a415c0730a7e14b41de8d170a76003c3c0882b087611c46c385a1064220bc35b8d4702be3db2415c0730a7e14b41de8d17001e1e044158d87161e20be36b86d30a7e14ec0268bc30ae62cd45cd482b90560c54183825f1292363a415c6d3161e2ee2413c1270f4b07640e04781966231c20f5c1eb1b1e1d262228d7e83d714fc29683bd15722cc44138c711b1e07ac35b899c8e8b0a8c0e1467b8dc23642337c1ef037d01ce33780730cf63644321c6d50da6190a33dc66f205e0a8c6c8466f9ada01cc01681770cea1d5433785350a5a19b425d853f077a18ec5988d3718e2282429a852d0cda12ec3698b0319aa2bb414b85c1171518ee415883f0c7519be01681770cea05e43aa866f16620034638466f851e16840ae86d70da6151c3f588370f4219ec1a581e5087600345038c648c771b54369882e80e701cc7cc8d911b1e05dc183831504ba060635b8aa1009d01ce29d852d08d205dc0ae86d506320c54183895104ba01cc07381c303c207bc02e800d126a28ac0278181166e2d643ad82cf0ce60ab43ec82990e521e0442087450c7635d45f78cad0d7204e4061463b82ee24d4183831504ba14ec296846914561b6431d407382ee14ec296846902f21b8450c81c303c201cc6c8852d0a6a1b8425f8177060e0c5412e86d90dae19bc3d288ef0e9233846ce8d47052e12945c38b850aea202a4a8c53b0a5a11a40bb86d906320c54183825d205e0a8c50c895103c207bc0068935145618ee53f863a92a340bc151828f02ee14ec296846914320c1c18a825d0a7e0ef44a88d491b5e092c562495182ee0c1c18a825d1b1e1adc1c8804f104e1d244aa49419616087247bcf690ee11d5601686d70da614ec2968315060e096c235864c8cf71b5c36987a10eaa0d2c33d8f62904300b42a88fd68e9311144a0463b926a28ac5694333805a3fc218dcf71068d01ce6d380731a7d06360ad8748831311341a541878a7e14ec199838a82f30c841918d6e805b00b418a856f031a0c642b38aea805b00b40c4818c820f2ba4694402d82f22cc40bc805d060e0c640f781c30a5a14fc1e281870a9a0c6c31d899b11ee00b40a381070196102a016c307062a159412e817900ba0c640f788210db21b5c369802d12a6254430e8b48805b05e402e802c93370c1c0bc805d063207bc0e1902f1a2d18ee18c863b031925660f28d2692a729ac030895292a329a403089508dc700ec37149498dae1b4c4a48f85009d252630d8621169506360c689490ad2361a4a4c18d129205e402e818d0ade14b429f83c516620d4a4a4c56f0ad214fc29d8009072506360bc805d06320c1c0f7818c80e72bcc0394925948a018c4a3469f8ca6189a1a9c6d913360d4c2bc857517290d4e36c86d7177e15dc5cb418d86a606342b58d8e831b1a7c1a9817900ba14fc29683c5166206346c388f78aca363a33dc43b047619221a9c1870d3e23dc2b38949072224941a98f990cf6347a4a4c619062a0c1c12e49258ace061c1c8835308c219ec58a8da691ef1a7c30c817900ba14fc2968315060e09741e28b311043208456c484f8be22bfa410c6d70da62bf430e8af88d3f345c0f28178861f2004410416b82b605aa0c6c6d90dae2a1457c857515ed061e0c3856f0632159c18a8aeb030e0d5c0bc805d030e15bc183831903de063421d856b0ace0c5434f81e50cf60c3c6d2469f862a0c1c68f8d2712b2188412e89de831b061c2b783190ace0c540c68359801606da0c6c18d02f201740c3856f060e0c640f7856706b20d4c413867b1b0d0d660c6817900ba061c2b78307063207bc36c86d3104e2a220c6c187031a0c642b785670c7506360bc805d030e15bc183831903de070c2b585670da60d644aa8353031a) (ReplayFast.packedGroup 6 0x121c1b04b598bda12e42044b5586c616625a4c44506952d0e28883bc968332e465b831c909b11244264b3d8b9618a259dc1e30f112cde125817e966b09440bf4b3388762cc62068406965f12e45534b1b86160c441194b15849a2c9a579c44d15e52c2e160820306392c166248c47063905ee125817a9607105c2fd4b0184963d8257fc37f036d2bf620b8e8895eb05fc0c78af495f30c3c3ac4af5954605ca534c44914d12bce128862895db11141a4422d850606da0d4c1a9045a28e2575c3891ff52ba6263832c95a30a04333426595ca059a130c26506020982563c36906512b161478f9c958307847b14abf833205fa55dc55506fa0cea55cc28b0ccd12d625784b50a852ade7ca8a18955f10b42034aa78bda102a36ec6dd06512a8e10f8f6095431ad43144a8988360fd253fc5e514fb154c2a74a7b849a2562535c40d07ed29a612880c29457103450fc37f067928660ca8166940f0f6c19d49fd84a23d8a4f8d0010185277e3a382fc8fb71f6c41147838e8e1e0a3f4c7e9069126762cc85950516266e2458666931f15542a74959844a3d824abc363081a0cf24aac1951015254e1b4834892a30db41a449498ca617e24a0c7db0a8d240e19d833f06c61034480c34911df33dc1fa484d81a6210606086771fa920fe37488378eea3d8241ac2271ec120be2b18174905b1a1c2a744ed89da0b1c09343a7874e0cfa415c7771ec10b9617281469043087c10d481f86c60d2240bcf61081a205610f8612901f0dac1a4480d882e106c73a48019dce106473f47ff833a059a3fbcfc10e9d1fd620d82270fe30fd47d88f608d5b179435686968fb310643ec47eb810e3e0438380488fcf08943f2cf610fc33e5c0b5416f8bca05ba3efc41707e91f762b1833e8fb73f041fa47d987ea3f2c19647d78bca2a9a3eac21502d51bbe19186ee8fa70534803477d87ae1df2071c14f01c50b460a682d08fa31b3458d47cf82be3f0a03bc47d00ed1ebe23e87ae8e831b343a042778d9e09da3e5c6d720411ec613e8fae8f271b5c61e432d863e0cb232ec6cf0cb9196e367865a8243053409046bb8d961aea047c151011d0cae18f832a86530c7c19446598d9e1962351c6cd0d45059e0ad816686930c841a4416982b605a20b2c15b02c902560a880948123054404845db8da2176a06ec14f01b903660a780d881b7053c06d46a58d9a1a92354c6cd0d511a8636686a08d4f1b34353476d8f261db23c2c7e50f611d1e3f2874680071e1400147778f0a1dda395c7850e551c863c287208e531f64394471f8fb21c7a380c7d90e011ede40787b68f6b20b43e747ad905a1eb23d0c8410fa91e4642087b4807b213401e478f909a1f4a3c6c801102d1ce640087388e3b200438e4707903e1c1a242c83709091e2e41b87f68dff20dc37f4787906a20523c0c8350fe9151e3f885468a4b1f9c29247798fc214923b2c7df0a491d7e3ee85248e071f6c29244858fa2121217ec78f05f91bb63c682fc807b1c0c01e40038dda000a1fcc6cd09ea19c426587d687eb0c8c1fa414b86460fe209cc14b0271024e0a880928eab057c7c6421b82be086a0bfc15d02fd05ee0ae817a82fb05740be434b86420d2a09dc14b02751b1e28287648d8b1b4c3bc460b8daa182a03ac15700e904760a8811c8d871b444c746c182b6409a35fc48f201d1ace141901e8d3b0a0c7fa409d82b2027204dc159013502860ac80a0813f056404f412382aa048a0a3c153028d050e0a981428bc31b642f040e582ae039206fc15701bd03860ab80e08cd71b5c335467b8da61b1a334c6d70cd1199e36b86668ccb1b5c332414182a605020a2c153028919d636986c48c9b1b4c36146438da61b0231dc6d30d7d185e36a86b28427056410945d5833e0bf43c5882d0ebd100617e852520161e421e3c78705f90f0617e87930f210cce2a38f670ffd06061e3852b078105e60f283b30dc501ce0c0807302f217ac199418182f201cc016818103d717b47f8418183d60c5418381810026097a0c0c1eb002606021a3c5a10ba90606296853f03020f1429d84710f0225420f5c1eb14310876190821c83d714fc29683bd064205e4039802d15a2287c5988d910b4207ac1a3843b08020d2c2a787a10aae20dc53e8726868f14fc29683bd060e0c54568825d143e2cc44a841eb8b420c1c18a825d064207ac21d834b0f4220dc3f58d8f0da61adc3e541eb805a102c41f854b1a4e25647eb41798daa1b4c29a852d03d605e42f486430d220a8c25e43459ed21d2a0bcc179001e1e0429f852d077a004c4a941798a7614b4234853f062a0c1c12e81791a5e35d4687824b009e0ef441f8fb70b82186c55d417983d60c1c336817900e600b436c86d70daa1b4c18c8d1702ba19ec15186930386152c0f785950b2e00341b1818f145624d434e41eb83d635b210ec15d0d3907ae6c8802d0dae01cc36c81eb0da619d410e82590c8e152c2ca83630c2e193421d800f14fa05e42d087810689087629a852d097614fc0f58675001e0f14039802d0db21b5c369853b062a0c1c23586450c92152c2ca859706c63ebc10e8d9f198a1e042238954843b1b5c369853b0a5a11ac324853f078a05e43c089550c760d1c14787a1106e1dc410e8d3b088e32aa33ac31903d61d54039802d0db21b5c18a86750a96165c00383d5035d)))) (q (q (q (ReplayFast.packedGroup 6 0x140c56f413d827a2824239c10909c2049a237c2790906036c5e5809284fb11cc294846e830709f41028183036d2f7e18f8f2a827f04fc170814508ba14242054bdd894a0fda5edc5270a660f0a5ecc41717ab0fd45e9cfcb0655182e161860a978315b47fb4bbf888e0fd21f5c3eb01412e5e5cb8bbf17812f462b18172979f391c5e6c3b31e352f26176851502892efe5df81bb172e214c16fc55d05bd13fe0e884fe978f074c2ae85b4978b155c39d422b8ac208aa27fc1bf03822c3c27f4bc38aca2c325e0c1d303812e6e2818b9a977f2e5c0e981be977b2c3c0f74bb983a22c3c0df81c10aba13fe0e884ff176e2ef40ba42df838206fc0b8817517720aec16f4bbd85762ef216fc2df177b081411b4bbb89d6049a5dcc175050605c25dbc1d109fe0a0c0ba4bb587d217825d9c4e306392ec60b882c102e52ebe1ed83c2975b144433d4bab81a600aa5d3c653170615fa019c49700652e96282850b08152e8e1b4832a9743144433a4b9f96ea03025cec6b70c512e6e244875c904f0a8c34a81c1021a0b144134b6985022da4335862f023d2e660eb829d853a0702287c50f028d2e5e0ad815f1dc12e56210832a92df06942b4859a839b07340df485382be05740aa81591a0a25bc5548009188230344298087001e318a429c15f02ba34140048c0d191205640ab885301a6004c6544b8f872e0cb25c6c4471fb12ade0ca817d156e1d4a4cac15302ae3da47b2834b02fe02e405d896492df057c0ad8ce6922705640a98157132a244c031896e97170f7c10485e097073f9c3fc4b818a9216e42d983e50bc12dfe061834b16eb1cac3d34705890e142c18e4049809200a437f870496e705741248b7496df0a04568866b0c5e18dc7f84b638c722b425b0c48b0cd12d7624383fb08d92d3e23185eb080d1e4e1458792962740140e4449989320a34072458b833215fc1f9817e81c31264070444b8b16112a4dfc4990cd525d64ba8a91014e26fa588c3a906752c3e0df82df03812c2e26e84e3081100b60168b0a896b00b425a475d805a1d72389c02d0e25150e016900c863b00b42a14237805a0c7211ac237061208d2586c5e104122c260e781be960f0a3c0e14a03940629da4f7c0ed13dd2bfe01b86e895f717ec1fb8fc110312bc63fb83f695df1ddc10d4ae386562b940b44ae1831e05ca4b0c9b3016a25824aec9a7016e257250ec9f514c603ac5b84a1b8972042a4d0c9a1143a03c450d4adf87f612f256dc2a3038126f60ae89bc95af06640be4ac9941a2a6405b8976951709247b04a03971203ac5014071807601c2543c70900dd296e7ca8168929b40243b2433386660d1a49ac4170655213e7cd884d9f123d823e7c79b06550996132832a8f2b07840df46e182ba3ed47d646d994a228ec05c89688daf19c452d46d5881a0caa369c6190d75188e15b84008c2317b42a74601832e05f229fc1a302e114ee11481688a6b2dfc10d452d832e059c233cfe502f90fce7f087fa860f0a8c3d2407384763d82016c02d060e01ca1eac15b07210c66477834a862b194c3114071825601c2183c319060e004400b81ee83eb07940be413780761ba2016c073002e00b2017c1d9037d00b601680730022345c0f28c70805b01cc017802d0a9e15441ea801106320c540d8853f0a5a0f0c67981f5026d0e463ca832a83eb361c0cb8d16826f1b643698a8b150e170454241078aba153a027c1e30ebd0136191884c805f01cc00b86d90daa152c2d985b10a7e14d45bb8073005e04dc2f4804f009a345a027c5a11b210136039861102ba1b6436a854b0b6607146bf832303a60c9c7c18b7319e500be36c80730c22013401786d7062a0c1c12e804f0b86363c69b8d171b0e092c3298b60809f0c54183825d009d01360398d8b009a119c2f185e70bca00bc083804f809e005449a41078a6a14b425d81f50b861b6436a8b6316ba19c46c8404d802e01ca017c073002e2e0403986d70da614ec29a8107005e2c4c1c881370bc60fcc03986111b0e184436b86d31626013418c83150c010e4636b86d3020e2c4c0268b8100e60c6418a83911ac218443008da487231b5c3698107162601345c0807306320c541c88611129a18062ba857315162bfc57843f39aba10cc42743919a160c54183825d0c0234b2083c1071a2e1d14370410780e60c541838107002a096a083c107002a01ca0facb0f1a5236bc1258d48820f2e042a586d50db201cc36b86d30a6a14b40fa81370bc619241c887cf020e0fcc586867109762c1a1f9c107087600b436c86d70daa17041f98b1115f60d342ca8aef0ae6347c65c82491a7d0fce36b85350a5a19c41f984bb16111f3e6a18cbd0492348a1f9c6710be21f3c69d8d0706460fcc0ae8fc10b751f3e33887cf196a092468d4391805a1b6436b86d515c22b7c57185c115b20d342ca8ad70ae6369c6ca8da31a7e19c43e741f58db21b5c36a853b0a5a24d45708ae315921adc1c88d6508da0ff40fa8b6f15b52b2649a8daf1a8e2b246934adb969e170c56d47eb806e1faa5c0c3250a961b5436c85b10a7e14d47c783aa8b7716ec2a34b7f9f620fda3e7c6730f9d2dee0b38b798e963d940bf4b7783b20eaa5bacf6f02fd2dce7ca816696df17c46d54b6d80a22af25b4c2810cd12d9e26d84c096cb0ba40a2403380660a240724b5f891e) (ReplayFast.packedGroup 6 0x4845c285a916e201140ab899106260c3439f851b1a3e2c7a090c4d90d9a03a40ac894b02ae26440a98a53021a14f4189814902aa29d41ec89d70cd6340c2b886c31022204c0ef80a3078234bc1358aa5105a1e4c31a8b6b00f612042808778823303a40ac894b02ae26442d385af170a2dc402284d702321cfc0908165014a2c7a0b2c313061a347a08cc15912960f6408ac7b7073503a6086815314a603a40ac894b02ae264417a82f7056a0464158811505722b3c58f8b890b4e2e142ff801d02ca2a942f7869c8bff05644a583d902ae264429e809517ae028c23e848310222df44eb85db0ae232aa0b2cacf163e05644a581571322238c4298313062e006c00e801f154a2dac374816d0e9e06e40b2844b0bfe33f269dc6a907a6013a045c20107b2022a69bc15502b2246c4f4810d03f208044e485a713fd30be2d28a58970f0f4c022875f0f220e6a350c153021a30ac05480ed12be180c52780a7192102a60868c2b12be32042f7815302aa2e1c03d86a10c0618144f389d101523242350c15302aa26a416d84f702b224644af853d0626055c4f78a5909961a8441e88451096077c35d86190cd215c436189eb0b1e163461789c0985732042f7810d0a7a0c4c0ac815302aa055c07880f7122e256c5c3807b0cfe13d41678c2b13760ab4351883d108a212c0ef86bb0c3219a42b886c3136e163c2c68c2f133d30ae0a9815702aa256c301860513622694539c0a9194127fe0a9815513fe03ac539494f82a60554086852f060a193403d853d062619a465b815902ae163c2c680351a6e30ac00e8023129d34de0a98155138a03ac50b4d2d9a5234b2697c01d04ea025408c83c09a5b14f4189866902b2252c0ab89910b1e16345528c2f806a0074615cc2f0d6e30aa694c541062e197c2f04b878a5e0c143268631023d275e08689d7170d280e086815302aa280a59cc2cf0d752c7629e8313061a14dc05380a5046610dc58e4a3b9f4605fa500cfa70e321b6a4ebc15302aa2802416c10d02a6055459c8a3b01da275a2d5c5ab1059349e2b6854e975b1a5c34a85e91759348e0f080829a3f074c11c410d82a605540868cd09a3717ac22f840a9a2f14bc18286749a1f154c32f85949a17154c32f859694f30c4c18682328daf19d433cc6d70cf219cc53c46d78dae294a683c15502a6055c4ad8479090626cc31989b899b71cd438b8cda877b14bc2a083bd08be35ea09ac13507b2080420082fd022e046c0518a6f023a04ac06c4135840204d253ac201090609e415c8d07026b04d4099812f05fa028c5378a749a0f0ae426c83d90402120c13c84010a4a04c40968717023a044c0714d0382a6294c0aa82db05a601ec31a8b3899c329bc051848119c133fe29e815304ea09c450b8a370c121e4a672c53d0626054c42888490d76186433385ef0c063392319c52f060a18cc33d4cfb82a6055416482cf14862b4631a807a8d4b054c0aa80eb0c6a01ec0ac892307b20aac29e81490e862b4465c8a770d2a17bc6d686a5108e1ae43f146358a5e0c1431a867a99e714bc1828ce98cf6335433a4ce58d4a29da670c01f07ae336e06e8113012933562f48696998b18244fc47658eca1ed42294cc182b2054c48f820114a932f60a9815514ae03b44f649ef82a605544f7495f82a605540ab895f01da25a253ac11d02260362500ca0101d629d265cc0eb09b229da65bc15302aa055c4b880eb12c5253636782790906253432d4cb596a21bb24efc0b504d6277c09d4cb182a6055433f8673140529660a981550ce227be4f78a588c0f181c335480d888a2a22400c80d100103f639b80fc8fd30c841b487e8995b0a14072c49301c932ae14386090cd5329e01d8002885f10bc218831c993b0574001411f8bc6047a64cc5e90d3132062f286ab0d2d31fe3c5874a98fb0f7c2f04c798bce041a638cfd50e3a3e24632c0b118c303c410d4c598a2a193262ac1ed03d208da626c223189305ac623c18b043530f614781c08e0b0f6c2f68b0b0bda2a9c38284089873109c7fd4c3788320fda619c71d0e9920e61fb88390d051fbe2b2898e8d8b179435586970d260bac362478386461fba09cc2cd05321e0c09c4c3185460422616c56706fa15542cc4c2998da00dc6224c25984a00dc01d8c38984b30c401c8c5a98433d8c5938c1783c22c1a60ac28f0435304e067801508d125b60a9815712da02e45324c0f888e09243fa4c0b86c6063c2cd4c038bd63fc25ffcc1f06da364a5fdc773157906ee0dd815902a605546368037007631146688aa919de04241478d3302b2055402981c51922088c3f0c7e104352fbe111821a837705640aa800f000a00440068bef037607040e181c503c233446898c1b007231145548ab719dd06ee0ac815302aa334401c8c4500a62aa40e281ba97ef197c3074bf58bd6153a5f7c15502a60424147800d001e2fbc0df81e11a2632bc8148d3297df00340088005001e05640a981c503a606ee0dd8083075a0c4c18b81af1a26306c6b48caf19de2fbc0ca89950e952fbe6898c1b143233ba5f3c313062e06e400481b094fb15a453e4be58aa6197c2cd46e78dce2c9a5f1cf7f1f2a0cac054816897c305640ab818f003a00d45fa4a9582a6055c50880b512f1250e0ac8157152a261c00e894297970dbc1b48c1495bf0c7c3744a0989b6)) (q (ReplayFast.packedGroup 6 0x56448d889710a6007c4f986dd052b0cbc6b141cb81b2055404789e914060ab43668153136a0b340ab89630a7a0c4c0a4870f0146078c17e86a304f217bc33389d68243054c0aa808f023726d40ac891b0a5e150402e8063078627da08bca03022e0366336852f060a054c0aa810d1406023c06c89e8822f055404789e9055a1b3408a8153136a0b340ab8963021a14f418981490d4e20f4423884910960f04135827904e2276c4eb89d50c6a01ec28086bb0fc6186423e8cc50ccd04560aa808f13d2054c4da82cd02ae258c0ac891b021a052418b85230a3e0f4c1ec83cf143a27fc4fb85a90b4a280c4e581150d4e21241e0827504f227144eb858f18f90456086852f02a60554182866d01b319cc048c67500f5023e086885302b2054c06c8cb701d6248c4548115022e02441788295059633ec4eb84830236280c65c87411086211442481c716a2048406e8cdb01b6044c1e786e3011d048608680d901d6054c0ac8923196e045408b809105e20a5408d8cb914061d044238ce114c221140ef82cb14520b24521801b003a285c0c185710b221b0c4ff411b821a036465b80eb022a045c048815302aa0b3c03d82cb14520b24521815912460aac08d89ff024226842d6852f060a04d633a867b0c7e3fda090c3d9008607243b590050146202404a85db003600742b88183142d046e2978541062e0c142d185e10cea1cec33d411782b2054c08680d901d6248c0aa86d10d9a27fc53b85a50b4e298c02c804517d504560ac8153021a036407589230a5e055418281f9040226844ff85a719d205640a9810d01b203ac491820113fe05540fc89a10b52298c02285a714061a5433c87a518a102460a9810d01b203ac1558cb70292055418685370122146428e847908fa120c2408a7114da275c530863319fe01ec1e08ce50cda32c430186168123054c08680d901d632dc0aa809104d609e41388a4313ae28dc31a807b01d2280c65c869519621d04423883d1096045427d8a710c72253c35289fe822b05640a9810d01b203ac49181490fc60f6435d89ff0c32253a074c53d061a14dc3a186051932185a048c15902a6043406c80eb12460aac65b853d029205542a086ed0f120bf43db8a6f19c229840748091022a100465c84d7022e134c50e80dd14da169400d832f13fe0e542b8808a822b043406c80eb02a6045453041198b22178208ac51700ba054c08680d901d60564491852f02aa150418283b514ce0f141a6834f14e213ec03d86750cf617a434b85ab14c601141cd409182920364155878901d20f0442486ed16a205640a9810d01d6248c2978155060a046c0488517008601144d08a1d0b5e280c353866d0dad03a60ac8153021a03640758923055605541e983d9143a27fc2d489a100862c4a06cc10d02b2054c0a481550a820c5c0ab8a531322252c07480d9022a04644eb86cf0906072c6408d1700f60b6c09a81211709046e376840116a2046c04841cb82ae264408c89d709061b3c08a80e902b2252c0a98a53021a05240aa830d0a6e072c5c28a7504020f6409a8b8905b604c409682d705a6185c03d846f15ce20b4343801b003a007c5528b6b0896060a0e5c15314a6043429781550a820c5c18281cb05b601ec2f086750cf60b462b282b18bd23fc20e5c157132204644eb8483022a03640748159129605242a08317024304840b2c5710bc1048636787d10cba2e2441985a7078207e45674119822a036407481591296055c4c8810d0a7a0c4c0a48d0302322fc4335857101162e143e5858d154a00d400e8c2682330434681811501b203a40ac894b02ae26440a98a53029205546408d1700f61b2c08c8b85040204d41e0851d08fa21245be86a90c062e2208cc15302aa04346408d171a5a01ea08ac0d901d205644a581571322054c529810d0292055417d826b04f209c441689d7163e18d403d8501022a18143048a0316fa136423e80a70d520b444238043008a1f8c5678a1d07b216a45c2411582ae264413c89d704d620b429e8b6e81b3055c4c8853d0bde03641358279105a2dbc4eb40d9861a17bc0ab8991062603640528233163d03660ac894b022a2b3c0fc80e902ae2644086814901b2148428e84830df6275c2118d0305f9036618685370bde04645c4861702b2252c08a8acf008607e40ab8991021a14f40a981550a821df45b580d90a3e135c2698bd7143a2df400d801d065e2a941ca84330bda112a06cc1591296055c4c88115159e1df45b5804303f217bc074815314a6043429e81490df60d6c39e8423003a071c55280d90f2604b44eb86cf05f9046609089d70be22df42f98b1f02ae264413c811902b2252c08a8acf008607e42f780e9021a14f4189830d0a6e08e421c8161065e072c5b58ce10ed504862f781591296045456781f902422e1436680e902ae2644086853d062605243358d030f9616345528b6b04ea338417e41198bde05644a58115159e07e40908b850086055c4c8853d062605545b880590232275c33587cb0b1a2f84552411982b2252c1e98115159e010c0fc85ef0a7a0c4c18685370be617c458f8b7d047210e40b08325200504562f78159129614f4189830d0232280c08a81fd04022a945c287cb13ae17cc81e8b1e822b046450184d902b2252c0908b850b522dc41e98045022a05644a581191406) (ReplayFast.packedGroup 6 0x9e424186cf0292036408b8571023604963a48a54823714bc18285850cf60ac433a411782a605544d48159123e150418b81170bc2295208bc52f0626052418b830507b2149466d867b0cea006c2f481b7037203762b6810681b3054c086808f0a5e0c1425084f309e2293452883bd0cf502a62a083170bc1012e047810d0a7a0c4c0ac8153029205540ab804b01da1334078891f12d2295c06c80dd0f2619ac3e58a490ae202a452a8cc109021b44361881119c21f8c13584f515a220b206ec0d9011e043402580ed02a603c452b8541062e0374660858f0bc103762f7804b021a023c07880ed02a6295c35089ef05721334354884503be20f442581551902345c03d8a5909ea03640ac891f0a7a0c4c06e82f10d76186433485710b1e02a42ed8a5481bb17bc025810d011e03c4076815314ae1a844f782b9099a1aa4424884702aa320468b807b0d9603640a483c101ba0b5441640dd82a6055c4b48159123e14f41898ce11492164c334863716d10366047810d009603b40a980f114ae055c4b48159123e13340aa8a0f003a03642f78c811a2e1a8403d89ef14b20ae43548843038e1ebc5278609145e029465040d9821a023c02580f102ae054c076896902b2247c00e81fd14ae14f418981550cce19ac2b280a901b2025402180451342292c2d78ff113de18ac317862d0bd219e436c80cf198503660a98159123e0c4c29e866b015215c40ab8969003a07f429b87110146071c3d688110f5e176c5278a550b1a29242408b4481530f641eb8a550b1a2922025c08f021a14f4189815902aa045c054866b01b2012c4af8919023603741ec83d713d616344f040dd82b2055448c89c1003a07f406e8092823705640aa891902a626a4074c05d00c2018c4e689e50a5e150418b830503de005c1e240dd82b2055448c89c1003a07f40a989a909ee0c4c29e866b0ae2052429b81570e22028c38b87ad1022176c4f5858d006a27845f4848106ee149419284c70872279a025c3130a7a023c054866b0ae203a430c810d02b2054c0aa830d02ae03dc48b895b0236267c13a81fd003a012c4db858d006a26ac613848107ae04943b081a1033e058409780930e22071c06e822904722692097c17702a6055418b830500ba07940f789a2824b05540ac8153122e0f5c0ab895b090214bc2a080a30f0a024c1ba805d06820ecc1e289ae8097054c0ab8155021a023c07b895b02b2245c00e81fd04ea222c07c885302921b441ec86c3100e2044409884b01461d8c04a81a11faa3e0438e87070096341c03d867f1671012e53782750fc6037426484c71f4e058c02540d9821a023c08b83130a7a02a4335857101b21e4c092885302b2054c0a4815512be246444889a913d6278407a84f70da20f643618481003e20443c287e306ee132426387c4824b0c4c29e808f015219ac2b8810d10a605640a9814902aa055c07c80f7122e222c4ad89b713561b441ec86c30902007c40881df0f0a0ddc001879d02361de42648ae88237023c086815302aa13d4278807b0c6626ca08bc15302aa32f407b89b881d3023c29e83130152199a06cc08f0a7a0c4c0aa80d913da02a43e540d9811e043429e831302a6055407b89b918561f2a047c10d0a7a0c4c0ac8155011e27a448d80e903fa08044e289ff01b2275c3e5858f1a5219a206cc08f01d204340aa89e902b2246c10089ff022e07f44e281f3139e0be40a989b502ae258c182848301b2036c05980b50f62276a06cc08f01d234dc501815502b2246c0fc89c9021a27a410089ff0b5227d426a82f70e5e078c06c86a6823304ac0998b9301b5045e0aa8159123607f44e2815712c6150418b801f023227ca074c15302aa023c08d80e8822b14bc2a083c281d3055404789e9021a054c4da80f3112e214c074866d1a2e01ec33e8f7881d3055404789e9021a054c4da80f302ae258c0ac891b112e214c074801b003a2714374874f022a0aa415389c902ce2754359816d0de2317208ac15702aa023c4b1811702b2246c074801d138a007c4f9811513ae09e436789e9021a054c4da885301e6225c374801b059a14f418981490a820c5c17e81250e8e40240e5812f0d0e112c1c981b7037215bc083412f82aa023c4f48153136a0b340ab8963021a0c4c0a4830500f63264280813b13be02cc09741cb82ae05540478963138a27cc08a89d704f2120c3fc8153112e0434429830d0a6e185c2f78d170cba01ec090c5bb0af904560ab8155011e258c29e87931902181430189d514e627e2074c117022a055404789e902a626d41668159123614f418981490126028c07481cb13ae199c0908743190227545f982a705f9072e0aa8159011e246c08a8153136a055c4b18313060a11bc05980b5025f097c4ed40e982aa0564047891b022a024c386884b014627a40a989b5059a055c4b1810d0c3203a44eb846f016a02dc09789db13f61aec320807a81d3045c0aa808f13d2054c4da82cd0292048413882fd05520a9c4e489d50b5a03a431581ca84e3055404789e9021a054c36886cb17e627fc03d86870b46072e318854e8243055c0aa808f12c609ac13889db13aa18d40744117822a055404789e9021a054c4da80f3059a056448d8a03022e145c26a84d1143a27e406c8cf300f61a5409082ab01261c340e5884b0da50aae0ab815512c6))) (q (q (ReplayFast.packedGroup 6 0x2344d5870310961e3c35d86190c3626cc04a83ef094d02560a981551116214c29e852f08d20d344d785c71ef1024e0aa815902a6245c1e983d9135a16944db408d80ee0b3c04784f50cfe012c08680f102a6055c0aa80f712b609e42418159122e1b3c1898149060a007c1eb87030a4a212c39a86bb01b6186430e80b304be269a03bc04b0d9e023c086815902a605240aa895f090609e403b85ef1902023407684cd123e345c03d84f50126007c1eb812f012a1f8c17b81f9108e1aa44d085a713dd024e047815302aa043403b8c81011a03b468b807b09ea056448f84cd0096257c24186cf02922e1c047810d011a03b40a9815500ee320468b807b09ea03bc26685ef0096257c13c84830d9e150418b8a4b012602542d289ef02ca1f4204ac15302b2247c0a48a5519820f6408b409382a6292c52488a502b2247c24186cf10a614f42a0801b003a283c37486dd024a02541ca8829065e1f2452780a70849023603b8c81021a023c4af885302b2054c0aa8919112226a407a8093003e278404684c9098e127c4f186dd052a279a046c08f021a054c0aa89a910a6056448c895f012603d444886e9003e007403b8c811a2e01ec16d84f70bde012c13c84830d9e05240468095106220cc3f183c107a60f644f189eb0b5216944e540958ff209e4241885302421972046c15502b22464086808f12be024c00f89e1003a27040a989a900ee320468b807b05b613dc02584830d9e052410081f903e602344f589c7139a1c0c3f185910b4e1dec42389ef04ee02a2049c15302aa043403b8c811a2e01ec04789a909ee056448c85ef0096257c13c84830d9e0524049809513d6028c17b81f9138e16a42d389e31a7627ba051c1550292257c0ac891902a626a427b809513d60b6c07183d301b230bc4f1409584020f64071409382aa043404784cb099227bc4f180918b5e070203bc04b021a023c4af827909061b3c0ac814902aa01dc27b80ed123202444f5820107b2024c4e3809501c6132c26489ef0b5e278a04ac155011e043403b80ed0126271c0ac8919012227ac1ec84f70096257c24186cf0a7a05242a0801b003e278404a89ef0b5e278c26487490ef215c43db8395064a0e6204ac08f021a01dc076815512be056448c801d1382006c04989c7012227ac1ec820109ee012c13c84830d9e0c4c0a4831709961d2429280950ae20f040dc82b302da2742049c15902aa023c086807701da246407a895f061a14dc08c84cb0992131c24e89ef13ce185c049801d01462702049c10d011e046403b80ed02aa13244f184c713ce056448c809113d6012c0748092814705544f1889102b22464429801f025a278436e844b065e17b46aa409382b2055448c83d9040214f429b809301462044361857308720cbc4f0412d82b2055448c853d0a82006c00f8c8713c104660ac8155011e043403b80ed123202444f583d90402224427b80f50096257c13c84830d9e214c0a481330e921c0c29287e3138215c43bd8717012a0bf41578119015227342df8f788233046404940a982aa023c08680ed112203d4025895f04f2214c1898317003606dc0c186e902ee20b43ba80b50436094a04ac04b021a023c4af848302b2055403b80ed123202444f583d90d9e13dc0a485250e2e1d242b8827902662704100813105ae0b4c04989cd105a006c0c1409182aa023c086807701da13dc025895f09061b3c297815302920c1409d812d138202a429287790fc61c5c3db8847033e271c04a89e30b4a058c04889ee833f04ec0aa8313061a169c4f78277207a274204ac15902aa246429e854103f2011c04a839d0036007c19289e10b220e520b1c13b02aa16a42d289cb0d4e27ba054c08f021a01dc0768155025a27040ac891907ae27842c880a8825b043404780ed027605640aa891909ee012c4af827909061b3c297815302920c1409983d313c616944f7812d012319b43388090825b03b40aa8159123205244af84f7027604cc1e989e30b4a27bc2d489cb003a07f406c86a7025a210c0e380da8277055426584c913de16944f14133803a07f4071c1190a4a1c5c04940d982b2055448c81490a3e0f4c4f185a90b4a272c4f783c110921a9a03bc04b021a023c4af82790a7a05640a981550a6e247c4d480d9141e007409d807b01c604cc1e983d9149629542d485a513421a5415a804318a201dc1d48439149d04ee0a980d9141e056448f804b011e0434297830502760f4c1ec8a4b14aa19ec33a85a519a904ee4af815302b2247c00e81fd02aa26a4266827909061b3c2978149061a14dc1828cdb1092204c29284a30e8227bc30b8687023629540548ff10aca19ea08dc5750d8503660a98159123e04340aa8541062e036466081f9134216a452583d301c6046c2f040d9811e054c0aa89a9099a056448f804b021a257c13c84830d9e052406c807b09ea04bc52481250266038c1e983d9079e292c52a8a4d0b5216945c589a113de289415a86a705b22cea071c10d011e054c0aa807b026613d44d484cd0096257c24186cf0a7a14bc1898149061a14dc18281570fc6211c3a089ef0c2e326434c85ed163a038c059825f08da1b62099c30d0a6e19b430b8a58824b054c0ac891f029215c42c88124825f007c1eb811799b6149206cc08f02a605544d484cd02b2247c025810d12be) (ReplayFast.packedGroup 6 0x2eaa2c9c4470695163e07780b08b0b1b945df452788320da4028c32b00a2149216ac369032e0b5417b82648a4b111c1a444eb890e10d2029c05300ae13ac80c4523846e404c29e846a8a4314145b3451f86de0674571451d82aa056402945198e021d3a28bc18702d50e461b4831f072114061a28abc89f73d843f28771038a3d9456081be811708d404544819f620fd21e0c36b15c5022e1e0808a88df2b2c34f42f58f4e0d2216ec2dd046d022e17a8017011510e615e901881331a3415f861681170bd400984811c7e152c0458099081507767b080b9015d02662378551064a152c28b848709f610e458584e709ca02642f0859e8133077402c85b70132084a27dc5330a7210e2045c4810aa238fc23783250a96022c28c851d0996123c24884fb1c721404727451d88de145a28dcb19145a02dc4c041418a120502045c4811c7e11bc192854b0a92146c28b84cb0922191404587a48a2f154428b451b8902154471f851988de0fec28bc7a503020a3c5948bcf1cb2086c3ba879b06560da472744d589aa28d405a89848a03113472e44fb96462cb472c83691ca6194c72a44d5817602e44b344cb880e132c20544d385d2051a268c207014111be2378e370446392a265c4db087113160b484c3909a1d32240c2f5002e120225fc78d0bf1120672b82f51c9e154424084a7802638e2251c28f0f4912065df84811cb1127e7ca8f7f0f0e05a4245c32b0af217e2240c36917a511be11282291c59112e0b5842583161d52211c2c90ba90f663de87c71f2a0f5e3bb8c4c87a70a2c33542f585ea0f0672d84211c610ef60ad87f30ea20ef2165c2cb005d0ef60ca8a1905ee202a1adc36b06550bd67218e3f06b6154417a8e590f3a065c3a880d981b2391a17ac55105ea39621dac44503bd0d6e727855106b50e763a781688737065c138437789221992138c25102fe2be434f425384e2094c7314271882e09c21bac22516010d6e72c82d705a90d3e5b6832a85fb06fc0f0817c85f70cac028834885f3065450c817d05ef07143ca42f581c60bce0058dbc85e33e543b7875485df2d341fa42dfa002030216dc22515150b660ca8a5b0edd0b5e0f0802e85ab0da430082cf92660caa166c5fb0f1a1d32165c1e10c010ae60cb836915c50ad67f086f5055b305c7b142ab9f2a3e24624429d887608ec328864a852b0dac0ca8ae283ab075414e428d852e12941a94279897e012a13bc22504eb0a5c252853484e310847194253882e106471b41fd829e277a0f1c15f109d077e1918940839b057c3e141cb82b63e4a023c1f9008d071e0a7894c8373057c65341b582b61ba20d9c5e7155d06861908c9c833f079c0e64189864206220c1c5651a1d05b62b28d0a82cb06d418881b282c70e1461c414983a60b7a09dc50316b904d62ab896e826713643a0408b85c6022a097c491195504b61768c58824b0c845ef4121851a26fa08dc48b16c504662ad8b1081c30a3407041178ac60cea086c41715da111447740e9893610ec20540e386de0caa06dc56f0a9d03660b48225044638da054c3b303ca2b4a051c4cf0735025626285270985024e226834881232a4c3ab408f89be185a046c0db04aa1dec396408b8d1e01ee283867480ef1a2468b404b8a5e054c0aa8305021a023403d8ce902a60554086808d00f6023c03b80f701e2022c02584f11366024468b86870a9e16b40e040918a5e0c1431e867a811719b468b404b82a60554086808d00f6012c047807701e2055c07b895b0906056448b86cf0a5e0524182808b05de0b244d38095012226ec35388470fc60f3c4d78bad0ce9024602586cf021a023c03b80f101ee054c0ab815512b6120c04582ef011a01ec16489a7012a024c3b682f302b2245c2978305012226b402389a10b5a04d2023c047039102560a98155099613244dd89ad0a5e0c1433a867b0c7e16aa045c15302aa0434046807b0096023c03b80f102ae03dc4ad82790906056448b86cf0a7a14bc0a48541060a025405189a10552024c26584c9098e26ec4d689b10b4a26dc04585710ae626ac33a867b065e16ac2b5838a812721240a9814902aa149435380931375028e0aa815902a6245c0a480a30a4a0f4c1ec89ad0b5226da051c15302aa02a204ac04b021a023c03b80f102a6055c0aa80f712b609e40ac89170d9e052405189a1012a02a626584c9137616bc4d64095821a05540a9808f00ee03dc0a4804b0d9e03c40ac891702ae256c13c80a31342023403d84830a5e0c4c18b8305012a26ec049877903be169c2d689b704021d2408d84010ae2267c15386750cf62694343816d0a9e15b40d840a3855207e41e0409580960434047807701e2054c0ab815501ee256c13c848302b2245c3678149055a1a9c1e08847040207e43f189b713420f4c2d489ac811b012c086808f00ee03c40a9815702aa03dc4ad82790906056448b86cf029219fc27a82cf011a26ec26582ad0d4e211c42487e307820f4c1ec81f9135a26dc2d489a0811b01dc167808f09ea19fc025810d01e2054c0ab815501ee256c13c8159122e1b3c29e81490a82023426484c7135a26c42d285af136e268410082a901160f042b8857310a226ac35d832f0b82186c1c589af069a26ca046c10d011e01dc07880f701260b3c27a867f0096054c0ab815512b6120c07c86cf0292)) (q (ReplayFast.packedGroup 6 0x7143cd89b684eb0a5c5ee82750f8e1ddc59382491c7a09dc722443f863e00e437340ff8aa203fa159c419130909d614b84a50076204a07fc0ff082e09d407f84170832103425282970b423a7c2f18919139a087c34d821b0c621a0a07fc0ff0b4e3d1415980171e290ace30c85710492071c13ac59d1eb503fe2a38ea30b42110c21f815f094a0a5c5ee827510721f043de87c70d9a0acc39b8f7f0eee2c9c05d872d01fd169e0af85a681ff03fc26c832d06560f443e9454782be0c7c1fa8fc11322151a4f7c5e317ed26be4d789be93db1aac2dc49eb8d5627a60ec85b893cf074c35585b2842b111410a49bf9ed23d9455e89bf02f9279634d81c50b71077e5cb81de93c72e5c2a349e19e123c1c224824d123e179435583f5051e1efc349881d1541277e33b80f7018519fe223824d1362197407c80f50cfe2c5232ec4470cba052a4edcb970e591eb630a860d043e19447b08acb0c4d1dfe0ae87ac842b12041fa87bf0f8e3d943bb821516010a663bf829893af171c31449d586d2065c10e48ef84922bd210ac21f042a23ba240c44509023e72245c4870c950776113848b1069071e20c82270fea077441a84430eea1dbc38f879b0f0e02c4057832b0bf2135c1e881c693a311141fa49cf843e02c2396c31f0e5927362f1865f0c19272e2f18d268d1f3d947ca868e939305fc3ad8807900e1ba24e3c0371c29075e0eb829b0381083e10780a08c77143431d41e9837e07a45c049c5849613ea419c83303811a163188684938316847a849bf831e2d52372c31f0dc90bde3d2802f051e07847d24219843e063c10c42ad855a3e720bdc2f71f3a0a3c0e081c3038a07840b38fe502f50bde3b8876f1eca3e5417b817a900f112440349bb85da19ea403c7291f82201a4dcc5a11eb926de5c785b8936b112420b848114f526ce36281c293631124126815f1faa073433b8f89018603dc58a49238b42248a4d7c5d70b9d1bae375883491531aac4548c80935b1aac30a466f83a60c1418b866e9357092c7d649a99ede3eb24d3c0d3018126864d086d88e4b1c947b049a58b423bda4d1c03b1cad26860af86e88dcf057c373499f8b423b524c8c5a11d45261620b8e9e8d43087c350861288ab1f3422a4277882e09da13cc3050a6e0c341528278930308cc4b7c1d302e925a60e98c3c92cf168475f407f80fe196231ac63502d1258e7f087510d1d257e0c5816a8987130c3594807900e29a24a7c03b025625047ea494d8476033a3eac7d51ec5252e2528297020300ec09581011fa91f8e3f1864485df27f422482ee902b194440a49418cee030a491cf9b061e2e723edc4170fb5247e22484811629077620c81dc9237178c48cc65f0c250ad60ae82b4922f197c32241dd844e0772477cae102fd238e68984ff1c2522a634882e30cf5229627f81d10a391c36125870c91231854306828716c1214e1248f7a90a3089c776484f8ede1e1c4a4484d838a2b6a1ddc15b032e0eea41fc249107d20c601788310f49122e3b887750ede3d943cd8787091605fa373c2490dcd1b561b186d49097089c0f14073844e01ca424c0d3015d211e1b78baa8b3f0dbc2cf43bb9ede07d21dcc3bb07720c7224fc41702b60c7c112849e908b022c701468f832e1a3a17bc2f702cd174e35a85d29087156478843338b420cca24fc49f0db520f601c8e02907707140f0852c8fb30c7c3e241018e7204020eec7d9065a1e74390877703b920ce0df8831851e2b0a3edc449049a1f6c34f482d9f82208a409c12b1ffa0fda408c44903bd20261248fac900f03d40a547f9832e092433987530eb23e547c4816703162c9a3f1c64b05ce2e823e8c24d17391f2e1b680d3033200aa3e4c5511e451f0e20d83f68f6f0ecc71f47b1850219aa3d7cf0f0aa63c423d6c2490dd21c323cac55b0aba3b8a317c15f0c5d1e4e3db87788f0b1a6c2fd47838cfe2c9a334c2250cd11df606180f7164d1db620b81de8e8f1d1c2ab85611ea5053e2ab8ece815705340a780aa8ed70da4292476386423dc429247618aa23ae23a4c5511d9d1d1e77985531de11d0e74f85531d391d06210849e8e7f19cc0cb87531f2a1aca39ec73d1e7615547af473d8aa6157c79c47358aa2156476b472f8072056c1148a008e5b00e4001458582be0c842c247179f4e086c387c7190edd1c363ad8775184118be01d862e8df7106c5df458f8b1e30da376c41717451b9601c86e88dc70b6c7d186728dbb3e8c7b046d98eea086a36bc44d049a2dfa369c22715151b2e5bc86b282f30c840bc46c383ca1b8a35dc75b1ec50ad615a87f28d67088c0b446a984920654352cb7902d11a8e12484fb844613ea350c6510afd1a763a5874d1eca3e243008699982e086a09bc321026d1a560cb874f0eb61a3e0b382f70c011a366ab85531ab51a1e3ba874f189919ce0cb86728cff27c43b8467d8642329a33cc49b0a6919ce124817e8c73111c31c85248ce30ecc55e46698ea21ddc62443d78ea20f5a32ec7bf06a6400407980c28c83093456a463999ee052a31acc33015d18ce11380ae8c631ddc41d462f800631c4316c7c707ed18ae0ce839d836a0e72302c5511e7d17fe1b58b948be70dac2edc41700a116fe1b585b788320142246c48d01bd16b61b58abc8b5706742d185190a75169e25285a10f05168e1b6859f833a) (ReplayFast.packedGroup 6 0x12a4f7c52f02a6055429b810b02120a8c25d49eb864635ea4f0c3211ad107fe6128313061a0c5c1828c5d198e328c6418c3b0256044c0ff49df972e2bfa3edcb970fb50c6e5cb831a876b2e5c1da476d972e1db2491cb971245201e5cb88068dcb2e5c3724811972e20424a7cb97129d27365cb8f76826f2e5c09b467d972e19f23e2cb970f8908665cb82188fd32e5c3f449c9972e3de2199cb97066501365cb804c8b772e5c2dd4841972e210236fcb970dbd1b6e5cb86da936f2e5c7c049b5972e3f523f9cb970fe526ce5cb8f9a864f2e5c19347ed972e1fb2393cb970e4d000e5cb800293532e5c50241ff972e07fa4c2cc4119123dd46654101972e04024a5c3251243150429b8b768d872e5c361491f833a066467147eb972e1faa1aec52f0a820d741e2470b82b2054c38546e9972e1ba23eccb970fb124665e58c2306d635c2385ca270e1624e403689208e1705640a9870a8df3126c147804a8cb71be432d41738aae05ca471c49301bd214e2aa859a908f0db42bf8b8306911e862ab8a9e85870b0c30b4145828600340a244ad8ebe1e8425648458aba05c241fc5490b6120e61f283aa9027158c0b842dd885618c2063c27f018d09ee13d82dc8fb70c8c37447d78d563204349850709b612f23b4c41b0a761b047d380b10bf607dc15b81c90ed204ca3e9cabf03323f6c423451b8ace153a26ac4d50a351f0626d85070639119e0ca846702d11ef663083f68f5f3b0c77b84a51ddd1e0e0038cad019d1df63be8f011e06106c740477d8efa2bf4742477d8842106478b426f854e09ba3b5c4e7203109be13783c6824f049c08746838dfa06545f1802a8c73179c203855f0b0918c62f3840889cb3d843b88f6901250e4624a866482b7056c1c842c58b6a16c416284e50c2d0c6e1b6831a8c0b136c2438503063916162c2833c8b4f09ec140860e8b0b0cfc5cd8408893f0cf419d8487176505760ae803713510b4e3ad8fac851b092413ac1d3106507f616981fc82f305740bc421986421ba20eec55913d5057e2a989ee81ff126c08840f381fe0c7c079876b0a4e1e9c0ee815f194e003c71841dd81fe111c07983690c721dac3d186771f121df412485271d0503ce10c80ff01e6003c72c803b03ba161210cc0ff0d0603cc78741cd82ea08640b840ff839a03fa129c5e50ab2036a0eec4191d39073600b81dd063e073401d89b104ea3c4a0e6c1dd01e6094c7878f13089209343ed828d1e223c540e6828f136507360e6891e84a7077418f84430c09077618f81dd0c6200ec2b580f304a609d478a85e90a9e210c083849f1db109d618f803b0efd094e0af803b0dbe3d944048f0e83bb15ac07982750b4e004472181dd0fae38fc39f8e3083bb09241f782531cb6077471845a78022396213ac56b0b4e09d414b8f150f06047c7ad47838492105c0ee8ea284eb09d40088e5e84eb09d421fc56b023d09d61f7801118da390c129843f04ea2ee470145a781e63c3c7ab8249094a0a5c59387751f8230dc74e40ff8f0603fc0af831f0b4e3d0a3c1c0ff063e3c142218f4281ff35a407f81491dd103fe18f80ff02be00ec7ea8f890db63e546268e9089ff1aac34840ff81fe03cc18f87830a923cfc6b48e4f1e0a1ef477484ff000a386c6f7803903322dca3c1c7830f5e1f4c3e047e582be214a3e9cee90ac23fda3e0c7af1ad23d147748f05052e158421f84ff1c351ebe3d787bd8ff23c123d7c0f31e7d1e0e7a08e4f01e6105c79f8f05049200146f78763957e24cc071472d8ab2405233fc561139519760cb8b7a81e71cb418f80f30cfe19740048df90b7e3a82396c31f01e619743b187830aa61ebc1b585bf001e38c43188bc102be1cb472f47af8aa615a43d78ff71bf51ebe318800f1b791e0e3b180f30cba003c3c1800f02be37dc72d836b0e591e0e20b85f30b0a00ec6de476380121972396c03b0ec51a0e18f80f48cd30fa4244838c8cbb0c7c07980f50cba00ec72180051bc616fc741465d863e03cc07a8585039b106474140f5888e09240e6865d01f203d43c141cd8492111c0af8fd5039a277c3734547849220c2079c0f3002e151a318c15f1295151e079815f063e151c2d3c449049a253c07fc00f1c9d03ce07980ff0b4e159c2a9831f202a18c4224824d051a110c78a46319e26154c2b390150c620a5c7ae4631863e18c437345a781fe03cc18f8547089209341468443049a11242a985ef1e1617944f086ab081a1eb2221c24d02be201c3ad877508863d8a2a3c0ff1e8503ce2d38547082e03fc0af831f0cd211244da891f07ea1efc3e3900101e63b642ab872d11c519a63348ef51b1a0522334cf13044a0c7c0e38631807618160088e5c8b4f151c20b80ff063e3d0c224891f07ea1efc8008f0501e729a407989b08a8f03fc2a38571063e3d644d880391de6388c6c4874709fd151e0af831f1eb209342a38f11032a27222a3c15f089209344a78e5b000a37da221cc171629071e0af883e81ff03fc22180170a8e15c439d85570e8e3b641248619038e39e20b9c1ab02e5151e00b85e90aca15c439d855302c2057c18f85470cd21f1c40d829d00221dd437486e5007621122a3c15f063e1ebc008800b1cb637dc01d8adf0dce1d3c14781871431110e2b886050e7603fa14ec417044a17e41fa829d1ec109de7b087e50eea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25145938d44928b05640ab844d162a25144c58d05003a05fa4c9c00f00ee32fc65289931ec607840e18ac51951264e007897580ee32fc652824b195125ce1908678900f0c8c403496f9f2a14ea4a6c0390dd124fe0ca902b02fd24ee20c8bd48ce319f43d38670926f3d8c3b9834880ab05640aa805480ef01dc6994921999a32340898c42923f248448f8d1c924f2a0c493801f12e524be3d1830f0d3d0e2e686838b181101860ac8153127624bc0308a12924306540cc8cf8906f05640a9893689870c8c26146bb8dd21aea3dccf690e4d18f61a48d0c898728740a5435d84463e9a066c53d0626150418b8393036e250a03bc0151ad20c4c1ae8077002a03340038013123206ec1908153060a055c261843b019e08ec12e8b4f081a1ba4001875b0f3a0cac6848d57157e3042261c35d002a03340038919037618fa1e2c6e9106d0336003835d02a6055c00680cd019e10ec0dd83c4819b004c03b835d0a7a0c4c18280cd04ba17ac2ce84ca878b18fc4d48a3d07660dac633435d800e0d721dfc22309850d7603b835d002a14f418981530a820c140ab8393077e0f141fd83ff019e004c3f7825c878b012c1868077077e10b41ae8363060a0f141528aa708760d243d18f89192218f46c443c582a6055408543bf80ee06ec5a78015001a0efc1898153060a055c009825d019e10ec1e2463f86420bd21dfc07706ba0d8c1908c53077e10b463b863d0cf21dd231ec22700ee054c0ab8835043608ec14789f1019d0efe19080770626054c1828157169e06ec00187a7069210ec51280ce86bb0c8403b8153061a0c140ab835d077e033c006863f00960a3c15282d90bda10242168c6d19a233bc6c4803b0c7918fe50486f2877f004c03b801506260c1412e85eb001a001c18b830503de14bc2a083bf0ab61fbc2a7863f0f72264c51a481f876626a233cc1bb0dd118de2b4898e86bb01dc1ae842d0abe0cf21e2c9f313510d762ad831700ee054c0aa810b05b20c4c0098007035e00542978541001a0efc50d853d060a055c19e833b07fe0fec067825d0cea07bc0df85a90fde19ac3dc8a3513e60d7451b838b86da34721aec317060a07bc2978541077e27cc51b81e512750b66189830d0ac61bdc216898080ef289c03b80131a320f146cb83210a7a0c4c0ac815302aa0c3429b8317060a055c21b8233192a089c16c835d19ae2aa458280390dd2044c0d0877513a61e9c41a84210476355406786f70876207a1aec3c500ee365c64a8227144e0c840a9815502120a3c0dd89a085b30f1403b8d97192a089c1868313046614dc29e8437002634640038cf5183e0c4c0aa831702ae05dc0ca81af12e901de1e28a2706820c8429e831302a605541868537062e0c1431b8013000e01dc21b823305b20a3c08481bb06ba0e2c6428bfd19060894234c19507390f0620b83c087170c5c18981af0836089c50b8a91199230140ca8cc686bb14f42a085630aae11a41c589190836089c59042d980ee001c00680130c6e0f1451383410a7a0c4c0ac8153061a14dc21b823305b2106c113835d142e24fc10d8a331992316c3b8806300c2253216cc313061a0c5c1828c8517fa11a4641822505b21d52234cbfd060a0c3418b8313190a14f42a085630aae0e2c48c8c8b036e325c20b8199155901de003800d002618dc23483c5144e0d04190815302aa01dc084828f037629e41ae863d12de320a31eca0f0ea90d76113867880ef18f41ae863d062e0c140f781bf0a5e14dc25e804b0aca14f42a083930bc210dc19e891912421ee403b883e8c7b3fdc13c46379b120f164f7815702a618dc067843b08d228a42af8a2706820c8429e852f0a82004c006800713fe28141e283930c7a0cf43dc840d17fe0fd418c87c7147a0db466c81b918e928f61d98bf88c6f11a4514855f144e0d0429e852f0a820c5c1828259001a001c4ff8a0503de0f141c9863f0bc21ee45ff863714691ee62a083170bc20c4c0db830503de1c2c62f8bf918ea1ee40cc8ab30b822ad251acbf906da31d231bc31304b20c5c0db853d068215041c98637067a103451a8343146e0db449d81e51a3928de1898317036e308c60481e5150a2a6c57b4469944e0d040098468946b0ecc18c4a298a7a14bc0a98157146a28a46094a35944e0d0429e852f0626150418b830513fe0e2c009800d000e24640db85e1078a07bc3858c5f17f231d40cc8ab31506171455549ff8aca154c4ff44698a7a14bc1898153060a055c234825d019d28be583821a94530c4c1828a24944f00546b44a2580260972169c6e905a5288e1be8ffa8cf3054c0aa841b0212042c1478678943b000c3e34a1782a605544e98a3301da03ac29a4a0f8dd21dd2502c55f13ff405413cc52f04f10bd600182f49327306c4ff8d68930f054c0ab8a05130e25ae4b580bb132528165028b3f016e28f2502c0b9016a297a501cd331922089c6c44a01888e11346cd49f59836034c64849138a5e15041df815313e6244c5a380b514c924664fa89191a9527fe6c1853d0a5e15041a0836d077e0e4c38549f9849209446a249f78ca6162a4fac9191aae0db460849f3876635a24a6c15302ae3da47b2834b1ec610ec4a6491180460084488497f957a000c3d3493795b224dc0318a22927705640ab897f12760074542496d82a625b451f49f187f6) (ReplayFast.packedGroup 6 0x1024216823313c2000c3d387ef071a0cec1b182a70062102c5e8843b027218f41a489f30d86333239bc52f061a14dc1828bc106991be64f9852f0a820f0c1c6815712da244c05d80b7131119e660f8535181914760ac815717ce00d2118c31f072e1f1202cc5410a6e01641d582311aa1016602c8d5081f70e344da873901f50e4e22389a880b30e4c02c8cd101fb054c0aa8c3080b30c7c1c98059007226dc39b80cd00720e346488c6d022603ee09580fb0df203f227ec55913d901660ac815500b2311207ec12b01fa26da1c9c15302aa0e4c27e828f021113f66a881bb071a34cc18f86e71a261ba43ba8b1504363634501856d023d130e0a98155021110ce22384c2872714bc1868537060a0d3615284c1009508c6118805480b3076402c423192961472100c0a710e107f62b1854e835f0d8c37b40438a7a0c4c335807702b205541868317060a096c0d78aa9040207f45a08cbb186a32fc4ba865313ba251c02181d31599080603b8313060a096c1ab811506aa148a0fec11506aa08044fc807706260c1412d853d0cd6054c0ab81fd1a7a35046a28653046229120fec20113f206bc03b8313060a096c29e866b0a5e054c0fe8a41148a0d3430d867b148d0d360aa815302b2228c5548c4f006e1dfa0fec1570a7a0c4c3358077060a096c10089f9046204ac0d78393069a194c0e981fc869b05640aa8aa919b20d34625439382b205545548c4f19be0d3601b8745165e07844f587e48463263405b8b56840306bc03b8313060a096c29e866b022a05640a98157194a34746908d05040234941268653124a26345228b4b016e0d345ab42019a0a01dc189830504b60d5c7fb852308be158c10041af80ee0c4c182825b022a03340ac8153061a0c5c0ab8231035e32946908ce31a0a089426a834d0cf233240958a31123a01940f78a20835f0c4c18b81b1061a08c403b830504b614f43358357022a05640a981af168232a465d8ca3032e08945058929151a018c4ba8a8f069a148a0d7c313062e06c4186823100ee0c1412d811502b2054c27e834d0cf206bc4fc8837145a2c5c031893c835f0c1427e8357035e19e418b80cd0c32117c0f781bf0386156c147839303b210ca33cc0cd062e0c140f7874489fb0c4c18b81b1061a08c403b830504b614f4335835702a6055c26a852313f213f40f08f630eb620dc59789eb0cf120de4fc853d062619ac0a98841108a089469e8837199521160a98d01198e33e4329812b148921060a98da119fa337441bc19702562832411c8231b4233f439f8c9a90470b6c1138c8289fb01dc189830504b613f2219cc250dce10ca27ec3570a7a0c4c3358523019a14bc2a083c309f9148e2f4864a86af0d5c08a44fd93f2079441b413980ee317c62b8c7518c631dc3718c5c822b13f409c8567022a0d8227ec1390ace15440d744338a7a14dc2198313061a08c40a98ccb1a8234ac6738d39191204ac20b8229146504e600b8138822b033408a41af80ee14f42978ff7035d0e4e191831f1aaa117c6af435990e6210209cc07702b2055c1ac8035072604e46068c011812308c603873f17f904e603b8313060a096c1c98359019a0c3418b891f0a4604e427e8ca51682328c4ba8695104632cc1918678904715ac297854108be0f0c1b0413986b2247c03b8313060a096c27e8a95027234f4682836f13f234ac346c5e90ad619ba09cc07706260c1412d891f027234741268d2506de17a42b58d090cdf156c2a744fd82b2055c27e413982b2054c1248139141a24ac0318a968a47247c066807706260564182815718be315c12d8c63049213f64a1892b003e25da236c1d310890e4e066866e86b30c4c18b8358819b0014066438d80ee32ba100c077194a342468c80f313de33220fec0771a4232ec4fc8832819b004406641af8c2211b209cc077062605640a9830502ae092412d8977141a24ac05b801f15320d344a140eb849220ca066cc1b02b2003c03b831302aa0c3418b83051ad203ac2f482a7027232941c681b716820db40cc892d138603346518aa903a630d40218a80819b306c6b48317060a0c4c03b830d02720e345a0836d02b203ac2f482a702a6003c0db8ca5033224b42a085e1156608040ab897914222fb402e86951fce096c1a48abd019a13f42e281fd08ce0abc296413981d617a46b48c1b001e0c4c18b839306d6208c3f78d09178a06bc675819506d6003c2f487ef1a1201dc189830d062e0c1449887710272148c6aa8447123104e62b285e90fde0dac1b68611178a1a3409c82db19d5208e60d8d6907260c840078313062e06dc1c58823126206ec36f493182b2054c7b2899502fa0eb4691491982b2055c498801f12f5208e48c8313062e06dc48f86b98ac63f121c9c0eb0bd20a9c6b48c1b001e01dc1898305071a0e4c12d8986872717a415380770a7a14bc189815302aa0c1421d846b1436096c1898317036e05640aa80cd152a247c55483930492066469e4393999230fc01c863e871b0b4407542a78a7a15041c987ef071904e61b6836b1a7a1fbc69540eb983635a400780770a7a14bc23889730eb61dd4411899301d627e4682824d1a4903ae4c9866d02a6003c189830500ee098c02e8155128a0a3c0e181e11ec63414692844d0c523d8452089d90d720a9c0758138928b0c4c182807704c6)) (q (ReplayFast.packedGroup 6 0x7fe19e818307ca07fa389c3690536254a387c3e505491c2e2b2864a8e0f1cac41244c18a061302217c369085d1c166df8db71b7603cc6dc46138bce184a37cc24d09c902a612580a885eb0c841b482f48dcf16844f146e18bd6117c2654237857608da228c7030f9a1142369c50b05491b0e1be85670aaa117c2f583611446054c20546b98aae3fca245c49109151a062b289168cf3089c4278b00835f3d84387884882e3158c0ba8171043e063c4248bab081a06ba320c18911ee2c52085c11102160af45dd463d84962afa280c36d0a021ffa31cc5190051185656d883b0e890b862de857c821f042c170810e8c130dbc0ce81690c0f31fc2bf429f849627da14dc43b16620caa065c0cb0221079e0e081bf053e0a6c0f346059dd608947a445af957e162c3ad85f50f9d079e0f380fc8b2317e43c383268b13161475e84611e85161622f84631d650fae0c4844d0f460c3c3e842e5840e0faa0a1c2ed0285032606482e4813f081c04f454383ca1adc46088e105d6190a2a0c505078514f601c8e048a6f065425dc24b0d95053628384ba8267053426c804f026511ee1088591176909ce23d827285c30b840a341438a2a050a05ac537016a25ec05d8976816b02d405b8a988a6f28544b280b9141914be2898bae8a43109c08a451d86421ee457644db84a21134060427b885a09ea261c641162912f66f08de7044a376225acebb1d4e0894755449f9ce6066473e4471832e3712139c5f504e61962217c7b915790ee61b58682871b1ee41a4438b82d62b94195435990023b9477c84211cf50d5e74f82231e490d4e4fe812b1fd1054e28284db084e08bc08a8153140d0d36124831d9ec61a0406143178b421b82189c3db07020cea186c4070a42102a182c5e7085a00c6018840685b31dcc1a5403180621612152c031093d09ee018863884f300c43e0425f8062181211bc03104f508be01883b883ff00c42174149806205220edc03118a906ee0188704805b00c40164159806212d20abc0310eb90556018871282a700c42a141398062408a08ac031063903f6018823681f700c426d8549063a1f04282864f014e0d8414085890c0d01de1068bb480b3204c5e88557022e0cf42d4859900f215942488609050e199a025c1db0422204a018c04b00b20e340dd83210dd21dd4018828f01f634ca018c4c30061012e025803102a6055403b40fb84361b9c58a8a031a263634052c55f139501de24d810a8097012c6b48059001610ec2978541002e01dc7e680cc80ef01dc189830504b601641868317036e029435c822e819b159c5c840a78ad61912052c05906260c5c0db827917a20e2a025c03101fa012a02ac45f165d012e6b4804b071a01dc189830502ae002c0dd805513ea34cc43f845f1b1a097c126835880ab0e3402c804b006206ec261828f0dd21dd46998b1504363634501845f0365012e03b853d0a5e012c235801100aa14bc29b84bb18da05640ab891502a625c4297854100c60f0c4cb405580ee14bc29e804b08d6002c4fa838c809714bc29b84bb00960a3c1c680770626054c0aa830502ae266453889fb016a2d4c12d805501a6029405380090cf1015664a8353191100c6297830d0a6e0c14018834c808725844ec403180b200c41d480548063334402c82a503fe010c4f08031071a045436f8f69019a04e46278c7b193e044c07d413981260d8c16c838d008601dc02c82a5027210b4018853d0a5e11c41898153061a0c140ab823904be280c26a411583fe010c4f080cd02290a960ff8139081a010c6b48031071a280402189e1136a3ef41fa8d7a827300c429e80770a5e010c23882a5054e0c4c18280cd04be309437c8138854f17b420142a5808600c429e80770a5e11c429b9016822b010c666892101f631a2021c059061a0c1425e804b054a010c1be8114808712f40058313062e010c2368017036d04e6018838d18c631ec62d8c73064626c2021c305061a012c152835700b20c34182804b054a03340b78017008604e213cc279054d12f62978537098212f42f683570cde016213cc27907190e2e48f8c23180e065c60442a7871a054c0ab8ac884f309e405d80b91fdd09e61c6815302ae25ec05a8a14842f159c4c741ff819a30920d8c55b178101863dc8592806301642ad807706260c1439b825b071a14f4297803113d609e40668ff70ad611ac37c8c5f18b631a463980f518c500c639b852f0a6e00c426080cd0c2215ac030807700b206ec4f086e90eea0c4c182825b071a10b450486f918be314c63186d318ed018639b85eb00b200c4297853709821fbc308856b00c2150418b85e1060a03340f781bb06260c340d889e7130106c602c833d06c614dc19f839713c21ba43ba89b70e0e000c3d3838d0a5e0c4c186822f037e070c52e81c50b5e0a3c21d89850c2a18f41248823042d018618b83050a5e14dc26080cd03de00ba018c0590bd61cdc0ac8155061a0c1402582a5019a18443f7856b00622aa4204805900aa01dc197851d003100c6182830d00960a94308856b13c201642f58541062e1fbc2f08737019a07bc29783c3051e01dc29e831300620a9c197842d05b2147433581b103fe04e44f9870b146e0e2c0ca8060854f17ac2044031860a0c3402582a5019a30a402587370bd60c1418682a500b20334308856b0626) (ReplayFast.packedGroup 6 0x45422d892708ba3c6c03a80e1091a0a143098058808b0c84748831f06423cac13d80c1008a0c7c1908f2b0ab604947a0813f058604541d2833e859b08d446c42c3863e0c84795855b073e03c419b87dd1bde0d8c1c08ee901a63cfc0ce8229122a16243298606827f0c847a080c1008a0c7c795855b024a103421483fb07fa04541e4839f01e237bc06980d70b12161409f83810bba045c77486370b6a16c41148f05038a1a6c1668a18827f0c847a08d671ad6049418f8f3f0ca6199448388ed09920e643c8875f09ea13dc4878515115503c61cf83830e610306022831f06423cac191843b08b6140c493845d1d6603042168e9101a637bc076cf1b00b30c847488f411d660c7c795824d044e02b479f800900b2098411a88c681830c7c1908f2b1e36093474880d31bde2bac79f80ad0c623d02056c46f106901161908e91063e0c847958125064610ec0228651015a0e941cf811508b6249c22e8eb3017e093478d40bf81821c1c31340ad863e0c84795855b067e21e402286510642359c6b5831f1e5610a424483cb063e0c8c190843b081a10a41fd83fd1102132427983990f661e443dd878f0ebe0edc254805d01ce02fc05688690e36048c2428363023102fe07380ed01e221ac09f8874808b0c846b38d6b063e3cac44284871e820b0c206842907f622041b888790956011443d80bf0e461c643198f1a808b0c7c1908f2b024a05542858119022a386c1f0804510a912ae43c83fb110210a420680ad0e36400405f848990f6055439840bf89920c7c1918321087613cc1e583990f661e443dd878f0ebe0edc25486550b1204ac05f4371910a121c16183fb110210341908f41063e3cac2ad8d671ad60c8c21d839f065e0a94369887709de116c286892708ba21ec23f88890ca63acc1e6861d06e2030425587230ef21c6426680ac85870c847a0831f1e5621f42f885f5110e21c424484e907520b0c70d84ed16b221a40898eca89131f7411a4487863e0c8413d8f2a824b122424386f3063e0c8c09284571e5d131e26384ac924f3d3c22c8f428a3b077c4ab851c922f10b401644098bda10a42578408909f17b408a815908ba102a21ac4e308690e562948503072a0d82314c25113fa2be43144847833215f2416c3231e5d1e4e2a58ba48d9b10641c540e98a96253c07481008d7724bc4a9465b83c22c221a2c915068a25422fbc19d108d11d63ef882d0d3d028e3ce87a706d22af41a48ac7065613e41e580a3099e11d43c944e184a21a92038c1e510123eac038441d86d624d2136c5f9059209b432d4367883a0d9c195446b8d9a1b3c2fb445186d6213a0c2c74f0eb60be2081c18506c200442b3800b020606da18ec4f9068611dc228427f84fe3fb2178c3e701390536244846a81870bc448b406b8642053418e80c316fe19dc03589b4829b0c840a687a7069601b403486ba829b3f840d080671ec504260968109022213840a642ad84960ab2317c28f0c8112f6191862e83f302d426a819d032e12f2020c04103f22ea23fbc53b0fee2a22492c4a51e512476125891c836b065c0da86b29243088c57745cf8ffa173a103c1bf040e014a0dac1b50e9d247e114853b0e9e1c7c7e0841b0f8602c407787da923b28ec4ac47bd8f7a02c248dc9b50e3a2122488c19903e900764938911127200744be4919966e092c0c786250ca201e203dc65f0d02192c173807a922f089448a448f891e09e248ac19d02d103ee2a580fa8faf0c844bf426b8fae00b2046c26b011901f625c807c8f730c843dc4845807621121a9c03b06a5110e191844281eb0c8407a47e98fd220ba340c5e30d010c4e2aa83129153154c48d409989be026228ac515137521462f288a89083192c28686468fd3158c38a860b0b711f1622387e88a47148c08b425f9046097a3d6cf6906923d9480080c1004605fa103c20717791b2620c83b48c1b183478f86c91dbd1a9e12483be809f013c353429985320f1a306c60d0d27088c1128e968c1b214473b453186463d3a24fc159154d115622a870288e309343d643e588e2210424f402d8f8a0f942f285590d561834143802c85d714c429c83aa839f08342f0402d8582073c07e82a10d26070c175802c8087010c4ae80bb0172256a1f2c5590bca153c27e85e50ab21aac30685b30b020f92099c6cd02650f961f28b0c8f730ecc2d087b90695244e2b5845f06c11ce639c88f7896e0452427c31f12fd0a6e3ce829a908b07941a946858d0a2c522fec4e90c2e17f44c747378bd6102a2cac73713ca2bc4360452388da11ec5e3450f8bfe2b9429d4491889a034c1b68b9f01250abe32f85650d02148c35e825a80b306ac1c48058849f159c1be85550b2a1244511424183320db42238525043a1e7c12782410dfa3e543c080290ffe05a42be81f9023a0abc65a431b86420c6a03bc6ab0abe0cec27e80770b6101f61518745022201f4174850e908306540ce8e86906f399c41b8e6e907720ec7368eb108323b0241dc83b1cd61084757483b8836105c7324837888a39aa301c017002a0982238cdcd08e2370a1bbc60306ed208e295853908d520061c88665084e0cf23e7c36912751f162f2855913591f06191832689ff179427f4061864601823b9c42d0c611d7619089e28e73102c20484590852045239bc41b04522bea395c22318c9))) (q (q (ReplayFast.packedGroup 6 0x81620188fe828337d40698e9c82073af475c86531d7502ee06283db053e09fc00a81b3002e0f0c29785290a2219941308103111221cc435887f0c4202ec75e410384fe06cc09f8331053e3af475c8ea91ba6066432988e91176007c1078864818b0a7c13f8015002e033410281b312260d841fc800b0a92153421388010816037c0a080c5054e04fc1988ebd1d723aa46e981990ca60794462810311750cc6198837f9bf2034c75043318662229c13083a6866304ac05b8dd71d8a3b3c472802304e10a9e14f887b10d6116c0368855089e21ba062c29f1c6236f472c8e5d1c72031472d420584fe033400b801506c60f8c198832f06f60dfc1538204820f09841d5810704a2228c46d80b710e5041e77e8ec5049a041a1d5c2611d563afc754824b0a850e9e05c80b71145081613f81b30912101c2028a5d0bd6141c1308801075208141b983a71eb6194c7ab4205853e39747aa8df91e263894043820484ff0c7c1908f2b07460c7c1908f2b002e0c7c78c827f07b60a7c77f854717b60eaa13fc27f063e0c8c797804509120eac1908f2b07f63ab400b8eff0a8e3c621fdc31f0642005479543a3802a3ab213fc31f06423cac00b8eff053e39341918f2f0a560f8c48980151e6a3ab412881e504fe032426988c084ff0c7c1908f2b008a0f8c1b080151d5a0c8c797854d080e002c6f683e7053e39341fd83a31c32021c13f885889270c7c19080171e5512362718520845b08b4417448591fe2214201c0b711550a7e14f83a586460c840088f3c853f12140068011053e0cd41908f1b085a3d047488227081a3acc2018227091a0c841d282491a4e3c121d2c22706420e92201c3211d66100c78d448d864217ac201cf43049a0e960d780051bdd0a7e006832100223acc78d8045090a0a7c0d986f7080e3d0477485eb044a3d0c1268235118e003c130429f801a0c840088eb31e36011424283e3053e0e141538f45074a045420283210a8a126c25b8ecb080e0a5c2f584031e850a9e0ac82a6853f00441908485008a0a7c0d98f40853f00441908f3f06c63c6c0228321000a003c2038def1e0a17ac14f8f42891313742718404890f034c4364485863e11c6190846f80223caa232c5cb0b8a243222dc86b00c621ea227c3e709a110ae191832109f2113a201c6b70d09081648881992055040e102810284ff02dc05d885510ba124c13f43fb90c223cc03188a687f30d842a4833c87e71c74058413182260c8c445889d112e226c09883f887c310b42f384028797220c44485c310dd0ede12481ae874f1adc1b989050c3e23821aac11306a90e66431885f0ae621921b9c90f11fe188446f4371921e23142e1890a86ab225444e861b11310a1e35b84c2850b066400b8f0c840308a44478201119d066e2af85e71122137c3b9413f9d7637dc0698e9e827710a41d3412587e6211a08dc11b121623a42bb88ba8237046c45885731171046e2bc857511cd041e09588a281cb0de419e40d5850e266a060c3211d963a4470d81230226222a05fc9a704461c9204ec56714fd01d60cb84ba808b01d4022831f087620b4230845f1d5a3cd406a80e51e66027405f8f310aa2030205fc43b008a01d418f882d08c23ab422f8f3501aa0394799813f013b0c7c41680ed1e62194c04e80be81db159c0f540e5808a0c7c03a882d08be116423080ed005a04ec42840d580ea0c7c022882d08be3cd42308ead0876035407285590bce10ac35884711e31039603a831f008a20b40728f310aa2159c0f580c18a3601d418f8f371e660114416845f1e6a118475684591e320934083811b13360c0432680c0820f0c7c03a8045105a1184756845f1e6a3c6412683fd1e6e10ec31d86b70fa2243c47d88250bea20aa072c13f01aa01d418f8045105a117c79a84611d5a10ec2f684af0d5e1a4434b86b5051e130c78c40d581ca01d418f8045105a117c22c8125022a0354799819b1e620a142f681070587005c77f410780ea0c7c022882d08be3cd42308ead08760e6c771835f020d0a1603a831f008a20b422f80e503363cc409fc075063e3cdc7998045105a117c79a81250c761adc09f419b8aa2159c2ee899c827f15c43298665121d03560928045063e01d44168459022a0f24072845f1e6a11847568321087604fc09d8e8f01a603544288f370c761adc48488eb06e61ea43d587bb0f22066c47884c90731066e1e4831f06420f6c1f3801711f2219c77f84f3076e0194314413f805a03b618f8075008a20b42308ead08be3cd478c824d1e6e005c130863b01831adc470409d849a3c6203ac045024a03041cf83a5022a116423283a906463a6c75b800b002237cc246809d00b201d2072c3550089031e329823511ad031632980d311090306022855b06aa0cea00ecdb11c06384c0f2801c80eb034c42a40598646387c6f980871cad011619183211e7a049418f83211e56156c022805907920e7c07880c7067e0c846f780d11ace35ac18f8f2b081a0fec21688e3195a03947a08e91093202cc06282670512162478d8bd10c66089c774871d0e3e234c46388af1142235c465874d1032091c0cd84f70caa132436086230bf50166022831f06423cac092832308760164214842d022a116c493845d01da238a02cc321063e3cac2ad833f008a0c7c1908f2b0ab60494191843b074a) (ReplayFast.packedGroup 6 0x3060008abb00b20074021800b01be0de41ef8117002e046c08240438182000455d800b0085029e25a810311ad026e2b585eb0c8a123c39b4059864600041908f3d063e20b402c8abb0016148c0214059874a0c7c416832306423cf40328001018a37cc2ad852315763bbc7a5819d115a029c2da820303b2016404d885a814f0c8c0628df300020c8479e831f105a2aec7a585231dde06741d28213002e216c0538f0c818b0c8c190800b1e79029e02c806500020c8c02b81c503a214b477740a18aea243a04ccde51bfa065c6ee408f8abe10b40d98155066d019604780c506423ba404c80a1000201140d98e911e8208a405380650b8a08d446683dd0e6101960478321014201140628ee9013206cc7a08e910452019406440a7811e03141908ee9014202640d98f411d2208a403280a7019308d446a40a7811e03141908ee9014202640d98f411d2208a42e285c3014e08d446640a7811e03141908ee9014202640d98f411d2208a45a182cc8133023c19183211e79023e04c808f0142002c03280c9185a078400b83231e963c346f98199117217142e181c3116a22f4171868917410266050855b00ca00042d8408f8142156c03280010b62078404780a701321a240e1409980020284022800b0ab6019400e8099002a07840648017185a012439b826101be06cc1e5810702820cc2053c00101420114005855b00ca007404c833f085200540648017185a0124047873704c2037c0d9861705fe2ec432181070209023e00080a1008a002c00e855b00ca02641bc833f0852045400a80df019230b402481b303c2005c0ac83ff02a609e4284808f08ca0dc405383cb05fe0c2412e88f3074e040a04cc001014201140d9855b03c2019419b82c50b622a9c04c81c2820f01940f083cb06e20cc4107813e820b3c3c74e8ef11bea3ae40ca84868193005c050800100162aec0a48164818b0284060c0010a4502ee2aa833a80cb02ec05080010e620284032837d0cb62ed2032c00101421c5403283211e0a079472780050642079472780a11d2200046f7800d1d66238c069852310da065477440658002028438a801706423a4400780090026393c0c08def04263acc47180d310f6019442a40bb8142000423d873081430c7c2498eff03ca11c4726409f8a560e52036c1d30fd101260d98379003a0e44335856b0bd60a0419f864f04f21cda021c01702c90076213837b067100061918321053e007479e8e57002e3c340f283230642007479e800104fe011451184e300da033414f83c30a52144402185310d0210da021c04504fe0c8c190801d1e7a0004066806d053e0f0c288852f0a82288c27180151d6e005c78683ad1cae27f41a987571d9a2a4c1a388271ea100061918321003a3cf4005827f07520c8c00e8df31e960c8479e827f053e0bc402c8043000208442d48017045a0592021c323064200740218f3c8003007404f832306423cf400b818f003a0c8c1b18df3053e016401487010eb600041cb8e1f0092071417e8f0c813f0a7c178801d00b2218c1918f4b06423cf413f801710be0e642bb885b02ca0a2c2b186f7036e04bc105817480870a1442d401d8086007413f8045013e010c00e827f09120284213806d091a1ce425b854d06c2144c1d4810a81431bcc04fc48907c60cbc1bd88f7080901b61cf827e80870114190827f003a010c3b98f410912101439b840b1e363a442068335065e3d0c2a682270752018c10d876f1f2a1e1c2fc89490ca23cfc2cd818f0a7605247744063851e075c093404386423c6c02280430642027c20385eb1e8609340318eb28087011402185eb013e101a021c3211e86007425c829f0d8e35ac6b3827f03663d040218129020a04b40508e91106a089c3b89001013e1bdc0368ee9046a02f4068820081430074190827f03663d0425b829f02ae058c24a8f3f0ca603241b94043864209fc00e81b31e8212dc14f86c71c9e010c050815702c612541c384971e7e0a9c3298204814309fc04f84070a960cf204fc01d096e027c13f4043864209fc00e81b31e8212dc14f86c71ad6359c7598e91044e010c036809f873e1232036c3230dee08d446688d11192233c1e6841f0639010e13f832106c6055c1c283871e7e37bc4fb804280c70c84125804380263c1200ec04506420074765827f03663d0474880431e3610142068063154e3d12031c22704fe0c8414b821b0eea1c7c7d383a91c35010e13f8045008600740508509053e1b1c26e827f07520c847488ecb053e393c70d81230182044c449806300da215c04f888c81431374246901680870074190827f0742386c1f383db0a5614cc765829f1c9e3a4409181131126215c031806501822d94446401d808a0a7c06283db003a150468d401d84fe03141ed829f002a02ec2aa837d0016159c00b81b3091215042978ffb02c604e40dd88e30c0604c4333830106220c2414581ef014217f43b585990b52014c00e81071c6238ec71c8113008504c6005827f06fa3fec47180170ace0a7c04083a90b4a048c0838e311c7639741aa8e02820f041c7698ea10262389205dc0c507b60a7c00a80bb078614a400580de8177031414f8015017638e45d7829f1cba396413f85290a2614141f086651cb6194c24240bb801602ea198cebd02060dca05dc0c506a202ea107c65306fd)) (q (ReplayFast.packedGroup 6 0x19e0648ec900ce3b3c76280c70a9215ac7698e71010a3b4476380e50cf228ac6eb40fb89763b1a042cecd01923b240338ec5010a06ca063cecd00ce03247648ec51d9e002c6eb827b1da2031c2b18ec701ca2fd476940e5849618f43ac8f89106a39c2063c0671d9e3b1476180c71d8d02161af845f1da61184752843b1d9e0394768808504e23b0c0cc85631bae153c1fe8a1e81cb117c22c84570abe10b40cd80e50229032600b80c900ce3b3476280fb0ad63b4c2a481059d8e092c068410380020b4a07dcecf1d8e31e476880151d4a09240058dd706de2afc2d786dc81a3074c0e640ad815a39c2064cec71d86019c76780171d8a031e738873f018b005475240c181c624cc56b40bd8cee02d2042c43b08be0e6c76940679d8e019c04240bb9da2029e11380a680cf019c7618015051a3a9205cc0010492212c73840b7844639c205ac9a71ce1019e0058dd700ce089400a8ea50d520212053c421035d021600b8ec481071b2c73840679d9a3b442f385710e6a146a013c249157e3b3c0698ecb1ec60dac0138775106a3b442ce8ed301262dd426d4027800207841b580d31fce1c0439486e90b5a009c05e8067075a021409480831c75028675280d31d8a1d6c3ac87291f12029c05087d31d8e3b3c41a8ed10bce02d476584db1da6159432f86810c960b9c0d4825a816b179c2ab851a814f1ca47f3843b134e203c1288ecb08be3b4a050c2491d8d026e4248ea4811f154c28d408d8aca07ac2a885e90d56197c0c1826b02be166c2ef823705760a0c32386bd01f901fe25782dc80e710ec0d9406d844618d2032ce5907663cfa031c24b04923af202cc001101501262398110806b092401a40458d9e0894110807e806b0b640bf403380020f5200fc36d17f62b5a00ec9c900030c7c0008f19003a071418f832100023cac00b8eff003e20ca00ec31f0642000479582c3063e000400e8ee3063e000478c8065003e3d8c3ac8f8912d22c9a00ec065003e3d8c3a98f950039007e18f832100023cac00a8ead04923c6200ec31f0642000479580171dfe28640058dec800300042ad833b003a0c842ad803500b200cc748842d0852000400f80450b72185c163860b057e075c44787a51d96044c70d4045803a0c84000801f00da3ba402c80330852109c2ad842d058a0fa408a80351e8207140ec816b0e9a01247c48ecb096e3c6c0318754803f0004291801d064201640228b2f1d9601242ad8611006a00cc2168f41003e3d0c0008ee902d607142da85b90b060ddc0638f3e80930074190855b006a0164019842d1e823a4420680010e9e1d3438f878d1f4e17ec70d869b13d100d600e832100b200cc2168f411d22089c78d403380021c5200fc045003e01640d985eb003a0c8439b84070852109c08a849f04f212dc2848f451d9600cc025856d1e0a01243248f1b024200d40678eb28093007419080590bd606cc20384270e6e007c13c8033009615b47828e911e82019411d8f630eb23e24024404b8c8a1ec4327403580ca2b72019c01d0642016439b801f0bd6101c2138429022a12dc765849f1e8a141413c80011d22019439985650c8a193c24c823b0066163401a82591e0a2a7478d4035864237bc75980d3110621ec2e088888067000405d401f80b217ac203801f081a0074190800100b23a440d98f4100ca1ccc2aa83810aca37bc08b8ee9045200cc0c7853b0e961d347b2878d02fa17e47828651006900ce2ee8598803f10341e48059036600741908f3f003e0f741c18def0066012c0978bd11dd218340ce88ae80970074190800100b23a440d98f410c3235ac6b38065006a3c140cc8ad7116622ec45b88b50eb61d4c32b84f908561c7c7ca87cd0a761c0c77484d7139e2f42019c36306423cfc29c852b1d223d0402c8065031e0f4c01980351e0a2b5c3ad87590e023e245d58eb3008608ec024c8351e35010e32480cf001a0bb45e48b2f0ce900d602c85eb064215b478d864b044e08ec12c81af1d65007e00e83211e7e103429c800100b23a440d98f410bd6019408b8ee90452010c00f818f0a761d2c3a68f651f121804782856d1e3601cc325401f803a0c8400081171dd2019408d83ed003e0344057871b0e3a3d943a68601122a3c140048dee803f0c8401a8def033a216c458801f10d9010e1908f3f081a3d0430c865107a619ac090812f050217e443888d1119222bc463881b1e3611e4011819701721ddc10d82c90119007602c806500020074021800b00961b0c22f80150366037c024852b06f200444898117002e0ce4060866b025e0a041808311028e07bc05a84b5117d012602c804b0bd6117c000801d0092346c07d840680930164025845f0d86000419f833b0092026a025c045011e0004025837906c2152419d404b8002148c00080590086002c00a801d01be2aec0d98665011e005c0258235020a098405380b50a2a028447e888301722372050c0a10b8223d42ba88b48143028445e404b80b206cc03285e106060c2c18882090096098c11c88c310de230405c80a6811f023c0088bda811f01140008059011e0074117801515761994060811502721e4c28980170002016400e8abb0cca010c005801501be01941308331016a2f445d88b1b04660c040f788c310de02dc44f40b5816a08d408283e503f2135477982271dc1) (ReplayFast.packedGroup 6 0x9c33f806c812708ec325864f01c2050c4b540439bae3b24035802700263a94763806d0b3a3b440a080a71ce1009e6eb8ec700ce3b2c76280271ce2010c752824901263b3c04dc7cb1fb62afa021c06b00da375c0138ecd1ce23b14763808303663b440498ecf008608ec41a8fa3157d010e5a7842703661cdc0218bd1105e082c1e981b70c920c041448507028a033a021c737169e32b409787830a12010a049c12700d5009e7388ec501263a947648ec700da019c76680a1004d024e76480011d9a01ac5a7840d00ce3b2c1b585eb00da0d3c195879b13c6026c76785c9018101ae04980d51da6019c76580b51d4a1134763824d012601ac0028e3a816b001c049cec71da601b40338ecb1bae024c05a8ec500263a94126844d1ce212444d38ecf200206943b88aa317a102d603680930ac6375c7638ed300ce3b2c12580b71d4a11343d6877111de1d6c39480b4816f00047638ed3049601b4049856301063b340d98ed11ce2089c41a83c50ee23d9459b800d031e38ec5e88bb1006e08cc5db8e0c81273b4c76480b71bae019c765836b1d8e004c752824d012502de7638ed31d8a092c6eb80671d963b241b580bd1d4a024e22680b7012502f67638ed31d8a092c7648dd700ce3b2c05e8ed11ce21bac2ff40bd9d9a3b1c7698ec51bae019c7658ec906d6020c2f38407081a02f40c782cf166d02f67698ec51d8e092c763806d1472087c7b087711eca3eb40068e3a8137155c2c3406d80da0354766808300ce3b2c76180bd1d8e01b42f58407081a026c7678e710446035c76481b31da21b8c06ec0071d49035e15c80d580123b1204dcecd017a17ac06a8e711d8e3b3404180bd0b3a3b442b285710bd6101c76183250996122c11d80dc80db019c7658dd701363b3c1b68ec3033a3b1c76680bd0bd618640418ccf19a6101c2068e7104461acc03683450a3e1d2c3a7874d01a6035c7648f690dfe1c7c3c681b3157a00a40588ed109f20f3c3b284d90bf5026e05e8dd71d8e3b342f58ec30106019c7658407081a39c411180d506b60a543ce8ec50e42004c04d40d58fde3b2205ec08500123b0c7638ed3017a3b240988ed100ce3b2c6eb80d501cb0894126844d14f61be4262877100460b7a05ec085001202f206ec225084220d43a4876f04ee1e1c3c240bd9d8e02140338ecb1da63b0c6eb836b017a3b4411286f901ab3a940098084817b019c7658ecd1ce2088c0568ecf033a0d14304861f077d02b62f38a7c810b3b4c76180e51d89020e0418139010a3b3c0338ecb1d9a02b42318ea501ba10ec05e40859d9a02b404185eb0d72021205ec951016f02f43d140ad81ba10ec76980b71da2035476780ad1d8d035604281111d9202dc76980dd0106019c76581a500262f44752821f01aa04d41b184e51d8d04460418009016e3b4421d80671d9604446eb40b79d9a02dc13d8ec8816f021404180b7034611b205bc325010a158476685e700ce3b2c76980dd010610ec6eb880f0f3e1e8c7bf8f89061e3b1c3138651016e3b3c40b80e2816f15a40d285970cd204d2042c0830876019c7658ec3010a3b3c05b8ed1028e089476340b7816e020c0a980a51d91054e0338ecb1d9a02dc2f580851d9e3b0c041843b06d2254c3cf8f7f0656103409c812d8ab2031a05bcec3010a3b3c06e843b1da602dc768869f104a1ddc4ac8ec6816f02dc76480851d9e3b0c041843b00ce3b2c76685e7085a157c09c80c78bee20541a240b79da6021476780dd0876019c76580b70d763b4205bc00108763b0c0428ecf1da6019c765836901ba3b1c4918ed5016e3b4c06e80671d96031c766845d005a282442840c789ca3a92042cec3010615a406e8ecd1d8e031c7688225024604b4042854e825b15c43a441238002078a06ec0830012048c041843b00ce3b2c7668dd7025a3b440a08ecf12a20db43cf87a31fce1e0418781531da617ac06e41538002194c18a85bb0af505067638ecd00263a941268ed30bd61ae2096c123010619fc09641239d8e020c21d80671d963b0c0a08ed1044a048c7678147868a04e2091c1231d92051c7698555010610ec0338ecb1782003c76a87b91c75051e04181071d8d05060918ec9026309ec76641239d86048c767812d00ce3b2c1b48ec7010610ec7668ccf0c32118c7528953048a08fc3cf86fd1f2a1e0409881398012375a098c19d0bee0d1401587ff0afa120c0fd8044825b3b1c04181071da5048e76380830ae2041c76987491d9a17ac7f94107849a02e60098ea4810710ec0338ecb1d9a3b140838ecf02463b1c0418ed1015a3b4c2318ea51ce202e441a87711ed23d941a585c91ec5020e0968ec91d8a041c76781231d8e020c7618563060a3b32041c197010504b67638123020e3b3c0338ecb1d8a10ec1b4895313aa08743cf87a31d86063c7bf8f89026204b47684131954628e2096cb951ce1048e0918ec4824f3b342f587ee82473b340918ec6820f0524083411186d6044417d41238496092476984631d4904867b48f650692302c0bf411780021642083cec51d86045c2b28106823713ec738411782363b4c76685710bd6045a08dcec508763b1c12580011d9a248c0f58ed4822f1d242a74111884239c207dce71032a03ea083ced301cb39c44e28ec68193034c26d40c78aa6179c2a74067802e019a042c5ed133d)))) (q (q (q (ReplayFast.packedGroup 6 0x6ee01d81af810a1a5203bc3a900ed034607081af01a106e61548298836f07941a341b581ba088c15580e0835f3e2462340bd8aaa178c05e418b8316049a05ec65f017906ae203843b12a106a61268152834f3da406a41a584f6117c2f58d1b080e109c5b385070095068e04286d8833f10345a7419b844a105c29a418d84463d820c1cf7f01b9027e22f85eb1a360c3404f840682ff02143ad409f96ce002c04f4175844a257c036417381aa1a3c06e4001800210ba074c00101d105b600081b482cb00041ce415d800225520adc0010c550566000891a82af0004373415580020c5a0a9c0010789053e000894c829b00044ef4101800204020a3c0010efd051600087e4828700040e3414180020ad209cc00102b904d60008922826300041dd412f8002253a096c0011095049e00089cc823700043974111800206e2086c0010665041e00086de820b000436d40fb800226d2071c0010fe5038600089b281bb000419340db80021fb206bc00113c5035600087268007000400140d180020632067c0010de902ee3fe89ae810330b4040824f157102e621681b30ee6066c26040b7800211a205ac0010779021600086e880db00040e54067838a3d9456081bc80a30fbc2f2802d04d610341478480808b06540494027804e0114042805100da15242b4856f0ada3b3c7658ed3088a267c0cf81d30a7e2e046eb86ab06da254476880670f3e063c7bf88130dda3b22036c051008a033c03680b51d92158c5e040b5816a3b2c028804500da033c2f486b91d9e009c1b480b71da2176c05c40b780a208ac036c0cf00da3b2405a8ecb004e3b4c2228ec702de3b4405b80d080db009c769806d1d9e02d405d406d808a009c004801714fe375c765801300da3b42068c7f51ce101460288045019e06c476180450012375c0688ed11da602d47658ec701ca02e2068c085133e011402880a51da6157c761802707de179406d8ecb1d8e00b4135840d051e274473889210f8d033e4cf8084818b103401640bb9d9611143e78e70810b000401380b51d96011404280091bae02ec0d28ecf06da278c7f38525017102ee0008027008a014404280091bae02d476585631026004c0e28ea5001e111c71d8903072e1fac0e88e0c80a30144764406d8be63a92028c0b51d9601140048dd706d6009c036801300a23a92042c001010a3b4405a8ecb008a26cc7de80b9004e1bec7384085808a02ec05280848107087c0418bbe817b15b432588410026208c0a682a4817702ec76880271da602d4765875d1f82203473840bb804e3b4c042855f016a3b2c222851c816f041c02240859d863b240428045004e02dc0c780bb1da2105c05a8ecb02b63b3c0d38dd70a1e39c205dc0bb1d9615642f180b7031e02f4767836900021fcc19380330ea21e0420686a102d102f605d8ecb016e063c02281a71bae0dac00087f300661d442068169043e22a205dc5590bc6036c02240b7808a009c0098ea5016e3b4405a8ecb088e1db205bc04500263a9405a8ecb017602dc76740bb8f8a009a05bc001008a15b40098ea5004e111c2ac865f0b360d8c1c640b5802e0112053c445101d02160138ed3010a3b4420b8045102202e2042c0851bae00240224085810a3b540138045014e112405c40a780021b9c7f38045101e005c7654085804e0114129802d1d9610341da404582923b1c7628ec3008a3b3c0cb8e71044601ae34e86b2808b021476180451d8a009c575800b081a3b2c763806b1da208940538ea5088e09243f840a7800e0212035cec71d8a0214022855500d615941c487331d86178c32f81ff10a62104738818f04761b2a042cec51d86375c0ca8ec71ce2088c0428ecf122a1d2c3a68f651f121a640be40859d8e3b0c73882231bae3b140ca80851da214ec050c4670e9a07847c48a2e810b1674035c045010a158c76281051da5019e5d38aec808f106c114853b0fee1a943a6861f097d011676280271d92011402380671ce23b1c0058ecb00d63b4460780dc80d7002c7658027083201ac767852701b901ae2b085e3004e1e840b981ab0aca197c0d482c102da166c106836301fa01444808ea50876095c32540679d86019c763824901b9019e08d8ec6808f01147648ec5004e3b4c763824b008e002c765844500ce3b4420b8475029e0852033ced3004e3b147648045008e002c7658ec70ac2019c10a40479d86011c7648ed31d8a3b1c12580271d961114738822308321fc2023c00b008b05240138ec71bae3b247628ec3032a0114768822507821aa40628eca808b3b247618ec51bae0654763806b0c321674767816506de01142628763157e19742c5893f04421d6c139879b10520ca48028046808b375c764859d1d9e0dbc2f18195004e18641f78ccf0492090c11e8ea5002a3b2c1c78045081a04b41f88ab1005a0252022c36f032a0a5407180c117aa09943cb843d03e21e2c022857e812700044de4083881a22a2036c067004d01ae6eb8ec51da603ec7618ec7049609d2033c4191ce1010e1b5810c804f009c06a8ec700da39c40338ed100863a9412488350ee23d940bf818f08d9019e03685611d8e010c752824901a201b2021c007004f3b3403585eb00da009c2b681fd1d9a020c035802700263a942b68dd70bd63b1c0338ecb1d920dac021838f1ce2034c04980bb00d6) (ReplayFast.packedGroup 6 0x2dc0088e1b1bde06143cd80c5106200bc1b1824b03c23d0c233808d0d2502de01c80b7031606ac6fb40b78072154c05b81ab1bdd06be002801882f305e401380191d1a3aac0d78f190aaa1cec79388070eb62cd40ca816c835f3aac0d78f1b0b7e05b20d7c09d1e4a247c0ca800b1bd506ae3ed8184832708144074179801a00620b6c0051bd5050e01b8e1882531a347aa411d81d21d3a07fc2d11e8503c6111841901d21d3c3ba86b302d6064c0c880f081d31e6c7e0832d06560fd407483f681e33d8410d8243037103b609480fe80931d3c02440e989e2132423b83d109590126426816a80330064024802681970a8c3628744809305dc151874515b60c1c0eb820303de0ba4024407d89722cbc15180cb00f901d648e8e9e80cf1cec7a1401980ea019c07480ed01e2065400d834107de05dc72c836d0286393410e803912c61a543d387fb0e02006413d8951157a15fc2be80290166396c27c86570ca6082408e41438bda258c16a87a7081a06aa098c36b000618fc3ce812b88762cc41ad40f180ce38c4076819500ce01d42f680f11c9a391c365824b0fde3972078c0ed01d2019c1b586831c8e0414078821081db019c09580ed00ce04ac03a85ed1c6238e47238223028608440788e4d0fde271472e40f1938a082c72e40318bda156c07884090062109c427412b80ce08b2074c06700ea393c074801501db38c471c8e590e7e391a074c0ed1c9d019e0748067026200ec0958107010a3d943a7816d032a1acc7488e9d002a19cc734416d9bea05b46e440e980ce05e401d82d101d105e6033803b038e37aa074c0e9038e37e20b7c5ed042d057e22f8d1b0dc2101c29c854116bd046e7f08777055903a60838f651355019e08d807502de04c40b7803b01f63e242b8800702be167439d876104920b6c0748357051e019a0afc03b02f2057a0d0c22302a505be003820f00163aca0afce6904023af208dc11b000e05e47554067820e019c093411b823604ae0dd8f22823701d4061c0ed1e35028e09586d680eb028c72b8075014604c44d18f2101f6041c7c48f65055a3d3c2f4818b1e9a154c08d40bb8aca2f92051c075018602ec72c8e4701ea38e40af80390422258c6378c6b005e07640518e4d02320ea4003805785ca015a0afc16d1c6102ee723815f1cba039c0bb80bb042207540ec8206817717a42b2866f1c9a039c0d087db0f8e206c3ba829d1cb609ac35580ba82bf391c4e28e30818701d40618131807605e40e381311bea001c75c40c380ea154406185e90237159409b88030076041c1d981e503e226a44df823b0876175c2e9864e818700ec33e87a7076605e40e38b491d7a001c6fc40bb851e20840af40998766079405d40758186268c03a8e51013206bc7304099934602740058e631c9207ec6df4075818601d408d816f001602640bf416f83763d1a08dc1770aa207344d18f1d0222062c3ce8f4903ba00b41cb83a9081a0cb479640c3823601d4073816f0f4a00bc14781e11c9e3964723800b1b7a030c56b8e5b0eb23e240e5416f82ee15440b7851b1c9d046e03a811b03f200ec3ed87750f4a06ec1478f230eaa3e747a9843f1ea907e601d87db0eb60b2c79f411b823605dc2a881cd8a3605be2a881d90f4a00bc587868b03de177c2d9411b8aa200ec3ed81fc818b24d419580c51e8102de2b3901480eb01d472b80750236084405b868d02de38a40fc8e16813305dc0ca809882df1a3479081cd1e9d02de70e8f1d010a04143ba871902de3d2430282db016e3ad40038df082df00b4206835d1d2501d608d821100ea380c70d868d0fb61dd43ad8e251c2a08541ba816f1c4501d608d8211042608ac3468e5d1c8e110c71c80751cb6089405b822d800e36f203ac68d1cba027472c80751c6108ae727821382360844109814d0eea085409881c7001637d20b7c16f0ad604c479189ab1ea908562ad800b013a1cec0e38deb1bee0dd46fc42138ab605340fe81bb1e7d07f63ba80e70e763d0c78d83751f3a3d0414781d18bca09aa08dc11b04223cac78c8e8f0446050c1d141cb8bca09ac396828f0ad63e7472e411b8426084408d81cb1c0e385c11180b7001636ca0e5c2111e423a6c0b681fd0396159c53f8f4c8237084c08d821101f63ef40e882b307ed0746535802c8237084407d8fbd020a1c6404287750236381470a8419039f088c3de411b893a128424d80fb1f7a04147bf8719010a20643ba8215065a0cac1cb83d1023607440e7809d043b391c718816d1cb1046e08d87df08d6323c746847701e60dd422a41d19d3e0d5c7d341cf83a21cb427f8c810d5613f42b5883f05c619ec29581ce842b103420c8417005a3a7a109c211020a1c6478d8e910446386c7d3840d083210840168f48842300ec41e420f8076051a106c22508cd01ae111806a83b7092409c40fd973203f40ed8b0884171cec2ce808a8413114c3da8710840b3f9c0c2406b832e01aa100c2230496054a0ffc2e11579062e0428775044a062c3aa41fd81f61c741118fa7081a10840168f5e83a329fc2a68549005a1aac20681d1072e13f441f81c50b022c94093417b832a05ea0bfc03b02fd07ee11280b6828309240a041f98076078a0f8c03b0205078e042870c83a300ec3ec41cd849604e20e5c4210235071e0ca817f82fe07d20dec251025d)) (q (ReplayFast.packedGroup 6 0x6400b81010ad617ac08f815e8203040408780ff1e25043e12685a102aa048c081c2231d0504062a38f1481ff09240aa40c9810a1dd40d48b1504460a5c75140198192005c00c801501a5006603e8027042203d4042875b01fa006477e80f90ad63fdc0c5884281f303d4042875b01f203f677088091db103e60238f131dfa019c74140f19d4e011c75440c9802e03d40648d1b002a015424d80d301e2009a064c015002e03d403e80c881eb390c00c8e3e8193009c00b80d3019210ec553849b01e3128c08040d39d4e006475440c9825e0324789824d1df903260238ef5037a3a9a04fc2271db9014e73982251d11012e2b586c3013e15ac22f827b0d8617ac00a8d1b080e12dc213805300960de448986750fc60c0433540c583060caa061c2510205027e0d2809e80f7159403d40bb84521d02050c569056102062b38080812f15644f3404782c2011a047c41b0b2901d606e809700d901ae361856704f6020422c837d0aaa1c3c55d4067849a0682029c11509621014273810e80a302140ab40478032014402380531d3a019c124800d1d71019e36581950175014600c800d00a2019c734405180ce0064028800d00a601f401381970d661d2c7b2874f00ea1802028c051032e014c359874b1eca1d3c300861503c2009c0a7806a80eb053c0f0802f1c1501ae0178e1e80cf1fe4029402581a60092029c067011e01d402986950e02168c746405382da0062028c05100a60064050806b0c2a009c07a800d1cd1028600c800500a2011c6fa8e9d032a088c05086b280a70064023805100a6030c03580111d21030e0028f3f1bea065474e86cb049604a2029c051008e014c798806b1d1d014e02980c3032e0da434a89631fce1fec0ff80e281870144023866d1b0a360474e822308321a1c078871f1f82163c042405380320044029801900a23a441118419000a147c6f7405380a2011c00c8f3f002a02ec75c81950d4e3a72028c019000a023c023805300ba34c469a80511e45014e01f8052817700146fa405182da0904028408f803200347554075808e3c8a029c0471e4638540298dea80cf014400c40538c2a009c01c81aa809f103420d802d1e65011e02985550e76013c56d8745008e06bc0e281e100ce2adc0614067956e3722029c1af008e013c00c80670e8a078403e80531d3637cc111846680a72b6c0e2874503c2039c336805300ea2adc6f6407585662adc3438c1d183203a2033c07d0bca023c2a9874503da0a8c18381d70d5600b464080fd019604f42d3825f0cc61c2a029ce8f1d3e324c64782b3044a014a023c04f003201f40338555000a1cec03a8f211d1a37ac7928f27032a011a03ac5550e76032a033c04f15b607143a281e100ce2adc6f5406780ea013c00c8adb038a01f4073866d1e423a3478c8d311a6a10640338f25023a1b02033cf1905463a3403e802d00ce179403e8f2108321d140f08177001a3aac2db82ef06c63c9c05d81ad055d01d60278adb038a1d140f0801900ea004455b8de880eb002c78d406789d612cc3564053823a05aa028c0111e35013e00c8051000a013c0b780530aaa1cec00c80670192065403a86cb0492092c06240759d42245c03a40c98032001407c4067800a3a347938deb030a1ca400680c91d55014e2aa80671d223c6c29b8dee809f00640288005009e155439d8f211e9e05ec6f940518032014c02885ed1e3200146f681951d1e1b2c11d824904963ab479a85650b3a118c5a7848b099501460298051003217b407f80051bd637244e28df90257159460140ff830a064c3cd812a81f337ac6e480c3938a37e2046c02d09fa10341184053809e3cbc0138019009e014402e8d7d1af2014c6f9819506d606140c98fe70e021e6c04286e50b5a00ac014835b06520f3c27c847d099e01045d481f3156d014e7908b99011a00e40298e1e811b0214001818b0eb61dd43ce8f4d055a00b40468f4e816f02140c2408d8daa0232028c01900a206bc2378027003200446f78185016e1b9470d40b785ee03fa028c04f01863c82027c04f02f2009c00c80b700a203d42aa80050e7603141258833038a1f9c5bd81951bed014607a85e50fde0144062c00d1d7902de2aa8019001a004403384431d65025e1478f950a2d013e05b8179004e006404b804f1bda06ac01c8e19005e03140f0820d1e6503161a08051005a077479a86bf0119013e33680c50072071c07c84a303aa1dc43ba876f1eca1e6c7ca878705f2306460e8df7044a066c49a836716061f84250849d06ca0adc02740f99b62388c1128195078103161f787db0e9e1d6c3ba81bb030a086c3aa821f018a37da04bc179004e02dc07a8019012e0034756409782f2009c05b8019037200e40e6809703aa0a3c07c81cb038607b40e081c50aa21e9407e8e231c4a06b43308225082e15942cd83630715025e3368b9903de014e04b81d900a507be3b787871f2a1dd438f8e23044a1da470241d584361d541ab41cd803205e40e3c3ef0bca071c147826a83970ab422286ee838f0fbc01680c5081a087c10d87e10eea07143cd8b8f09f906e63ed874f0eb61dd434381bb031606e474f41bb851e07040e181c503c21f520dcc3ef0436087c062c5530bca1aac135860f0542198c07e40b782f2009c00c81af016e3cac6f6809d1e66089435483a2816f) (ReplayFast.packedGroup 6 0x78c77a80a3081a2d3c0a38ea68147276c3ce812b17463bc204dc07d004e003c71f87b700761f5c1b480f91de102561b4802703b2383c04889db05360bd2048c125004d00be770809b012200bc0f0801f006a269477b87b700023bc4095810d1de9024604d801f006a025477b85a10f6e38fc76c800101223bc40958ef4812b026c00f80a30b421edc04a40a39c8238441d980a30012377a051c03708a1026e77089a5001a003c00f80351dee39e476c8ea7049204b477985e701363bd4095810b1de1026e124811e810704ec1d4803183b21e9421c805a803f3b8c01a801f0bda020c3f7807d004e3b84778809b1c7e04dc338875b06da1e546ed8bc1006203f4753409b80fa009c0078ed9013600e4707800d0a8e3a9a04dc00f1db2051c0544083806a01f40138ef51dc2020c3db8e3f014604dc753875b135602ca041c0351dea0034753824d089a00146ed800f04f63b6477987ad0ee220d473c401f806a020c7718ee11dee026c71f85eb0fde19bc2b68ed9003e001c07f8ea681373b8401a80051bb60034753812b1de2003c76c8e790492026a041cee11dee3bd404187b71c7e0fac0488ea70167004c76c40839dea3b840068ea7021e113414787d10de2209408d8ed8810318bc05940359dde020c06787b7006a03b4040834f0bd20da477885651fe103b63db8ef5088a020418c40cf810626943db80610f6e00d44d280d71fce3a9c2d68099800e376a04ac0d71fce16b40048dda81073bbc77080350152111c079802701061d140f082a30de23b64124893706d600146ed4083806a02a40798027088e26943e2876d012a111c7788ef30e8e159432f800f1db2092409087710f7e020c7b04095801e0422040c40d082e00b47794035806a3b82029c44d00a500d67778035013202543db85930f4e3f840408795178203f471f40818f6e269403040358132025477180cf1dde17a43f7800f000a111c01a800501da376c76c8ef10b7a09241b68080819f033c77d85a1001e050476d40cf800a269406740359bb63b647788199006903b600280cf9bb6033c0078ed8819f111c12487ad01a9026677180950132033c75381b1000e17a43f7801e819f0264007800d01e102660548ea7000e026402bc3a90232076402b802e8133001c4d280130ab6026400fced91bb638fc00f8ef0813315947078ed91c7e00dc04c8106815300347534087806e021a04ac0a9012a3bbc77a84470cda093407683b1075e1edc6788ced000a003c6ed8ed902361eb43d387c7104a1dc429280cf177e052c3138b1508fe0d3407b84c681db2e3436b864101ee0a3c01380b3971a03b436b40959dde0d04059827d088e3bd4126812904c204243d7809516a5042605982611dea111c77b824d068202cc13e86b7021e2d6c1478108825304a471f86f1051e043c77b412987660fac77b411f889a2e7408d88248153047c7778ea71dea11140068e3f01523b62092c0391c1d047e0098ea6821f1134143410b86d20312080c36b018b03547b4834916660312048c9ab0122032207cc56903d5021e0438a87020d033e2228b3d0695033612c80bc81930ecc0db40c387662d2205cc03901f5027e20c80c48103049455f401f8766079400f404d849a0132027c04f1d1d01ae2d08f2880c7088c4c840558b4237ea025cf0f1bc63b6477f804b0a3d000e008800280a7094409a404b82063b62022c5a11e2900660298223013d000e0a48003003238fc02286c3001609ec00a8e5d1b7a396c71c8e310452005c721819509c10116001801701ea397c00c804b1cba396472185a101c63f840058dbd0c7a391a001c003017200640228ef500961b0c02a800b1de2009c6ed819902fd011600c804500060df400a8ea70172094409c81191c1d011600180b91dc2092c02281551ded011605c80031de205dc00c801501e2245c77986531dc2092c0bb80fd0eb23d9418780d500fa189401385c71089000e05c80470032012c0018f27008e012c00580151bf2018c0804003803201141be80150172011c025817700d609ec55d80cd01020eb4189852f0bae04642a0810b004e00ec06180030d6e168440281e50ba1011605c8019002a011c13d80c91d56011475f40c9819e011c7ab8f290dc63d6a05cc0b9002e3b6205cc0b90032032402580171e25032600c80c90d1a3c4a064c5ed0ade19ba05cc0b900fa005400b8efd1e2a043c75440b9804e006405c803b02de005c00a80c88173009c30c801901f202e400b8efd1e2a3c442d0811e81f300ec30c8015002e03e2064cefd01923aa208fc29700d903e607c80f0822b04d479b40c380763afc0618f14820306541df8ea080b307942d08058812701f401340458496055201ec22300760a5c0d14019802e00f400c8ee11c1e38fc76c803f806e07940a281148033005c00c8101008a024c0228017003200fa022c03d002e006408f8e431cbe09242d0804505e5047e08f85a101c600747f080371012384a08fcf1503b6389a01ec017003200f4770811d9c7e3b6477b80ff022b0054753403d802e006401e81019dfa3ca472385a103ca3bf4005815d1bd5033e1288154807b005c00c803d007e024e00a8e38807f00540058ea912ce374c0f2815c807b00fc00b80190202390c6378c6b1cbe09242d08123019e00740498297052600f40c8826e8203))) (q (q (ReplayFast.packedGroup 6 0x3f9c01b804d1c3e015c797402b8086017c0338069003a00ac04e85e30ada019432f806d1e6e1ee421d84470c960964756406d81c61ddc1a080cd017a08ec1d9818d00c239a2032c34100ca01840098eb880d30ecc03080131d79019e06b8fe70185017e1d980610026374a021c9c10ab2272c4dc8055088a010c01b801312ce093402f80a701021e8c034809080bf017c02b811480bf033c70c4043888a207a015c0d71fce1c040214029806e06741b6806d157a07143cf87a303ce070437e8f950f023e24133828f005200ac48a857d0afe2c9c0a880890906088436881c90ece40148048789048e1962010c017007e008401a4043833a0db4014805f1579008601080370086019c05080ca80db14043ff819d06da017c31c406795b607141d98501060e3882021c3071b61008656d8745038a0784093822304321d3c0b383b3020e1c243eb806f0042372201fc043007e00d472d807d1cbe019c7184049881a07141c540438086062c01b8017076600fc01a807d009201d403680d7051e1e9404d40758b423cdc078834f08423a8a024c03f006a01f411280cf00e9010e01f803500fa3d6c6fb801706820ecc2d0818101aa3da40268abd1e660db47a98013046a0d5c09f816301be260a01fc017007e395c72d8dbd094e05dc0218e4d044a31ac63780e5088e39741a28e590aaa2f0472f85a10f8201b4091806103be3e541648291047e0ec41d7840f082605ac0b481f7080100fe0498017006a00fc024808b1e5e37cc4e0809d834e0132045c177044a022c3a787750895022e1d982251fce1e6c0618abd0b2603c42d087c100da048c7ca82c9052205ac0b481f704d20954069877b1a9e354c1e3404980923f9c1d9808b1e5e01346f9408b8f363f9c33680e70b26022c20e80131d59022e6f68c1d183202ca01fc08b1e6637dc1838f5b007e0132045c1770116027410c80490149034e0218ded183a306437685d4814b041c7b483b3157a00742d080f0813b00dc0a18db10086387a024c2250091026e1d98fe7010a2af401b814306d636c2049c0570126005c01a809b044a062c01b80d31c4d026e2ad8bc1044a2b6c0c581c5006e05ac70f8e2507661d2c7b48b488127015c00b808b9e9a388c01b8013076603b2021c36b044a0f0420e84170be6010c5ec819d0f3a1e6421e87770f1a1d54136895880e73c94790841d1e3100d601380351c8e00d400b8093011601cc1a08deb179a3c8433e87a70abe00ec1a08b4906363c9c7918bc1124a03342198eaa8127005c01a808b006a37ac00b81370e9e00ec1a083b30ce2060418d82351e4a0d8c7918e8d0ad208a429d818f0046214c24c8982811737ac33e87a7009a3c62039c03b00e6207a026c3b30b5900fe2d081a6807b02b472c40358026005c0268035004e00f47188013044600fc1088dbd1c7239341b580eb0df2396472e8569015a17ac045854e807f02942f380f4807b00f4726870506d600fc31f8e39088e395a01fc9a30b7e38e201ece2b1c6603cc7174035809a005c013803b103e10ec3388013006a00f42f380ad080e103401f8e8f1bda026c756403d8076062c33880f706d63cca01ac03b031603ec38e81370eea04443e3881f0ce20ecc0098341006a15644e5803d106e024c74d403d826e1dd4338803d01e2088c04e40678b42038c0368751051e061c360403580ce0e4c01a883b0e5639b2033cdff06d63cea026c01700ce009c026827b002638c46de8e391cb616ac0728e591cba15a42f5898e814b062c72d404d809a015c108404d8026062c72d80a51b7a395c7188e39009a3972033c017004e019c07c827b007603ec38e867106c6004c0c586f3081a04fc74f8357015d03e601d83b3063619c41b1881f064a004c0c580f90e7a0cf42068e9b01363ada07cc0ed072611140528ebc80cf019c13d80f78076062c6fb40678766004c01d8137031603dc6e58dd51bfe019c0528e0081ef0e4c3438dc081eb36f40988e4c81e337ec1b58f3681db0e4c75d40878766021a049c03b088e207a00bc011002e024c78d40eb922a14642cf4093802e3a44075801701263d12075c22301a7168406840cf8b42015c71340b3882e03a2049c093002e3c6a049c011002e024c059800900ae386a060c0a5019502ce04980091c9e02cc1118e90816700dc06085e50c6e02ca060c03703163d02059cdef02b63cfa054c0390315028e01681d1081a0a3c38b40939e5600243368e910446024c79e8d671ad6393c20c84bd01d21a1a049c2230126393c6f7803b02b63cfc0c580ad1e81027660a81d08137088c0ac40999d1e04046e44095893618b2027c40d005a0acc027403386d600ca048c449049a2502019c419006501c62e780d4807f0da41b58df4806b0fdc5c6883a8023007c04880711dc200440178035007e005c77780f5012a376c73c8ef11db23b8c0f284190181025604e83591bb639e476c8ef3044e00541db80d2807f00440178035002e03d476c803f00ae383a048c0031dd101c6005802e806b3b84008802f002e0472008c011005f3ba400fc035005e01f400f8ee1004e026c76c80911c7e1edc01d87d700e20dac04c8ea6812300d404d8ed90bda01f40028ddb012202540df883301d607841258ea70182067c77a409180fa026c76c80911de204ac418824b1de902460138e0f0122) (ReplayFast.packedGroup 6 0x10c01580270bce3a7a013c0031d3a3a447468027007500ae02781490022011c751402786c6006c7b2802d061e00ac54986b70496246409a85d70686009a021c149002200547ca80451d19008e011804f00060524008805500860014095804700562a4c7188ea31d4203247484043804601540a48011009e155413d8003008e00ac5498043005201646e78dc71ba203246da405980363d9400a8f95032a07d406c4043801a006c7b280151f2a013c023804305f23742021c55500363d94016830f002a3e54001804f00520be46e78dc70086370202ac04f00020524008801500363e547b28055000a0be46e640558002004c704814d1c69008e13d804f02920044023802280030004027401980321b0201ec5d7007901364b780148003000402f404b888e00ba000c00102e5012600086c8808b00040ba403d800201c201dc001018900e600081b4806f000408b403180020182017c00103bd00b600080e08057000406d402780021732010c001013d007600080e28037000406a40199f2a005600080dc8027000406b400f800202d2004c01d0003004c00080091db2157445281d31c26003c01c803b004d003e000800900263b6477e801303a6011456d8027001e3bfc0468f1100363a0a007c1d3002600dc0078ea9020a1c6408386ff02e23a0a004c1490011000600080138b42017c0238ea302920044023800f12ce1a8c023806a801f0064009802d0032004c00a80451d06012c013800f0aba229402c8f111dfa006e210855d114a00ac7094019806e052402580270022011c0ca85a11d4600647ca86b300d500663a9810502fa0b5c00c40159dfe003e0a48009005a003c00a8149008e00ba007c00f0096267a007c01b0292003c1d4801500c600ba00dc0130089003e2ad800f067d006601c8048801f0064291800e8033052400c81490096006c4d2899f004210c402a804b133e00e401880488043016c02a401b8292012c01b801b000610b44d28023001a01ac026802103f600f2031c0490072015202dc1490ab6008c01c804b1c4e387c29e8e0f1c46016c0474055816e00da025c04b009e00dc02f8195038a28643a58f65001a011c0fa8020809f0524007404b837e078456d81490012004401b804500d6018c23340498b42389a01dcadb008900de0a4803700d616840048037008a0044751803b0d46259a01dc00700aa00de0a48019001d00b60008ed8805315945fa401f8292007a00cc0470021003e00880018032003c00040199dfa00a401d802d087e1a3400c402d805200ec005843f00061df40b0802d05a2012a016c43f0033058400c804501a100a601d816100ca17a478280290cde1fbc7878e83006e3c340168f11046a106c11185e90cda0f5c34387c710361c7c3e18a890bf602c424d8441087a1a6c099869107920ebc2ec8b4317862caa016cf0d044600b403b840d1c26019c15183d7012a320201bc07d122e00dc034802680533454688866d00763bfc014812b1e1a3a0c027822307ae1a1c3e3871f01d20fdc05880ef010900a677f8f0f06d201247868e83009e00a419581c50f3a1e6456d87210eee3ef40e7802680933c3c1b4807d004e19c47218e8304460124788842101760e2c3b7842480931aac016872d009207a2032c04500c9019e0518026807705840048efd02c2002401d800300163c346f18f13002a3aa41268449017e3a0a01dc1610012019c7828f1300763aa4126806d0ee2040c7b0406d889a3da440e89d7031100ee0b0800900ce3c4c78280451d0600ec78683d913a22034206802d1e2100ee0b0800900ce011403e80270076245c01b80699e2202a4709403b82c20024033804500fa009c2f68e831a2a3c146888eff00760034721403b844600ec33e8165024e068c0a98131002e07dc13482a90845019e0b0800900cb06d4741405f8292004202cc1d3005a01640e9809700fe20e427e405b894a009a02cc4fd05d610d202bc463006901461248120806b179c01a840a809b084401340438d6e2bca020c19500b100fe79382511d5500f67a08df71c46079404340378ab6020a01ac5e300f500060b080008013003c004403382a20102015c1130172089c1f940238ab60ea43d281d9067e016c2dc84e7057a185a00bc79d0f4e1c4a004c017003e000600480011c8e00d40158023002e00041a08deb1e320dac5e6804d069e3f9c2068b5900d6035a015c0230002005c6f5802b013a3c62015c0171e320dac015806b068200b45e6840d069d00ae1a08bcd0b5a1e7c7bf8072804700d4011800100fa00aa011c001006a005c011802b9e52015c4e3805080473c841a08307179a271c1c980131d55000601f80230bce00d400080171b7a00ac726836b00fa0084062402b802e179c2af81b3085a10ec063803c8047008c0158001002e00846de8e571c9a00cc718402b8046000401a801715b636f472b8e4d038a0dac718802984461b32011c0011c62000401180210369008e01a80c1007d00862d08e5e800300fc0108035002e00a41d9827b02ee179c2d087b901c2037406b843b0e3a3e247ca8fe7080e2af42068099044602ac5f786b302d63d8405782c9052207dc13480231bda307400085d480530ecc2f3827b00fa00ac6fd85ef015a00a47ab402b9e6e04c46fd4021802e00fc01a8021008600ac6f980d7003a)) (q (ReplayFast.packedGroup 4 0x447908007001a013c008805f000e001402e800b0026000400d801d00123da437f87511bd634d47558195143200c40258525004a0f341d88415082200ca003c0110016004c0038bcf00623aaa003c0070022013c02f80471bd63ca40208e468007000c13d800e8007013c00180151e4a006c7468f65003201340e28197032a06fc7918deb03c204ac003803f1ec500560118003803e000c009cf1b02923ba401c8e90801f017c00780010016004c01c8f188027013c20c80391e36012416a8f271e460084017834300261674792400f8016004478d805f002e004402780471e523c8400a800f1e4e014c0038eaa801f17ac0074015809e00046f583b90029004e0098fe7157a0d8c00e87510452108400c80370a760714328818f037e01e40f0803c801f003c79187c90051003e007804e802f004478c400f92c6005a005c05f0002002c0278039001e37aa008c001029200e400840238072000602780230292004400e80011d1a009c08d8ea0804f013c0078dc900163a44746802d1f12006c74e8565004e39a416d8249088e1d0c74f865f0241009e027800f000e3722011ce9b0046000c00080271d2a04ac74c4027809e008c0218001029200440238e9d0e863a7c7468ea1006a015c2b2865f0876006c0288e688047008c747804f0002) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29983 : (runProg 6 (evenMask 217) (s29983,get4 s29983 0) p29983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h55 h57 h67 h69 h74 h85 h89 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s29983 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1221 32),Z5184,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2121,Z5966,Z2121,Z2121⟩,⟨Z2982,Z6867,Z2982,Z2982⟩⟩,⟨⟨(R u67 Z345 67),Z4103,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1446 96),Z5317,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),(R Z6172 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3125,(R Z7217 u74 74),Z3125,Z3125⟩⟩,⟨⟨(R Z644 u9 9),Z4685,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1644 96),Z5573,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z6394,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3357,Z7590,Z3357,Z3357⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4979,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1856,Z5741,Z1856,Z1856⟩,⟨Z2659,(R (R Z6605 u37 37) u101 101),Z2659,Z2659⟩,Z3591⟩⟩,⟨⟨⟨Z160,Z3855,Z160,Z160⟩,⟨Z1312,Z5222,Z1312,Z1312⟩,⟨Z2156,Z6004,Z2156,Z2156⟩,⟨Z3018,(R (R Z7010 u37 37) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z404,Z4203,Z404,Z404⟩,⟨(R u85 Z1507 85),Z5363,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2308,(R Z6230 u74 74),Z2308,Z2308⟩,⟨(R Z3179 u54 54),(R (R (R Z7270 u37 37) u74 74) u101 101),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z697,Z4774,Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5610,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2466 48),Z6438,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3420,(R (R (R Z7705 u37 37) u89 89) u101 101),Z3420,Z3420⟩⟩,⟨⟨Z1015,Z5058,Z1015,Z1015⟩,⟨Z1963,Z5784,Z1963,Z1963⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6662,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3644⟩⟩,⟨⟨⟨Z250,Z3875,Z250,Z250⟩,⟨Z1368,Z5252,Z1368,Z1368⟩,⟨Z2200,(R Z6058 u89 89),Z2200,Z2200⟩,⟨Z3044,Z7094,Z3044,Z3044⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4375,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5405,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2345 u101 101),Z6288,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R Z3259 u119 119),Z7380,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z772,Z4837,Z772,Z772⟩,⟨Z1765,Z5668,Z1765,Z1765⟩,⟨(R u112 Z2485 112),(R Z6522 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,(R (R Z7773 u37 37) u101 101),Z3456,Z3456⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5077,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2026 u101 101) u119 119),Z5834,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u55 Z2795 55),(R Z6748 u74 74),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3701⟩⟩,⟨⟨⟨Z308,Z4027,Z308,Z308⟩,⟨(R Z1410 u89 89),Z5272,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2230,Z6120,Z2230,Z2230⟩,⟨Z3087,Z7152,Z3087,Z3087⟩⟩,⟨⟨(R Z614 u74 74),Z4511,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1601 96),Z5529,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z6344,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3320,(R (R (R Z7514 u37 37) u89 89) u101 101),Z3320,Z3320⟩⟩,⟨⟨Z883,Z4915,Z883,Z883⟩,⟨(R Z1812 u97 97),Z5702,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2557 113),Z6564,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3514⟩,⟨⟨Z1148,Z5138,Z1148,Z1148⟩,⟨(R u112 Z2065 112),Z5869,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2891 u119 119),(R Z6807 u89 89),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3827,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u96 Z1236 96),Z5192,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5978,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2988,(R Z6911 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z359,Z4119,Z359,Z359⟩,⟨(R u96 Z1456 96),Z5337,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),(R (R Z6190 u74 74) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3135,(R Z7224 u74 74),Z3135,Z3135⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4707,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),Z5578,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),Z6410,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3384,Z7603,Z3384,Z3384⟩⟩,⟨⟨(R u67 Z972 67),Z4994,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1860,Z5745,Z1860,Z1860⟩,⟨Z2668,(R (R Z6618 u37 37) u101 101),Z2668,Z2668⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3859,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1327,Z5230,Z1327,Z1327⟩,⟨Z2167,Z6020,Z2167,Z2167⟩,⟨(R (R Z3025 u51 51) u57 57),Z7020,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z4235,Z475,Z475⟩,⟨(R u32 Z1521 32),Z5370,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2317 u37 37),(R Z6250 u89 89),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R Z3184 u54 54),(R (R Z7324 u37 37) u101 101),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z724,Z4786,Z724,Z724⟩,⟨(R (R Z1735 u2 2) u50 50),Z5625,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2473 112),Z6448,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3428,(R (R (R Z7711 u37 37) u89 89) u101 101),Z3428,Z3428⟩⟩,⟨⟨Z1030,Z5062,Z1030,Z1030⟩,⟨(R u118 Z1969 118),Z5801,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2776 118),Z6704,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3652⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3879,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1374,Z5258,Z1374,Z1374⟩,⟨Z2205,Z6076,Z2205,Z2205⟩,⟨Z3048,(R Z7121 u89 89),Z3048,Z3048⟩⟩,⟨⟨(R u67 Z555 67),Z4431,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1573 32),Z5417,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z6298,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,(R (R Z7445 u37 37) u101 101),Z3264,Z3264⟩⟩,⟨⟨Z777,Z4848,Z777,Z777⟩,⟨(R (R Z1789 u3 3) u51 51),Z5683,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2506 113),(R Z6532 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,Z7779,Z3488,Z3488⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5097,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2030,Z5849,Z2030,Z2030⟩,⟨(R u55 Z2803 55),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u55 Z2803 55),(R u55 Z2803 55)⟩,Z3708⟩⟩,⟨⟨⟨Z315,Z4051,Z315,Z315⟩,⟨(R u32 Z1418 32),Z5289,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2236,Z6134,Z2236,Z2236⟩,⟨Z3103,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3103,Z3103⟩⟩,⟨⟨Z620,Z4579,Z620,Z620⟩,⟨(R u96 Z1606 96),Z5543,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),(R Z6360 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R (R Z7531 u37 37) u101 101),Z3325,Z3325⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4926,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1821,Z5707,Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R (R Z6570 u37 37) u101 101),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3531⟩,⟨⟨(R u85 Z1177 85),Z5143,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2073 112),Z5875,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2930 113),(R Z6830 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3831,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u96 Z1245 96),Z5198,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2140,Z5990,Z2140,Z2140⟩,⟨Z2995,Z6958,Z2995,Z2995⟩⟩,⟨⟨Z377,Z4147,Z377,Z377⟩,⟨Z1473,Z5345,Z1473,Z1473⟩,⟨(R u112 Z2280 112),(R (R (R Z6202 u37 37) u74 74) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3152 u117 117),(R (R (R Z7257 u37 37) u74 74) u101 101),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4737,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),Z5584,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),(R (R Z6417 u37 37) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,(R (R Z7609 u37 37) u101 101),Z3394,Z3394⟩⟩,⟨⟨Z990,Z5007,Z990,Z990⟩,⟨Z1868,Z5752,Z1868,Z1868⟩,⟨Z2673,(R (R Z6628 u37 37) u101 101),Z2673,Z2673⟩,Z3619⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3863,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R Z1355 u89 89),Z5239,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2179,Z6030,Z2179,Z2179⟩,⟨Z3030,(R (R (R Z7045 u37 37) u74 74) u101 101),Z3030,Z3030⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4275,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),Z5377,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,(R (R Z6264 u37 37) u101 101),Z2328,Z2328⟩,⟨(R u118 Z3201 118),Z7359,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z738,Z4793,Z738,Z738⟩,⟨Z1750,Z5649,Z1750,Z1750⟩,⟨(R u112 Z2477 112),(R (R (R Z6501 u37 37) u89 89) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3434,(R (R Z7742 u37 37) u101 101),Z3434,Z3434⟩⟩,⟨⟨Z1037,Z5066,Z1037,Z1037⟩,⟨(R u55 Z1994 55),Z5823,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z6723 u37 37) u101 101),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3658⟩⟩,⟨⟨⟨Z293,Z3886,Z293,Z293⟩,⟨Z1380,Z5262,Z1380,Z1380⟩,⟨Z2211,Z6098,Z2211,Z2211⟩,⟨Z3052,Z7138,Z3052,Z3052⟩⟩,⟨⟨Z565,Z4447,Z565,Z565⟩,⟨(R u32 Z1577 32),Z5505,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),(R (R Z6318 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7465 u37 37) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4880,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u67 Z1798 67),Z5692,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6538 u37 37) u101 101),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3496,(R (R Z7802 u37 37) u101 101),Z3496,Z3496⟩⟩,⟨⟨(R u85 Z1127 85),Z5116,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2041 48),Z5856,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u55 Z2811 55),(R Z6763 u74 74),(R u55 Z2811 55),(R u55 Z2811 55)⟩,Z3726⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4071,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1425 32),Z5298,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,(R (R Z6140 u37 37) u101 101),Z2240,Z2240⟩,⟨Z3108,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3108,Z3108⟩⟩,⟨⟨Z628,Z4619,Z628,Z628⟩,⟨(R u32 Z1628 32),Z5550,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),(R (R Z6371 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R (R Z7540 u37 37) u101 101),Z3331,Z3331⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4932,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1839,Z5720,Z1839,Z1839⟩,⟨Z2628,Z6578,Z2628,Z2628⟩,Z3555⟩,⟨⟨(R u32 Z1203 32),Z5147,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,Z5943,Z2084,Z2084⟩,⟨Z2958,Z6849,Z2958,Z2958⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3848,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5207,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2145,(R (R Z5997 u37 37) u101 101),Z2145,Z2145⟩,⟨Z2999,(R (R Z6993 u37 37) u101 101),Z2999,Z2999⟩⟩,⟨⟨Z391,Z4179,Z391,Z391⟩,⟨(R Z1490 u21 21),Z5357,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2287 112),(R Z6212 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3157 u117 117),(R Z7263 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z679,Z4757,Z679,Z679⟩,⟨(R u96 Z1656 96),Z5592,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),Z6422,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3412,(R (R (R Z7689 u37 37) u89 89) u101 101),Z3412,Z3412⟩⟩,⟨⟨Z999,Z5042,Z999,Z999⟩,⟨(R (R Z1945 u37 37) u54 54),Z5766,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨Z2677,Z6644,Z2677,Z2677⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3869,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1359 u74 74),Z5246,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2188 u74 74),Z6042,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3035,(R (R Z7060 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨Z522,Z4299,Z522,Z522⟩,⟨(R u32 Z1535 32),Z5393,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2340,Z6272,Z2340,Z2340⟩,⟨(R u55 Z3228 55),(R (R Z7371 u37 37) u101 101),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z748,Z4816,Z748,Z748⟩,⟨(R (R Z1760 u66 66) u97 97),Z5658,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),(R Z6506 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3446,Z7748,Z3446,Z3446⟩⟩,⟨⟨Z1041,Z5070,Z1041,Z1041⟩,⟨Z2010,Z5827,Z2010,Z2010⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6733,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3677⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3983,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1406,Z5266,Z1406,Z1406⟩,⟨Z2226,Z6108,Z2226,Z2226⟩,⟨Z3075,(R (R Z7146 u37 37) u101 101),Z3075,Z3075⟩⟩,⟨⟨Z588,Z4467,Z588,Z588⟩,⟨(R u32 Z1581 32),Z5524,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),Z6326,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7493 u37 37) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4903,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1808,Z5696,Z1808,Z1808⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6548,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3503,(R (R Z7815 u37 37) u101 101),Z3503,Z3503⟩⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5132,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u48 Z2050 48),Z5862,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u55 Z2846 55),Z6793,(R u55 Z2846 55),(R u55 Z2846 55)⟩,Z3756⟩⟩,⟨⟨⟨Z334,Z4087,Z334,Z334⟩,⟨(R u32 Z1432 32),Z5306,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z6160,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,(R (R (R Z7207 u37 37) u74 74) u101 101),Z3115,Z3115⟩⟩,⟨⟨Z638,Z4647,Z638,Z638⟩,⟨(R u32 Z1636 32),Z5563,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),Z6378,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,Z7549,Z3339,Z3339⟩⟩,⟨⟨Z941,Z4942,Z941,Z941⟩,⟨Z1845,Z5730,Z1845,Z1845⟩,⟨Z2648,(R (R Z6601 u37 37) u101 101),Z2648,Z2648⟩,Z3564⟩,⟨⟨(R u32 Z1215 32),Z5173,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5958,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6861 u37 37) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3824,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u96 Z1229 96),Z5185,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2130 u97 97),Z5968,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2984,(R (R Z6893 u37 37) u101 101),Z2984,Z2984⟩⟩,⟨⟨(R Z350 u69 69),Z4107,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1450 96),Z5330,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z6178 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3130 u57 57),(R (R (R Z7219 u37 37) u74 74) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z647,Z4689,Z647,Z647⟩,⟨(R u96 Z1645 96),Z5574,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),Z6396,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3361,Z7594,Z3361,Z3361⟩⟩,⟨⟨Z967,Z4983,Z967,Z967⟩,⟨Z1857,Z5742,Z1857,Z1857⟩,⟨Z2660,(R (R Z6606 u37 37) u101 101),Z2660,Z2660⟩,Z3595⟩⟩,⟨⟨⟨Z161,Z3856,Z161,Z161⟩,⟨Z1315,Z5223,Z1315,Z1315⟩,⟨Z2159,Z6006,Z2159,Z2159⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7013 u37 37) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z405,Z4207,Z405,Z405⟩,⟨(R u85 Z1512 85),Z5365,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2311,Z6238,Z2311,Z2311⟩,⟨(R Z3180 u54 54),(R (R (R Z7271 u37 37) u74 74) u101 101),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z719 u74 74),Z4779,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5611,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2468 48),Z6440,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3422,(R (R (R Z7706 u37 37) u89 89) u101 101),Z3422,Z3422⟩⟩,⟨⟨Z1018,Z5059,Z1018,Z1018⟩,⟨(R u118 Z1966 118),Z5785,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2771 118),Z6664,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3647⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,⟨Z1371,Z5253,Z1371,Z1371⟩,⟨Z2202,Z6066,Z2202,Z2202⟩,⟨Z3045,(R (R Z7099 u37 37) u101 101),Z3045,Z3045⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4399,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5413,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2346 u101 101),Z6290,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3260,(R (R Z7403 u37 37) u101 101),Z3260,Z3260⟩⟩,⟨⟨Z773,Z4839,Z773,Z773⟩,⟨Z1770,Z5669,Z1770,Z1770⟩,⟨(R u112 Z2487 112),(R Z6524 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3460,(R (R Z7774 u37 37) u101 101),Z3460,Z3460⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5078,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2027 u101 101) u119 119),Z5836,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u55 Z2796 55),(R Z6750 u74 74),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3703⟩⟩,⟨⟨⟨Z309,Z4035,Z309,Z309⟩,⟨Z1411,Z5280,Z1411,Z1411⟩,⟨Z2231,(R Z6126 u89 89),Z2231,Z2231⟩,⟨Z3093,Z7155,Z3093,Z3093⟩⟩,⟨⟨Z616,Z4535,Z616,Z616⟩,⟨(R u96 Z1602 96),Z5530,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z6350,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3321,(R (R Z7523 u37 37) u101 101),Z3321,Z3321⟩⟩,⟨⟨Z894,Z4916,Z894,Z894⟩,⟨Z1818,Z5703,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z6566,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3515⟩,⟨⟨(R u55 Z1155 55),Z5139,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u112 Z2067 112),Z5870,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2921 113),(R (R Z6810 u37 37) u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3828,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u96 Z1238 96),Z5195,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5980,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2991,(R (R Z6924 u37 37) u101 101),Z2991,Z2991⟩⟩,⟨⟨Z366,Z4123,Z366,Z366⟩,⟨(R u96 Z1457 96),Z5339,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R Z6194 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3138,(R (R Z7239 u74 74) u89 89),Z3138,Z3138⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4711,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z5581,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),Z6412,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3385,Z7604,Z3385,Z3385⟩⟩,⟨⟨(R u67 Z979 67),Z4996,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1865,Z5746,Z1865,Z1865⟩,⟨Z2670,(R (R Z6620 u37 37) u101 101),Z2670,Z2670⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3860,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1333,Z5234,Z1333,Z1333⟩,⟨Z2168,Z6022,Z2168,Z2168⟩,⟨Z3026,(R Z7037 u74 74),Z3026,Z3026⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4243,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z5374,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2318,(R Z6252 u89 89),Z2318,Z2318⟩,⟨(R u118 Z3189 118),(R (R (R Z7345 u37 37) u89 89) u101 101),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z735,Z4787,Z735,Z735⟩,⟨(R (R Z1736 u2 2) u50 50),Z5628,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2474 112),(R Z6494 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3430,(R (R Z7733 u37 37) u101 101),Z3430,Z3430⟩⟩,⟨⟨Z1031,Z5063,Z1031,Z1031⟩,⟨(R Z1972 u101 101),Z5813,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u118 Z2777 118),Z6708,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3653⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3880,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1375,Z5259,Z1375,Z1375⟩,⟨Z2208,Z6078,Z2208,Z2208⟩,⟨Z3049,(R Z7125 u89 89),Z3049,Z3049⟩⟩,⟨⟨(R u67 Z556 67),Z4435,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1574 32),Z5430,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R Z6306 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7453 u37 37) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4854,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5684,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2508 113),Z6534,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,(R (R Z7797 u37 37) u101 101),Z3489,Z3489⟩⟩,⟨⟨(R Z1121 u54 54),Z5100,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2032 48),Z5851,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 Z2807 55),(R Z6757 u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3710⟩⟩,⟨⟨⟨Z316,Z4055,Z316,Z316⟩,⟨(R u32 Z1419 32),Z5291,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2237,(R (R Z6137 u37 37) u101 101),Z2237,Z2237⟩,⟨Z3104,(R Z7181 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z621,Z4587,Z621,Z621⟩,⟨(R u96 Z1607 96),Z5547,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),Z6362,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,Z7532,Z3326,Z3326⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4927,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R (R Z6571 u37 37) u101 101),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3533⟩,⟨⟨(R u85 Z1186 85),Z5144,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2074 112),Z5879,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2933 113),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3832,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1247 96),Z5200,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2142,Z5992,Z2142,Z2142⟩,⟨Z2996,(R (R Z6963 u37 37) u101 101),Z2996,Z2996⟩⟩,⟨⟨Z378,Z4159,Z378,Z378⟩,⟨Z1479,Z5350,Z1479,Z1479⟩,⟨(R u112 Z2281 112),(R (R (R Z6203 u37 37) u74 74) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3153 u117 117),(R Z7258 u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z676,Z4745,Z676,Z676⟩,⟨(R u96 Z1653 96),Z5585,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),(R (R Z6418 u37 37) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,(R (R Z7610 u37 37) u101 101),Z3395,Z3395⟩⟩,⟨⟨Z991,Z5015,Z991,Z991⟩,⟨Z1869,Z5760,Z1869,Z1869⟩,⟨Z2674,Z6630,Z2674,Z2674⟩,Z3620⟩⟩,⟨⟨⟨Z187,Z3864,Z187,Z187⟩,⟨(R (R Z1356 u74 74) u89 89),Z5240,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2183,(R Z6036 u74 74),Z2183,Z2183⟩,⟨Z3031,(R Z7046 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z512,Z4279,Z512,Z512⟩,⟨(R u32 Z1532 32),Z5378,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2331,Z6266,Z2331,Z2331⟩,⟨Z3207,(R (R Z7362 u37 37) u101 101),Z3207,Z3207⟩⟩,⟨⟨Z739,Z4798,Z739,Z739⟩,⟨Z1752,Z5651,Z1752,Z1752⟩,⟨(R u112 Z2478 112),(R (R (R Z6502 u37 37) u89 89) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3437,(R (R Z7745 u37 37) u101 101),Z3437,Z3437⟩⟩,⟨⟨Z1038,Z5067,Z1038,Z1038⟩,⟨(R u55 Z1996 55),Z5824,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6724,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3671⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3973,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1381,Z5263,Z1381,Z1381⟩,⟨Z2212,(R Z6102 u74 74),Z2212,Z2212⟩,⟨Z3054,Z7142,Z3054,Z3054⟩⟩,⟨⟨Z567,Z4451,Z567,Z567⟩,⟨(R u32 Z1578 32),Z5508,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),(R (R Z6319 u37 37) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7466 u37 37) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4882,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1799,Z5693,Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R (R Z6539 u37 37) u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,(R (R Z7805 u37 37) u101 101),Z3498,Z3498⟩⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5120,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u48 Z2045 48),Z5857,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u55 (R Z2812 u51 51) 55),(R (R Z6771 u37 37) u101 101),(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩,Z3733⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4075,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u32 Z1426 32),Z5303,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2241,Z6142,Z2241,Z2241⟩,⟨Z3109,(R Z7202 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z632,Z4627,Z632,Z632⟩,⟨(R u32 Z1629 32),Z5560,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),(R (R Z6372 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R (R Z7543 u37 37) u101 101),Z3333,Z3333⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4938,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1840,Z5726,Z1840,Z1840⟩,⟨Z2645,Z6580,Z2645,Z2645⟩,Z3559⟩,⟨⟨(R u32 Z1209 32),Z5152,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2105 u9 9),Z5951,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2959,(R (R Z6856 u37 37) u101 101),Z2959,Z2959⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨Z141,Z3849,Z141,Z141⟩,⟨(R (R Z1279 u9 9) u57 57),Z5211,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2146,(R (R Z5998 u37 37) u101 101),Z2146,Z2146⟩,⟨Z3005,(R (R Z7001 u37 37) u101 101),Z3005,Z3005⟩⟩,⟨⟨Z400,Z4183,Z400,Z400⟩,⟨(R u85 Z1500 85),Z5359,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2295,(R Z6222 u74 74),Z2295,Z2295⟩,⟨Z3158,(R (R (R Z7265 u37 37) u74 74) u101 101),Z3158,Z3158⟩⟩,⟨⟨Z680,Z4763,Z680,Z680⟩,⟨(R u96 Z1657 96),Z5597,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2458 48),Z6424,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3413,(R (R (R Z7697 u37 37) u89 89) u101 101),Z3413,Z3413⟩⟩,⟨⟨Z1001,Z5053,Z1001,Z1001⟩,⟨(R (R Z1948 u37 37) u54 54),Z5767,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2678,Z6646,Z2678,Z2678⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3872,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1360,Z5247,Z1360,Z1360⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨Z3041,(R (R Z7074 u37 37) u101 101),Z3041,Z3041⟩⟩,⟨⟨Z531,Z4303,Z531,Z531⟩,⟨(R u96 Z1546 96),Z5394,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2342 u101 101),Z6282,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3234,(R (R Z7374 u37 37) u101 101),Z3234,Z3234⟩⟩,⟨⟨Z749,Z4818,Z749,Z749⟩,⟨(R (R Z1761 u66 66) u97 97),Z5659,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),(R Z6508 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,Z7751,Z3452,Z3452⟩⟩,⟨⟨(R u85 Z1070 85),Z5071,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2021,Z5830,Z2021,Z2021⟩,⟨(R u55 Z2789 55),(R Z6737 u89 89),(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3987,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1407 u89 89),Z5267,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2227,Z6110,Z2227,Z2227⟩,⟨Z3077,(R (R Z7149 u37 37) u101 101),Z3077,Z3077⟩⟩,⟨⟨Z590,Z4491,Z590,Z590⟩,⟨(R u32 Z1582 32),Z5525,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z6328,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3317,Z7494,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4904,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u67 Z1809 67),Z5697,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6558,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3505,(R (R Z7816 u37 37) u101 101),Z3505,Z3505⟩⟩,⟨⟨(R u118 Z1134 118),Z5133,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2058 112),Z5864,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2866 u54 54),(R (R Z6798 u37 37) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3758⟩⟩,⟨⟨⟨Z335,Z4091,Z335,Z335⟩,⟨(R u96 Z1440 96),Z5309,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z6162,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3119,(R Z7208 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R Z639 u9 9),Z4671,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1638 32),Z5564,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2407 48),Z6380,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,Z7551,Z3341,Z3341⟩⟩,⟨⟨(R Z958 u51 51),Z4946,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1846,Z5731,Z1846,Z1846⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6602 u37 37) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3572⟩,⟨⟨(R u32 Z1216 32),Z5178,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2110,Z5960,Z2110,Z2110⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6862 u37 37) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3825,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u96 Z1232 96),Z5186,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5970,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2985,(R (R (R Z6909 u37 37) u74 74) u101 101),Z2985,Z2985⟩⟩,⟨⟨Z353,Z4111,Z353,Z353⟩,⟨(R u96 Z1451 96),Z5332,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2266,(R Z6182 u74 74),Z2266,Z2266⟩,⟨(R Z3131 u57 57),(R Z7220 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z648,Z4691,Z648,Z648⟩,⟨(R u96 Z1646 96),Z5576,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R Z6406 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3373,(R (R Z7597 u37 37) u101 101),Z3373,Z3373⟩⟩,⟨⟨(R u67 Z968 67),Z4985,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1858,Z5743,Z1858,Z1858⟩,⟨Z2661,(R (R Z6607 u37 37) u101 101),Z2661,Z2661⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3857,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1316,Z5224,Z1316,Z1316⟩,⟨Z2162,Z6008,Z2162,Z2162⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7014 u37 37) u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z471,Z4211,Z471,Z471⟩,⟨(R Z1515 u89 89),Z5368,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2314,Z6242,Z2314,Z2314⟩,⟨Z3181,(R (R Z7299 u37 37) u101 101),Z3181,Z3181⟩⟩,⟨⟨(R Z720 u74 74),Z4783,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1712,Z5615,Z1712,Z1712⟩,⟨(R u48 Z2471 48),Z6442,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3424,(R (R (R Z7709 u37 37) u89 89) u101 101),Z3424,Z3424⟩⟩,⟨⟨Z1019,Z5060,Z1019,Z1019⟩,⟨(R u118 Z1967 118),Z5787,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2774 118),Z6668,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3649⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,⟨Z1372,Z5255,Z1372,Z1372⟩,⟨Z2203,(R (R Z6070 u37 37) u101 101),Z2203,Z2203⟩,⟨Z3046,Z7104,Z3046,Z3046⟩⟩,⟨⟨Z545,Z4411,Z545,Z545⟩,⟨(R u96 Z1560 96),Z5414,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2347 u101 101),Z6292,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R Z3261 u119 119),(R (R Z7415 u37 37) u101 101),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z774,Z4843,Z774,Z774⟩,⟨(R Z1786 u51 51),Z5671,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u49 Z2500 49),(R Z6526 u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3462,(R (R Z7775 u37 37) u101 101),Z3462,Z3462⟩⟩,⟨⟨Z1095,Z5083,Z1095,Z1095⟩,⟨(R Z2028 u119 119),Z5837,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 Z2797 55),(R Z6751 u74 74),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3704⟩⟩,⟨⟨⟨Z310,Z4039,Z310,Z310⟩,⟨(R Z1412 u89 89),Z5286,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2233,(R Z6128 u89 89),Z2233,Z2233⟩,⟨Z3099,(R Z7178 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R Z617 u74 74),Z4567,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1604 96),Z5531,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),Z6352,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,Z7524,Z3323,Z3323⟩⟩,⟨⟨(R Z905 u50 50),Z4921,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1819,Z5704,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z6568,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3528⟩,⟨⟨(R u55 Z1167 55),Z5140,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2070 112),Z5871,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),Z6811,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3829,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 Z1242 96),Z5196,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,(R Z5986 u89 89),Z2136,Z2136⟩,⟨Z2993,(R (R Z6938 u37 37) u101 101),Z2993,Z2993⟩⟩,⟨⟨Z372,Z4135,Z372,Z372⟩,⟨(R u96 Z1458 96),Z5340,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R Z6198 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3141,(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),Z3141,Z3141⟩⟩,⟨⟨(R Z668 u69 69),Z4719,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1650 96),Z5582,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),Z6414,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,(R (R Z7605 u37 37) u101 101),Z3392,Z3392⟩⟩,⟨⟨Z980,Z4999,Z980,Z980⟩,⟨Z1866,Z5747,Z1866,Z1866⟩,⟨Z2671,(R (R Z6622 u37 37) u101 101),Z2671,Z2671⟩,Z3617⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3861,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1348,Z5235,Z1348,Z1348⟩,⟨Z2170,Z6024,Z2170,Z2170⟩,⟨Z3028,(R (R Z7042 u74 74) u89 89),Z3028,Z3028⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4259,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z5375,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2319 u37 37),Z6260,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3190,(R (R Z7354 u37 37) u101 101),Z3190,Z3190⟩⟩,⟨⟨Z736,Z4789,Z736,Z736⟩,⟨(R (R Z1737 u2 2) u50 50),Z5640,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2475 112),(R Z6496 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3432,Z7734,Z3432,Z3432⟩⟩,⟨⟨Z1035,Z5064,Z1035,Z1035⟩,⟨Z1977,Z5815,Z1977,Z1977⟩,⟨(R u118 Z2778 118),Z6710,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3654⟩⟩,⟨⟨⟨Z287,Z3881,Z287,Z287⟩,⟨Z1376,Z5260,Z1376,Z1376⟩,⟨Z2209,Z6092,Z2209,Z2209⟩,⟨Z3050,(R (R Z7129 u37 37) u101 101),Z3050,Z3050⟩⟩,⟨⟨(R u67 Z558 67),Z4439,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1575 32),Z5451,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z6314,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7461 u37 37) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4860,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,Z5686,Z1796,Z1796⟩,⟨(R u113 Z2512 113),Z6536,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,(R (R Z7800 u37 37) u101 101),Z3493,Z3493⟩⟩,⟨⟨(R u85 Z1122 85),Z5104,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2035 48),Z5852,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z6758 u74 74),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3716⟩⟩,⟨⟨⟨Z320,Z4059,Z320,Z320⟩,⟨(R u32 Z1420 32),Z5293,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2238,(R (R Z6138 u37 37) u101 101),Z2238,Z2238⟩,⟨Z3105,(R Z7185 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z622,Z4611,Z622,Z622⟩,⟨(R u96 Z1608 96),Z5548,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),(R (R Z6369 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,Z7536,Z3327,Z3327⟩⟩,⟨⟨Z920,Z4929,Z920,Z920⟩,⟨Z1828,Z5713,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R (R Z6572 u37 37) u101 101),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3534⟩,⟨⟨(R u85 Z1188 85),Z5145,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2076 112),Z5891,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2936 113),(R (R Z6840 u37 37) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3842,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1255,Z5202,Z1255,Z1255⟩,⟨Z2143,Z5994,Z2143,Z2143⟩,⟨Z2997,(R (R (R Z6984 u37 37) u89 89) u101 101),Z2997,Z2997⟩⟩,⟨⟨Z379,Z4167,Z379,Z379⟩,⟨Z1482,Z5353,Z1482,Z1482⟩,⟨(R u112 Z2285 112),(R Z6206 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3155 u117 117),(R Z7259 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z677,Z4746,Z677,Z677⟩,⟨(R u96 Z1654 96),Z5586,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R (R Z6419 u37 37) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,(R (R Z7611 u37 37) u101 101),Z3397,Z3397⟩⟩,⟨⟨Z992,Z5030,Z992,Z992⟩,⟨Z1870,Z5764,Z1870,Z1870⟩,⟨Z2675,Z6632,Z2675,Z2675⟩,Z3632⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3866,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5241,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2184 u74 74),Z6038,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3032,(R Z7047 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z518,Z4283,Z518,Z518⟩,⟨(R u32 Z1533 32),Z5381,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2333,Z6268,Z2333,Z2333⟩,⟨Z3211,Z7363,Z3211,Z3211⟩⟩,⟨⟨Z740,Z4812,Z740,Z740⟩,⟨Z1755,Z5652,Z1755,Z1755⟩,⟨(R u112 Z2479 112),(R (R (R Z6503 u37 37) u89 89) u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3439,(R (R Z7746 u37 37) u101 101),Z3439,Z3439⟩⟩,⟨⟨Z1039,Z5068,Z1039,Z1039⟩,⟨(R u55 Z1997 55),Z5825,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6731 u74 74),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3975,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1385,Z5264,Z1385,Z1385⟩,⟨Z2214,(R Z6104 u74 74),Z2214,Z2214⟩,⟨Z3055,Z7143,Z3055,Z3055⟩⟩,⟨⟨Z569,Z4455,Z569,Z569⟩,⟨(R u32 Z1579 32),Z5520,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R (R Z6320 u37 37) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7467 u37 37) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4900,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u67 Z1800 67),Z5694,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2551 113),Z6542,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3500,(R (R Z7806 u37 37) u101 101),Z3500,Z3500⟩⟩,⟨⟨(R u85 Z1129 85),Z5122,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2047 48),Z5859,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6772,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3735⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4079,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1430 32),Z5304,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z6146,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3113,(R Z7205 u74 74),Z3113,Z3113⟩⟩,⟨⟨Z633,Z4639,Z633,Z633⟩,⟨(R u32 Z1632 32),Z5561,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2404 48),Z6374,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,(R (R Z7544 u37 37) u101 101),Z3335,Z3335⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4939,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1843,Z5727,Z1843,Z1843⟩,⟨Z2646,Z6596,Z2646,Z2646⟩,Z3560⟩,⟨⟨(R u32 Z1210 32),Z5160,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5954,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2962,(R (R Z6857 u37 37) u101 101),Z2962,Z2962⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨Z158,Z3852,Z158,Z158⟩,⟨(R (R Z1280 u9 9) u57 57),Z5217,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2150,(R (R Z5999 u37 37) u101 101),Z2150,Z2150⟩,⟨Z3006,Z7002,Z3006,Z3006⟩⟩,⟨⟨Z401,Z4187,Z401,Z401⟩,⟨(R u85 Z1501 85),Z5360,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2302,(R Z6224 u74 74),Z2302,Z2302⟩,⟨Z3165,(R (R (R Z7266 u37 37) u74 74) u101 101),Z3165,Z3165⟩⟩,⟨⟨Z689,Z4771,Z689,Z689⟩,⟨(R u96 Z1658 96),Z5601,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2461 48),Z6426,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,(R Z7698 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z1005,Z5056,Z1005,Z1005⟩,⟨(R Z1950 u54 54),Z5775,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2679,Z6648,Z2679,Z2679⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z3873,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨Z1362,Z5248,Z1362,Z1362⟩,⟨Z2191,Z6048,Z2191,Z2191⟩,⟨Z3042,Z7082,Z3042,Z3042⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4311,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5395,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2343 u101 101),Z6284,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3250,(R (R Z7375 u37 37) u101 101),Z3250,Z3250⟩⟩,⟨⟨Z761,Z4826,Z761,Z761⟩,⟨(R (R Z1762 u66 66) u97 97),Z5661,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R Z6510 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3454,(R (R Z7769 u37 37) u101 101),Z3454,Z3454⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5072,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z2024 u101 101) u119 119),Z5831,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u55 Z2790 55),(R (R Z6740 u37 37) u101 101),(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3697⟩⟩,⟨⟨⟨Z300,Z4003,Z300,Z300⟩,⟨(R Z1408 u89 89),Z5269,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2228,Z6114,Z2228,Z2228⟩,⟨Z3078,(R (R Z7150 u37 37) u101 101),Z3078,Z3078⟩⟩,⟨⟨Z591,Z4499,Z591,Z591⟩,⟨(R u96 Z1599 96),Z5526,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z6338,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3318,Z7498,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4909,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u67 Z1810 67),Z5698,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6560,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3506,(R (R Z7817 u37 37) u101 101),Z3506,Z3506⟩⟩,⟨⟨(R u118 Z1137 118),Z5135,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2061 112),Z5865,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 Z2878 118),Z6799,(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4095,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1444 96),Z5311,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z6164,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3120,(R Z7209 u74 74),Z3120,Z3120⟩⟩,⟨⟨(R Z640 u9 9),Z4679,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1642 32),Z5565,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),Z6390,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3351,(R (R (R Z7580 u37 37) u89 89) u101 101),Z3351,Z3351⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4969,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1847,Z5733,Z1847,Z1847⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6603 u37 37) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3579⟩,⟨⟨(R u32 Z1218 32),Z5182,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2112,(R Z5962 u74 74),Z2112,Z2112⟩,⟨Z2973,Z6863,Z2973,Z2973⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3826,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u96 Z1235 96),Z5189,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5974,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2986,(R Z6910 u74 74),Z2986,Z2986⟩⟩,⟨⟨Z354,Z4115,Z354,Z354⟩,⟨(R u96 Z1452 96),Z5336,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),(R Z6184 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3132,(R Z7221 u74 74),Z3132,Z3132⟩⟩,⟨⟨Z660,Z4699,Z660,Z660⟩,⟨(R u96 Z1647 96),Z5577,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R Z6408 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩,⟨⟨Z969,Z4992,Z969,Z969⟩,⟨Z1859,Z5744,Z1859,Z1859⟩,⟨Z2664,(R (R Z6608 u37 37) u101 101),Z2664,Z2664⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3858,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1317,Z5225,Z1317,Z1317⟩,⟨Z2164,Z6018,Z2164,Z2164⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7015 u37 37) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4231,Z472,Z472⟩,⟨(R u32 Z1520 32),Z5369,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2316 u37 37),Z6244,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R Z3182 u54 54),(R (R Z7312 u37 37) u101 101),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z723 u74 74),Z4785,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1733 u50 50),Z5624,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2472 112),Z6444,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3427,(R (R (R Z7710 u37 37) u89 89) u101 101),Z3427,Z3427⟩⟩,⟨⟨Z1025,Z5061,Z1025,Z1025⟩,⟨Z1968,Z5788,Z1968,Z1968⟩,⟨(R u118 Z2775 118),Z6672,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3651⟩⟩,⟨⟨⟨Z263,Z3878,Z263,Z263⟩,⟨Z1373,Z5257,Z1373,Z1373⟩,⟨Z2204,Z6074,Z2204,Z2204⟩,⟨Z3047,(R (R (R Z7120 u37 37) u89 89) u101 101),Z3047,Z3047⟩⟩,⟨⟨Z548,Z4423,Z548,Z548⟩,⟨(R u96 Z1561 96),Z5416,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z6294,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3262 u119 119),(R (R (R Z7436 u37 37) u89 89) u101 101),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z775,Z4846,Z775,Z775⟩,⟨(R (R Z1788 u3 3) u51 51),Z5681,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6528 u89 89),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3465,Z7776,Z3465,Z3465⟩⟩,⟨⟨(R Z1116 u21 21),Z5091,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2029 u101 101) u119 119),Z5842,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R u55 Z2801 55),(R Z6755 u74 74),(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3706⟩⟩,⟨⟨⟨Z314,Z4047,Z314,Z314⟩,⟨Z1413,Z5287,Z1413,Z1413⟩,⟨Z2235,Z6130,Z2235,Z2235⟩,⟨Z3101,(R Z7179 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z618,Z4575,Z618,Z618⟩,⟨(R u96 Z1605 96),Z5537,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),(R Z6358 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,Z7528,Z3324,Z3324⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4924,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1820,Z5706,Z1820,Z1820⟩,⟨(R u113 Z2604 113),(R (R Z6569 u37 37) u101 101),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3530⟩,⟨⟨(R u85 Z1175 85),Z5141,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2071 112),Z5872,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),Z6815,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3830,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1244 96),Z5197,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2139,(R Z5988 u89 89),Z2139,Z2139⟩,⟨Z2994,(R (R Z6951 u37 37) u101 101),Z2994,Z2994⟩⟩,⟨⟨Z374,Z4139,Z374,Z374⟩,⟨Z1466,Z5344,Z1466,Z1466⟩,⟨(R u112 Z2279 112),(R (R (R Z6201 u37 37) u74 74) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3147,(R (R (R Z7249 u37 37) u74 74) u101 101),Z3147,Z3147⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4727,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1651 96),Z5583,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),Z6416,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,(R (R Z7606 u37 37) u101 101),Z3393,Z3393⟩⟩,⟨⟨Z989,Z5001,Z989,Z989⟩,⟨Z1867,Z5749,Z1867,Z1867⟩,⟨Z2672,(R (R Z6624 u37 37) u101 101),Z2672,Z2672⟩,Z3618⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3862,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5236,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2176,Z6026,Z2176,Z2176⟩,⟨Z3029,(R Z7043 u74 74),Z3029,Z3029⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4263,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),Z5376,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,(R (R Z6262 u37 37) u101 101),Z2327,Z2327⟩,⟨(R u118 Z3192 118),Z7355,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z737,Z4791,Z737,Z737⟩,⟨Z1749,Z5647,Z1749,Z1749⟩,⟨(R u112 Z2476 112),(R Z6500 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3433,(R (R Z7741 u37 37) u101 101),Z3433,Z3433⟩⟩,⟨⟨Z1036,Z5065,Z1036,Z1036⟩,⟨(R u55 Z1983 55),Z5816,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u118 Z2780 118),Z6712,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3656⟩⟩,⟨⟨⟨Z289,Z3885,Z289,Z289⟩,⟨Z1377,Z5261,Z1377,Z1377⟩,⟨Z2210,Z6094,Z2210,Z2210⟩,⟨Z3051,(R (R Z7137 u37 37) u101 101),Z3051,Z3051⟩⟩,⟨⟨(R Z561 u73 73),Z4443,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1576 32),Z5459,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),(R (R Z6317 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7462 u37 37) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4863,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1797,Z5689,Z1797,Z1797⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z6537 u37 37) u101 101),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3495,(R (R Z7801 u37 37) u101 101),Z3495,Z3495⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5110,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u48 Z2039 48),Z5855,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z6762 u74 74),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3719⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4067,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1424 32),Z5297,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2239,(R (R Z6139 u37 37) u101 101),Z2239,Z2239⟩,⟨Z3107,(R Z7186 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z627,Z4617,Z627,Z627⟩,⟨(R u32 Z1627 32),Z5549,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2401,(R (R Z6370 u37 37) u101 101),Z2401,Z2401⟩,⟨Z3328,(R (R Z7539 u37 37) u101 101),Z3328,Z3328⟩⟩,⟨⟨Z927,Z4931,Z927,Z927⟩,⟨Z1834,Z5714,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6576,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3553⟩,⟨⟨(R Z1199 u119 119),Z5146,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2083,Z5918,Z2083,Z2083⟩,⟨Z2946,(R (R Z6848 u37 37) u101 101),Z2946,Z2946⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3847,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R Z1275 u9 9),Z5203,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2144,Z5996,Z2144,Z2144⟩,⟨Z2998,(R Z6985 u89 89),Z2998,Z2998⟩⟩,⟨⟨Z380,Z4171,Z380,Z380⟩,⟨Z1485,Z5355,Z1485,Z1485⟩,⟨(R u112 Z2286 112),(R Z6210 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3156 u117 117),(R Z7262 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z678,Z4751,Z678,Z678⟩,⟨(R u96 Z1655 96),Z5590,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),(R (R Z6420 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,Z7615,Z3399,Z3399⟩⟩,⟨⟨Z993,Z5031,Z993,Z993⟩,⟨Z1924,Z5765,Z1924,Z1924⟩,⟨Z2676,Z6642,Z2676,Z2676⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5242,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2185 u74 74),Z6040,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3034,(R Z7050 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z519,Z4291,Z519,Z519⟩,⟨(R u32 Z1534 32),Z5391,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2334,Z6270,Z2334,Z2334⟩,⟨(R u55 Z3222 55),(R (R Z7370 u37 37) u101 101),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z742,Z4814,Z742,Z742⟩,⟨(R Z1759 u97 97),Z5657,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2480 112),(R (R (R Z6504 u37 37) u89 89) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3445,(R (R Z7747 u37 37) u101 101),Z3445,Z3445⟩⟩,⟨⟨Z1040,Z5069,Z1040,Z1040⟩,⟨(R Z1999 u37 37),Z5826,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6732,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3979,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1405,Z5265,Z1405,Z1405⟩,⟨Z2217,Z6106,Z2217,Z2217⟩,⟨Z3066,(R (R Z7145 u37 37) u101 101),Z3066,Z3066⟩⟩,⟨⟨Z580,Z4459,Z580,Z580⟩,⟨(R u32 Z1580 32),Z5522,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),Z6322,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7476,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4902,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u67 Z1801 67),Z5695,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u113 Z2552 113),Z6546,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3501,(R (R Z7807 u37 37) u101 101),Z3501,Z3501⟩⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5127,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u48 Z2048 48),Z5861,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,(R (R Z6785 u37 37) u101 101),Z2840,Z2840⟩,Z3739⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4083,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1431 32),Z5305,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z6158,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3114,(R Z7206 u74 74),Z3114,Z3114⟩⟩,⟨⟨Z634,Z4645,Z634,Z634⟩,⟨(R u32 Z1633 32),Z5562,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),Z6376,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R (R Z7545 u37 37) u101 101),Z3337,Z3337⟩⟩,⟨⟨Z936,Z4940,Z936,Z936⟩,⟨Z1844,Z5729,Z1844,Z1844⟩,⟨Z2647,Z6600,Z2647,Z2647⟩,Z3561⟩,⟨⟨(R u32 Z1212 32),Z5167,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5956,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6860 u37 37) u101 101),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨Z2155,Z6002,Z2155,Z2155⟩,⟨Z3009,(R (R Z7009 u37 37) u101 101),Z3009,Z3009⟩⟩,⟨⟨Z403,Z4199,Z403,Z403⟩,⟨(R u85 Z1506 85),Z5362,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2305,(R Z6226 u74 74),Z2305,Z2305⟩,⟨Z3177,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3177,Z3177⟩⟩,⟨⟨Z694,Z4773,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5603,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2462 48),Z6428,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3418,(R Z7702 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z1014,Z5057,Z1014,Z1014⟩,⟨(R u118 Z1962 118),Z5776,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2680,Z6652,Z2680,Z2680⟩,Z3642⟩⟩,⟨⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1363,Z5250,Z1363,Z1363⟩,⟨Z2193,Z6050,Z2193,Z2193⟩,⟨Z3043,(R (R Z7087 u37 37) u101 101),Z3043,Z3043⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4371,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5404,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2344,Z6286,Z2344,Z2344⟩,⟨(R Z3258 u119 119),(R (R Z7376 u37 37) u101 101),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z771,Z4831,Z771,Z771⟩,⟨(R (R Z1763 u66 66) u97 97),Z5666,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),(R Z6512 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3455,(R (R Z7770 u37 37) u101 101),Z3455,Z3455⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5075,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2025 u101 101),Z5832,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u55 Z2791 55),Z6741,(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3699⟩⟩,⟨⟨⟨Z304,Z4011,Z304,Z304⟩,⟨(R Z1409 u89 89),Z5271,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2229,Z6118,Z2229,Z2229⟩,⟨Z3080,(R (R Z7151 u37 37) u101 101),Z3080,Z3080⟩⟩,⟨⟨(R Z613 u74 74),Z4503,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1600 96),Z5528,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z6342,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3319,(R Z7513 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4910,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u67 Z1811 67),Z5700,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u113 Z2556 113),Z6562,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3510,Z7820,Z3510,Z3510⟩⟩,⟨⟨(R u118 Z1140 118),Z5137,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2064 112),Z5868,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u118 Z2879 118),Z6805,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4099,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1445 96),Z5312,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z6168,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3121,(R Z7212 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R Z641 u9 9),Z4683,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1643 96),Z5571,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),Z6392,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3352,(R (R Z7589 u37 37) u101 101),Z3352,Z3352⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4971,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1848,Z5738,Z1848,Z1848⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6604 u37 37) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3589⟩,⟨⟨(R u32 Z1219 32),Z5183,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2115,(R Z5964 u74 74),Z2115,Z2115⟩,⟨Z2979,Z6866,Z2979,Z2979⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29983 ok29983)
