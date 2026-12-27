import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s41910 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3293509) (lf 945840589646479386) (lf 2113542)) (node (lf 99517145063557) (lf 1144027565989544014) (lf 99517145063557) (lf 99517145063557)) (node (lf 14564270217) (lf 88520081440780) (lf 14564270217) (lf 14564270217)) (node (lf 581671) (lf 909804095509151756) (lf 581671) (lf 581671))) (node (node (lf 1207006483456327693) (lf 3416479) (lf 13556596774) (lf 1207006483456327693)) (node (lf 168229171806259) (lf 6641539521041959993372) (lf 168229171806259) (lf 168229171806259)) (node (lf 13893165199) (lf 11007172644) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 78068681326606) (lf 2007157) (lf 2007157))) (node (node (lf 115459056910483) (lf 981874339434151964) (lf 16375529588) (lf 115459056910483)) (node (lf 11585104751533025091610) (lf 6863008537417445982238) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65427317907479) (lf 129753177571436) (lf 65427317907479) (lf 65427317907479)) (node (lf 114852675792889672658419804) (lf 311316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6862900449933387776138) (lf 1116988376039227438) (lf 1126029657402949740) (lf 6862900449933387776138)) (node (lf 1564849) (lf 8855355989767643299894) (lf 1564849) (lf 1564849)) (node (lf 138003407855771) (lf 108860778528776) (lf 138003407855771) (lf 138003407855771)) (node (lf 3277079) (lf 82466727837718) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 90163309232164) (lf 1006706695)) (node (lf 10920724719606218145800) (lf 1117024659922944112) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8634004080183119200394) (lf 141296773791758) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 76973733199884) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 774708755769425936) (lf 107760058925094) (lf 7527046280383705464964)) (node (lf 1098981675520925860) (lf 9371720694350722990108) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948559) (lf 141303619682342) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982863572) (lf 882783596854001678) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10256777044238889312262) (lf 927831144039825438) (lf 945866977925742642) (lf 10256777044238889312262)) (node (lf 8389107765) (lf 8043708244528061857822) (lf 8389107765) (lf 8389107765)) (node (lf 999917878962077846) (lf 639585916427550728) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 14093889002893308837950) (lf 966676) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 85837127663781805736230924) (lf 900819991971561526) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 9371873833230728282170) (lf 1663171) (lf 1663171)) (node (lf 8389369885) (lf 7748515291257270468616) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 909809593067388950) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 137449960325156) (lf 22541666230281)) (node (lf 1062946280693858444) (lf 7379508356586416799760) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724082829) (lf 17247289364) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399415980) (lf 945832895481266188) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 113810124955787) (lf 734173610880778264) (lf 13288128562) (lf 113810124955787)) (node (lf 104465954168982) (lf 9150422815860589019164) (lf 104465954168982) (lf 104465954168982)) (node (lf 118211795902611) (lf 17249026170) (lf 118211795902611) (lf 118211795902611)) (node (lf 113643749955258445950812216) (lf 9002956941965119864846) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13745439023113) (lf 918826693899681832) (lf 891820486278299716) (lf 13745439023113)) (node (lf 4228341815) (lf 9371765739143089799212) (lf 4228341815) (lf 4228341815)) (node (lf 14564384921) (lf 891787497707831304) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 945864778902454292) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550798358) (lf 963872585778118714) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 954873085387358340) (lf 9298276018015710412876) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14967038159) (lf 78074720927756) (lf 14967038159) (lf 14967038159)) (node (lf 3522857) (lf 9002920917566147346454) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900803498022609028) (lf 3277173) (lf 891802894092255268) (lf 900803498022609028)) (node (lf 3288670225) (lf 9371720692151699734552) (lf 3288670225) (lf 3288670225)) (node (lf 100948774286038799349235726) (lf 1157509776696098838) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657395039200706640) (lf 675618012786769934) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 82209907429036952849072136) (lf 1134996726496591896) (lf 129755660517446) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 9298140883638609985564) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400518164) (lf 141300398473284) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204713140459) (lf 10334978068) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 50031738724379) (lf 963864889196724268) (lf 8707809067571555745862) (lf 50031738724379)) (node (lf 17114325175) (lf 9372026949020989390894) (lf 17114325175) (lf 17114325175)) (node (lf 52232909840411) (lf 738665108229881864) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 6051225692985136201750) (lf 3178765) (lf 3178765))) (node (node (lf 270367) (lf 1144024267454660680) (lf 270367) (lf 270367)) (node (lf 12101460473106039095304) (lf 88520082333708) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827025) (lf 1098955282677137420) (lf 1827025) (lf 1827025)) (node (lf 3359035) (lf 945840589646381082) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3539273) (lf 1125984577425653786) (lf 1204363)) (node (lf 810742502000967812) (lf 1117009266760155220) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1486237360290627659) (lf 1157507577001721868) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16711753897) (lf 9395650572) (lf 16711753897) (lf 16711753897))) (node (node (lf 112709673787531) (lf 3539325) (lf 966694) (lf 112709673787531)) (node (lf 64324987412517) (lf 7600770212876601507868) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465229) (lf 1098968479837356068) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 1098956382188912654) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 1134996726765027356) (lf 909834881834975282) (lf 46732801187861)) (node (lf 137451705696443) (lf 7527109338470707314718) (lf 137451705696443) (lf 137451705696443)) (node (lf 103367511432038939215052822) (lf 630578715964833800) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792886373586534460) (lf 111055640772628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8043618171440365453450) (lf 837768497676632116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548465) (lf 8043735279319965663286) (lf 1548465) (lf 1548465)) (node (lf 1126021967331868826) (lf 134149546344456) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3473689) (lf 945838390623125526) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1543626759) (lf 3293523) (lf 945846087204519972) (lf 1543626759)) (node (lf 12416524425) (lf 1135043456478969976) (lf 12416524425) (lf 12416524425)) (node (lf 44535388921925) (lf 141296773939214) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 8707745985290935238668) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 837759150552727568) (lf 1126008766681628710) (lf 1171471)) (node (lf 65424767508519) (lf 6862999529118679597084) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432081) (lf 2105394) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982617780) (lf 1098956382189010958) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118207768879251) (lf 981874339568369694) (lf 1126010965704917042) (lf 118207768879251)) (node (lf 12685107381) (lf 9298140884738121613342) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 7305550239107557474312) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118423230) (lf 111055640870932) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 846764701413228684) (lf 954863187500105782) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1459212463857270853) (lf 9298140900131284402234) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 7748524298456525225992) (lf 8523604059) (lf 8523604059)) (node (lf 3490079) (lf 82471291338774) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152083120300038) (lf 3514795) (lf 945846087204618276) (lf 9740205152083120300038)) (node (lf 1433647) (lf 9371846788543219826704) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 108862456250388) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734827) (lf 78067875872782) (lf 17114734827) (lf 17114734827))) (node (node (lf 927828394321764490) (lf 810737553325326360) (lf 16375513138) (lf 927828394321764490)) (node (lf 3825655849) (lf 7822338307344378200092) (lf 3825655849) (lf 3825655849)) (node (lf 8043744303020015894674) (lf 141303082745906) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114361) (lf 82465922400276) (lf 16712114361) (lf 16712114361))) (node (node (lf 84628054252200188107210760) (lf 1080956280485314600) (lf 9224281871739832057924) (lf 84628054252200188107210760)) (node (lf 4228309039) (lf 9371864818334892130348) (lf 4228309039) (lf 4228309039)) (node (lf 16711885001) (lf 6051207670890045292552) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 1126008766681628692) (lf 3318163) (lf 3318163))) (node (node (lf 105014032031895) (lf 1116994973108994106) (lf 105014032031895) (lf 105014032031895)) (node (lf 5302198343) (lf 9372081009808703979598) (lf 5302198343) (lf 5302198343)) (node (lf 14966972575) (lf 7453124193896525578252) (lf 14966972575) (lf 14966972575)) (node (lf 3506477) (lf 1098960780370280470) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597722763) (lf 3408249) (lf 909817292601770020) (lf 9597722763)) (node (lf 11879702697) (lf 7896026202248525037592) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 141297310908438) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188794928) (lf 7748308128972945932302) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 114908697059469) (lf 756694358065217564) (lf 115462277578826) (lf 114908697059469)) (node (lf 12416524441) (lf 9372080982320913285148) (lf 12416524441) (lf 12416524441)) (node (lf 134704738771141) (lf 1157559257941311558) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204578857179) (lf 84670314397716) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1270064576834289691) (lf 1135001675037114412) (lf 9003074066341757288518) (lf 1270064576834289691)) (node (lf 9371806279240076607646) (lf 7822257255745224917044) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626072694811) (lf 738665113598590984) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211535) (lf 7231817313704694988822) (lf 3211535) (lf 3211535))) (node (node (lf 1319071) (lf 981896879892283468) (lf 1319071) (lf 1319071)) (node (lf 13490512069) (lf 137449759055994) (lf 13490512069) (lf 13490512069)) (node (lf 2105561) (lf 675616917838544908) (lf 2105561) (lf 2105561)) (node (lf 3350935) (lf 1125984577425555482) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 882790197279359002) (lf 1597587)) (node (lf 2751782919) (lf 1080981569252753494) (lf 2751782919) (lf 2751782919)) (node (lf 120410416455883) (lf 17248124940) (lf 120410416455883) (lf 120410416455883)) (node (lf 16644636840) (lf 115458116829196) (lf 16644636840) (lf 16644636840))) (node (node (lf 95118293082253) (lf 3441023) (lf 111055640870950) (lf 95118293082253)) (node (lf 93091568025198314593337380) (lf 9150296715071022415900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 1056806) (lf 5436448841) (lf 5436448841)) (node (lf 1675407238955171892) (lf 107761669537806) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1237015) (lf 783715955963707422) (lf 107760058925106) (lf 1237015)) (node (lf 137451705688218) (lf 8043618172535514284062) (lf 137451705688218) (lf 137451705688218)) (node (lf 122609976631495) (lf 630578717978099720) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609606975724) (lf 7919157268) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537051025429) (lf 954862087988478004) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515681) (lf 9372026953419035902006) (lf 1515681) (lf 1515681)) (node (lf 6241869901) (lf 891787497708077064) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 10066739222) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764917767) (lf 3539285) (lf 1125990074983694372) (lf 4764917767)) (node (lf 59926403915789) (lf 9371630615761105649680) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458688525) (lf 1062938032275816462) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507057873101) (lf 7748524300655548481548) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43433863667727) (lf 954852740864573456) (lf 111058593857574) (lf 43433863667727)) (node (lf 65424633258007) (lf 8043600157037493141532) (lf 65424633258007) (lf 65424633258007)) (node (lf 8855378520966094717072) (lf 17248632906) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121147447) (lf 882783600209592334) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615985488019) (lf 1134996726899245086) (lf 1099008059235991602) (lf 100615985488019)) (node (lf 12685058221) (lf 9371765736944066543656) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 639585921796259848) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 7919255572) (lf 1056889) (lf 1056889))) (node (node (lf 34636696870935) (lf 1116992774085738550) (lf 34636696870935) (lf 34636696870935)) (node (lf 178126521466949) (lf 9372026963314640552008) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376054815) (lf 7748542312855034740744) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 7748515298953851863062) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110510650499205) (lf 3375473) (lf 7305793448880598712356) (lf 110510650499205)) (node (lf 104465417232526) (lf 9372080975723843518480) (lf 104465417232526) (lf 104465417232526)) (node (lf 1062963875027697860) (lf 115454224113684) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114734767) (lf 909805195020632078) (lf 17114734767) (lf 17114734767))) (node (node (lf 1187857) (lf 900809545872900120) (lf 111063828348996) (lf 1187857)) (node (lf 3825639449) (lf 8043708243428550230044) (lf 3825639449) (lf 3825639449)) (node (lf 1744981) (lf 1157533969039278148) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 891795194289242132) (lf 2056315) (lf 2056315))) (node (node (lf 828750302635278472) (lf 783720904101576748) (lf 9224317900536851087428) (lf 828750302635278472)) (node (lf 8523341871) (lf 9371927868729675431980) (lf 8523341871) (lf 8523341871)) (node (lf 1794139) (lf 7231799291609604079624) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 1062964968028782612) (lf 3449251) (lf 3449251))) (node (node (lf 122608365592731) (lf 918844288233209928) (lf 122608365592731) (lf 122608365592731)) (node (lf 118211393167559) (lf 9372026971011221946454) (lf 118211393167559) (lf 118211393167559)) (node (lf 778321) (lf 738667307118788620) (lf 778321) (lf 778321)) (node (lf 3162419) (lf 738675004639838234) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13624270987) (lf 3506553) (lf 9224317882944665042980) (lf 13624270987)) (node (lf 11879686289) (lf 9371864807339775852568) (lf 11879686289) (lf 11879686289)) (node (lf 122609439695047) (lf 10805788698) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974481) (lf 7305604285601620901902) (lf 1974481) (lf 1974481))) (node (node (lf 114908697043081) (lf 819744752848519196) (lf 137452510462026) (lf 114908697043081)) (node (lf 1531963) (lf 8043555122140730982430) (lf 1531963) (lf 1531963)) (node (lf 134154714497220) (lf 1126010968322555978) (lf 134154714497220) (lf 134154714497220)) (node (lf 9372081034555501002938) (lf 882795691481792532) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 102814874558611) (lf 837765199141748782) (lf 9224471024023693590598) (lf 102814874558611)) (node (lf 1056831) (lf 9150539922645040398388) (lf 1056831) (lf 1056831)) (node (lf 122610245066955) (lf 891787497707978760) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440913) (lf 738672805616582678) (lf 3440913) (lf 3440913))) (node (node (lf 1351843) (lf 1144026466477916236) (lf 1351843) (lf 1351843)) (node (lf 14564270279) (lf 141296371138568) (lf 14564270279) (lf 14564270279)) (node (lf 1153043564894748832) (lf 738667308058443788) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3473729) (lf 111061009776666) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 13221568645) (lf 3490125) (lf 891797396534116378) (lf 13221568645)) (node (lf 26940786663461) (lf 1080983768276009050) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221707) (lf 1157554856002420748) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906726091) (lf 891789696731332620) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093893) (lf 734170311808974864) (lf 909834881834975270) (lf 112710479093893)) (node (lf 1098981675520925860) (lf 8043537106642709839900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5436416017) (lf 115459526115366) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 129751902421006) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832447000599) (lf 878304192522305566) (lf 1062958370958917682) (lf 47832447000599)) (node (lf 4094124061) (lf 9371783745845017919518) (lf 4094124061) (lf 4094124061)) (node (lf 999917878962176198) (lf 9224002615577585745928) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2089087) (lf 13288128532) (lf 2089087) (lf 2089087))) (node (node (lf 85835946946058649289785356) (lf 1116991674574110772) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105505) (lf 8043699252721969889338) (lf 2105505) (lf 2105505)) (node (lf 8389369941) (lf 74774709944328) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 10067296278) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541129293831) (lf 3359067) (lf 111061680865316) (lf 22541129293831)) (node (lf 130303739076749) (lf 9371648630159615164432) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1125988427059118094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 7748542315054057996300) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938927759) (lf 1116982327450206224) (lf 1126015363751493670) (lf 96217938927759)) (node (lf 104465954168982) (lf 7600896313666168111132) (lf 104465954168982) (lf 104465954168982)) (node (lf 185823237144659) (lf 1319030) (lf 185823237144659) (lf 185823237144659)) (node (lf 7986667575) (lf 891790799464349710) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191877664914) (lf 810740302842593320) (lf 7453376426261984362564) (lf 963857191877664914)) (node (lf 16980091053) (lf 6862999537914772619308) (lf 16980091053) (lf 16980091053)) (node (lf 8120901657) (lf 74769340989448) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 945863679390810132) (lf 2105593) (lf 2105593))) (node (node (lf 52231030431771) (lf 900822190994817082) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747289221) (lf 8855419052257054507084) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070935) (lf 1125974681821560840) (lf 14967070935) (lf 14967070935)) (node (lf 3309863) (lf 7453376400973216923670) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 882795694837497892) (lf 110511187435657)) (node (lf 7583703087) (lf 9371648634557661675544) (lf 7583703087) (lf 7583703087)) (node (lf 1062963875027648652) (lf 134151224066068) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139654084772014) (lf 78073244581902) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 44531361882121) (lf 963859940656201752) (lf 13154304068) (lf 44531361882121)) (node (lf 8120639513) (lf 8043744272225569259548) (lf 8120639513) (lf 8120639513)) (node (lf 48933972254741) (lf 1157554859760517188) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827243499579) (lf 1098960780235292692) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 972878685320454280) (lf 900814494413422636) (lf 8707773038774536716358) (lf 972878685320454280)) (node (lf 12819325087) (lf 8043618181331607306286) (lf 12819325087) (lf 12819325087)) (node (lf 51133398212635) (lf 675614718815289352) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 129750291808276) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104918) (lf 981894680869027912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117661570228418) (lf 9372081016405773746266) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056857) (lf 891789696731086860) (lf 1056857) (lf 1056857)) (node (lf 3391797) (lf 9224110711864247484442) (lf 3391797) (lf 3391797)))) (node (node (node (lf 24740957921293) (lf 3244411) (lf 1125990074984349732) (lf 24740957921293)) (node (lf 16174686353) (lf 9372080980121890029592) (lf 16174686353) (lf 16174686353)) (node (lf 122609439694991) (lf 141297579900954) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846332147) (lf 90169483231246) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252833928) (lf 918823944650850332) (lf 137453047332946) (lf 7674638256168252833928)) (node (lf 67624193450011) (lf 6715425577628246376478) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232641470487) (lf 1098993766457311314) (lf 52232641470487) (lf 52232641470487)) (node (lf 2072701) (lf 1062939679260966932) (lf 2072701) (lf 2072701))) (node (node (lf 120407194820755) (lf 954858789453594670) (lf 1126010965705277514) (lf 120407194820755)) (node (lf 1056825) (lf 8043618185729653817398) (lf 1056825) (lf 1056825)) (node (lf 122610245001371) (lf 74774709846024) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 7748371183765775745046) (lf 3178773) (lf 3178773))) (node (node (lf 160531650773029) (lf 981897979403911246) (lf 160531650773029) (lf 160531650773029)) (node (lf 14564270277) (lf 1098966828892192776) (lf 14564270277) (lf 14564270277)) (node (lf 1597603) (lf 9395552268) (lf 1597603) (lf 1597603)) (node (lf 3178821) (lf 137449289236506) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 1138821) (lf 3342661) (lf 1062934181702942746) (lf 1138821)) (node (lf 99517413499013) (lf 963886879429279828) (lf 99517413499013) (lf 99517413499013)) (node (lf 7969930299079227113608) (lf 76974471151628) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712081609) (lf 945832893064986636) (lf 16712081609) (lf 16712081609))) (node (node (lf 1207006484530069517) (lf 3441021) (lf 14093533222) (lf 1207006484530069517)) (node (lf 1482805) (lf 6862900449926877265948) (lf 1482805) (lf 1482805)) (node (lf 14966972559) (lf 17248321572) (lf 14966972559) (lf 14966972559)) (node (lf 68727597867093) (lf 909805195020779534) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004497941) (lf 981891931620196380) (lf 137455329034356) (lf 29139004497941)) (node (lf 138001394393243) (lf 8043600158137004769310) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426780905495) (lf 141303082827884) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672658419772) (lf 3355754516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043492070650799079562) (lf 1135002774548742190) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564833) (lf 9298077847537477845046) (lf 1564833) (lf 1564833)) (node (lf 138003407790235) (lf 111059801817096) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375385) (lf 882787994900414486) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1543577607) (lf 3162451) (lf 882795691481808932) (lf 1543577607)) (node (lf 10920724719606218129416) (lf 1135039058432458864) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634058123378647646346) (lf 1157509776159227918) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930637) (lf 7305793435686459179020) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980976582794) (lf 783715955024183312) (lf 945864778902454310) (lf 7527046286980976582794)) (node (lf 1499191) (lf 6862972507520915324956) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 17247944742) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863540) (lf 891790796242960398) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10256777044239291965446) (lf 954852741804097566) (lf 1062960569982206002) (lf 10256777044239291965446)) (node (lf 4094009373) (lf 8043735266125826129950) (lf 4094009373) (lf 4094009373)) (node (lf 999917328870719638) (lf 78074452492296) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114816735) (lf 16778215444) (lf 17114816735) (lf 17114816735))) (node (node (lf 103914386186381) (lf 918834390481076278) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 8043735281518988918842) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 8707745983091911983112) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 945838390623223830) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 882795691481907236) (lf 40133852274697)) (node (lf 1062952877965025420) (lf 9371765723749927010320) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130305886871749) (lf 270356) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218401956012) (lf 1062926485793112076) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 113811198697611) (lf 756694357796782104) (lf 13556596786) (lf 113811198697611)) (node (lf 12752183446) (lf 9297996768450533867548) (lf 12752183446) (lf 12752183446)) (node (lf 120410819158163) (lf 141300398063666) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710259286072) (lf 945833994992893966) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 84626873552489231146975240) (lf 927833893154439208) (lf 9224263857341322543172) (lf 84626873552489231146975240)) (node (lf 4228341807) (lf 8043618180232095678508) (lf 4228341807) (lf 4228341807)) (node (lf 14564368585) (lf 945830694041583624) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 1062958370958917652) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614550798350) (lf 981886984287633466) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 954875284410613892) (lf 9372062994310682837068) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 17114587351) (lf 639588116256112652) (lf 17114587351) (lf 17114587351)) (node (lf 3375405) (lf 909809596020375574) (lf 3375405) (lf 3375405)))) (node (node (node (lf 900812294115631236) (lf 3309941) (lf 9224263839749136498724) (lf 900812294115631236)) (node (lf 7583703081) (lf 6715425574329711493144) (lf 7583703081) (lf 7583703081)) (node (lf 12322848423588720623630) (lf 141297310810134) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1657395039200706608) (lf 7231799294908138962958) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 82209907429036952849055752) (lf 1144003925751349272) (lf 134153707094086) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 9371927859933582409756) (lf 12416622761) (lf 12416622761)) (node (lf 119311307530437) (lf 1126007669787672644) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204713140443) (lf 891797393312530452) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 50031738740763) (lf 981879287706239020) (lf 9002956972751445442630) (lf 50031738740763)) (node (lf 12819226783) (lf 9372080992216517935150) (lf 12819226783) (lf 12819226783)) (node (lf 67626341195803) (lf 738665109035188232) (lf 67626341195803) (lf 67626341195803)) (node (lf 3244301) (lf 693636808537489430) (lf 3244301) (lf 3244301))) (node (node (lf 270365) (lf 927853684363739212) (lf 270365) (lf 270365)) (node (lf 12101460473106039078920) (lf 88520216551438) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105567) (lf 76973732954124) (lf 2105567) (lf 2105567)) (node (lf 3391803) (lf 1062934181702844442) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3162443) (lf 7305793443383040573466) (lf 1335435)) (node (lf 30239724216359) (lf 1135023665269669972) (lf 30239724216359) (lf 30239724216359)) (node (lf 181424653697099) (lf 738678858970333196) (lf 181424653697099) (lf 181424653697099)) (node (lf 16644964552) (lf 107761535320076) (lf 16644964552) (lf 16644964552))) (node (node (lf 95118293049483) (lf 3359103) (lf 16778215462) (lf 95118293049483)) (node (lf 64324987412501) (lf 7822131141761518780444) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465225) (lf 90167872618529) (lf 5436465225) (lf 5436465225)) (node (lf 1675407239156768852) (lf 78073244729358) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1243022086335823893) (lf 1144003926019784732) (lf 945863679390810162) (lf 1243022086335823893)) (node (lf 1126004373065261210) (lf 7600896314765679738910) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 119311441748167) (lf 6051162634893771505672) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245805) (lf 115454224154644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618172539877081226) (lf 900818892459933748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548449) (lf 9371900852629469298742) (lf 1548449) (lf 1548449)) (node (lf 1126021967331803290) (lf 9127772168) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3490073) (lf 1062931982679588886) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3342675) (lf 1062939679260983332) (lf 2617368583)) (node (lf 828759099802157192) (lf 1144050655733727352) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 51132458688581) (lf 945833992576573454) (lf 51132458688581) (lf 51132458688581)) (node (lf 1639378441600868396) (lf 882782500697964556) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 25840603766799) (lf 900809545336029200) (lf 945866977925742630) (lf 25840603766799)) (node (lf 34638307680295) (lf 8043591149838238384156) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948553) (lf 17248583748) (lf 16174948553) (lf 16174948553)) (node (lf 8523817079) (lf 7453367389375915655182) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615985504407) (lf 981891931754414110) (lf 1098993765584617522) (lf 100615985504407)) (node (lf 12685107373) (lf 9371927861033094037534) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 7453124191697502322696) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 115454224252948) (lf 2105473) (lf 2105473))) (node (node (lf 103364831715468) (lf 963870386754863158) (lf 103364831715468) (lf 103364831715468)) (node (lf 1459212463857270853) (lf 9371927876426256826426) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 8707754990291166740488) (lf 6376087583) (lf 6376087583)) (node (lf 3522847) (lf 1125982378402398230) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152083657170950) (lf 3539297) (lf 1062939679261081636) (lf 9740205152083657170950)) (node (lf 11142112670088899641358) (lf 9371864802941729341456) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912724033677) (lf 141300532297748) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175161551) (lf 9529622542) (lf 16175161551) (lf 16175161551))) (node (node (lf 927837190414786698) (lf 819744752580083736) (lf 966706) (lf 927837190414786698)) (node (lf 3825655833) (lf 8043699236229295472668) (lf 3825655833) (lf 3825655833)) (node (lf 8929188018558074372242) (lf 141303619682354) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641107641) (lf 10066509844) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84628054252200188107194376) (lf 1116985077504344104) (lf 8707809066472044118084) (lf 84628054252200188107194376)) (node (lf 4228309023) (lf 9298113870836938735660) (lf 4228309023) (lf 4228309023)) (node (lf 14564270233) (lf 675614713446580232) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 1062960569982205972) (lf 3326211) (lf 3326211))) (node (node (lf 122606218076311) (lf 1135009371618508858) (lf 122606218076311) (lf 122606218076311)) (node (lf 5839069255) (lf 9372026969911710318676) (lf 5839069255) (lf 5839069255)) (node (lf 17114587295) (lf 7748272099076415275020) (lf 17114587295) (lf 17114587295)) (node (lf 3522861) (lf 1125982378402955286) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10403029131) (lf 3424633) (lf 9224281854147646013476) (lf 10403029131)) (node (lf 11879702673) (lf 9371765728147973521432) (lf 11879702673) (lf 11879702673)) (node (lf 14027448519) (lf 1157554856673509398) (lf 14027448519) (lf 14027448519)) (node (lf 1974509) (lf 675618017350172686) (lf 1974509) (lf 1974509))) (node (node (lf 114908697059465) (lf 774708756574732316) (lf 129755928952906) (lf 114908697059465)) (node (lf 16711622825) (lf 6862945487022662680606) (lf 16711622825) (lf 16711622825)) (node (lf 1098997070630109380) (lf 141300532691014) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204578660539) (lf 90162503909396) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 87421711769747) (lf 1144008874291871788) (lf 1062958371630317638) (lf 87421711769747)) (node (lf 516157) (lf 8043618184630142189620) (lf 516157) (lf 516157)) (node (lf 67626072629275) (lf 9127116808) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244303) (lf 7305604289999667413014) (lf 3244303) (lf 3244303))) (node (node (lf 1319069) (lf 1080976071694614604) (lf 1319069) (lf 1319069)) (node (lf 110514274869385) (lf 725156514947497992) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777825) (lf 6051225687487578062860) (lf 1777825) (lf 1777825)) (node (lf 3375425) (lf 10335174682) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 873787397950750852) (lf 3342667) (lf 9224254827052323602458) (lf 873787397950750852)) (node (lf 3691307015) (lf 1117010366271782998) (lf 3691307015) (lf 3691307015)) (node (lf 129206509478091) (lf 882794047046451212) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549610152) (lf 129751768203276) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 112710479126669) (lf 3473791) (lf 115454224252966) (lf 112710479126669)) (node (lf 93091568025198314593337364) (lf 9297870667660967264284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965261) (lf 2105382) (lf 7583965261) (lf 7583965261)) (node (lf 139104664576213) (lf 108861181181966) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 17044108140551) (lf 810737553727979550) (lf 1126007667169984562) (lf 17044108140551)) (node (lf 1548349) (lf 8855274911780210950174) (lf 1548349) (lf 1548349)) (node (lf 122609976631447) (lf 7748263089678137262088) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153060609606975676) (lf 137447141064724) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51129237069845) (lf 963869287243235380) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105529) (lf 9372062982216054931510) (lf 2105529) (lf 2105529)) (node (lf 8389369947) (lf 909801896485994504) (lf 8389369947) (lf 8389369947)) (node (lf 3293467) (lf 108861718052886) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 11006263332) (lf 4765048839)) (node (lf 11068532865974057410572) (lf 5829873768000938803216) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928551710733) (lf 1157554856136638478) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 8707754992490189996044) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961593097067841052678) (lf 963859940119330832) (lf 1126010965704917030) (lf 9961593097067841052678)) (node (lf 65425170161703) (lf 9371765730346996776988) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 17248911468) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 7453376396575170412558) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118208171532435) (lf 1144003926154002462) (lf 1126029657402867762) (lf 118208171532435)) (node (lf 12685058205) (lf 8043618178033072422952) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 9224011622776840503304) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 137447141163028) (lf 1056881) (lf 1056881))) (node (node (lf 52228882915351) (lf 1135007172595253302) (lf 52228882915351) (lf 52228882915351)) (node (lf 117111747322053) (lf 9372081006510169096264) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 9002920909869565952008) (lf 8523604047) (lf 8523604047)) (node (lf 3309861) (lf 9002893895968383074326) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92919001325701) (lf 3408241) (lf 7453367401470543560740) (lf 92919001325701)) (node (lf 1450033) (lf 5829873772398985314328) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 141301337702420) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16174932143) (lf 945833992576466958) (lf 16174932143) (lf 16174932143))) (node (node (lf 9346855575561) (lf 918823944382414872) (lf 115461874925636) (lf 9346855575561)) (node (lf 8120639541) (lf 8043735265026314502172) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158341) (lf 945863679390810145) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827377979483) (lf 909809593067159572) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 972865490711134344) (lf 810742501865848876) (lf 9003074065242245660740) (lf 972865490711134344)) (node (lf 8523341855) (lf 9372026947921477763116) (lf 8523341855) (lf 8523341855)) (node (lf 51133398278219) (lf 7305586267904576503816) (lf 51133398278219) (lf 51133398278219)) (node (lf 3482023) (lf 1098993765584617492) (lf 3482023) (lf 3482023))) (node (node (lf 122606218043535) (lf 927851485340483656) (lf 122606218043535) (lf 122606218043535)) (node (lf 963883583378350274) (lf 9372062999808240975958) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761945) (lf 76968364245004) (lf 761945) (lf 761945)) (node (lf 3277107) (lf 7231862351899992031258) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624369291) (lf 3539321) (lf 9003074047650059616292) (lf 13624369291)) (node (lf 16174686381) (lf 9371909843336049639448) (lf 16174686381) (lf 16174686381)) (node (lf 13893198023) (lf 17248239642) (lf 13893198023) (lf 13893198023)) (node (lf 1974449) (lf 7453178238191565750286) (lf 1974449) (lf 1974449))) (node (node (lf 7674566190327676371080) (lf 837759151358033948) (lf 129756465823826) (lf 7674566190327676371080)) (node (lf 33539064487963) (lf 9371720695450234617886) (lf 33539064487963) (lf 33539064487963)) (node (lf 134154915848388) (lf 1157562556744679498) (lf 134154915848388) (lf 134154915848388)) (node (lf 9372081034554964132026) (lf 891802890870751252) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120407060603027) (lf 900815593925050414) (lf 1126008766682021958) (lf 120407060603027)) (node (lf 499769) (lf 9298113875234985246772) (lf 499769) (lf 499769)) (node (lf 138003676356819) (lf 945830694041731080) (lf 138003676356819) (lf 138003676356819)) (node (lf 3457297) (lf 7231862349700968775702) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 1144026468625399884) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 1157532865501102088) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 8707601870102859120652) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 115459056353306) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 11074117765) (lf 3359055) (lf 9224263834251578359834) (lf 11074117765)) (node (lf 31338833174565) (lf 1117012565295038554) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206375243915) (lf 1098966829160628236) (lf 129206375243915) (lf 129206375243915)) (node (lf 2056427) (lf 909804095509250060) (lf 2056427) (lf 2056427))) (node (node (lf 112711552966797) (lf 734172510832263184) (lf 945863679390810150) (lf 112711552966797)) (node (lf 134153036562613) (lf 6862963500321660567580) (lf 134153036562613) (lf 134153036562613)) (node (lf 7583965201) (lf 141301337702438) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 134149948997646) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30238650327047) (lf 900809546275553310) (lf 1098987168514752562) (lf 30238650327047)) (node (lf 8389107771) (lf 8043681222930297585694) (lf 8389107771) (lf 8389107771)) (node (lf 8191327264458147414166) (lf 5534662808028219293704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243728991) (lf 13556596756) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 85837127537679366701088780) (lf 1135006073083625524) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9445588753034933305504) (lf 9298077849736501100602) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820701) (lf 1125974681821003784) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 137449020801046) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666164743) (lf 3391835) (lf 115459727441956) (lf 22541666164743)) (node (lf 130304812884109) (lf 6862900443329807499280) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 1157562552718147598) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 909804098462236684) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124972175) (lf 1134996725959720976) (lf 134148338384934) (lf 113810124972175)) (node (lf 12752191671) (lf 7822257242551085383708) (lf 12752191671) (lf 12752191671)) (node (lf 185823505580115) (lf 2105462) (lf 185823505580115) (lf 185823505580115)) (node (lf 2039929) (lf 7748542316153569624078) (lf 2039929) (lf 2039929))) (node (node (lf 963870386017198226) (lf 819747502097350696) (lf 7748524331441874059332) (lf 963870386017198226)) (node (lf 16980091037) (lf 7822230229749414133804) (lf 16980091037) (lf 16980091037)) (node (lf 14564384981) (lf 9126969352) (lf 14564384981) (lf 14564384981)) (node (lf 2105585) (lf 1098986069003108372) (lf 2105585) (lf 2105585))) (node (node (lf 34636696838159) (lf 918836589504331834) (lf 34636696838159) (lf 34636696838159)) (node (lf 954875284611965122) (lf 9298140910026889052236) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070927) (lf 639588114242846732) (lf 14967070927) (lf 14967070927)) (node (lf 3424553) (lf 7748524306153106620438) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261177481) (lf 3506545) (lf 9224254832549881741348) (lf 110512261177481)) (node (lf 3288703017) (lf 6641539518842936737816) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 141303619682324) (lf 1695823) (lf 1695823)) (node (lf 131957100495022) (lf 1125977980355641358) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 82208726765350394861289480) (lf 981874339165716504) (lf 137452107808836) (lf 82208726765350394861289480)) (node (lf 12416639157) (lf 9371909845535072895004) (lf 12416639157) (lf 12416639157)) (node (lf 64327135043605) (lf 1098986069003108385) (lf 64327135043605) (lf 64327135043605)) (node (lf 1702428837122097210) (lf 82471291109396) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1269787) (lf 918828892922937388) (lf 9002920943954426413126) (lf 1269787)) (node (lf 17114325179) (lf 9297996778346138517550) (lf 17114325179) (lf 17114325179)) (node (lf 67626206978075) (lf 693629111956094984) (lf 67626206978075) (lf 67626206978075)) (node (lf 3178761) (lf 134148338384916) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104910) (lf 1080973872671359048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 9372063014101892137072) (lf 1646665) (lf 1646665)) (node (lf 1056849) (lf 909804095509004300) (lf 1056849) (lf 1056849)) (node (lf 3424565) (lf 10335076378) (lf 3424565) (lf 3424565)))) (node (node (node (lf 42333143965709) (lf 3277179) (lf 409638) (lf 42333143965709)) (node (lf 32439284441139) (lf 6198817663272125448220) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893197967) (lf 1157562553523453978) (lf 13893197967) (lf 13893197967)) (node (lf 16443662547) (lf 7453223274187839537166) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403111059) (lf 927831143905607708) (lf 134156257230956) (lf 10403111059)) (node (lf 67623924949019) (lf 6862999530218191224862) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426781003847) (lf 141301337997394) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727732084845) (lf 1098968476816801812) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 102815008776331) (lf 963865988708352046) (lf 1098993765719113810) (lf 102815008776331)) (node (lf 96718788214909369626001440) (lf 9297996782744185028662) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356763) (lf 1125974681820905480) (lf 138003676356763) (lf 138003676356763)) (node (lf 3277077) (lf 9002749780780306956310) (lf 3277077) (lf 3277077))) (node (node (lf 160532187643941) (lf 1080977171206242382) (lf 160532187643941) (lf 160532187643941)) (node (lf 119310502109321) (lf 1157559253780561928) (lf 119310502109321) (lf 119310502109321)) (node (lf 133056612024482) (lf 76969169698828) (lf 133056612024482) (lf 133056612024482)) (node (lf 3195205) (lf 882790193923768346) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 1204357) (lf 3424585) (lf 1098962979258777626) (lf 1204357)) (node (lf 774711505958748292) (lf 981901277938794580) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663051) (lf 141296639574028) (lf 1663051) (lf 1663051)) (node (lf 16712081577) (lf 1062926485121449996) (lf 16712081577) (lf 16712081577))) (node (node (lf 1207006484530167821) (lf 3473789) (lf 15838576678) (lf 1207006484530167821)) (node (lf 33538661834789) (lf 7379409283991684235292) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191291231262545068174) (lf 1157533966891794468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 945833992576614414) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190542357) (lf 1080953531236483100) (lf 16778215542) (lf 46731190542357)) (node (lf 138001528610971) (lf 9371765731446508404766) (lf 138001528610971) (lf 138001528610971)) (node (lf 103366625961301253300994070) (lf 1126029660020228204) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852675792889672658288700) (lf 107756703236116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618172539944263826) (lf 1144009973803499566) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 2105535) (lf 9371864823832450269238) (lf 2105535) (lf 2105535)) (node (lf 1126021967331868874) (lf 115457848393736) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408153) (lf 891795194289373206) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 891802890870767652) (lf 2617319431)) (node (lf 11342749833) (lf 1144046257687216240) (lf 11342749833) (lf 11342749833)) (node (lf 8634058124478159274122) (lf 738678859104550926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 7453367388276404027404) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046286980775231620) (lf 810737552788455440) (lf 1098987168514752550) (lf 7527046286980775231620)) (node (lf 31339772796967) (lf 8043564128240474112028) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432137) (lf 141304022384678) (lf 14027432137) (lf 14027432137)) (node (lf 1117027414004367540) (lf 909805195020877838) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 87421443301523) (lf 954870333990141982) (lf 1098989367538040882) (lf 87421443301523)) (node (lf 8389107757) (lf 8855419026968287068190) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 639585917232857096) (lf 1777753) (lf 1777753)) (node (lf 17114816703) (lf 107756703334420) (lf 17114816703) (lf 17114816703))) (node (node (lf 87971467575436) (lf 927841589735833654) (lf 87971467575436) (lf 87971467575436)) (node (lf 1613893) (lf 8855419042361449857082) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 882780301674709000) (lf 6376087639) (lf 6376087639)) (node (lf 3440927) (lf 1062931982679687190) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 891802890870865956) (lf 40134926016521)) (node (lf 1062952877763625100) (lf 8043618164838932889616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 10804936724) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930401964) (lf 9224434963340837355532) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 113811198828687) (lf 774708756306296856) (lf 14093533234) (lf 113811198828687)) (node (lf 1515577) (lf 9371783744745506291740) (lf 1515577) (lf 1515577)) (node (lf 133605092909203) (lf 141301337702450) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710125068344) (lf 1098956382323769358) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 84628054144109948558278664) (lf 963862690173468712) (lf 7748542345840383574084) (lf 84628054144109948558278664)) (node (lf 4228341791) (lf 9371783753541599313964) (lf 4228341791) (lf 4228341791)) (node (lf 16711885013) (lf 1098953083653881864) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 1098987168514752532) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550765582) (lf 981891933633462330) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 9372081008709192351820) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 7231763265011608305676) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 9002956946363166375958) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900812294652502148) (lf 3252619) (lf 7748542328248197529636) (lf 900812294652502148)) (node (lf 7583703057) (lf 7822230218754297856024) (lf 7583703057) (lf 7583703057)) (node (lf 12322848423588720590862) (lf 10067386390) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161132188794928) (lf 7305586271203111387150) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 79724190736521) (lf 734173611149213724) (lf 13288521798) (lf 79724190736521)) (node (lf 12416622745) (lf 9372026939125384740892) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771155) (lf 1157540566243360838) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204713140411) (lf 909811792090447892) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1270064574955225115) (lf 1080958479508570156) (lf 945864781318471750) (lf 1270064574955225115)) (node (lf 17114325167) (lf 7896026217641687826484) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694859) (lf 7231862342004387381256) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293453) (lf 84672461881366) (lf 3293453) (lf 3293453))) (node (node (lf 270361) (lf 954875282128011340) (lf 270361) (lf 270361)) (node (lf 114912455614661) (lf 141303082745889) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826977) (lf 1125976880844013580) (lf 1826977) (lf 1826977)) (node (lf 3506491) (lf 1098962979258679322) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597579) (lf 3244363) (lf 7453367395972985421850) (lf 1597579)) (node (lf 30239321546759) (lf 1144030864524427348) (lf 30239321546759) (lf 30239321546759)) (node (lf 181425459003467) (lf 1157515273583230988) (lf 181425459003467) (lf 181425459003467)) (node (lf 16644964520) (lf 108861046964236) (lf 16644964520) (lf 16644964520))) (node (node (lf 112710479093899) (lf 3383707) (lf 107756703334438) (lf 112710479093899)) (node (lf 33538661720085) (lf 8043492070646436053020) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965263) (lf 311329) (lf 7583965263) (lf 7583965263)) (node (lf 1675407239156768820) (lf 1125977980355788814) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1243039680132481045) (lf 756694358199435294) (lf 1062957271447273522) (lf 1243039680132481045)) (node (lf 1126004373065261210) (lf 7822257243650597011486) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 119311441748119) (lf 630578717172793352) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245757) (lf 129749620146196) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1286173) (lf 918833290969448500) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 9371909859828724056118) (lf 2105533) (lf 2105533)) (node (lf 1126020317460381850) (lf 137448081276936) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522841) (lf 1098960780235423766) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764852231) (lf 3391829) (lf 1098968476816818212) (lf 4764852231)) (node (lf 1417261) (lf 1144052854756982908) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 945844441963970574) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639371844329504812) (lf 9224254819355742208012) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 43432789811215) (lf 918823943845543952) (lf 1062960569982205990) (lf 43432789811215)) (node (lf 30239992635415) (lf 9371756723147742019612) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027399313) (lf 17248600134) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 7748515294555805351950) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118208171548823) (lf 1080953531370700830) (lf 115456640434226) (lf 118208171548823)) (node (lf 12685107357) (lf 9372026940224896368670) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 7748272096877392019464) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 129749620244500) (lf 1056895) (lf 1056895))) (node (node (lf 1302559) (lf 981884785264377910) (lf 1302559) (lf 1302559)) (node (lf 178125984563269) (lf 9372026955618059157562) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376054863) (lf 891787500929466376) (lf 6376054863) (lf 6376054863)) (node (lf 3178789) (lf 7305793441184017317910) (lf 3178789) (lf 3178789)))) (node (node (node (lf 84122371432581) (lf 3309933) (lf 90167872733220) (lf 84122371432581)) (node (lf 11879702671) (lf 9372026932528314974224) (lf 11879702671) (lf 11879702671)) (node (lf 130306155323533) (lf 111055640731668) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175161519) (lf 882783596853755918) (lf 16175161519) (lf 16175161519))) (node (node (lf 927837191354318991) (lf 837759151089598488) (lf 16778215474) (lf 927837191354318991)) (node (lf 8120639543) (lf 9298077833243826683932) (lf 8120639543) (lf 8120639543)) (node (lf 8929206032956583854226) (lf 7919255585) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16711884985) (lf 82466727706644) (lf 16711884985) (lf 16711884985))) (node (node (lf 119307280507017) (lf 1134999476013858856) (lf 9002956971651933814852) (lf 119307280507017)) (node (lf 8523341879) (lf 9371900847131911159852) (lf 8523341879) (lf 8523341879)) (node (lf 16711884953) (lf 82472499068936) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 1098989367538040852) (lf 3350935) (lf 3350935))) (node (node (lf 105014032031887) (lf 1144016570873266234) (lf 105014032031887) (lf 105014032031887)) (node (lf 5839118407) (lf 9372062998708729348180) (lf 5839118407) (lf 5839118407)) (node (lf 778333) (lf 8707502790911056789516) (lf 778333) (lf 778333)) (node (lf 3359023) (lf 738675003834531866) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13624254603) (lf 3449251) (lf 9002956954059747770404) (lf 13624254603)) (node (lf 16174686383) (lf 8043618169236979400728) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 1157559254720086038) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177937) (lf 693632410490978318) (lf 16175177937) (lf 16175177937))) (node (node (lf 114910844559503) (lf 783715955829489692) (lf 134153975529546) (lf 114910844559503)) (node (lf 16711622809) (lf 8043537107742221467678) (lf 16711622809) (lf 16711622809)) (node (lf 118761551708356) (lf 1157554860163170378) (lf 118761551708356) (lf 118761551708356)) (node (lf 9372081034555501134042) (lf 11006148628) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 102815008792731) (lf 810743601377476654) (lf 9224434995226674561094) (lf 102815008792731)) (node (lf 516153) (lf 9297996781644673400884) (lf 516153) (lf 516153)) (node (lf 104576584825608357357895706) (lf 74770146443272) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375377) (lf 693636813906198550) (lf 3375377) (lf 3375377))) (node (node (lf 1319065) (lf 1117004868713644108) (lf 1319065) (lf 1319065)) (node (lf 14027399367) (lf 630578723279699976) (lf 14027399367) (lf 14027399367)) (node (lf 2105553) (lf 84671790792716) (lf 2105553) (lf 2105553)) (node (lf 3408193) (lf 107762474844186) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 9463472261) (lf 3391821) (lf 7453376403172240179226) (lf 9463472261)) (node (lf 10846928735012546469894) (lf 1135024764781297750) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 113813212455051) (lf 1157532865769537548) (lf 113813212455051) (lf 113813212455051)) (node (lf 1941739) (lf 9396207628) (lf 1941739) (lf 1941739))) (node (node (lf 112711552868493) (lf 3506559) (lf 7919255590) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 9371657643955939688476) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448785) (lf 17247387686) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576181) (lf 111060204470286) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650343447) (lf 819744752982736926) (lf 909835981346619442) (lf 30238650343447)) (node (lf 4094124085) (lf 9150422816960100646942) (lf 4094124085) (lf 4094124085)) (node (lf 118211661586583) (lf 8707493781512778776584) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606910140) (lf 409620) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 33537051025421) (lf 981883685752750132) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 9372080996614564446262) (lf 1450145) (lf 1450145)) (node (lf 6241869853) (lf 1062924286098292744) (lf 6241869853) (lf 6241869853)) (node (lf 3326235) (lf 111060741341206) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122313) (lf 3424599) (lf 107763145932836) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 6862891436130552741904) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 1098966829294845966) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 891789699952721932) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593105864873598982) (lf 981874338628845584) (lf 1098993765584617510) (lf 9961593105864873598982)) (node (lf 65424633159703) (lf 7379535384781250838556) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033618231379) (lf 17248977012) (lf 50033618231379) (lf 50033618231379)) (node (lf 8523800631) (lf 7748524301755060109326) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782210711) (lf 774711505823563816) (lf 134148338384946) (lf 118209782210711)) (node (lf 16980091061) (lf 9372026945722454507560) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 675614712372822024) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 891820483057057812) (lf 2105599) (lf 2105599))) (node (node (lf 34636696870927) (lf 1144014371850010678) (lf 34636696870927) (lf 34636696870927)) (node (lf 112713432342661) (lf 8043735291414593568844) (lf 112713432342661) (lf 112713432342661)) (node (lf 6375989279) (lf 909801899438981128) (lf 6375989279) (lf 6375989279)) (node (lf 3326245) (lf 882787998256103446) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110511187370117) (lf 3441009) (lf 7748515306650433257508) (lf 110511187370117)) (node (lf 3288719405) (lf 6862891440528599253016) (lf 3288719405) (lf 3288719405)) (node (lf 1062963875027697804) (lf 141303082745876) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114456239) (lf 1062927584632930318) (lf 17114456239) (lf 17114456239))) (node (node (lf 26939175854093) (lf 927831143637172248) (lf 129755526299716) (lf 26939175854093)) (node (lf 3825541145) (lf 9298113862040845713436) (lf 3825541145) (lf 3825541145)) (node (lf 46734814781461) (lf 945863684692525124) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827377979451) (lf 945838390622994452) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 972878685320454294) (lf 819749701120606252) (lf 1126007667170394180) (lf 972878685320454294)) (node (lf 12819325111) (lf 9372062976718496792620) (lf 12819325111) (lf 12819325111)) (node (lf 51133398278171) (lf 7748308125674411048968) (lf 51133398278171) (lf 51133398278171)) (node (lf 3514795) (lf 115456640434196) (lf 3514795) (lf 3514795))) (node (node (lf 7010483411371519295630) (lf 954873083104755784) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 113263121064130) (lf 9372081014206750490710) (lf 113263121064130) (lf 113263121064130)) (node (lf 761937) (lf 9395404812) (lf 761937) (lf 761937)) (node (lf 3309875) (lf 7453223280784909303834) (lf 3309875) (lf 3309875)))) (node (node (node (lf 909811796654784651) (lf 3187075) (lf 1098968476951674916) (lf 909811796654784651)) (node (lf 11879653521) (lf 9372026936926361485336) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 1157536165243994138) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177937) (lf 693632415859687438) (lf 16175177937) (lf 16175177937))) (node (node (lf 7674638256168252850316) (lf 878304192388087836) (lf 134154512400466) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 6862972508620426952734) (lf 67624059232283) (lf 67624059232283)) (node (lf 1761367) (lf 1157554860700041298) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 909817289648668692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 102814874558603) (lf 918829992434565166) (lf 945866980341727306) (lf 102814874558603)) (node (lf 499761) (lf 9372026952319524274228) (lf 499761) (lf 499761)) (node (lf 122610245066907) (lf 1062924286098194440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490065) (lf 7305649325995941199894) (lf 3490065) (lf 3490065))) (node (node (lf 29140078370853) (lf 954876381639639118) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512009) (lf 1157540562082611208) (lf 13490512009) (lf 13490512009)) (node (lf 1925283) (lf 9002749775282748817420) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 129752707727386) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 13221601413) (lf 3408207) (lf 909811795043631130) (lf 13221601413)) (node (lf 22542605918217) (lf 1135026963804553306) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478226456770) (lf 1157562552583929868) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925323) (lf 945832893065084940) (lf 1925323) (lf 1925323))) (node (node (lf 6346382602072256233604) (lf 734173610343907344) (lf 1062957271447273510) (lf 6346382602072256233604)) (node (lf 134152768102564) (lf 8043555121041219354652) (lf 134152768102564) (lf 134152768102564)) (node (lf 14027448525) (lf 129753177489446) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 9530425358) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47830836371463) (lf 900827138461597726) (lf 108859570569266) (lf 47830836371463)) (node (lf 4094074925) (lf 8043699237328807100446) (lf 4094074925) (lf 4094074925)) (node (lf 999917878962176150) (lf 5682236760618164142088) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 115457138711704186634616894) (lf 14093533204) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663781805736280084) (lf 1144013272338382900) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 9371864826031473524794) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 7305793433487435923464) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 882787994900512790) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 134151425392676) (lf 40133852209159)) (node (lf 846773498580074636) (lf 8043492064049366286352) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082885) (lf 141297310679060) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 8707809035685718540300) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113811198713999) (lf 1144003925214478352) (lf 137447141720102) (lf 113811198713999)) (node (lf 104465954168982) (lf 8043618171436002656284) (lf 104465954168982) (lf 104465954168982)) (node (lf 185823505596499) (lf 16778535034) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440393817) (lf 909805197973864462) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 963870386419851410) (lf 837761900606865448) (lf 8707755023276515573828) (lf 963870386419851410)) (node (lf 9298010295745849426076) (lf 9297969755648862617644) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384969) (lf 74770146295816) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 107760058925076) (lf 3162371) (lf 3162371))) (node (node (lf 86440483642843358226989070) (lf 927843788759089210) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 7822338331541218279556) (lf 9298239989218691383372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587355) (lf 6051171644292049518604) (lf 17114587355) (lf 17114587355)) (node (lf 3457321) (lf 891795197510860822) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 7748524313849688014884) (lf 110512261243017)) (node (lf 3288702993) (lf 6862900447727854010392) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 10805493780) (lf 43435743043599) (lf 43435743043599)) (node (lf 139653681889454) (lf 675618011981463566) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 82209907356971112272592904) (lf 1080953530968047640) (lf 111063962566726) (lf 82209907356971112272592904)) (node (lf 12416639145) (lf 8855419025868775440412) (lf 12416639145) (lf 12416639145)) (node (lf 102762089264516544363790356) (lf 1157559257807093828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1702429936633724986) (lf 738675003700232212) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 32437673631771) (lf 927836092177694764) (lf 909835984299442246) (lf 32437673631771)) (node (lf 12819292335) (lf 9371783754641110941742) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905995) (lf 84671522357256) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211529) (lf 1126034055449444372) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843072142) (lf 1117002669690388552) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120453701) (lf 9372081028500401651824) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194915959185433296928) (lf 945832893064839180) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359031) (lf 84665751093274) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42334217707533) (lf 3375485) (lf 13153894438) (lf 42334217707533)) (node (lf 168228903354419) (lf 6346391615862070296604) (lf 168228903354419) (lf 168228903354419)) (node (lf 14966972615) (lf 141298250334244) (lf 14966972615) (lf 14966972615)) (node (lf 16846315731) (lf 738668412133474318) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 954852741669879836) (lf 15838658668) (lf 14161207443)) (node (lf 11585104751533025091634) (lf 7896017198347805163550) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 47834326425623) (lf 1157562557281550418) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366109) (lf 90167872618516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120407194820747) (lf 981880387217866798) (lf 1126015363751788626) (lf 120407194820747)) (node (lf 1564861) (lf 9371783759039157452854) (lf 1564861) (lf 1564861)) (node (lf 138003407855819) (lf 9127215112) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293461) (lf 738672810179985430) (lf 3293461) (lf 3293461))) (node (node (lf 160532187676709) (lf 1117005968225271886) (lf 160532187676709) (lf 160532187676709)) (node (lf 13490495625) (lf 141296371941384) (lf 13490495625) (lf 13490495625)) (node (lf 974919) (lf 882782497342275596) (lf 974919) (lf 974919)) (node (lf 3227973) (lf 891797393312727066) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1335429) (lf 3457353) (lf 84670314594330) (lf 1335429)) (node (lf 810740302977712260) (lf 1080980469741125716) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 50033081294923) (lf 675616918576742412) (lf 50033081294923) (lf 50033081294923)) (node (lf 16174882985) (lf 76973733101580) (lf 16174882985) (lf 16174882985))) (node (node (lf 95117487743115) (lf 3506557) (lf 16375513126) (lf 95117487743115)) (node (lf 29140480991253) (lf 7526983236581629083676) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 1157554857613033508) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 1062927584633077774) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 1116982328255512604) (lf 891820483057057842) (lf 46732801155093)) (node (lf 104466222637210) (lf 7379535385880762466334) (lf 104466222637210) (lf 104466222637210)) (node (lf 103367511432038939215151126) (lf 141304022384758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672121417788) (lf 108856349081620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618172539944263818) (lf 819754099167117364) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548473) (lf 7822347328837284118582) (lf 1548473) (lf 1548473)) (node (lf 999919527894007962) (lf 129751499767816) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424537) (lf 909809593067290646) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 909817289648685092) (lf 4764803079)) (node (lf 11879653513) (lf 1144046259834699888) (lf 11879653513) (lf 11879653513)) (node (lf 1679437) (lf 88520215805966) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 7748515293456293724172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980976582788) (lf 819744752043212816) (lf 108859570569254) (lf 7527046286980976582788)) (node (lf 31339772698647) (lf 9371729701549977747484) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948557) (lf 409633) (lf 16174948557) (lf 16174948557)) (node (lf 1135041812513849524) (lf 945833992576712718) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615582834835) (lf 963859941058854942) (lf 111058593857586) (lf 100615582834835)) (node (lf 8389107741) (lf 9150566932148176764958) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 7231763262812585050120) (lf 5973401685) (lf 5973401685)) (node (lf 140204578693311) (lf 108856349179924) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 103364831715482) (lf 927848737836482614) (lf 103364831715482) (lf 103364831715482)) (node (lf 46734412161093) (lf 9150566947541339553850) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 9224254817156718952456) (lf 6376087631) (lf 6376087631)) (node (lf 3473695) (lf 1098960780235522070) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 909817289648783396) (lf 40134926082057)) (node (lf 8707709976289488437388) (lf 9371783738148436525072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 107756703195156) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399170220) (lf 1098955282812141580) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 783713206245908618) (lf 783715955561054232) (lf 15838576690) (lf 783713206245908618)) (node (lf 3825655861) (lf 8043681221830785957916) (lf 3825655861) (lf 3825655861)) (node (lf 8929206034056162730178) (lf 129753177489458) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114393) (lf 738672804676943892) (lf 16712114393) (lf 16712114393))) (node (node (lf 84628054252200188107210772) (lf 981877088682983464) (lf 909834884787814468) (lf 84628054252200188107210772)) (node (lf 8523341883) (lf 8043699245025388494892) (lf 8523341883) (lf 8523341883)) (node (lf 14564368537) (lf 74774709698568) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 108859570569236) (lf 3293443) (lf 3293443))) (node (node (lf 87421577519247) (lf 1080966176089964602) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834058006599) (lf 9372026966613175435342) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 7305550241306580729868) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 945838393039405078) (lf 3457325) (lf 3457325)))) (node (node (node (lf 900812294652559497) (lf 3375481) (lf 9002920925262728740900) (lf 900812294652559497)) (node (lf 11879702701) (lf 7896017195049270280216) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 17248206870) (lf 14027448523) (lf 14027448523)) (node (lf 1657395039200477232) (lf 7453160223793056235534) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 97316511015053) (lf 878288799225069596) (lf 137452242026566) (lf 97316511015053)) (node (lf 16711622837) (lf 9372062967922403770396) (lf 16711622837) (lf 16711622837)) (node (lf 134704470319301) (lf 1157554859894734918) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067032763) (lf 1062934181702746132) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1270064576834273307) (lf 1116987276527599660) (lf 9224317901636362715206) (lf 1270064576834273307)) (node (lf 17114325151) (lf 9371765743541136310324) (lf 17114325151) (lf 17114325151)) (node (lf 50033349713947) (lf 9002749773083725561864) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 693636809342795798) (lf 3326221) (lf 3326221))) (node (node (lf 270353) (lf 963882481382768716) (lf 270353) (lf 270353)) (node (lf 119310502125765) (lf 134151224172660) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 7305586270103599759372) (lf 1777873) (lf 1777873)) (node (lf 3522875) (lf 84670314496026) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335443) (lf 3260747) (lf 7748515301152875118618) (lf 1335443)) (node (lf 3691323431) (lf 981902377450422358) (lf 3691323431) (lf 3691323431)) (node (lf 181425459019851) (lf 141296639721484) (lf 181425459019851) (lf 181425459019851)) (node (lf 16107765928) (lf 111060070252556) (lf 16107765928) (lf 16107765928))) (node (node (lf 95117487743109) (lf 3408255) (lf 108856349179942) (lf 95117487743109)) (node (lf 64324987297813) (lf 8855148809891132719132) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465169) (lf 1318950) (lf 5436465169) (lf 5436465169)) (node (lf 1675405039931916340) (lf 9529868302) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1243039680132513813) (lf 774708756708950046) (lf 1098986069003108402) (lf 1243039680132513813)) (node (lf 137451571470490) (lf 7896044219945569435678) (lf 137451571470490) (lf 137451571470490)) (node (lf 119311441649815) (lf 76974940848136) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067180221) (lf 134148203528212) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15944730714125) (lf 927840490224205876) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 9298140897932261146678) (lf 1515697) (lf 1515697)) (node (lf 6241869909) (lf 882780298319118344) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 82471291240470) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 90167872634916) (lf 2617434119)) (node (lf 59927477723173) (lf 1144052856904466556) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336231399437) (lf 945833995731091470) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441399271468) (lf 7453376395475658784780) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43433863553039) (lf 927831143100301328) (lf 1098989367538040870) (lf 43433863553039)) (node (lf 65424633258023) (lf 6863008536317934354460) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948497) (lf 13557047370) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 8707745986390446866446) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782161559) (lf 1116982328389730334) (lf 1126015363751493682) (lf 118209782161559)) (node (lf 16980091067) (lf 9372080983420424912926) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 9002650693891923230728) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 134148203626516) (lf 1056893) (lf 1056893))) (node (node (lf 17044242358287) (lf 1080963977066709046) (lf 17044242358287) (lf 17044242358287)) (node (lf 178126521434181) (lf 9372080998813587701818) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604055) (lf 9224263824355973709832) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 7453367393773962166294) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 1125990074983792676) (lf 92918464454789)) (node (lf 12819226767) (lf 9372062961325334003728) (lf 12819226767) (lf 12819226767)) (node (lf 130305886822541) (lf 111061479538708) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734799) (lf 891790796242714638) (lf 17114734799) (lf 17114734799))) (node (node (lf 927837191354310794) (lf 878304192119652376) (lf 108864805060676) (lf 927837191354310794)) (node (lf 3825639465) (lf 9371864809538799108124) (lf 3825639465) (lf 3825639465)) (node (lf 8929206034056095482002) (lf 17247944754) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410180837560) (lf 882787994900283412) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 119309428007063) (lf 1144006675268616232) (lf 945863681806843972) (lf 119309428007063)) (node (lf 4228243487) (lf 9371909854331165917228) (lf 4228243487) (lf 4228243487)) (node (lf 9150562459341049888920) (lf 675614714251886600) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3416479) (lf 111058593857556) (lf 3416479) (lf 3416479))) (node (node (lf 122606218076303) (lf 918844286085726280) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834057990151) (lf 9372081013107238862932) (lf 47834057990151) (lf 47834057990151)) (node (lf 778329) (lf 639588120819515404) (lf 778329) (lf 778329)) (node (lf 3457327) (lf 90170288537626) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403045515) (lf 3473785) (lf 945846089620799524) (lf 10403045515)) (node (lf 11879686313) (lf 9371783742546483036184) (lf 11879686313) (lf 11879686313)) (node (lf 14027448463) (lf 141297311465494) (lf 14027448463) (lf 14027448463)) (node (lf 16175177905) (lf 84671925010446) (lf 16175177905) (lf 16175177905))) (node (node (lf 97316510998665) (lf 810737553593761820) (lf 13556957258) (lf 97316510998665)) (node (lf 9150418326558640242840) (lf 6862963501421172195358) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134154915848402) (lf 141300801126474) (lf 134154915848402) (lf 134154915848402)) (node (lf 9372081034555501134010) (lf 90163309215764) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 120407194837147) (lf 819750800632234030) (lf 1098987168649347142) (lf 120407194837147)) (node (lf 516145) (lf 9371864822732938641460) (lf 516145) (lf 516145)) (node (lf 104576584816600607743361050) (lf 882780298319020040) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3408145) (lf 738672804811276310) (lf 3408145) (lf 3408145))) (node (node (lf 1319057) (lf 1135019267223158860) (lf 1319057) (lf 1319057)) (node (lf 114912455614601) (lf 1157502079175065608) (lf 114912455614601) (lf 114912455614601)) (node (lf 1712289) (lf 90169349013516) (lf 1712289) (lf 1712289)) (node (lf 3440961) (lf 108861986488346) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 11074084997) (lf 3457357) (lf 7748524308352129875994) (lf 11074084997)) (node (lf 1384489) (lf 1144031964036055126) (lf 1384489) (lf 1384489)) (node (lf 129207314784459) (lf 1157540562351046668) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846266603) (lf 137448349712396) (lf 16846266603) (lf 16846266603))) (node (node (lf 95118293049477) (lf 3539327) (lf 891820483057057830) (lf 95118293049477)) (node (lf 103366442524836) (lf 6862945485923151052828) (lf 103366442524836) (lf 103366442524836)) (node (lf 7583965257) (lf 141300398063654) (lf 7583965257) (lf 7583965257)) (node (lf 134706483601589) (lf 115458251046926) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836387863) (lf 837759151492251678) (lf 945864778902454322) (lf 47830836387863)) (node (lf 4094124077) (lf 9297996769550045495326) (lf 4094124077) (lf 4094124077)) (node (lf 122609976533143) (lf 630578722541502472) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153060609204256956) (lf 13153894420) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51129237069837) (lf 1080962877555081268) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105521) (lf 8043681238323460374586) (lf 2105521) (lf 2105521)) (node (lf 6241820749) (lf 1098953083654127624) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 115458787917846) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271623) (lf 3490135) (lf 108862657576996) (lf 13745036271623)) (node (lf 130304007577741) (lf 8043483056850111528976) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 88520216461326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 9224263826554996965388) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113809185431691) (lf 1080953530431176720) (lf 115456640434214) (lf 113809185431691)) (node (lf 93696104730989123407757334) (lf 7527109337371195686940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1522266157846528083) (lf 966689) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69826975031351) (lf 8707754993589701623822) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 819742003801809042) (lf 783718705078321192) (lf 137447141720114) (lf 819742003801809042)) (node (lf 12684992669) (lf 9372080988917983051816) (lf 12684992669) (lf 12684992669)) (node (lf 5973286937) (lf 738665108095533064) (lf 5973286937) (lf 5973286937)) (node (lf 2105597) (lf 909834881834975252) (lf 2105597) (lf 2105597))) (node (node (lf 52228882915343) (lf 1144021519950659638) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111478853765) (lf 9298113888429124780108) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523603999) (lf 9224434961141814099976) (lf 8523603999) (lf 8523603999)) (node (lf 3260711) (lf 9224254824853300346902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 92919001391241) (lf 3457393) (lf 9002893903664964468772) (lf 92919001391241)) (node (lf 3288719377) (lf 8043483061248158040088) (lf 3288719377) (lf 3288719377)) (node (lf 1062962225558880396) (lf 134148203487252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139654084772046) (lf 1098956382188765198) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 26939175854089) (lf 954852741401444376) (lf 134153572876356) (lf 26939175854089)) (node (lf 8120639529) (lf 9371900838335818137628) (lf 8120639529) (lf 8120639529)) (node (lf 64327135158293) (lf 1157540566109143108) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727731871803) (lf 1062931982679457812) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7969822190145161576584) (lf 837764099630121004) (lf 7748542346939895201862) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 9372080991117006307372) (lf 12819325103) (lf 12819325103)) (node (lf 67626206978123) (lf 9002686722688942260232) (lf 67626206978123) (lf 67626206978123)) (node (lf 3547567) (lf 1099008059235991572) (lf 3547567) (lf 3547567))) (node (node (lf 8191075032088930599054) (lf 963880282359513160) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117661167575234) (lf 9372026973210245202010) (lf 117661167575234) (lf 117661167575234)) (node (lf 729169) (lf 76969169551372) (lf 729169) (lf 729169)) (node (lf 3326259) (lf 7748371185964799000602) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1155085) (lf 3219847) (lf 9224471005331995918372) (lf 1155085)) (node (lf 16174686377) (lf 9372062965723380514840) (lf 16174686377) (lf 16174686377)) (node (lf 14966972619) (lf 1157540563290570778) (lf 14966972619) (lf 14966972619)) (node (lf 16175177905) (lf 738668406764765198) (lf 16175177905) (lf 16175177905))) (node (node (lf 7674638256168252850312) (lf 900809546141335580) (lf 14093828178) (lf 7674638256168252850312)) (node (lf 34638576115739) (lf 8043564129339985739806) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106488855) (lf 1098993765584617505) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372076526007534436538) (lf 945846087204503572) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 120409073885339) (lf 927837191689322542) (lf 1062960570653573194) (lf 120409073885339)) (node (lf 466993) (lf 9372080995515052818484) (lf 466993) (lf 466993)) (node (lf 138003676356811) (lf 1098953083654029320) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522833) (lf 7453223278585886048278) (lf 3522833) (lf 3522833))) (node (node (lf 1315079681447624741) (lf 963883580894396494) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14027399365) (lf 1157554855733985288) (lf 14027399365) (lf 14027399365)) (node (lf 1990819) (lf 738667312621846540) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 10335731738) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13221798021) (lf 3457359) (lf 11006165028) (lf 13221798021)) (node (lf 10920724719606218145828) (lf 1144034163059310682) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8043708269824413548682) (lf 88520215658510) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 1098955282677383180) (lf 16846250187) (lf 16846250187))) (node (node (lf 7526974222789667537028) (lf 756694357259911184) (lf 1098986069003108390) (lf 7526974222789667537028)) (node (lf 134153036538020) (lf 9297933718055750565916) (lf 134153036538020) (lf 134153036538020)) (node (lf 14027448521) (lf 141303082745894) (lf 14027448521) (lf 14027448521)) (node (lf 139104664330421) (lf 137448483930126) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 918823944785068062) (lf 1126008766681628722) (lf 47832447049751)) (node (lf 4094074909) (lf 9371864810638310735902) (lf 4094074909) (lf 4094074909)) (node (lf 972895731106496662) (lf 6051171642093026263048) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093889002893577273406) (lf 16375513108) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 85837127663781805736280076) (lf 837769597188259894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 8043708259921224646714) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 7453367386077380771848) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 891795194289471510) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134925950983) (lf 3375457) (lf 11006820388) (lf 40134925950983)) (node (lf 1062952877965025444) (lf 9371720687753653223440) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306155323595) (lf 10804838420) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399416012) (lf 9002956940865608237068) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 96217938911371) (lf 734172511369134104) (lf 13153894450) (lf 96217938911371)) (node (lf 12349530262) (lf 8855274910680699322396) (lf 12349530262) (lf 12349530262)) (node (lf 120410953392339) (lf 16778272890) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440393785) (lf 8707809036785230168078) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1253401) (lf 900812295390167080) (lf 9002902928456405270596) (lf 1253401)) (node (lf 1564735) (lf 7527091331768779194412) (lf 1564735) (lf 1564735)) (node (lf 16711885015) (lf 882780298318872584) (lf 16711885015) (lf 16711885015)) (node (lf 3187075) (lf 909835981346619412) (lf 3187075) (lf 3187075))) (node (node (lf 86441664234464075638292494) (lf 954865386523361338) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 918844288368394372) (lf 9372026965513663807564) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14967070879) (lf 639588115450806284) (lf 14967070879) (lf 14967070879)) (node (lf 3506473) (lf 7748542320551616135190) (lf 3506473) (lf 3506473)))) (node (node (node (lf 756688309946753156) (lf 3178869) (lf 9002902910864219226148) (lf 756688309946753156)) (node (lf 7583703085) (lf 8043492068447412797464) (lf 7583703085) (lf 7583703085)) (node (lf 52232104534031) (lf 137449758998548) (lf 52232104534031) (lf 52232104534031)) (node (lf 1974385) (lf 82472901722126) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 1116982327987077144) (lf 115462009143366) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 9150566931048665137180) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632852) (lf 107760058925089) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204713140467) (lf 84664945688596) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 50029859676187) (lf 954857689941966892) (lf 9224281872839343685702) (lf 50029859676187)) (node (lf 12819292319) (lf 9371927869829187059758) (lf 12819292319) (lf 12819292319)) (node (lf 52232909905947) (lf 693629117324804104) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 137447141720084) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 1135017068199903304) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 9372081032898448162936) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 1062926485121302540) (lf 1827033) (lf 1827033)) (node (lf 3522871) (lf 909811792090546202) (lf 3522871) (lf 3522871)))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 13288128550) (lf 42334217805837)) (node (lf 168229171789875) (lf 6420178592157042720796) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609439662223) (lf 11006148641) (lf 122609439662223) (lf 122609439662223)) (node (lf 137455330025682) (lf 9529769998) (lf 137455330025682) (lf 137455330025682))) (node (node (lf 14161240211) (lf 963859940924637212) (lf 137454792163436) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 8043591150937750011934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65426781003799) (lf 1157559260491448428) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329366077) (lf 1125990074983677972) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 120409073901723) (lf 1080959579020197934) (lf 1099008059370274924) (lf 120409073901723)) (node (lf 1564857) (lf 9371846809433940754486) (lf 1564857) (lf 1564857)) (node (lf 120410684874907) (lf 107761266884616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326229) (lf 10066640918) (lf 3326229) (lf 3326229))) (node (node (lf 99517413531813) (lf 1135020366734786638) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399305) (lf 1125988426656464904) (lf 14027399305) (lf 14027399305)) (node (lf 974887) (lf 891789696731234316) (lf 974887) (lf 974887)) (node (lf 3260741) (lf 909811792090644506) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p41910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a24312862316822e1494892872506114422c806d00ee025404d8a431566079c13285a1064e49a43b7874f0f32067c0d0928109da14ac29c8b8d14d613048e49284a5231cd439c8b930bd20e641c982d925224a3e0ac8a6aa50f1cd439c8b93171614c439b8b950d061cec5c892890c462e143128b4116fe1cac1cb838d0d8a21ac3a88771250e49c45fd8a4304ca1aa4934824703fe1832943c7350e722e4c5c585310e6e2e54341872b0d8a21ac3a887710e762e449448623170a18945a08b7f0bda4a1c93483fd08b149a603b80951486079c934528996fe1cd439c8b930e762e4439b8b950e562fdc943928910aa1d444359291251e2e2c34185310d894a3e39a873917262dfc5fb929107ea1cec5c89287251221543a887bb19ce4a3c29c8a6b00ba2cc43008220a5230b5c16c8b3100ba29aa947cb7f17ee0ff439a873b17224a1c94488550ea221ac39c8b930e5617a4946c6c525171a0427952898e6a1cec5c8872b0cc54a1e13182651662016c52152858bd20e641c98158a5072dfc39a873b17221cdc5ca83b3170a188c1fe8bf6a503056c5bf87350e722e4c39d8b910e6e2e5439585ed0bd20e641c684f3034e1a0455986c524ee063c43586250c461d445a08b850ee2116404a8a4324f30994934c49b01c52dfe30a87350e722e4c39d87370bd218fc93492790a6214d45c58b7f076613b293fc265093619a293dc3210e1149e6934873b0e6e185431f86410e6a0e641c6927924f649f6559809b035549ee31087350e722e4c39d8b910e6e2e5439585e907320e4c2d083270e1249dc43f837705ae0b643a78b3114d6214c0ac866900ba125c5bf52798e6a1ce45c98737172a17a4340868309de2e2a93bc3270b421b14384927590d249ce440887ea4e317b41cc8397012a03e2937c6830a62166436284df241621a2934d26924db1ce439d860ca4d71ecc400c83d100149a639d87370c2a190439a873917262e544da89b7072649a48f88b670d0a32d2934c67b0bf51e363ab878ca4cf0584932c6d718f5498e8e98868a4c30e641c681aaa4bf186c379430b871a0e14675830aa4bb01bc0c5525b8e761cdc30a863ea4b30c240c55257897a209e0008827109e1d123adc8750eb5495628a91caa4a70a3c0fe52518aca12ea927c7350b8e17c20bdc35902f6076a926c349058e0dea54fd24d06360c5c54f524d95360c94561524b8e6214ac2d285dca4930dec3619247a42e1fba917c4a5245d05d61c285e303b505c60ba81710025491603580a0a4870ccc920c1eb034d48362ee920d09c148fe396858f0db248ee2ee923b0e3948f62ee91d7247747f441f488b9116223443e523983d60cb41aa839aa46f0d7415c44c98992161a91ac38f24670dfc12852318cf217ea917c3b3080548b60358012830f150c2774185830e00240c243e7873a127c2dd83e70be210442a183c2982b0ac415a8dfa9827304c60a839aa457178c2f2839aa4530ecc229522788221212912c7ed06f50f9e24f83e70be1132626484cb0cfa162a911c39d078147fe8ff837aa44307c411543e787ce121290fc2ad1e214876035809ca4371cb43988a76a4331d5c4255201869a480290bc75110d548562ee8799110221028f5d1eb0331484e3f6921191021f12907c1eb013606a2906c8412417220441648478eaa211c2ee5209a0c213f48375207864a480a902c5df0909480e2ce8629046a10ec3e4881990922062900c2c70d6e0dec8eb91ff8fd647f6446888aa0e310442c3506ba0e2159c83551fb91021f628fcc4bb02d220943c7c8650f1d47de17d90be981b185c3224c0b84de0cc40ff8c0d18160e6a8fac26f066207fc11e51f383da47942f4839a8fb7068414a879b10da1f6a8f8c1ff06620a628f7c33104de0e6a0a8c1ed02a107560f481d4a3db185c2fd51eb8f3e0dec8f4c7550fe5324e6478c930735479e1cf801282af07b42a58156a3cb07b40ab51e383d20d640ea51e18976477e20691dd901a20928eac32723a91c8639685af0e411f8644687e0a3b7186c2fd43d3873e0f4a8ecc72d0b661c828ebc72d0e41475639785a106f606843f691d391021e628e8c7330cce473e1bd885710b21fc2315c72f0e6618aa43cc86510f10f6600683d89067223441951cd911a206a8e5c39f07b120a625d874990521a443a488628f03213c3c041798bc60e641c281790b1203f40ec51c98bda004c00c91c7802a11623a3c0010e921d1a3b4c8770ed133ae30d873b0e6a195c1c2861b0e6e1cd41c68ceb060e1bca8cfd19f081d1d0e3a1800099d7471c23986010bfe33aa8e3c3850c361cdc39a85e3071a161c33e83070ddd471600c8012901b219440647b58ff221d43e8474d8e9a1ed28e1c3a1003a11141e151c1a32a208a8c6c001231a07f23bcc8750ef146fe0c78166a37b1a1434191bb84fe46c425d51b9907a20a28dbc84f104d46d61f4860aa36712f414091b1905220f43ea51af855e46aa8d6c18f021d46ae1568c6ea3530abc14051a78fa21eb643a87aca34b0a5c35151a3851209fa3b0c8750ec11f4e42787d2a34310348cfc001101a46764328742a337465c1d64811907a20428ccc42d0819465e405919590ea1fe28c9c06901ca032a8c8c1fb231f00048c6c7ad10ea1cf28c5c231086646260c78084a30f01a400951858a2a133a8c1c0e508a9) (ReplayFast.packedGroup 6 0x2b9459692a72556104c0978bd10b624aa495652af84a21962956c7370e6a1cec5ee83270b42078c395838d070a067c3cb879f0eb21d543d0888703821c141a286d1061a2eb2955c7370e6a1cec5ee83270b42078c39585e306964aac0cf87970f3e1d643aa87a1110e070438285ab0da2162c5eb52ab8e6a1cec1c68385255305741838bac8fbb22343ee52a78e6a1cec39b8bdd0e722f6c1c9838d254b1a04342829b16e94a8e2f48399072600540ac52a187320e3494f80fb034d0a561cc838d05294a7e1cc83930bd2055294ec1e302be16ac94dd215033d106639d87350bda0e641cb838d08a610640388073082a2f5c07a81a902ea2f1c5268ae5165a02b40af8c22a5330b64360814b252f21c494ac8490f1533765fd83df19b94a4e0388012a523185432b527b864e0682665c68524f51f0e6658ca107260e1463682b90f854a3e935883ea51717743b9c78710da210a3a9c7530ee54a16428926b911a1e820bec17d002546ae30a865899df052c93e81a0999312e4643d1b104f92fde6358cc907260e1415e8d030562104a5f2c06b02e92f0e1c9838505752dbe39c87370bee1a8a4f9c73b0e6e1cd44f98b6f17b9081e0f88206977f33842168cee973b29dc3598a7297171ce439b873517be1acc5ea4b6f8c4e2d5a5a4c73b0e6e0e5c1c6823d0c8d27ce39d873513e52c7e16c9276959f1cec39c861294e3333c8d58ca293e7188c3148b52837706ec92d87350e762efc39b8bc513e618945c58b4894971f141d649f3a4b633240dd8c870e6a27cc5b7828718a927ce1c9838d052d1f6e1fe83be8fb30ec43e2d26b03f51f0e156841285231d5c3bb41bba4da1ce439d81bb0c1506fe39c87370bd21a8c354867b09d906ee941807703e61cd439b8bc50e762efc0df803500b6292c0f382650936038c3b7874f0f8a06ec5b781ff16921894192823483771cd40df805d14e2016c525873917861cdc5e28685037506fe39a873917861cdc5e28393071a06fc340868505362dba0dfd283003601dc0f987390e6a2f0c39b8bc50bda17a41cc839707260a4452580f700d206fc56780a50b420c9c0ff8b6f05a61f0c08192848f87078c3ed41bf8bda0e5c1cc80f701524a0c03b81f324b61cd439b8bc50e762efc39585e907260e340488b4904be18941928be517ee08d43e187c70eb21d4c3d0888502b231540d3870914e205040ad85cd18d606fc0e38b1e85234a0c00d8399071a034414881ff014e028414ac06b034d0a4639a85e907320e4c5b7928503771ce439a8bc305a61cdc5e283212506006c0f989f313e20e641c9838d070a06ec0818acf034e01ac14a874f0fb20a440b88013173a03ec13d9289857a104a14ac7390e6a2f0c1698737178a0c8439d8bbf04ca079c4f989f10e561fb41bd817100262e740b58345163d06ee39c8735178614e41698737178a0c8439d8bbf093609940f3928300ee07cc39585e307320e1414a87d90e9e1dbc3c287ed01be051c1bd80a9022206ec0ee8b1ea50f17b41cc839700b603e2942c15914e14a0e92d8393070a4a146648d032506327a942c38d24b60e5c39a873b177e1cdc5e2862504862d22941c2bb055e104a940c3ad24d607e293ec79911021e12934c75310ad4726043801299cf14e493b4b91872e0e345c88203172700541234b91872e0e340098b8b03fe018c043824297170e5c1c6823e970b1cec39c860d00ba182a5bfc0ff00252d9e437880790b2201a556c107020a2ab25a0c01b00252cc60f982a094870e9427947c18eae1f02209c73b0e72104c30549b78e761ce4305441396fe1cd439c8b930e762e4439b8b95136e104c5c2862314862e2c3418cff14d63364350867b19ea135462a4a6b8e721cdc1c9838d0d520f0c00f8296948729ac1d287350e762e442098b8509261cdc5ca86230b3a1ce45c9872b07260e3452180770876205440b874f0ea6214c442866906ea097c131870916822cc4340868516ce2e360ff82a094871cd42098b85239200d42f68399072e03e49348a4294d7472401a85e90bda100c39a873b17221cdc5ca8413170a188c5bf8399072631540ac84ed14d6050463580fd0a2a04ea559c0fb0025104e5598b7f24fa33fc213841307b62dfc39a87390e6e17a42f186a90d420a0c33d8d0319ea332413e87d10e7e1fe41d68cd907d2339c28c84fb1719104e5bf8ab324fa33fc8e480350e6a26d44db85ed0bd20e641c983b3245e114462a815909da29ac33d81410bf631ac2099254a4fb1cd439c8b930e6e2e542f486810d062e2c938c3b309e52c1603680129567472401a8b7f0e6a1cec5c88737172a17b42f4862525222d049388a4324fa116403b809b15664a045c5928325162c12941d1c9006a1cd439c8b930bd20e641c98539251d2c1639b8735172a0c9c2d0873b1722126c13281e70e722e4c395839916094a0639b8735172a0c9c2d0873b1722126c13281e70e722e4c39583990d0614c4582c6c510d221ac3a787510f321dc4421819f01be17740ad81b7015205d4582527d8e6a1cec5c88737172a18945a09291239200d439c8b930e5617a41cc8393071a0e941d98b8b0d0614c42cc86c510d21d3c41684e102b229ac082927ca4d31cd439d8b910e6e2e543118b7f183201ec9308ab2a3932dfc39a873917261cec5c88737172a26d44db85ed0bd2)) (q (ReplayFast.packedGroup 6 0x5f60378ab2824b03541128ace81ab02fc3a787990e6e1cd439d8bdd0b42078c043873917b617b41cc839701f229340be86810d0a2dd4092927b00f22d4c0ff8acf0e6a1cec05f874f024e03545e541258e761cd40938bcb0bda0e5c1cc808701f2293440a873717ba16842f48393024a05642798a75074a0ecc0dd807b092a106421d417d8e761cd405f874f024e2f2c43f87990e6e2f7419385a10e561c24310817d01aa049220cc9f317de07fc0208b34824b1cd439d8399072617a40ac8a7502062dd42f68397010e03e45268bb1159e04940ff807916a505f639a873b0bda0e5c1cc808701f2293439b8bdd0b42078c93d807b250611641d98bb102f71cd439d85ed072e0e6404380f9149a17a41c9815917e2010c53a41278e6a1cec2f683970732021c07c8a4d10fe20b43cc873717ba0c9c2d081e30e722f6c39586830a621c2431080d724f6138403d83a508b24a0a06bc73b0e6a17a41cc8393020a035a092c7350e7617b41cb8399010e03e452685e907262fbc02180d782b229d206ac7350e7617b41cb8399010e03e452680bf0e9e20543cc873717ba0c9c2d081e30bc603541d283b3037601ec24a819f181e10dc0ad8ceb080a30742c587de81ab1cd439d85ed072e0e6404380f9149a02fc3a7887f0e6e2f742d0873917b61cac2f484030c1a035403c807b16a64a0c0ff845916ea188466540d58bd20e641c98c0902b213b407e8515178604ea05fc7370e6a1cec5ee832703c6021c39c8bdb0e5617b42f48399072e1e1443480d516ea02fc53a853905b205240a38035020a03e45e58a4d0082010c59a8bb101ae07cc0ff8b5300f24a3412e83a5076606ec24a920281af1cac1c9838d024d02fe2f483990726055404387350e721cec2f68399072e02fc52680f900ae016430940bf8e6a1ce439d8bdb01ae2f4406a8b750b9e02fc16b8125166902fe39a873b01aa2dd406b8bd10fda078c39b87350e762f74193872b10d21ce45ed852b0b9e0dec42085e907320e4c1c68159024a02fc00b812785421a0436240bf87320e4c2f4815901a21cd439c873b17b614ac5128a270e560e3403180bf0026049c14d86810d8102fe39a87390e762f6c295873717ba16840f180870e5617b42f180bf165a16c41a785dd16c212542479283178e1064061841507d6121205fc73b0e6a178c1cc812b08260d041a48bad16c202fc0bd412587320e4c2f48159006a1cd439c873b17b614ac420876f0e6e2f742d081e3144a289c395805d00a62ec424c85dd249603842d88bd701522cb4092817d02e9035e39a873b0fda1cdc5ee832703c61ce45ed872b025a04bc5968413059a0d2c1bd87350e7603545ba87390bd20e641c9815901ae173c52680570c25173e043873b0e6a098412e8b3523ea2d4a06bc73b0e6a016402e8a4d04c22cd206ac7ed0f461e1439b87350e762f7419381e3010e1ce45ed872b0bda0e641cb82d318ce29d466785cf0a5614d45e88bb1253e04b40978b2d08260d2c1bd81c5015203d452680d70e761cd42f4839306de098406a8b35038a0174596812d23c9035e39a873b0e722f6c6678535176214ac5e885cf0f0a319c53a82d30fda1e8c39b8bdd064e078c043872b181204b40978b2d08260d2c1bd81c504c2035c59a805d17dd333e39a873b0e722f6c169873717ba1a144348c798e561b12093c7350e721cec5ed8129024e2f44359841298cf0b4c0f185390206051a61dc1e50b42040c93d4be582be49923dec8590f791f0e0f28cee8f0f1ce439b84e70cf61a82185c0fb24590b061bd81490fde0a56436878682d7337467441338fde0dea098c39900d22f92044c399071a05ac0d340878e761cd45128a270e722f6c61d82c1010e004c07d8089165a04c4099841317a21acc63c8ca3199e33ac1858d0705f62eb2044c7350e760b0461d8a27144a021c009829514ea1f0c340873917b60b6429c872b011230a63a788690d89022639b87350e762f741c682c11876289c5128087002603ec1cc81a715ca0c9c2d0829514ea1f0c34080fd03ca01dc39585e30f3221fc0cf870502be1b442c48bd6810f1cec39b873507320e5c1c2806900d630a4128817516c22cb40558a4d0112021c556c1bb0c8e27cc65947c38e6e1cd439d8bdd0e722f6c2f4839907260e3407e80fb053613bc0d38b7517962ab43428c5a858330ec39a873b052a29d45128a2707260e3463392ad1852004c3e1829b0e761ce439b87350bd2178c1c9838505820ae4350841302322f44260851c8f871cec39c87370e6a2dd48de87370e6a1cec5ee873917b61a143e151bd8d460b0639d87350bd2178c1c983850cf60b0428e91bca5630e4c1c682a098771cec39c83970726006c00a822b0c1930a639b87350e762f742f1838d070a01a4035806d185233ac186858b18762eb436b8bd6a55b319c39a873b052a29d42f1839907260e1405481dd25572cb4954c11525114a9e340829aa427484c1bd5247a48e0dea951c1e50296038c950c78710da1dc28decbd10232104a3efc56b17ad0a5694f829502221cec39a873717ba1ce45ed872b024a4a84094812701fa03ec5968ae517a2104c29586b3059a0d2c63c8cfb199e057c0ae91bd175a1b041858873056e1d5c3ef4295a5464a7c08880770e761cd45128a2707320e341c2801300d201ac036829502ea) (q (ReplayFast.packedGroup 6 0xe640d485ed082a11542e780b70de5105639d87370c8101d61c68399017e06a42f6839701ea1cfc03a85cf082a106c37945cf8e761cdc0dd864713e6173a3efc0870e6e1cd43958ae914722a8454f849b04ca18943ef887f0e9e214c33447df8e6e1cd4574872b0bc61c2438185930da2162c57147a382c205745954751873e1cec39c860d07aa0fa43a8479985f646ca3a8c5ed08a61d440ff81be8ea30e5c1c68b49048d1cfe05f873b0e6e0e5c1c680750486186431f84150de5106639a8419154d1bce39d87350cad106639b873516c62d7c9338b5c817f17b41cc8397071a106403780f5035602fc0dd925b0b9f1cd41cb838d1832090c0bcc179147201fc51f417980f601f455040bf80e617b4001873b0e7202fc914860a817f17b4229839f07d20f02043c73b0e6a0e641c68087017e06ac57240d78c2e1bca05fc0870e6a1cec2f68399072e0e4c1c68385017e04440bc80f923e6293453a80d7037601ec5f781411809140632389f31831035e39a87390e762f6c1cb8385071a0e4c05f811102f247cc53a85ed0732021c07c8a4d01ae1cdc5ee85010b9e1a0c3428bcb16ea48a45d88acf00862fbc03c8b8d16a5173e2f6808701ae115431087350e721cec5ed8397070a0e341c980bf022205e48f98a7505b214e439b8bdd0e5649da280c5ed010e035c22984550c421cd439c873b17b60e5c1c2838d072602fc088817923e629d416c8539073203e4526873717ba0c9c2d081e30e5617a42f186810f0e1c2443f874f108221a4360851d17a213fc2808c1717ea03642ee417981ae02fc08887370e6a1cec5ee83270b42021c513873917b61cac2f685e90bc600d40bc8bcb0fbe29d429c82d90ea21a042e7928324521154229862109ce1c2443f874f10d21b0428e8bd109fe140c1eb8ce48b9f078c39b87350e762f742d08327006a05e45e585cf0e7e067c0438397071a01fc5a982430e6a1cec39b8bdd0b420c9c3ef8a750e722f6c29c82d90ea21a0405f81110e560e4c1c286210e1221fc3a788690d820af420982b1056a32523a8c7370e6a1cec5ee85a1064e00d40bc8bcb0b9e1f7c53a873917b614e416c856f02062dd41c9838d05351cfe39a873b006a05e45e587df14ea1cdc5ee85a1064e173c39c8bdb0a720b642b7810316ea0e4c1c692a70f321d3c43487350e761f7c53a873917b614e416c8c788adf078c2b745cf817e044439d87350bd2178c1cc8393070a056c0ec8b2d02be173c5eb417981ae02fc08887370e6a1cec5ee83270b421ce45ed872b0bd2178c1cc8393070a1a0c298817902b60764596815f17ae162c2c386d109661c144418751105e137c08287a282f31cd439c873b17b61cdc5ee80bf02220c9c2d085e907320e4c39f40d7817e044439b87350e762f7419385a10e722f6c2f4839907262ab40ad80d7006a05e45e5873f8f4614c40f182d9020a15be0a5927d033905e606b8aad0e761cd42b78bd70afe01cc05f85e902f213b439d8735144a289c8e241798b06044439d87350bd20e641c9838502f205544168b2c81af2ab439d87350ade2f5c2c180bf02220e5c1c9838d070a47cc53a80d702f24aaa093c0ad1865035e39d8735024e035c5e541278e6a1ce439d8bdb072e0e141c68393017e04448f98a7505b214e439b8bdd0e561a0c614812681af1cd439d8aad00e62894513801309a21cd439d8397070a0e341c980bf022247cc53a85ed0732021c07c8a4d155a15bc5eb857f10722ec40218bef17ea01ec25d92831046035c39f8bf30ff20ec241cc5e9076e13b22b7c73b0e6a2acc2d28bd1017e04442f485e30b4e2f1c1c283990b562cb40ee84750a3612cc39b8bdd0b422ab40ad84050ba202a405d8a4d018a2d8412b8b350eb220e42b786d10aa203fc039818d03120e341844b35817e044439b87350e762f7419385a103c60e5c1c9838d070a1db43cb80e1033a00d40a091f314e92ace39b87350e762f745598bad0dae2cd2559cab3181f0e341c2830898130b341a4837a966b2ab40ad84050e6e1cd439d8bdd064e168439c8bdb0e560e4c1c6856d10721d6443e92a50e092ace2a880bf02221cdc39a873b0bd2178c1cc8393070a187c376867d057a14742098bd102321e8a556c0bf02221cec39a85e307320e4c1c281d9165a1f7c416d2a914e91f7e05f8111253d173e2e787a382aa29d22e7c7350e760e142f180bf02220e640ec8b2d0bd2045c5e884bf0a3905ee19385a10e0a049693a86c081af1cec39a8019076a0ee45d88bcb01ae05ea06ac38d072e08f439d8737155902fe39b87350e762f7419385a10e722f6c3958393071a02fc3a7887f01aa04943108ccb0e122dd434082a0824b021c60881250e6a1cec043838d072e03541238b530462320a092c7350e76035405f874f10fe1cdc5ee83270b421ce45ed872b19961c245ba86812561035606a925b0e761cd439b8bdd0e722f6c19380bf0e9e21fc2d0872b01aa1884384868317961a0409285e924e1035609280d5002e02fc3a7882d0e6e1cd439d8bdd0b42021c512873917b617b41cb838d0b9e11641d283b317961a0c29884e1020a29d402e82430409173e0dd87a30376021c1cb838d0b9e30623d1c0870e761cd41cb838d00fe090c5a947558f161d5443886c48b9f090c4f944198c4217b41cb838d00e6090c22a89f30375) (ReplayFast.packedGroup 6 0x38c93f80790c422e445ab40558e6e1cd41c68399002a06ac57481e3002e00d4340873917be021c395839700aa014453c8a5105b214e4132849b0d8a21ac436877110aa038c93f813180f218841238b56809b1a0439b87350e722f7c39583990bda17a41c9838d02b229e44db817902221bcc10181bf08060134098801b052d04c639a873714f228b451783990bd20e3418581a715d204145e784ed01fa145400981310271080e39b87350e722f7c1cc83930bd2056453c853905b21a0439586c510e221243c581e502f204440a489b710d621b442188691102205451785ed072e0e341d2878704060ed41d98bc507d606ac07c8ae914a2319c020807b16ee2cdc8fa850087d7021c24987370e6a28b4517872b0732178c1c680770616069c574859f0bba10dc202858717b215742b08c76876b1cdc39a8a2f136e080c395868107320e4c2f4815914f21ce45ef817902221bcc1c68bcf0786041457481a70356023407d841884070ed41db8a6a82f326dc39b87350e722f7c3408399072617a40ac8a7905b21cac29c86c510d621b442a817907d249b410183d11792021c24681bf0e6e1cd43958393071a0a5c0ff8b5704be199a101c7350e6e0e641c985e902b202fc53c4179936e1cdc39a8399072617a40ac8a790bda100c3c385e90bc6146c05fc7370e6a0e4c1c280be82eb0b5c16c8b3700ba29e205fc2bd017d04960358b7e817f107c5ca40758b4249ec2f98708809b080c05f8075073e1cec39b87350bda0e641cb838d0356049407d83eb0376191c280817901ea03e40e3804d082a004a026c73502f2006402681750a2a04e21f5c41907d5140639d87370a0206ea20cc7390e6e0e4c1c6841500260ee400f82970d5110561c9838d03e20a5c5b74125824a1d44209417593e633d462a87350bd213b466c84d515ae01fc5a64125840604943c383eb037627cc39b873b02ea0fae2f6845308b2186420a41758c8e2fda092c399072617a40aa838d0356080c34080870e721cd42f1851d024a107c20c862507d62b9c0ba8ada88331ce439a8b55169e05d6359817487d717a42f1851d0d02080c1c6839903560e4c0aa8125083e079405f815b073e1cec39c87370e6a1cac20c86f117a6041408c8bcd18d613b41f58646883f1cdc39a8b8b02ea2f5220cc72b083d049604387390e6e1cd43958a6114b229dc53c8a7308320c942d082cd0c4a14ac0928708840702fc03a8681073e1ce439b87350e5617a42f18399072e0e4c1c68243047a18840f881ab0406004c07d80ff0eae05543aa8a5914ee29e42d083270e1221fc3a788690e7e104c166851d14e6106429586c08e7f0e4c1cf8075017e0e341cb823d03e2080c00980fb0e7d1d5e05f8075073e0e341cb823d03e2080c00980fb07260e149448c69235e318a3aac38d072e08f41cf8075017e07c4101801301f603fc1cc81ab0486188434087390e6e1cd439585e90bc61d4420981190a3a2f545e9841f15b51d461c9873f870a0af2379c1e505b214e43aa81468de316841938709033a17ce44384c390921e7a20fc2d919cd106639c873517390fae1d983d68407080c00f81be82eb046463740d7a4e61fb205fc0bf071a0e1418340d581aa2b8c5628163152903563d18b1902be2eaa060c39f0bf502fe1c68399035201d41cf87390e6e1cd42f685e3072e02fc0ba858b0b12030433d89cd01aa1a8c35084c30026005c10180d701f2173a0bac0bf071a0e640d48075073e1ce439b87350bda178c1cb86790dde17d430f86170d42161c22a8243097e130c2e783d70026014407c40d78bda105c20a878708b103561c68397047a021c39b8735175e2d1431280d51966105c20a40bf817e1cdc39a86790de102fe1c6839903521cd42f68397070a02fc0608bab01ae03d40ba8a471632057c61180ab04a2106206bc73501822eac1c68399035202fc03a85e90bc60e4c1c280d718f60fac63a856518ee030c0aa81d918c229bc9548b1887d70e7c39c87370bda11d420f84250be618641ea86a1061b0ecc22c40d781521cd439b8baf064e16845d58681078a021c39585e307320e140af8b1903b2030c06b8cfd0e0a159c2af887d19e61d6423a881b1742123423040d78ad2305c0c78c5281870e7c07e867b230903066398cc105f632a205fc7370e6a2ba45718ac50dae330203ac68107320e5c1c680bf035201d4038830d04861d441c68385060e01c437980d701521cdc39a80c1018610641f58ae9152a2b8c56286d702c631ea06bc7370e6a035a379c7370e6a178c2c585870c2e19f437743eb871a0e14183862107d6078c39b87350e562ebc5d58b190b420c9c38485ab069e057c44481c308371d5c3d543eb8e6a1e8c639430d80ea01c4054838d073202fc0d480030d020e7c39d87390e6e17b42f18385083617cc35083eb0c42191c30b92290b160c341ea83d7016e030406184190fbe1cfc60887390e6e1cd439585e907320e4c379815900f2293c5288a49146214d458f473f8e6e1cd45ab8af316a22f945a246f383c6021c12c87390e6e1cd439585e907320e4c01a806102aa04bc20986f3093601e40708b5716aa1dd419391e918111bce39c87370e6a1cac5278a5114920b3429a927687d701c41cf85ed07320e5c22a81bb0b9e27cc07c80b719da30641ea842f07d6336220dc071071a)))) (q (q (ReplayFast.packedGroup 6 0xc9c3834179a4d61e0a0bac0190fb505ce29e85c1093e17c20b8c6150cb905ae1d384910875035e2ee928f0389025e190872f04aa18a492680d7012d049e0f3807b0b3e068205fc1e3064601e40d040978e5e1664344870881170a241478f2681130b6429c85dd0ee6051a043c54102a901360ba8127011601a405487370e6a28b4517808707320e34026803501ca004c528809703ce099424d80e115d21db40d38171011205cc446815b175e2cbc5ec87a1068a16ac0e1404d809a0e4c1c687350e6e17a405f84f3179e1ce45ef816b0e6a1cdc1cc83930bd2056453c804d017e13cc5e78127145a28bc1c68bfb18b604140a08ae918da0c2c0d34127817e005400d812682eb1cdc39a926115d2025e05f804d0e6e1cd42f48393071a13cc5e781750212025a0bac7370e6a01342f480bf09e62f3c39c8bdf07260e340b58c5a817f022c05487370e6a021c39d87390e560e642f685e9072e0e4c1c6808d02ea02fc034806f00e206a457481e3040603e4528826509360b5c310927f10b621243ba80e100a601ec5e2817902b229e40218105176648bc5e742d78bda0e5c1c6824308aa173a101c3fd0c1505e60458175017e01a4602804d18b61cdc39a806f071a0e640d48ae9011a1ce45ef85ed0bd20e5c1c980f902b22fc45288a790082010c03d8079166e2ecc5e28b57245e47d41014175809a1cdc39a873917be0e642f685e9072e0e4c1c68019003a007c0d580f9054205645748a5116ee29e40818c5b17e21a1c0218bcf076e2eca05fc7370e6a28b4517801302f2013439b87350e722f7c1cc85e907260e344db8c5b07fa056453c80bf02e905e639b8735073217a41c9838d136e0ff40ac8a79017e2f3c0828ae9082a06aa05fc04d0bd213bc26080fd017d023639d87392369022e046808b136e0fd41f48127809a1cdc39a83990bd20e4c1c682a102b20ed42798b7714f2316c0838bce81330b5c111408d81161cdc39a87390e760e642f68397011a294407b83f50c150236045808d07ea023400b80d1044a018a046c08b009a1cdc39a873917be17a41c9838d011a01dc00d80991766049c62d83e909e605d65e7816b8d0e025a093c7370e6a01dc04c8bb307320e4c2f4815914f2022c026841515d204145e783e909e5026639a873707320e4c2f4815914f2013439c8bdf010e010c04c8bfb07d62fc2046c7350e6e0e641c985e902b229e40f9804d071a06ac0468ae9020a040c5e78b7709e6049c03c8b5703fe49b2093c3a50e6e1cd439c8bdf010e0e4c1c28bef013201045d98b370766302c280408b809a1cdc39a83990bda17a41cb8393071a05d407b8a51011605640d58a7915d20234081809785362dda046cc0517e2034c610408b8e6e1cd40458ae900ee17b41cb839902ea03dc528873917be021c2f4839302b229e40468097074a02645d9812700822cdc0bc8c4b0c023102093c1750e6a1cdc2f68397073203dc528808b15d2025c2f480870e722f7c03b839302b229e41d280991766023439d8bf102f2183204cc539093609940f3804301c60f8c3bb87f71011025e39a873707320e4c2f4815914f201342f6840309e62ecc5e78043020a2fc2046c04d0e6e1cd42f685e9003a006c20183b502d62eca045c7370e6a28b4517808d01322cbc04580970025026639b8735145a28bc1cc85e3070a07740ed830b012f007404c8097083e2d5a046c7370e6a10dc5d985ed072e0e640ba80f714a2001402687370e6a28b451783990bd2178c1c9838d02b2069c53c830b01fe05cc02184ef0a362f645fa8bcf096a2f52045c7350e6e17b41cb839902ea03dc52880870e76178c036808b011a12145ab8647178a2f243138126886f05d42f485ed0806007420a87350e6e0e645168a2f0bc60e4c1c6838502b2069c53c830b03ba30f4597811505722e5220ac04d0e6e1cd45168a2f073217a41c9838d02b2069c53c806b002603fc0c3829b179e041c5bb4179809a1cdc39a8393071a2ba40828103179e2ddc1d982a103fe029a0bac7370e6a1ce45ef89b702ea26dc20a83fd02f21cd439b85d710ae2164437873917be1cac21b8b3700ba089453c8539076a1b122ebc0870e56199a21bc21724d9107e39a8737178a0134043873b045a189c3238cff19b20fac62a4419820a166c3e14179806a013439b87350e722f7c04383990bda17a41cb85d70baa126c2498a51178a03d402d8059012a024c03b8b3714f22d5c57482d706461f0c0828178882b021c39b873504c6099459b805b14a10fae02687370e6a17a41d284db02f10ed602687370e6a1ce45ef85e907260e3415084f304072ddc3438bce82f313cc5e7413190b60156424877480a7099424d80de809b1a0439b87350e722f7c39d872b07320e340268053136e01540d58ae902f229e416c85390d8a21ac436877110aa04c4943860c8263078c01a80870e6e1cd43958397071a294402f8265093649fc112813101c505e65c2804c80ab013439b873500aa2e1453c405580ee013401a86810e6e1cd439c8bdf010e1cac0f282d90a721b14435886d0ee2015493c8a5080ab1ce402689b70e76016c3064053809a00d434087370e6a1ce45ef8a2d145e021c39d872b07320e340028019002a06fc0d58ae903c601545d98613092e14d4029804f14f2294416c82650d8a21ac436877110aa) (q (ReplayFast.packedGroup 6 0xf5a5ebc2bb026d2f5621383c297a70ac40904af387fa2bca5e5c51524aa0f5c24f8bca97a310344058bcfa32a0ec25e6c42d07612f2e1eb8b7f07e22e425e4c02310f71d0c5b0880d10f52f1e3da827e978b0a04053c7d30e89028e053800301452ee600a806497670b843674baf975e027a5d8c46b07da0f52567c2b105010b0e22d8acf07a90afe161837f057d2ebe19b823e975b0fb41f88b9116fe14442f84bab952a0ec25d0c0290a0121ee43d840a973b0abc6a74b9b8c1e182c17586ce972b08a43674b85970a13325c8c5730be12e3e00e83be9717132c5c2c00507852dfe33e84ce96ef039c04e4b75a32a0eb25b7c4b9104a208c4069195081621ec1d44b63a3be12f25b0ca9507592d7e30d923096af008c3a24b55881e477425d4b538c3621aa5a8c4d709712d3e8ee840e969b0a2479d4b4985622a9a5a3c82709712d1626884ba966f1d9c4014b35a3960f5c22d83db2336102a597c2d90f3d0f961f283d4965b0fa41ea4b1f843a07e2579c01924452ba60138d4a95cf1ea41bd42b3a42e2242154c2b305521e7a572c8170fdd2b8e1f483d695b70074911853b0be12b5e29f86ce959f0f6c5234ac58d621a3a559c2891e1d2ab68cb840a954f0a2413e4aa18c06196254ad195000129e615d8a7785be04e253ac30514b129ce01085008243050401181210f021d12538c0210e8d29be3a387d504f929ae28088130815298693483b4860b0c0c1824a598cf2186c37b86f50e4a1c341cd4a51851609f2527c4a901ed0c16182839a949b1b7c2fd4a49867606aa434c86924e61c12523c42d0759020e0698082947f13ec27f8f74947310b426a83b09463210c517c40f09ea116c8e54a2d8ace0f541eb845b09ea103c8ee884290af159c42b4a2787aa209422d880d081d27ce0118746911b46e43d9488189020f5243fc4d70516332243dc3db08b60f5243bc4d5109d21d601080d30e861d8c041486d851209f48d381fc90d70e7491848658c360e7c425486189a612e242fc847112921161cf81f11089216622d840a90af477c421484f897247041d8484b83e248c2185c39f06152126219840a908b006c18548438ace12f2420c66524d21fba41fc1e323d520f61a3923e8b9f12642e7417b8e5e05ea044c1e5011101d60f1807490771cc494c48398b2a4a7241bc2dd246d106629984188de3078c37848358e5e49ba417c1e323a9175e29985d68de71cc4379416b8b2e05aa0d3c72f034d20b63988cca903f078c93d481b85c647ba3fbc2dd05711b1639886c48d871cc4361419f83c6067a0cec1e3033906660f181988337078c0cd41a183c6068238ec72d0e391c7e396871e81b7079c06d40dd83ce0372360c7310d811c0e397870281c7079c07140df83ce037a331c7330cc519863998660829707940a5414583ca05120a3c1e5028d050e0f28142829307940a447058e5e1c12384c72f0e111c0639787008e0f1cbc38346658e6619923f3c7f70fcd1f2e3fb87ca8fd3212441b47a990921ea2280c7e90a011f5e3f487d68f2b1fa43ca477f8fd21dfa3b3c7e90ecd1e4e41e87928efb20f43be4765907a1d923afc83d0ebd205e42c881e902b216440b47cf90b21f3a3e3c8590f8d20264368834900b21b440247f9910220ea3fac88110291f8e44087e28fe7213c4304791909e1e423bdc84f0ef51d8e43287628ebb21dc3ae47f190ea217a2eec84b0bb91fbe42285dc8fdb210c2ee47eb908217723a5c83f0bb90dee3f9837a8e7b1fc41bd40018e7a0002280c74b000107060f081c0838707840e141bd83c206f2070c1e701c107160f081c4892f125c28043998b8a0e621f5c5bb07d50b5e39b82d6882b1cdc20a44c183de1302043c1ed010d0f0600f83c080a7079c02947df8e6649fa3edc543245d1f3625292288f770b8c8f840f983de03e2079c1ef01e503de0f780f6877f0e741df40f583de03d20d2c1eb034906a60f581a888430e8421041dd83d207720ecc1e903b10ef61ce83bc87870e741e144cb8746132a263c3a3098d0eee1ce83ba87af0e7c1eb43d5873e0f52266c3a30999133e1d184ce883b0e8420e4425874210920acc1ed02b1054e0f6815282ab07b40aa44238742108a38bc7370e2d1b3e39c86ce840b07c4102420983e208220ebc1e903ad076e0f481da8e531cd439447158e6e1c52389c7370e251c4639b8710883f07bc20f4175873a05d23d5c337241d1e8e110837b0fde1e8643687ba8f3f0dec2ee92190fe91e2e3f5837a8f0f0dec3fb87f48eef071c06447758902472a3b9c06901ca02823b5c0fb038e49723a7c06f0e9d1d6644687cc8e8b1d1400047418e8200023abc28903ed1cae427887a8827178c2c580ff0b090136395804d0e6e104c39586d5171d1d463a88c6314e20ac464a475581f6071c09e405b80b603223a8ca71055e0ad4634474f838e033a39fcc9b055e3312395c73708262de43698b7a809b1b6436b804c8cd31cdc0dd8b9b0da62e62333c0ad015e2bda309cbbb177218945a340b5835e00a405a8001233a1daa2ebc1e3020a0b540a545cf8086097403c92a28a371a4c2fd45018e66098c33444c184e203d221bc5c30a31107e257827901ed105619d871487d7127491343b7894a17c21dac7330ccd0e660f6812d03b90b5e34f871284071cdc173869b0d9d06ae0f581aa834f) (ReplayFast.packedGroup 6 0x172c0ee523f805600846b851e3a3c60d640ed85130b7e133a91dc569097548e62a1853b07ad48de25c922fa3820eba16bc33505ad48a603884750841489e30e847b0841486627e84b8a41f1dfc4015203895a03da8ffc53d0a3947ce1b385cb03b547c62698ca4a3df16f43758728a3d7497c37b86790e2d47a61ea91cb19c316e467051d58b8a31b28e2ccc50e0946f63bf810e8f2b1e544094d0780ae0562681c141009533ee2b28cd699d716ec2e084ce99d316f43944ce58afa2dfa670c53d076d335e20791dd0979330e1968177248132ee1fa8d62996b17140ee4cb18b92172c32e4cab84de0cac1874ca58762470425d4ca38c82328619a8712993f17140eb4c978a7632562e08310990b04fc151813a98e715f42114c4b885a102a609c3590b7e05fc0ec477380d2039400a8773013e0cdc9204c0f8cae02f432c4bc18c4a2f025fec341058e48925e5d21104652f0e2d0807f0c52067c2f987069783097c3324bbf8b862ef61b08728975b15341768158972309e407c4b8f8a7a152c09d4b838a9a05525c0c7150c362d76918871696b749f40a34b3f8d2a0cd42fd861b0e292bc61fc861095df113c5c74adb8cd6182c34d864094fb19ac52c8a7586ca195a52cc66b0cb5291e052809f04e203da437c66b0c85206e7d184d31f3901360268bac8ff701345e547c5809a29d23aec04d14b11d460268ada8e7f01345c84305809a0c121dbc04d076d05ce026817287cf01341f345f1809a206a1cdc04d24710c4602685f0861f01341cd429f861e0df4188429d853e0e1c14e473b98322ca239ac15f15850136026873b0e6a187467286588e732d6c5ae86d316b11cde40088628cd31f5c13f46138f8a0eba046c44502e90136026808d194a17fc68345ed929a252431289348bd316dc1a9923a8bc70d4c38f4413a3fa1c7a201cacb163a05745cc439781fe16040c1439394fa2bc40b08aee871b12fc2c343858bea17dc376817f0ddd08060728060837f067c02981bb8ea61e72046cceb1909013665d8c85011a32ac39c8c85193e17b4201808d08a232c439b842d037646f402687390e760e5c3058c851962327c21686fb196a17b4201808d08a206ec36983db0da21cdc2f1838d047e184c2c2867b0d42134467483ab23961ff422d8c4a809b327c02681bf04020e1437d85ff19410e162f68403190a02342288cb1085a06ec39c873723790806642808d0bfe325a0dfcc85011a33846588c85011a1cec39c860b0c1a085c1ed85ed0806114464f8201037e328a100cc850e761ce430583f517f906fe2168a47004a1fec3fe875d101a012c0248c730e761ce439b8bbd037e2f02061c2d90a72030a0dfc2d90a72126c13280c38d860ed4934886e809b327c6428bc30bda100c04684510e761ce430583f5072e0e4c30692210da232c439b85e90bc60e341c2804d0cf606fc350815903fe080418480c30826162c674813b024a1d446098b811706189459f40c39786030c64a404d990a2f0c2f68403011a11443688cb10e6e178c2c2804d0aca335c67d81bb0e7e1b4c5c1404d990a2f0c2f68403011a11446588c0f0cd201342168bbf192e0abc6614c0f8da2303a64fc4031a0617fc64f4cf5831a1de40874cd7880633d42168cd69927103c22d8c93239546f63558bc0a35f0ed409880e0a3570ab413e477780de1dda66cc2170c1930665d4815d15c12eee28a84ce8cd31cdc0dd8bbb0daa19a2309c73b0e6e184a609c39707260e341c28c190866304c2168c19880633642178c188ee700543b9519d8ace12ea8c2d2170fd9398626983ae99ff1f4c13e47998ad21e6267ec071019d2c3e5878b010232297258cc6d3163133ce0368445084133be11f809c99db1bfc3cf4ceb8e761cd430d86570e761cd41cb83850902186c9574cd183560602656c1e3064601fc94d49b784ae26da649c4f5097926de0e180e10ea61e9a201c40307b626da201c403011a3216656839707260e341c28c9298fb0a3c0fd4c7590562d42201c73b0e721cdc2f685e90c1a182c10b8c750806089430a925b0c82109c1168cd1250231f43008c8499a333443008c9699d3178c25f858498eb31d439d8735072e0e1412886150902195a673cc830cc9339639d8735072e0e14128847b0cad337626984b6999f10bc43b405180a203e2665c48d198b49cc3f54cc18fbe04c40294cb38aca12f2654c4110b09326e369817a992b1d440264b638aca2d8a649c6011925320e934889298f7185c4254c798c3201b4223842098ef205c4494c758e761cd48d54c7383761b4c2064c6f83ce1fbc3f68753052a03841bb814a98db0d8c0ed4c6b80ba0ba40ac4c698cfa160407f84cc98c70d74630c2df0575316e06780c918ab09ac07c4c53804a00bc6a94c4b901a102a3b3c767102531069399224987b10b41d8840d09a215442664c3386b20c1a614c58101fe2dfa611c2b51cc130861948306983b00a443d4125874604920b2c7450f22059260bc5810ded304633c869f0de92f96157827c96df2f943fe880d0816116c5b791ca9817134c7874c09800246545e64c058a8e05525fdd2170d892fde012850097eb47fc38f4bf3901a10325f8c65b04f2032a54aca9514712f4e27f8bd297df0f6c5b04be587520f6c1eb8b6f89ea2dba5efc22507ea183a5eec3a917b712e45ecc3db09ea))) (q (ReplayFast.packedGroup 6 0x2c928e3c1e905aa182457644e18bd60e440f488890d9e1a0434c84e097c717ac2f2839107062b8695d86ce8f7b07a4494892b03d60d041a38b030ee321d406a44dd83d21bf40ae892903de28f4495831914be1ce41c881df03d60e2c26e8aed0082098416a91c701aa2f8c5928733093620841a08b0310ea2c9c3de92a301c6040c3b88aff242e1e8436280990d022cc23dec2d504c201040f481eb07160e5403b8079031e0e4c0a582470f1207cc3de809890430b54130804106f6208402a8ae097c707bc0f48a3d03be193c3288b21019a2bdc247866706862f8c96551c794be0b540f781e902ba28f413080410632077c396834710421e1c1bd818f112e015407185d10e3d13760f486fd02ba297c39c84dd05960b641688b03164e2bfc302864d1649312634d87168c9b07a40ae81ef147a0c642f5820317664b3459486810e0a193444248758bd617941c192bb1765137637e815d03d213741a092711605217e3ac87168c9b49a493344dd8dfa057443a81ef03d228f439c81df03d60e2c26e825704ca2bdc592864d0c0e194c3288b1b164203548f584990b661c5438f92cd10bd137637e815d10ea07bc0f48a3d0632297c0ef813306f60a5402a8c1f163613743048b2689c31c1459444dd8dfa05740f484dd15fe297c0f78a3d03be21d418c8133052a0dec02a8c1f1636181c59284c30f0e20c4444838b18921c5c340869f1646166c09344dd83be1bf40ae8875063204cc14a8a5f020613740a54127820a052c09384e1006e2d82624c6fd0632057439c81e903d64b3459481a70e0a1a14312868115fe1eec1c94c1f808612645c9c14b15c3063c071487583d21ccc3988b250c0a2c9a26ec1e90dfa0574494892b071613743978b811651137637e81e902ba297c0f78a3d006e1404401882b00862c6c081892912560c6439c85eb03be07ac2f7878702660dec41882950986051c093840309ba2c8c1d583b319c6114430f85fb246219f427544dd824e07bc0f485ef0b3602fc0d0807710ea116422a8c1f074a01c494384dd189213f425e48218082098493e814a8dfb07ac37e882115c12b7e355871c904307ac1c587150e2e240c4808b5e8eb317941c192ba8dfb07a40f58a8d068a07bc51b8a5f0df20c6c5c98adf05b214e437e925f0eb2095c1328aa50ca22b723acc6f924be0b6439781eb03de28dc0f48a8d03be1e1c3c5882110ba1d6496791d115ba193c3288ad1154a16d405684650c02092a37ec1eb03d21ce42f283831a0a1ca406a81e903d62a342db872f03de28dc0ef91c715ba099424d87870f3e21cc37e86c4a38f07a40f58a8d0b6e1cbc0f78a3703be1c7c4488895112e485c3c386c504ae1bf455288470ca6123c5684b938df2297c96c925f17252ffe34e8ad297271ce468281eb03de28dc0f492dd15ba188c3128403153a2e4c5ff804300822b1c3048a98972707bc2f781ed172618241fe91c700bd2e4e0f7838b072a07b40338061044a2e4a96ec1eb03de28dc0f686050c062a6496dc06700822ffa96cc6f90bd617941c883830e521b3c30d86790de91ce62f283830da21ca439c52d78fda202428352d583de07a451d826516252b060f481eb162a057c560473583d207ac39a4a5583d207ac0f68a5502be2972969c053031e051a968cadf02ba2c9a967c1ef03d628dc933848f15ba193c56852cd82ba16845944a5f83d207ac0f68a5f02ba295a637c73105b214e48c286c28e730e2c368871503de07a40ef81eb03da035439692c7258a2c445228ba9157a29b42db85a1259a09941308257174a2ccc39c86050c0e194c5d38b97173e14e40218499015a1fbc6378753031e0372966c1eb157a0e2c36887151752168419381e9162216dc1a981ed14da07bc522872d03be4b343c3889723ae4b3c5d286ab174e180c5cb84990a6e1e7a967c1df0f0e21740f7926714894b360f48b110b6e07b453681ef148a1cb40ef82d505b22ccc5d38605174a126c30483b5172e216c29b8846a5970384964c7530e792b9e08a82cb15ce0712963c1e903d61b6436a873aa58b07a40f586d30e6b1cd458b4cef872a0e2c0f581ef19dd4b0e1ea91cb07b613d491b5057a5863bec26a9056955b10b45568a38a587134c26b8ef0a5830fd451652bf85ca151c0ac52bd82de06a295dcb5f0e514ae609a85c503b12ee607a8bb901ed026e04d81aaa56f13a418852b587ae127c8e552b386620a5a958c33904ce08f2957c423093a1092956c6170cf21c2c37a52ab82c209fa954c813081d4a9e120895aa54b1ffc8db929ca543172c394529f893a19f45bf8c970999138e2719222a53b135425d529b8c3a10921e0c39d07814a661f4860ea51f0bc413f4cdd89a648bc66e528d89aa329262cc4d318b146ce27e82ad23654a260f781e9250f11d40645283850e09fa940c19d038249ac3cb527f842e184293ec295026549ee2db8353038549e61938704a4ef46543d683af020e07ea5f5c1ef03da085c020806717d549d608281030c2549c61c88383057500f63be88010e8e043401e83ae8413006c11c8208871b16e41c6424587ea0f52120c24107120912937c02d08ba29aa936c06500be14f42568310a4cf099424d83b48a470b6429c81492542038228fc5230bbe147a932c53d0a31498624a85970fd9496e214842b0fd9493616c86c0a497) (q (ReplayFast.packedGroup 6 0x474204cc1b3019a05840b181e903d602642d485a701aa193c5444099836603340b18161048e049c0f481eb11ce23940dc8a930636164c39781ef146607b452987390bd60e440ef88470fda221c3df88050e0a1a0404c8a8500860f8c1d2830d0d9e2a42186c68103d207ac2f5868309e62a2a04cc68103d207ac47388e503722a4c0f78a3303da294c1c8838b0c06181c5488a7b0d0a0104130809916622a02123c1e903da07ac52985370a722a143018a90824f03340f481b302c605840f588e711ca06e4549831b0e5e07bc51981ed14a61ce40ef85d1091e12645448a850c9e194c30180d514fe2a441a3825705b22fd2066c1b30e7207bc0f481df03d60e2c52a80cd12322a0c51d89170d7e049c56082d9048e174424d848f16262c2c32786531702035457a873506a2095c1938bf4848f06cc52a8127158214e416c86bf03d207ac0668a830b2a07bc51d873903be0c3406a85a9108e177444a82910f1a091c38f836f183e1bf458380410c0e2baa186c6bf036629540938ac10a7207a40f580cd150616540ef86490bba1e34148884710e20b6448b81ef1476246426e8b0b0dfe19440dc8af50d8a1cd412b80af0d06307c06f8b0d061a2c1a37fc1e9019a1afc0d98a55024e2b0429c81eb150616540ef8649108e216c58992d507691bf63c682911725192606681e90366169c58584dd8c9e091e06692d503d22c4c0d98a55024e2b0429c82d903d62a0c2ca891703de28ec48c87390372499c39a885b10a60c9c02a92730eb2069c34086830d0a188c3128b0d15f62c241238392824f1afc0f480cd122e24640d981eb09ba192409385a917c6035235fc1e9019a245c48c81eb07161cb439780d510be2c5a324c1e9019a06cc52a85330a6e2c34583830d0c064b540f48b1309ba07bc51d860915d6010407180550df90c360f481ef147607ac54185ef00ee01ec1868b0889bb07a40f78a3b072b126c24c8b130c062c1a093c1b303d207ac0668a830b2a07bc51d8a5503be211c3f585dd110e1efc8e9920b05221e340938b130c0a180c5758b0704c20b5460f4127836607a40f580cd150616540f78a3b14aa1ce41c585ef0cbe099409386810e2e1cd40d386230c4a2c241c984dd161a091c57d82d11876307c03b830d160d091e0f481ef14760e441c5824700ee038c02082a103fe2baa123c38b0bde0e54123845903fe0ecc30744dd83d207bc51d81eb15060e2c1ca81050d12207c57d8077048e07cc0ff8aeb00820b54111412783d207bc51d81eb15060e2c93c8b170e2e1a6434d8b0d15f60b4418f8c1f024d03360f781eb0366057c51a8649157e126c13281e9019a035426e85ab0e721af638f8a61112519260f481eb019a035439684dd03de06cc0af8a3511ea23cc2d58a550e7207b40dc871f0e6a497c4488895112e164c68292170c922b04302860325b62a5a324c1ef03d628d40ef82d90a721b1442386ff091e1e1c55c82570ca62a8a066c4dd03de07ac0d9815f146a23d447985ab0e7217ac1c881e903be2b0c55f86510c9e19240dc8aa31572033460c873504ae02ac2478c3118721cbc5af8c370d9e30d456086bd0d7e33b2561c1eb0366057c47a88f30bd617941c8838315862b845604ac383de07ac0af8a350936099439985ab14aa077c29c8b2703d60e2c2c98ac30e2a1b8460cc1eb11ea23cc1c585930b1e2b0c55d851b0e2d2c9e42386fd90b60ed226ec1eb0366057c1a59271155d06ce0f481eb09ba2c440d98ba50dfa21a61a9834f01aa19445ac46fd83d6137455e81e9162227144e181b3174a06e460c83270b4207b453686fd174e14e416c8b2703de291439c81df10d203542db871f112a225c4238787091e095c5aecb9f0ca62d62434c1ef148a07a458881df0ca2193c5ac8b9f04ae16d4247879e8bc716dc2f1475990d21b120dcc38b170106ce0f684dd14da1bf45d3853905b22c9c0f58abd03de29140f48b1103be0e2c1ca8265093606d460c87170366064c18f8323032206545b58b432546010459981ff047d06ce4e189c503d22c440f583530eb203520c9c1b3093609943cf837b0326065c02a929500a606bc0a341b384ca06ca0dac2650a720b6419381b5036706e40db81b306f6015494a92d2836b0c9c2d0849b04ca14e416c879f0bba06d40d8829100a6063c04446fd964e13744e189c503da29b40f581ef148a07a458887390bd60e4462486fd05aa0b2c1688b3316f22dac3028875174a035424d85b70d9e07b453681eb157a07a458881df0d021a7434d8ba31832166c29991c4964f13744e189c503d22c4439c81eb07161cb43978be901aa30643708b5c8dfb137495d8c490dfa07b453681eb157a07bc52281e916221ce40ef838b072a0dec912813300aa4a548f592730f422e5c9438b330082175c5d18b270e2e306430185a1034e088c5d281f3093618940718b4300ee091a943c4dd2576312437e9286a577270c4e281e9162207ac1a9834b01aa21d45bc4c4983d6137455e81e916220e2c18f832716d6312460c528783da29b40f58abd03de29140ef837b23d618245cb51eba52a015429b8c1e964f1a0434c8c190b421c1237ec1ef148a09841328b330c0a2e9226ec73903de07a40ef8a5f0dfa057418c8a3d09ba17642e985330a6e14e45918b1b164e1ef427091c70f0e09841328aed0c0e) (ReplayFast.packedGroup 6 0x16dc2ec8621091e02b43ce825d168618e439d85a1108e221c384479d8e7a1e7c3a9819701bd06d60f68a6d00ce29ec29c873106f207dc0f78a4503d22c444e189c5030a02640ef81eb07161e745d281b503262ea41a98713103e03523cec1e9162206140f5886900ce29ec39883790bb207dc0f78a45013218840ef81eb0f921e1c3ce8889168601e460d80a30c6e1cec2d087088f9307b4536806714f614e439885d903ee07bc52281e91622061404c862103be07ac12e825716862d64418863b0ca21cec5cc80d50b421c2424a85b71989019e1bc85d903ee07bc52281ed14da061404c862103be4aec3e48be70dfe2e9430286031666019c0208bf88f93061495d83790bb207dc0f78a4503da29b40f48b11013218840ef81eb255a2b8406a872d0dc22e9413281930f0e174c299888917461c2434c8ba886f317640fb81ef148a07b453681e91622270c4e28185013218840ef81eb06f20b2c16c82d1112e29ec5b5887501aa16dc3e4869b0d3a1cec5d185a10a6604143848075110e01e403d88471686100c24d863b17491f260f68a6d05b229ec16588970bd62eca2ecc1ed14da17ac34085d905960b6444b8bb314f5176604c838b0d021f245d487130c2e07b453689c3138a17ac2ec810517462c5c27745d983de29145408b4304ba07dc0f68a6d030a077c43e85d90ba614e405f8a7b09864aec1bd487d81320e2c34087c917521c4c30b81ef148a2a045a181ed14da270c4e281850bd607a40f585cf172e21f42cf859b08062e8c1d984eb162f19f42fd487d83de29140f68a6d15022d0c2e78b9700f209740fb81e9162206140ef80bf0f861e6c2618041052a2ccc0a38609036229ec398837a8f9321f453d868317461a145b581ed14da0b6458b81ef148a2a045a1807904ba1a040fb8185013218842f5839107160a8427981f3076608d45cb91eb0f9121f60f78a4515022d0c12e887d174a1cbc0fb81ed14da06140ef92bb0c0a180c5998b9705aa47ac1bd4b1783de29145408b4304ba21f45d2807903da29b40f58b9901462c5c53d86050c062fac5994b1783de291424a8a81168601e412e86810bd60e441c586850d062dac5d182a109e607cc1d2920695031a040f78a4507220e2c418873b0f3a09841328b33174a181453d8685171a2daa3cec8310e7607bc52281e91622026443e8ba50c762e6424a807b0f3a1d4c06f80ab015a2d723cec1ef148a0264418873b10fa2e9431d8b9900f607b4536839107161e7461d829b16d521f62d0872f03ee07bc52281ed14da07a458889c3138a061404c862103be07ac0da849b14f64aec3ef885b10ba49a402a8787162e0b2c59988970c1221d45cb80d50a6e16dc3f7483183ee07bc52281ed14da026431c863d174a2e6403d859f10621e740d0887d02062daa43ec39107160a6a418c1ef148a126c13280990c421eee934866483ef06140f78a4503da29b404c83750646065418f832716862dac5d48639174a20c402081f716661a043dd483183de291424d80990c421a56071805510b619920fbcb43013218d45b581ef148a07b453689c3138a010401b8b330e8e07fc3d981f70bf61a54644478d8e121254662470183d607bc51b8abd030a026412e8265153a18e456e469383da07ac52b86930d2a2b4c55581071889137e31b92c481b307a40f5818501324ab4540824702be2b8406a85a90e5a07bc51d859514aa1a040ef86990d362c3457d8533020a0b4406c4247830a2a0452a8099255a1a0431081ef03d2077c0f58a3515062b842d580d50e5a1c0434c869b15762aa42c7853305a2041c06ccc5f0ad615a462784df0c32091c418920b18021e343f580d902951c060f481eb15060d4c2d58735258a164c43e8700950302649568681030a18840f481eb02c2058c57080d50db216a41a38a8115260c6c381887d882621f2540c1e903da07ac52986990d362a2c540810718bd0a4e0f481eb030a02649568ae101aa2a341a28a5f0d02077c17a92c705f61a6434d8ad315560b44083922523f60a4a56ec1e903d62b740ae8b24962f010416a80e3032a1e1a570c5e507061ca253dc18514f62e9a39dc18503d207ac39d4ac38bd60e441c5810502060a6c2778b68950b46b43bc800094f707a40f592d0912f06140f481eb16f22c040af8aae91270abc4cf474985121d2425c485f80da108a420c66b0c15207e30b8a4c8fcf185c33585fb0e721b7c31f47bf8fce22220c2c1e903d6061463847398c2a19ac32c46ff84ca126c8e786bc8dc319ac04c46bf8f5222548eb46bd84ca1992324c5f3033d1376132849b1081111e29c8b2e861b1864123c06d088e108a04cc1e903d6061404c8c70837706ec07141b9844a08120d9c2d10831049e16c85392491033606686d70daa2caa066cb19162102660f781e903d61ce40d980cd02c605845198099151e099424d8127037203541a386bc8373049c0f581b3019a058c0f781e902c228cc04c8a8f09361ccc47388e503be0e2c0dc926710b6211c2c9858f15262a2c38a87170dc2146a0dcc1eb03d2239c0f68a5311ca14e45f18a90824f07ac0d980cd02c2058c0f488e711ca0e2c093831b062a2a4c5408b3f0e2d049e06681b302c605840f481eb0b5203542d38a890caa29fc1a181ed14a6239c4728be315220b640f78a3301322a3c24d826503be))))) (q (q (q (ReplayFast.packedGroup 6 0x49cc0c98706836b06bc0db928b0291036e0f581ef146e098454c81ed14ae010c3038ac6816b07a40f58067151a07b452b81ef146e2af44808903030a02641c8838b01b602d40d781f706e60c5c1798315153a2aac31a81b514f614e4101814900822a640ff82a10d2617ea101c1eb00ce02d40f48a8d03de28dc0558aa5015a2b4432a8abd030a035411a81b7068a104c3c141f783d207ac0c2806701b602d454681ef146e02ac55280ad15a2195406a872d035e2af41a281ed14ae17ac1c881df04060a4c53d81f702660a540a485330d9e1a6456942938a720b641604203846a07ac03381e9151a07bc51b80b5030a06dc06d8abd068a07b452b8901120602640ef804100862a64563860914f61cc416c878b026647f490b82030c2e1c7c52680d4846b07ac03381e9151a061406d8abd068a07b452b81df071608d205ac0db03d6019c55e818503d22a341a281ed14ae077c1c580b5046b1b4417a87130d022b8406a872d052629ec29c82d917f604ca05ac1eb00ce2af40f68a5703de28dc05a8041006e2a643a387b3046a0c5c18a8a9d03f22aac0ff8c80846b07b40f5806714ae036c0f78a37016a010454c8043158e182453d82d90e622af40f48a8d068a2404481809903be0dec09987a9242e080c30b8a4d03d6019c55e81e9151a0d140f68a57030a0e440ef838301aa16dc0e28ae7022208d2101c1ed03d6019c52b8a99158e182453d82d90a720e2c38986810d8902d606d80b503d6019c55e81e9151a0d140f78a37013217ac1c881df01c2015417c8a7b0d9e07dc10192ad15562fa418a837a85f307ac0f78067146e02d40f48a8d03da295c1c883830a46044408a8235857a2ac20fbc1ed03d6019c52b82d1036a2aaa06dc0b503d6019c0c281e903de28dc39d80db0b3a16642018ad3032607dc92f823506f20be4070437983da07ac52b81ef146e010c01b8ac716c20db61d98ce285f3064c0f58067157a1cec18d872f03d22a341a281ed14ae026431085eb0722077c3b7805524e60dec38182d90d021b3c53d423580ce07ac0f48a8d03de28dc0568ad101562a940c281f701aa064c05a8abd0132188432985e319ce2b720fbc1eb03d2019c54681ef146e07dc568823501561954552423580ce07ac0fb8ad10e76036c2cc8ad303d206142ce84030b9a2af418d872f016a2a341a281ed14ae07bc51b89011206077c5738ab110ea29ec16c873d06f61d4c3d480e1038a00d40218117158e2b641e887da83ef07ac033873b01b6166456981e9030a167420185cd157a0c6c39780b5151a0d140f68a5703de28dc480890303be02b45738ab110ea29ec16c873d0ea6205c07080df006a010c03b8ac70f9a1f6c20283c508c1036e39d80db03271b442f2838303d207ac0c2873b00ce2af436a872901a9036e0f58067157a0c6c39780b503d22a341a281ed14ae24044818185013218842f5839103be1c1c44388890f0e0b2c16c82d1156229ec555887501aa16dc423853317fe1b3a05ac1eb00ce2af40f48a8d068a07b452b81ef146e061404c862103be176c2ea84950936123c2018add15a218ec31b873b153e02d438388890f0e0b5416c8a99019b181453d40b5830a07a40f586d50147193c06a4067830a026431081ef03d2019c52f815d147a0334051819306da0be41a187bd14f614e40fb873b259a069c441888511120a543a9823502961bf40a4818f091e02d406d4235830a019c0ae81e903de28f452f80cd0146064c1b680990c420be40fb92cd0e76069c44391eb16362214934804115da181c3ef8adc83ef06140338a5f02ba033405181930f7a29ec29c81e903d60d1c06a834315ee07bc51e8319013218840ef865115ba126c0fb83930c7a2c7403d859f046a216c02a8819108e037c21c845f0caa2c8211ac1ef03d21f7c51e41f7893601e4119921110a61992051c1ef03d20614033815d147a02640f587330e5e2b7459486370c722c74051807b17c103360f781e9030a019c0ae8a3d04ae099457b8add0ca207bc0f4818500ce057451e826515ba02640f5825d072618e439d925f019a32f20c9c1e9030a019c0ae892912560c6452f81df03d60e2c0c985d30a6614e429b8b2314f62c6c5f191c701aa1e1c27086d1258e1a64389419383d20614033815d125224ac52f81eb03260b2c16c82d1160629ec57f887501aa06d496386e10c9a2b720dac5eb0405064e0f781e9030a019c0ae8a3d0632297c04c862103be07ac39e8787244a0dec3e3881524d222248e991eb032620840da81f70f3e4b342cf84030c6e1bfc56e41f7830a019c0ae81e903de28f418c80990c4217343328add03ee1cec38380cd0c9e19443338b2083ef07bc0f4818500ce057451e831914be026431081eb0c7218dc1c98b1d00f208d405f9275087506d60ef8067063248940c9873d24d21d4c0f781e9030a057451e80990c4207ac06f807900f60e4c201863b0d7a2b720c9c1ef03d20614033815d147a0c6404c862103d6125424d840315ba18ec1c980791795019e0c28099072207bc0f481df03d60e0c0f68b1114da29140fb837900ce29ec3988539036a4ab457080d506a616dc0c98ba50bb22e7c3298b5904ae02ac57382bb112d17660ef818503d22c440f78a4503da29b40338a7b0e6214e41bc81f703d602640da92ad15c203541a98193174a) (q (ReplayFast.packedGroup 6 0x7b452982d901b20e4c29c80990c42033454980db8c72137454740d9862e09743c340cd816a0614033803702c207a40f681eb02c6294c16c853903de28cc39880990c42077c18d87070f0e221c132825d108e2a3c1c984950c762a1a051c0b5030a019c01b816103d207b40f5816314a60b6429c81ef14661cc404c862103be1b642d4834701462a4c2c9831b0e0e221c44488470f0e125424d825d150e2a3c31d8392814700dc1a380670b521b6405a818502c207a40f681eb02c6294c16c81ef14661cc404c81df0146164454386370c7a2a3c1c98265062e2fd2051c099030a019c01b816102c602241a385a90db202d40f481ed03d6294c29c873103be1d2c8fe8ade811307ac0f781e91466125424d8a870c6e2a3a01bc0b50e62019c0c280990c4207bc0f481df03d6295429c82d901121a04956803702be165451d8ae101aa16a405180430932064c066884706ea09744438709072618e439a40a380ce07a40f5818501320224956803702be2b8406a85a903de28ec2ca8681016a295429c873103be028c24a884710e2044a051c067030a00dc0af81e903d6026404492ad122e246457080d50b5207bc51d8595016a295416c85390e62188458480a3019a18ec3188393064601e43e1810315f610642fd8697161903360f481ef1476077c58992d50936036a051c1e9160e07bc51d85390e62010406c8aea806f026404492ad030a019c52a81ef03d628d40518043006e2ad406685910b1e156c55b8b6106da2aea066c067030a07a40f58a8303de28d452a809901124ab457080d506a616ac34080b505b214e439881df019a06c44388873108e1e1c24a849b156e2afc31d8637153d06c629c81138d564932066c1eb03de28d40c2806714aa028c0218ab500822a5c1328607157d028e0f481eb030a026404492ad15c203540338a830b5607bc51a8681016a295416c85390e6218840ef80a302262afc066837504ba2a6c31d8639156e1e3439a40cd83d6077c52a81ef146a07a454185ab02262afc1a981b5092a033426f8ab68227099424d81b4814707a40f58a83030a026404492ad15c203541a9806703de28d452a80b50e62077c2c985910b1e15642ad82030e6a2adc55d8cf1157e18f434f844304ca2a6c5548ce3063a0ec4149880302261402044c1eb00ce0614044815f14aa02641c581b10b2616442c785550e6a2adc55d87130c6607dc04c818500ce02240af81eb03de28d40518abf0936099405a8a5505b214e431081b7035e05243dd878883ef07ac55b88f511e607bc51a8043006e2ad45b085fb076619f466a41b783de07ac51a849b04ca038402a885b0fbd06c60f781eb00ce0614044815f146a028c55f85ab016a295429c8731013218840ef84dc814707bc0f58067030a02240af8a350b5602d452a82d90a721cc404c81e903be080c0518a97036217744238291110e08d454d825d03ee2adc31b81b70e6a2a7c369879f01aa0d3c3288aa2846b080c0f5862107220e2c31c8735105a2e3455441f783de07ac51a825d00fa038c0218607156906de101862103d618ec31b8a9f0e0e1cd20d8c067030a02240af81eb03de28d405a8a5505b21cc404c81e9092a123c55b8ab90c762a6c327825d01aa0d4c0db80cc814702640c2806702be080c0f781eb146a16ac05a8a5505b214e439881e903be07dc24a848f156e2ae431b873503621b4c05141b182be07ac0f78a3503be29542d5820303ee125455b86370e6a18ec54f804104c2188406687070362220c14a8148840707ac2c985910e6a18dc55b41f7808209840dac1b50bba0a4407040cd83de07ac51a862103be175424a8ab70c7618dc54f87350f0e2224383408983d207bc51d8185013207ac06692d504ba095c1c98af50c762c2424a86510111033603381e903d62a0c2ca81ef147602d40c28a5505b21cc404c862103be033406a81b70112125424d848f16122c4c585863b0c6e194c1c9873515ea0c8c3838351188102260c2806703d207ac06a81b70b522a0c2ca80b514aa14e439880990c4217ac2f2839103be0e2c1c181ed108e221c0d387350e26185c37b867d1586022408882bd0a3a2c3a0dbc38b0da21c4c96240d983d207bc51d81df0c0e03620c9c0430932036e37e85dc819b019c0f481eb150616540f78a3b016a061452a85390e62026431081df019a19ac06cc4dd162503360c28067013207a42e88621019a19943358b12819b07a42b181eb1506165448c89170c420e2c4299273034e1cd440f8712816b019c0c280990c4207bc0f481df03d607b405a815f0b2a058451d891714ba246458a80cd0c121814583839516264b5429b87330fbe216c8f58847059616a43b88896819b019c0c280b502be07a40b08b1503da29740f78a3b0b2a026431081eb15d601040668681255a2b8406c80d50e6a4b14193870911060a542eb8b0d0d3a2bec0818c5e819b061403380b502c207a40af8b150bd60e4436740b580ce061405a81e903d62b040b18a90816b019c2f58391048e1b3a033c18503de07ac0338abd146e02d4130826515322b740668067016a06140f58abd03de28dc1328add01b6098454c837703d22a340f68a57070614e40c98149022204543fb8ab08327019c05a87010e7607ac0f78a3704ba2a7404c8185157a099456e863b159616741ba86210f0a) (ReplayFast.packedGroup 6 0x2bd2584c48125852c1e3c88168960728b401183f51aed2bfe37e8a2d10160f6c5ba47c790ee0ec4401877f0fae1f1a57ec2510cb52bee1ae825095f306bc8fc451b83ee146a57bc50115eb20ac401889689c30ec427084ba95db0bec87345ef800a0024239855b084217bc677845895d713d492b451ba45211d428d4ae78ace4662570d04901fa3dc256fc5870ded2b7626b84ba946710b45194aa5885a2a9252ec45d14ba4aa256dcfa101f63ffa56cc35903b12b467ce80fb1ff52a7654e80ff01fa3d9a563cac701fe03f47b04ac79fae03ec7bc4ac39ee603ec7e94ac19eee03ec7ea4abf81fe03ec7d84abd9d9603f478e4abb9d9203f47854ab98c023dfa3b4c7691d952a0e5418ec8956f403c07e8f688217078c0f2810a956b019c94b814895633b1c07e8ef6955703fc77b47bf8f7e0c02554cee501f63b4a552c56723be2a8e269919c946b28d48d64a9f8eca1eca042cb3701092a767d180fb20012a6e2e481d8953308c48c64a9784fa2a4e1569082952310d41188084951f0a3c8984a85851e2a12546cfa701f64012545c43517552a263bc87d0832709d40c94a5789aa295a543d1a704fd2a0e07d8ede95030a1c6f04a7f84421f0442e4a7d85120a1c78f4a7ba10a08c46fc476981f63b82059c769016529b62c1842494cf0a1c0fd4a4d804e2932531c02d0e8d297e072809c94bb00b42804a5b89aa2eaa52ccec701f63b7252bc4d31e3d293e5278fd088330c6420c4a559dce03ec76b4a53827e0432527c0fb1ee11f7601387dc949b00c46a746e189a61b82522c4d5050e1f6251ec88d18f900ee01d810c8de30f7c26a86f1075d28de0728005146d28ee2b38460946f08040d88062946b483c1d84a3389b62eaa4e2c26b061d24ae931806692070d8c0ec48f58a7613b2473c5bb0b15239640091b9112f2f6c1d7488989ea1932443c42d10f521f61398279014121d632783d490e710942dc858890d3027452780a4907b00141fa806490770cc411f483186520a62410c56723c1207e8d884b88c270f7c30947f7814e09fa3eec3df16c11f6e19783068f9b110418843f387e60f5a3e5c32d24811f2621292af19291f1e13e811902191ef62f384f28f770d8c32e47a396ca2be408b8a628f3f16fc0eb479d8b3a211a3c4c78915fa0454533478d8cde195a3c4c11f0232296a3c3c09f066e02823b8c36303b91d7613580f68ccf199c72b82871d511cf6285873b87e20f5a39ac80307611c260fd870199fe1ec220dc41b10e508ee11d8237061d1bfe2b38a2d09760f6c91746fd8ace1032378c7ff236e4862370c28909721d2441187ad232a07f431483b08d7b0d043d146ab87e2143c1eb46978a0220ac42146938bfe3ae22bec28917c908162be8205253e1092333c2891d1d19361fa83d68c6b10b4319c02f10f518c62b391a08bd30a248d545dd8fe61ec22edc5650bb32f342168bf30ff9175e14485d385f615a48dd45d18a820f4a2e7c67304a1158e2108425084e154465244e18aa213822adc4730842146e8f4842489c711cc96144e1884e108a26fc22d014913762138bee88c3209c25d444783ca111a22fc1e515cd104e396920085270794149440383ce1bfa1e8c1e709b9049e0f28126872b185456d439383c217a21c8c59f19590e2e2d4883c81470d04051438383ca31ba1bcc1e724c10dde18a8bfc806f00dc3ae436d8a6e173a03ac32700e90dae0f2883a8227127408940db8cf6036a17cc1f1254d0bd61928bc28403005410042f38e5e1bc2033c53900cd0b062d09278857b00b491f42b787f2138a150c53924990a4607e8bba848f185452c42358c2a29f2102c61f18e5069e2d081a684070d7c95c409b866e026a0fbc071251107be1b392a083db0d9c92541eb8a7e2eca0f4c4af1721077e1768b82836f0d6c8f741b58a9631aa0d8c2e902a9064e25180f4830b19ac3064113893e0efa06dc4e70996001491140d987020e3c15c40d584ce0942066c01b0472081205ac2590769028e18a82c70e7902661c78389052d02260a482b70fba1e0a033c2d90d8500de0f481eb013218840c28067006e05840b180a301aa02d404485cd0ba2169c54480cd15260c6c383888524d207ac0f781e91466193c35e8a8e819b07a40f5818501460354033803702c6058404c88e511ce207c57040b58da22b82044c1e903d6061405180d5016a019c01b816103da058c529853903de28cc39880990c42077c066836b068629fc06c808915261c1c4438847093619445474089813202d4398818500ce00dc0b0816303d207b40f58a530a7203341b580a301aa036408987cb06de07bc519862103be02243f7926903262a1c0d880db072506c603e82328327022431081e903d6064a06cc1e903d62394473838b0b2616442c78a93150e2a2c319881f0a361c4a066c1e903d6061405a8067006e05840f6816314a614e40f78a330e62026431080cd10ba03641c9831704ba044c2ea85930b222a4c54381938c6e19945474113911218840f481df03d617743838089152503660f581ef03d228cc0ef80d90bba125424d8a870c762a3a06cc1e903d6044a066c0b5030a019c01b816103d207b40f5816314a60b640f78a330e6202640ef80d907260334089c5930b222a4c31e8a86819b06140f581e900ce00dc0b181df016a1cc40b081ef1466))) (q (ReplayFast.packedGroup 6 0x2ccc74b4409845e029c5c185eb08b6102424084d516ba2e847524409814e13540b482870f8e109c21a842d17060a1c00280090efe1d343eb810f03fa09f40c6822d055a0294700422f9796029c26a822f161a2b6a117c169014e0a1c26a83c517061dfc3a687d7021a07f413e827f15c208bc1a0842d17ce102418088770b4a1f9435c852d0fd21422053cf15001e004431a85fb09ba19ec2628abd02d218cc3ba8b351ca23d3c7a68029014e2d2226ecabd022200242ec8abd09ba2ac231acf01157a18d45e84b9188ea472a55ec4dd157917be01481af17921d1226ec5ef15fe00440078bd10bf63c6c26e86790012156c2398c59258513760ad84b308e6002426e45ef9e4205a42f7876909fe1b8478f45ef801e00445c885fb0cf22ff40b481f30c420e942f78f1a97fb2f9c7914bf387e21b1c3054a5983e6296217bc02f055a0bda5f5c3a50c4205a40f981f697cf15942044b07805206bc583874497232e445e8c61d1e352e4620485650c363c8a204c42d1722116c204880b101e46548db83ad17b212f25c8c3d523960f6c27a8b9097931e040914a59874a18840fbc61d0bdd05a652c816909c607dc52c8ba5801230fc2ad4b999cda03ec72e4aa994e6356a541ce5d14e6352a52cc16903ee2964840842d15522e945cc8a82974b05a40fb8aff21012b867ca80fb1fe12aa65548ae1085a04445958bc91a712c2e27f881f159d2b867848aa997a22aa2556c4d515592aa62f5848116163a0a52cc16915522b8477a8aff14b12b860b484d5161a40e2554ceed02d2135458685eb09022c2c73d4a399472159495241f782d207dc27185ff110f002462e855a8bd7135496145e59f5603ec80445d988e6156c8e585e50bd614720fbc169110e17645d281f701f617fc77441f7910e17640b481f7174a2aa42168b2b15c234d25d2cba517a310b45cc4ba589aa2e0c9618ba501f612045c68e72974b12045c68e668bb305a457f8f1b09aa4b0c2ec8b83171a17fc2408ebc9627084c2804887805e221c55d4af785060432560c02f16252aee2ff90ee89bb21cc8e541f79dda07dc26e4aad85161f1a26ec4dd02d2135455d92c308b62ab45604abb82d200bc54a903889bb2aec0fbc0090ab613740fb802b18492aee0b484d50bb24b0c2408af71cf505a60b48be7174a2aea595c22507ea192c41e47918ad6103217bc2fb178905a60b48be7165605a45d28be705ee3f8407d8f8885ef05a45f38011001e42ac216909305ee42d45af90b905f615ac2068bd1101e1e443e98167021209fa5f3c169178717fc87b4ba582d22e945584b2b8c3a2caa5d2c0090ab613740fb80291859137600484730c3a0f5426e842095632ac4855842d10f600a40118e8517d235ca558c02f110e43a251bc4ed0d491ed632683f5146d192e0ef861082d318cc0b480fd0f6a2ac4769842d15762b843258d3495c3009443d464b8022003c326864b17d51ed60b487b51e360044007842d166a21ec2628023005e17ec3258d38953b17fc7a747b59dea10b443d802f1dd505a60b486338022003c5e1416981fe2b840b48a9d1ffe10b43198fdc82d303f457080ff02d23d8c2ff8f6c82d32b8407f8011001e2f9c5d2842d17e60ac42ff87b51fca19ec2fd864b02d12fce21680ff0c663f9a5d2c0ff174a17fc7ef4be795c203fc7e74ae181fa00440078be717e62b847d0842d166a3e0443d84c5004a17ec3258d4e97e72f9c008800f17e62ff42168b3510f61314011802f0bf6192c6b64bfda24e17fc8484bf3a09a17fc8104be781fa2f9c5f98bf98bfe3dfa5f9c0fd1f312fae26285fa97cf00440078be717d617fc5f7842d166a21ec26280230bf635ac325c2450c962f7a5f7c5ff21012fae877842d10f600a4011802f1d1635e45f4c48104892f9e008800f17c62ea45f38acf0faa200440882c320712f9e834842d10f600bc8174be38cfa476a5f0c475048905a65e48d5a823705a408d828097b7008c6814bcb9fe603ec7cb42c38586312a51bca370401156e30e855a97872eec2628b36977718742fd4b35885a2cd25d9cf6d055a3f9a5d3c6f9174d2ea617d9040962f187c58b4ba785061a9a5d2d01d01fe45d25d1cba301f603f480b4ba39ed603fc7dd4b9f8516417a2ecc5670bb12e6626a8b6e96d31d345c14af780562bda17bc28b09b610b45b48bcd17a2200c0b091bc846708cc17b8c912425138e26a84e287530ea425c4b97a10603f47bf4b939f2a03f48744b91897a47041d64b2b80122caa5c6c02b0a012e0e26a8af497030ab453747b589b629443da8bcc96eb0ad47984b6b855a2f125b4c4db05162f1c5e64b6789a20eba5b2c6c316ce0f82226c44d062128d614784db14692d3e0a08b4f16ad28d62178a3496bb312c8cb8bcc96b3136c78e4b4f8ef604325a1c38702a92cfe21383ac966f11cc8e5447f88fe11b41884b33875a0f6c4404a378a8228da598c58306192cbe2168c1c965732642ad4b2987b628b2593c4811cfd1e56206879502d12c961c0823e9463159c280882b102628c2591c56716432d3c94e4b1d88fa472a58dc58308452c662698af6962b4454584c4d516112c4e26a8af6810b08c40424b0b89aa2c2a042c435031e02141d84b11845a494a587c0090a350ea627a855107ae108c1ed842707512c362168b6e95ff10b457f4b0b9742) (q (ReplayFast.packedGroup 6 0x17fc852411b82360e7c259867f0bae138c26987e50f0207c42fd861d13e643c23c0cba9161640fa2ebc4e30bae1e0488244e3a20213fc15887992205046e51f84e309a61fa45c084bb0236208c2178bce947f12cc33f8b87147e07c41d08bba947f044451f906289c745bc271917097032e048af4b87a1ce175c8714b5d873e2d7a581c1f123d90a060178b028237134c5528aa310561f5c08d828104fa0bec1418b5d22da082471b411b855a046c8544207844a005c103451b8016146a1ecc3d925352be626a84d31e9927ce17d8af909a642bc1568799050213d43ea864d13e636ca57cc2fb0ad248ec57c882b0fae0a0415690af1d0612043ba83d509ea0f6c66e4b81a2b6134c2e9828b1e7d046e17d856924762094415878f0fae046c2804af985f615a457c4b6b87424a4a23ace8d08ea42a25aed0a920c617a48b84b5580e2146a5a4c70b18192cd62fe9094965f180480f4b2b955a41fa374c4250dd2195a591c1fd0df22c8a270c82b1006134c2704b23845a19123b4c6790ed12c6e30f8b1a94db187c5364b118062048a587c02302451f863f0830095ff17fc8b94af79cca03ec73844f99fde03ec7c94009801217f48448601001313e40048aad8bfe439227cc00920fd0e0e26a828b10fe2ab452884f90faa1f443be88010fe2043c08683af0d1e167c248838294ab00bc1568a54959f17f48654ac183a6032254ec5ff22392a363e9872b04fe2e9c36d4a3fa0c228fc158879887530ea41404a4f8ace43c23f4c5690ace457a36ec56922bd17ae2ff85e58c023d1a004c4b3001108ce385863e83ef17fc78140098012064478a85eb170612045d08e8e814f009469240098012064405386dd0bd611cc11981f7212108ce2f5845b16462e0c3a685eb08b6135430a866b16de179421382330c862c4454646dd814e064436e87e903ef17ac5c1847303ed1fa636e80a709aa06443f48a4f1476009465d8a2c8fd3064405385eb170612045c6812917ee349236ec19120f5029e0c88f148013064405386dd0012331c2ad91228dbb029c79684050bd6116c8918f2d1f4a03ec59190028bcb2c8c3f485e48d6b19ac30743a98d6a1b720c8c19117860ea252ac28714dd0ea6841819194aa06441d48a590bfe40fa541c2dd057529560c8881f8bfe3c823c0c4ff09a6207c5a4412389fe0ac43a292570f021f4c0918163159d138e15884ff0f310fce28783f283230ea40c884e31e0120f615884ff1991138e088901f02d22cba119c011001e221a0c8cf0109c63c0426a83a9014e20f480f828717061dfc3a687d7235a042c087810d14ce07f413f827d03220b2c12d8232907b2a0c54e828709aa2e0c3a68b6f084e295430a866b107a07f254ecf6f01f63f32443c617246120f611686428ed31c2c35343ab993e075c23891ca875320f42ff883d07561da430c8b0f110e0ea45c68e9c910f221c1d5483d87562e9441e8619161e0ea473f8a73025235aa41ec0a7001232742ad43a989aa0024415880307524a723b4c0a7001234042ad43ab8ed20eac56083ab107a2a72425c5ff22ed20f61d58769107a17fc09486150cd62d542698b6f084e10bc32182391bc520f62ff80a71eb10eae840884b09aa1da408882bf15fe2cac15884ff075612e422d882b0fae09f41418209107a2bdc21781291a192cae57b81291af1212e3b480a700223c4478684ff025234e40118a2f0a023c4c41586171096302c25c483d89aa102c405880f232a46dc5ee43ab89aa0e941ea91cb07b613d429e851d097216e441184ed232a2e1c5c4840707551da63b485eb170620f4554cbef21dd2a0e7ef80fb1f0d20f622d8b23107a17fc0948481166920f6094848115062e6407d8aa882532cac3268225025220f25abc025112d1da63b48f4f0bfe3c223b4c769145a2d5c5ae85ff07ea34e25aec3f51a8d2d5e2b38897004a3c025aacf5b1a8e21940118a2f1ebd2cd659a80fb16aa2c8c8774b559abe29cc73a4b359ab229cc7354b33805e2e02597c28704fa1f5c5c14a89951209f257fc0a70bd62e0c280848115fd2bde26a800502822cbc5ab82170ef62bdc1034b2f80462d5c00091b70eb612e45ec8bda964310bc43d4aff805e00a47434ae1805e2daa56dc2fb21fd2af617491e48e031c049614ab189a62bd254bc42f16dd28be2b288978a02495c4098a2e9067134c44b4509906614222ebc4d30bad29661438b830e9a1f5c533827d041a140252ac0a714aa0a1c5c1874d0fae299c13e820f1f1603ec7f1483b804a28ea3f2cb290fc91fa62b28b208fcb134c9178aa28f8f159c85947b589aa17ac380c56508b62d5226ec2711075102692386c0814f029c83d822f8bfe432a0fbc481171a3a920b4cf7f05624222053c16903e618841d281f70812137420480fd096605a411780a7050e1f1c3e887d70f5a0b0c53381fd21021c04118821d1c1e1ed46c147c784fe09f417d8f9b055a422a380cb9321e23a5417d80290fed10265f584088587200c40982c2881308bc0ad810102221024319d0f70bfe2e5a204c169045e029c1438aff170643bc84087d717c908be1178633081108be11780ff0bb118d61588bb28bb33fdc2ff8fda89bb00440078be2881305a452c822f881208bc86244c58e02299a117c40921d210241178b2f085a029c0b484c5050e1f5c54b44c59006) (ReplayFast.packedGroup 6 0x109c1d987d9210613d4346800f000e002c2fa884f20fa488c78084d10972208c41587790fae043c13f818d05e206247ed82fb02c2422c6088994909f109c1d987d9210613d4427882589a21b823ecc68d20f607c480f85f7001e001c26684d109ce3c0483e828707621f6440182170efe043409f80651ad6011c4c586698d3a18421d9c4f5084e323c252853d062219a426883b320fa0ec43ff91b70972420c28886db823641fa334c00b0bea323c0b984252102129429e83110b8613d4346907b0bee003c26690830db61a9c37682832116159425e8a1f143a20ac36a86688db7002c2fa8c8f02e6109484084a50a7a0c442e284f5084e003c37c8aa72116159425e8857104a3f6c43c818b05e21b6a553d07b001617d46478173084a4204252853d062217142e184f5084e1a340f8901f0bee003c38586f708aa0bc442b8fdb0306024c78080c9050e39fc13f926f0fa61d1483f80290a2e3dfa346d087170e420c34684d71e01290e2e186f68e930bc42fb85f50df22e22346cc8f154e290c003868d20fa2adc1e18ce120f62e1c84184f5210e07c480f85f70bea12e43a48a0510561be43eb91a305e22e2636b86f521152ade5c390830d1a41f455384f5148613441d984b9156e208a5c3c68d20fa2a9c521907b03e2407c8438289191e17dc0078007001617d43a683b3097e108c0b9829d2102263c4ca840713191d361e18ce109991a36843868d03e2407c83d908714860f6c55384f51702420c14483af10061ffc3a687d70fe607f43488b8723462a9c25f86f920f607c480f9087051217dc2fa82f10dea422c36b829d13292e1e37c822d154e290c64785f7001e17d42668ce113ca191431490849703134c91b4aa783e20a740f8901f154e41f452183db210e41ec1448993170213441d788030ffe1f5c3f9868f03e2407c83d828904fa1acc8444b81a0f607c480f82890bee003c265899109a6420a553d07b03e2407c84382890bee003c55384cb21060a7478084d713212c3e83d800f05b60b9409d816913592a9e5218543161e323c18883fd154d2c9e2de84ce954f290c1d9907b03e2407c8438289156e1f4455382a302d2003c00585f5027a04ec2e485bf257e263c2128995131a101c8404ab789a207c480f908720f60a242fa87ad0fe207f4348822d0df219148428629053a2632553d07b03e22a9c80f4a43961e07c480f908720f60a2464785f7001e001c55b898b148635ac59383d7132641fc59f83df20fa2e0484184fb21112c9e55b8b0f20f607c480f90870512323c003811b20fe0f542e08b2320fa2c9c3468990964f323c587811b20fe325c1ea4a43956e2c3c83d81f1203e421c1448c8f000e002c2fa8a4320fa0efc5938b230b8617042e285b907aa263c212907f2102117473f8657019219ac8c14b27800e290c83e922309a22adc58781f1203e421c83d8289191e17dc00783d7132641fc59f8b81210613f47bf8b27054609f43e887ad0fe21a3c35d8611042e299c7804b81899e0adc2dd831094872adc58781f1203e421c83d8289191e17dc00780071702264452183d7132641fc59f8b872106133c2dd83110a8e232403282170e120a8c08c8b271efd2e1e55b907b03e2407c8438289170226441d284b309e1290e55b8b8120f607c480f90870512264429d8a4289bf07f426f8df897031a348434b5985c62d061738610967f262c4c783c713252c9e09d813d0a8e17241884b23a4462c6e29d8310962f08c44ac4b0fa1122c3c1f68b118bfa41fa587c5e70ce22e6a346c4db1e0117762ee868c961741ec0f8901f160f0a1c7804ab783e20a72536c1810b7e0622370c11b000e488c83e8c8f001641fc1eb83d509ea170453690830dc2421c55b855b08d6420421690850cd62fcc1884ab7800e488c83e8a6d21060f5c27a88771e0129b61ea83d7000e488c83e8c8f20f6002c28a82bf1efe05a42ad89a913422c9c84083a718391b8683d81f1203e0a242fa84d30dc22bd44278749210a1d342138b22947f135478049f3888a0efa3f4c4d316b101ce300861d0bfe01cc87243d388f6158a039c02f004611cc2ff8ff700e60f4a22fc34b08bd104e2d7841287a31ccc1e844038e66100a1c9c72d07251e661d08b168f032afc55b42058c3e081203ac72f00e902d624680b48dff01cc58d467f80e629b21e9c4250842154421383d28ba3152c2e843d3a4ae2d8427a83db07a517be2ff8e348baf15440c5451b8af21092271c39f230d11d638586ec87570f6c59f412383e22d0208dc5fd2111008e011860116224222011c11b09c60eac27f82b10bde175c09190810d2e2c9c01182451ad5048e2eb84ff056217bc1cf81230c3e48c4005851b184e156a091c5d709fe0ac42f7879908ea091409180231af50eae08882bf211200bc1d590ef0cfe14042688b3315c2204c14182fb15ce44143b490fc87570ab41cf815b02221bfc882861f2462146c1d58e9d035e245237fc2ad0ad20bec3cc8b0709ea2e4474e4383a31e2c7a140c06d0ab5046e271828109a6046c37f838317de19fc858438389a6187c1c184ff0562213c2f784272452175c73f467f805e28ec8774383a1120ab41c18f2089c743942eb907e85030a0427145d7805e048a140d1010bae0a0409145d789fe0ac42f78b0f1b122f8474d4281805e0a0485744e3a2de)))) (q (q (ReplayFast.packedGroup 6 0x3f842b590aa8f8f1f1c2b485651fbd1f1e3e38fe8950f10442c548f590f2426c84f84d71e0921e643c8c0b1e1521e626d84d5216921d628f851d0a7a0f523ecc0c71536032a3adc6b31ef91d2613c80f480971d6c10e927700951af633d84cc8d1b0d74136830e87cb056409b43cf8c8618fc19c8712876719ec27384ca875b14ec3e4413fa11205a409f92b5162104fe09f83ad076612fc47a413f82d2179c2f083b30d1a001c2738113027e0f9428c413f961641ec1d9868d09ce420c78083ad0aa2134425d882b0fae09f415188230ef2043409f800f0e9105a61d984d116160eb42a8868d191e003c37086bd0b7e0f3c83e84e71e02420c25d88230ef2043409f813902d10f3e35e87d9191e0eb41d986e10d7a16ec8e5907f161641ec2b9857521160a7c7ed82fb04fe27044de87d5079e1d1a3ecc3a50bbe13b41d946bd875a0ecc2688b0b0aa21a346468c91191e41ec0f8901f256e0c4483e84e524723c04841907f097646ec411882b0ef21eb48ca87d7021a043c0fe81fb075e09f4165831904b60f7c35e46e18a7616e418843b3875a323c1d987d90b720c4408d907f07da1b8242bc2fb151920965c886a08e9b1d3491147d98766323c5d9907b001e17dc265908316160eb42a885bb0b7e472c83f908902d213ec09e84bd0546321a3e8c4a70c151916250860a89d327bc17c862513d50ece34685f7001e07c41d986a10d4a0cd414b82db05ca191484184e90e9304ec0b444e98bee1a341d986a503e21a8419a84e9052d19162fb868d07661a940f886a1066a0a5c00784cb09d314f45ac43b38d1a17dc007853f0d96132c1d944df885e10321d9c16921050eb6780907b03e2407c2fb85f5050e1f4484583ad0efa1f541d9928f0ded0ece1d6877b0f621f4484581f1203e41ec143874909d2002c2fa83b3084642043468c8f000e137c1788c11255a26348428407085a263c0fe907d0b8e189c1df92b70956265a26fc3ad0efa1f540f8901f250641ea1d6c1f1203e41ec14384e909a2043c3ec8a870d1a13a40f8901f20f60a1c0c683b3075a1a7c0fe81f1203e001c00585f5045a02943228a7a875b1f4484581f1203e41ec14383ad001617d41d9842321021a342fb80070d46263438590850866137a3ecc18d0e92003c00582f102c2215a3e8c1f1203e41ec14384e909a21f643bd87d3021e1f4413f47d983e2407c274868d001617d41d9842321021d242b2908309ce41f483d84d1075a1ec43ff8a67075e085c1ed86108e9313a4268868d20f607c480f8f01050e1d2484587d920fa139c84184bb2376208c67a88788fb31d24845868d09d207c480f907b1e020a1c4ca869f076627a4268800b0bea108c840842d210a19141168331256607f41bf87b306121df44e1810f0fa3063443c47498d1a13a40f8901f20f63c0414389950d3e0ecc4f484d1001617d42119081191e17dc0038c110dda0bc419491bb052e420c1728b0f05c6139c27288db0b8649b44a3907d062235ac2168047210a2764255863e89d30eb400585f50766108c840868d0bee003c00383c3099a1a8483e908309d210b4842870b2116159455b44e9800e0ecc1e1907d0bee003c266882521050eb61d9868d20f6001c27483db0fa20f0c83e887505061a6c3ec89e913de0eb43a48bc68fb321d4346869b000e0ecc3e883c320fa13a400585f508461f6484048758bee003c3e884cd2106001c1d983c320fa002c2fa842321021a3483d81f1203e1a9c43a842d210a1c2c8458565160e265243ac5f7001e1f442669083000e0ecc1e1907d104b28fc4f247d187661a3483d81f1203e1a743e88b0713191f46346869d0d3213a43e88f008fb310b484286030c7d1f46268800b0bea0ecc2119081191e41ec0f8901f0bee003c14389951336101c3a4898f0fb2420c2b2856704fe1f543e8877d0f5a043c17a81fc8fb305cc26744e9801617d41d9842321021a34647907b03e2407c2fb800f000e0efc83e84e90a7e209484184cd0fb21a6434e8f01085a0a1c84289950c7e101c4c785c109420c42412c4e909ea21d441284b890eb208c8ca86e1001617d41d9842321022e1c2b2908b096613a429f8007077e41f434685f709a21a645e686ed210a10dc43a863e970f41ec27484f503e2407c00383b3077e41f400585f5084642043468681097a27a44ec8823074e10bc21687ad140a37e484286990d3a191450e8995045a0a1c0fc8075042e24040488063116a01146b544e987ae1b6a1d9cc8f0bee003c21383b3099e420c8448169170e42042748ba7174a2ece18892b50db52e9e5c39081076617dc00784cf210605a483d800b0bea04f409c82df05760d841aa818b0dee3f6c845856705f6270a5d2c5c903a6472c73f907f08ba13ec4fb44e989d21a325c3c3b30bee003c267908302d2109c3468b8709d31b1c00784e902762e3c5d0c14d029e2e663088b938c1609dc9104b87801617d421292af191e2e4a274cb0b0d1a41ec2fb81f1054609f43ea880109d21a8435282db172113a634684d109d22e1a365c6cb0a9a04ec09c8b9786be0aea5c9c47706212e4619a829697134abc9278424970f0ec483e41699efe41ec84482bf02d213fc4d54ab7947e2812553c29f06120d640c14879a0f6003c00582f105f6215e0c48fda909f0ca414b43b3a0f607c480f8b0720f6) (q (ReplayFast.packedGroup 6 0x43640fd8b83042e43dc03285150c953f466488f6921ca0f5c2878f589b170f5c287847e9923362c0f8903f21963c84143813f057e3e641568141130e32444654fcd8c0243927d5c00f0bea3e9609c8c63027a197416f8f9d86c20aea7cbc53b0a1a31a40ec4f8b93560f1c4d04f7387aa3dae8728f698c0204fa7b3c26904a13d86371863e9ebf150c29e84ca8ae715cc2fa873f076e19b431f86e30cad3d661eb83d50b823d5e23583109e5b0afc7cc82ad1359318e007813918c604f276fcf8f1dbe3c363008fbc9e1318047c74ee58bee003c26585b909993b7e76f8ee51f8e3b9c77ac3ed06213b9e2fb800f0a22472c2dd84ce9dcb3e3c772802507ea3562772c3e91f6a14045c18eda9dbf3e3c30083f11f793b7602180411316182449c4ed78212041c45f4ed38946027a733ce6712a53b2e5148a0b0d0e266a412c5f703e20a7417288249d53003c003800b1386057c48c47d1894a1f42746c54b05d22e4a3adc00f027607c45048a0311ae26a408c875a9d0f09bc9104e8393fa0f1c4ee4bfd97fa076a2bdc00f0016073c0c180cf030215ec1ab8e7b865e0c2273ad04b20e60a2c77c4e73801e002c0f88e729a6b07c469a4e73956e2a9c0c44e71a0ae415483684db1ded3996003800b03e209041958e648be717cc0ce4e6d851e375a17cc621046210cc17c4e6792be04244754e65813e09c411f4e37a1920a3c78a4deba17e436c17d8fec8fd31fa486984d71e2d295e52b90d69b2f3d3414391249acf07c41378d669af707c46b3c32b0479358e17480070016029404f826f00ae4882441c63b048120b6169882d0d0a220a31cc33903e218e469ac273047d2a3e69a8287151d34d679682891ead2a9e007800b154d3416244840708c5340e4cd81091415340657d897c99ff19bc32d4cd399a63f3a527ca4f21f133de7f885651fe5297e003800b14bd33d62f982c099e3003c0058329154d33be886842f224533b6705842d1c1d339e0f88cd31bd5338e0f889bb13e21b5487f8e1704624102670c1f117653376341875899b7180436e4cd591fa0e9c47c4cd39bda08c47fa4cc980ba4882663c95f00fe279265ec07900f6256a65dc5f50cb532e601a8148995b0c244674be78b4e12245f344dd800e002c0f8809f09ba0292655cc730539329e875842f21a902660f88098993b242431488f899330d646104c979db23c3c1568f2e81c309940704c9185ca0542562cbbf0cb929465628a50986f32448e5400d801a30da64ac1c70271324e0c1832d061132462dd92b50621323e19d9240991b32346b18d67051634da646cc8d1b2e0a3c69e4c8d85120a1c6a24c898b820efc24e8b22990f239c2674c838cf6139c3a64c45874631120dcc39f002a07c40dc822502524724640475188961d42640c3f500c531fe83785ff2051269e4d289a70025274630f8b548e9b1d3426549cf939e27442fd4c2786520c3a3a6cc270e99271661389c49647309c5914b1b984e2c6a346cc270d190eb661383ac9713309c5c447c9984e1f22587cc27161d1b8661386e0970f309c5c3444d984e113223fcc2708fd081661382048f9b309c3e64281984e0a022adcc270ab508ee613823a98e7309c95b4c71984e49b2637cc2719c131ae6138caa809b309c02647fb984e1fea3e2cc270f891d4661387508e7f309c39f4305984e0c121dbcc27076d05ce613817287cf309c1f34c5f984e493a2f8cc270be10c466138310861f309c1874c5d8c0240da099c72d069a04ca62dc06f039e316a62cc0152459315e09c82df02b12a7e54f808282f71b540bd4c4f89ea2b8a625c47316593126453820b11450ee600283b8988f19ac32041b9802e06e2622c67d23d930b61d18c2c988710bc5d54c3f8ad646820b2c071244d00a601481af02c906f622d919e82f305e40de4c3b85121c2261cc287235930de00591da898b0a1c26243b98772133261ac21d2321184e269861298630bc45e24c2d8cfa2c0a613cc8f0bfe32e2612c22b0c1d0e0e0128382983f060c1834c1da3722044649408785d2021a60dc54702a530666058154981b15142654c0b8a82151c2654c0184ea03e20ffc1ff0d4d050e0f08115059649f40a14bff86fe0df414b4bfd86be04ec0eb4bf7827607625f9c2e502a92fbe37281ee911716bc36a871d11161c125f5c3bf09d91b765f590150dba455a5f5cbeb22ce15ac80b4beb8ace159480d4be7880e16443fcc7eb0adb1fe42b64465878e11925f1cc830e3d233e46688cf00252f8619b823c97bb09bc11e49c586ba27125edc4a908a52f46138823c924b24944918012923b246c48e80129233245c48c8012979f0cb418344c1812213025e5c2dd03092f26254809308a9220e5fd88828e9312bc3a44bc7978e334c62884db19ed2f1e5e38c4709ae336a5e3c4d309aa315a5ddc1f5156d2ece1998296974f17fc6464ba580561d1a5c3c337061e09bc5c34b91a3e619725c3c27100bd2a266538b871512310c143820718fd2a261518a89194d2e1e65382a305062a266218a8902152c4619981aa8f471c2c30b92ad0dde16f42c347898f121e8a587c5bd06212c2e95584ba960f2c1c58585670ad24522585d1510ad64512583d013201e15948064ab7956e3f647eb85651fa92ade835856b0ad2419254dd2091ef92a368569099086a38023e3c7c72172) (ReplayFast.packedGroup 6 0x2c2fa82eb05c20b141c3837f0cae1c8c2de871306121094267818b123a3b744d289ab122a26b45dd848d0a5a20e276ec1e50e66003c003800b08be248448c848d0682474248ec3150642272a10fc8950f5249ea099c5a3071e274c01a80f70152265c21886c903e20bac17082ed058a0e1c1bf891d1196235446e8edd11c61cb41a68a8d118207843358717047e2384462832103ea096c099878b0f4247f4935821f23b20ad40e24a8d8bee003c00585f50b8a073c2df80b9060e109426788db1fca1bdc3e3491d871e274c01a80f7132e10c436482eb05c20bb40f28047151a180c809891d023204544eb85c51235247676e89e1069a1cb41ea85a30bee003c005891d019e25cc2e281d30b7e082c4eb84cf1fd12476054800f000e002c0f882c5070e0e3c05c866b123a1c5c11f81c513be2564935832104b61e2a76ec00b0b9619440674a8d8bee003c0f889af2166472c09d8a110232426435b8a250b7a133c7f4821d055e3dc24cbc03513a610c417382e105da0e3c4648edd008e22944c580f70a920c445468603132d2a362d1898f1192261c2fa865f04c6123485989930232196c05480b912260ed41a592850389274e21882e705da2a344e988c91dba011c45284ad13152a36175910305da0b9c1758a8d214a0b844c38487086212b425588a5132e09848358d21914a263c005896d0196082c0578d20a0d748d405491ae951b001c02f84ad00c9274e218800b0bea0bac17082ed070e0dfc85a8d4f246a44141ed84ad094a12ac064865717620fdc10789d304f642542fe908e93a717d40058421151a01044e988a9115a41ac183817f2122101c45a4a8d8bea002c210800f000e235446788d3060e05fc5f7816d151a236a835c7190bea002c210800713a622a4456906b060e2fbc0b68a8d880e18fc04f8a8ca20b0bac881c6710c1d43ae4638041114542d64659013008212b445350a583e21b246465089935e33044534d4f8bea19c432d47ed9ada35dc1448d6088c717d4338865688631b2417582e705c20bb449c8d4f211210c4175908912861b246a7846305da230c0f282e712720b8449d800f001617d40f882c50622168c852860312921ccc24690b302762514806852d2132052435b8783052a253c93587ed0b7a172c2128947121a3ddc2ac834b038142ce2fa90b18b86195a852c00703e2019464650899a9e0b9c17589390d920b841768fc12149353e23182e705d624e4364800705c20bb429f854900ca353a7e0c49f1f4312843074f779f823ddc1448fa09aaf12bc32b4d4f9186003c0f8813b201a35266a48d4f0512355a2abc5f50cad118e17582ed1186155c84486cd05ce24e417086c9086310c42f088c303ca24ec00785f5070e0dfc5d886710cb614844a48b9b246a04dc39984ad038e227c183826524ce24f493480a28863250c24388c303ca17d44a285ad0a5a19c432d8949173648d439984ad094a02a444f894104ca499c428885b239a015442384630862037a2abc6cd05ce0bac49c82ed11860b8449d86c90bee003c0f88311214a155c8e5813b128a403484c86b7129e16f42678fe9215f0abc856cf9f09f63e8a2abc6cd0d920bac17682e105ce24e485283110b46230c49d85f50b8a170c2dc890d129e251c08a834b0aae24fc854c6030cad155e396890d128600d40f283db0a6e010c245860f113e107c05481c50f4e49ac3d488170e9622542f1855708c54296461893b001e07c41888c5f0b9217044a78137200a251484fc6b721333ea47be82891f914226251849f113e41ce021893ea0df0ac41568d78a0d7229c45e88b504f606dc45449d393a612b44575063808a2342671c95b19c627ba653c9ad132a09ec4e140758bea18fc49c894d128225244748623194e01d282fc1f120c60abc82f8d68a0c707c46b082871a71417e14382af1a8d415e17d8d8ca097250c49f83c71289407602080471155406e2e186ec8a6714cc29b89d4883324e44c588ef1322011c20c4075820601d280bd2350cb51b761e386dca02b0ab41578edaa02724ec02389a0a01f171428c500d927604644a2500992ba0f1c4b05005a00a26ac08a8926a00b045c08c8914a00723dc47f83c711f54006083810311f93ffe00780070016232c46488d311ae236446088cf117e165c76b834b023e0c640ae9280943b26cc4cd88e1143a24c44e589090b2a0d2c08a831902ba040c9404ffb817a48d25ddc1f112763f8c5dd89ac9fef17042e1865c9fd33e147c784fb1f113f96461820b118d1066464841913113f8e4aa809111e139ce47588ef11d224040fa8e729fc30c64191831f16713f7e16e8f9c9fb3150433883109faf16c42db8a169fab1a1c16986c09fa707c414b4fd186aa31827b9d1cb1ebd3c267848fbc9ebf180488e4c93801e002c14f835719253cb62fa865c8c97173c32b45158c96145409f8601163a439228ac13f1f9a192c28a92b51deb0fc4188464b8c96145429e8ef506220fb49324ef5a196192c87b813f0b723bd42b3860121ca145c7964ef58b8a16e4865813f001e002c7fb818b05e22b847cc86010a2e4392325c64b0a29362e2fb800f1ebd192e09f860121ca3b9c1f88ef48a2b04fc7e68f73027e1454015802f1d3a362c7cc451587ae3f440f8903f1e42432c1438f7308b6001c280800110261eb42058427077e))) (q (ReplayFast.packedGroup 6 0x2e3c1884f7789463dda882c5b90b1534766968d1b1a4a008c68e4b7780d22dda582c3a1160943ae33e83a323b542d62b4856b21d142ce87090dd21be3fbc8718aa5219d42962f392048e83099c11f8c790479034e2df8c6c8167008406980b30e81427e8e592b50b7648e41885091850e44ac26a910e85ff0c5413d83770fc60bfa1bdc8f5043a39c212dc25b063a0dea835c54b0a8e179c9118452a0c70b2c08c8146a03b0d5c6354b5b80b22d6a7ffc5bb093a0c427fdc5490d9d1ffe2e08b22822700643268af3048a14ec2e0811306211fce2698b8105120ebc57a87ff0fae1fcc13e8fe58d661a3a7f1c44502c93f861be838904a13f560c58183065a06aa7bbc0bd0eb93dbe134923304550f060328c0507813cee40488909dbb1ecc0fd4ec983061b740c44a4b87be08745254e73a0ba0a248b143ad875a1332075c0eb019138a68e592b518bd2d6e13592028d9b0d9c36648558b5e2152364c5af0d9126de09581dc8bab04142cd8b5b033906ee05f80790375090e1218b0304791736055834f0b9a17544db4a7f80b2055a232c48b08c9130e34384c2892f02ec0f64045892e011453f4d498b520d3435782b38e3a0acc361419f8b420c9c0cf4d21869616d40e24133a02a04cc7644b858cf62e1268fc3650e5132b631f92b10c8531261578a6e85d746d494c82eb15ae2b8a006c00d0ab52ed629e8310973b0cbc1874b1d8b7a1612098c4990a6e010c168810325450386933813101c12b4e175830e959714bc1d3920c95830fe49114aa18a8a20e242ec5bd10b928763638310940b0d140e149d388f6115242ec6e30e512156356871c90731a64367482f905e20e4564858f159520e62c8859715a520be2cd859f0b2a2ed23e0c115059605223d0c5311fa91e2625a85a525ad1cf62da80d68d530a0c35d84d10d0e1aa41d381091e750bb6176854d23c91b761ac81dc8d9b172c0ec46c98d6e1c72232c5ad08c9191e0f28539108d038624d80e08a2340dc87082311c19130e16986c4877b109c31483a70c8e0ef4714443186520d5c18743b58cd64a42170cbb10e7a0c442888b1c816b0bac17382e105da003c2fb86c9086202d41da85e10bbe16ec2e485c70b822eec26784c30dba232c80986030d991b7636e90051182047c46c46dd83e21b743c480411192238c84f88d88f1307c445e88b3213e229236ec03503e20e3c7fd80f708fe1b7410e820b1efa261435b897a8dbb07c47f48f6f1f023e3414489928d9b00d42fa838f119601044538c0f01ed130e1da86c905c202d42e385c105da2eec2e480070bea0bac17384c300be01947fd8aa0898707c426182630fda1e246a544c383e2232c4c390051a9112362a4849f0621117e7d08310876b02d417586cd1f820c42110d01d20c62262099c2b1243d02d609989d30d92001c0f882eb05ce0b8417686cd06222eec11080b50c0601941318223991a261a05ac22105da0b844e986cd06222eec36e813308621b2417582e7044602d4131cc49173a356205ac38f13a61b7417682e105ce0bac364843102661b3411180f701f20c4416283871196261c4d289af016a02e441c422397360c445dd85a30bee003c00585f503e20b141c3838f06fe0ff432d8657246a170c2de85cb0e4602a407284cf084a1c4c184823d09d6114c0c592411ce63ffc50e8fe1200a1cbc1318223130e26b44d18f77080e2692131c26304b62592111cedd08be24b205ac1f1130e26bc4b78263016a216c42e84c30f82088c0fa8955047a025403b8fe313460c7c081859f0341088609984310d92001c0f882eb05ce0b8417682c5105e261c4d287ed00ca180c4d78263091a08843d08855076920be36e89d30d9a0c4409986c9000e17d417582e105da0e1c1c7837f158201941fe860321620c4441785f7001e002c2fa86570b7a1c8c21284cf061213ac0c587c711ea2812417c5f5105d2eee00781370b8a04ea560c00f01ee35b48378d4b03a604da36ec9d30d9a0c4409984310d92001c00581f105d60b9c17082ed00be1b746b687ed130e348483792351582352a36ec2ed000e0bac02f89d30d9a0c4409985f7001e002c2fa82e1070e0dfc5dd80c9132e17142e581d3039e16fc30191cb060e109426786f71a9a31244d289a113561b744d64c49a0de0ad46cc4bbb88620b8491a8c4905c210c491a865f05da0bac003805f02661b240f882e71776261c4b780af1a5e347c1448d24977707c46468d208cbf2694105897688273f94465413393a610c417686cd062204cc2098899008a2344301865f132f002c2fa80c9105f172c32b465f8bea405a209c9d30d9a0c44099899708621b242fa82e105da407430190b10082229c2fb800f001607c48e5813b1166046484c86b7117a16f42e584cf01923fa491a820b21d504ce1c789d3006a03dc4cb8431001e001c00585f505d60b8417682c5070e0dfc099865f0826232c46a848d105e23040f0865717761c8c6564bbb84c60d04546c31523a120be2e58a8c88270e3c4e9803501ee04cc32f90b30862098c07c89970d9217dc007800b0bea07c417582e1058a0e1c1bf81e51072172c0e785bf01720c1c21284cf0dee1c4c48e882f1776283c2098a1e97771f1c10e8ab6905f01dc4da896f13662eec1a88103105d20e632f90b30862098c39985a3015201dc36485f7001e) (q (ReplayFast.packedGroup 6 0x4474180c60121290476283800f06021c743ce82bf13563e6408e8c308e3b003c151813d0d821c723cac5151f851b06156813e8603003c18085070d820a8c09e87951382047c38e479584f61c7408a811f11b2264c0ef88248e3b3b7c7c783d71e191b261eb854b186d1b0628a90ef027e1b0474e89d11f991b060f8903f027e00ac3ca8a6e8603141c7eb800f0da21b0438e8855027a26d44d5899f06a6461c44787e31f3244c43ec8987062a1b240d7830090ab17d42fb871d0dee003c15f81390a8e30dc7b5471d801e1c743ceca7702791c76178871d1f311e561438f208e3b1b0415f8507135644c43ec898703e22b8481782871e211b2600785151d3a43bc67289d121ee13f487246c18a0e003c151813d1f3207c408a811f055a236481787d90f3a264a283c1f10da2249c499871d1246141c15f8915069a1adc3648891052a1b043ca88551182401429682cb20c605247c78f7d043a0a1c486891305c6213a42ac9330e3a248c28386c10f2a249c15f89150d6e1f644898f99124e0afc48a86b703e20ab4817879d850e04ca3cac2f1124e1b4415f8915069a1b2444a86b70e5a16bc0078ccd1f524014460854708e2447427e84f71fa230a46728b7f0e7e401c89385510dce121c3ca879d126111c695a91cb0622145423891268d83249c4998507057e245435b871d124617dc0078007001617d437789190d82401446087d9122609ec86546c1801e002c0038919057e24540f88fa904f6244c34f829c8a0f1c744918933124e16bc2fb800f0bea1b440888c63027a04e448882a305be151c1a891a30dde1bdc41c8551125e1ab429588551122485c40485070d82432a7d5c6390cb11b060f884bb10561f5c13e82d30d820a2481f471d9266249c2fb800f0bea13442658fab0e3a1bdc49484b51fa20afc53bca7723453f46493800f027a245435b912d216e0ab47e34fab9266249c2fb800f0bea1bbc4988fab016a468c09e89150d6e3f4434086891062244a7e8c4d10bee07c48d5884f0d4d3eae49884d1124e17dc00786a1125e1a0c3568fab23563f4409e51aba26a42ec15f8fc9055a24527d5c00f0272230415f90051f911c7600785f709a2132c49385271266001c00586d10dce24641a3871d125e1ab442a8891242e0a543d089131f5604e446082bf200a0a8416c8fc709ae051a7d5c4d110491c76499800f0bee1344265892703e21a6c489871d0d6e245415f8139175a3eac862903b1e3b0a1c78e4fab89f613443268af3219e135478c471d83e21a6c489800f0016001c37389190bee134426589270e3a04f448a827b1f5244b480284fd1182447432682ec8e3b1b4449989270b5e003c00580070dce24641a3871d112a149c39682bf027215347d585bb1ffe0c4448f84870946165c8d5889ca36b149c8da89d69ceb166c2cb88f8979f19ac38b474b82ee2f3a284c5090e9518a6313862914452a3e0f88a8f1ce947062518062906307c441851bd87fe2eb28dac52f0a52280a8d8c46f062124262ce859f12113aa6754816102ba24a2613c7330e6228823b4c36506ae1bba173c5bf06b205fc0ed41ff8e1619e435081ff0ed20b9c6134c7b8dea16f437742e786620b9c63d51a386aa0aea11bc5ad24e608da898c1ad09ea401408f88ca9597179c22947278b6e2b2a0ffc66b03fd08de0f38529234507fe33c870b184e0e741d086170c7e08dc0ff80cd0c1e129422942378e1619e435086c7184e1da4173870b0c2e18fc898823b046e113411a85bb0e4d44c630b8331047a47d4133860f0cb2091c24f8c5ea0e316e41884c278c2e1c2c623472788ea4ab43938c26a0db13fc15a89aa9f8b16ec8384fb38a9a077c09e85bf06213dee7de8fc308ba39aa6fac6b71bea1c8263dcc7b052d019e0338539252e051a76ac01509c53746540828b051237423ecc2e5180901a603480e50fb13b461f491309d9f1c2c32049038192240c0654cb586c632d2763d06d0516412256aced115aa3b6a5b9cb731db23ecc26a8fc496e72d2c76a84db1f612db67bd8f7105163b1a5a5c4d709a63b3a390c6b70e412cf605d81dc96732ce459e831716d92ce6192832106362ce259dcb3b16960c745b94b3b864a0c8459d4ca98bbe32a28d1c4990fd52ede1e380ad1d712b5627d8ed485e71a2408482f2959b16bc8d14ac995aa2b242cc859b15992b2656a8ac90b422eda56ac5970b3a167c56a51af817247528d5c1e7108d469e143828f1f4d468e396923c8d370cd434d519d8c6e11428ccc1e115950dee003922303e2011c1bd89d49ea7040c08289909e7740547664f2f857e27844ea898b134223444eb810702321adc76d4acb8922165c5654bf58e5a2fd252bc5970a5e1fbc40a816a8fd31fa452b90f49def3cac79784d31e49387e77b8f5305123caa390c34d0e4137d679d8506950337d45408e1e99bf0e9c2d7872d069a1adc66f923ca32f1cb42d786b72479463e37387148d370b9c34d8298a30f0d4c38e4cf599ea067a3a8cc6f0b721d428c1c53d0a7e21028bbc4a7062145c6300813f0bf545b60158d22a2cf16ec2df80ce88eb19e430b84748d7b139c35e515f885a466c20641bb84ba06ea8a8c49f095a0322898c3d719120f521dcc4e70cf60eec1dc9222a25703f4286814d02753d5e2a38310996f11f47ab4ba7974e32da892c3d7256a) (ReplayFast.packedGroup 6 0x99c1378fc11a9d0bd608e837506ce19c474e8007248a0bd40b787c5071206aa530c6011c0922168de84b085eb04741ba868106ce2fbc17a47bf8ce218343058269093e353a1bac6710bce17d43678b9b0c1a1c8c24f82690cb50bd6003800b014a19c42fa86431852056c08e8e9d256a121c0f886d116ca390c17a836f11f2226c4758c9d1f0d0dbe67a82c1197a221453088b685eb056c2f386d104a60dbc1ba830f060a1c8c19e82f50d9e1a7456487bf0e093a762fa84a31d3a02e432d4bef801e002c5f786e303113ec67b7865a9c8717d432181f1144622ec4f78e4312d13e1e288807d09f50bd64e589bb11e60bd44ab4f75933626344a982f511dd3dc61a082fe9c8701f4313851109f7390c27d8e3c9d3b17d4251881b0cb5397615592c895cb34142c88ae4987711bc00585f5019612bc32d40ed88de002c12680ed01952ede88e84fd22592d9650888b3142a499c47f885324e60b02391c67103e2183430583ff045517ce00381f10c1e08ac0ef806089ef0b042d085f2823b3a7439192b509ee3dc408e82bf1e12077c7e840eb801607c4134822b01d6094244ecb65122202bc44e4b65816202b4451491b9f0e117472e411d823a3dd47b884f70e464ad42f38e9d057e3f447b682e923ca00d402e80571236047c4d088a70c1612845db89a4923730ec48a892f12360b343058487094224841e38b64823b1c8c08e800b22a23e74328860a9f4f24ec08f890c9f3b002c06384a3019d3de6253865a9eeb1c8c7b884f7256a3c227b8c11d001e3dc2741c5950b2223e261dc52b0a5227725c4c72f13322644489898b0d064662282c5990b3a279227bc11d001e3dc439192b51d3a04742fb800f057e30ec2598c2916fe132c37585051fa2140c5c48e8309ee3ff448a899f02ba23c2741c2b1122a267c478815d1fdd2e2692083871809141635c8504901317d424e84a10c7d141615f800b122a267c28289a50caa128c4b788a7018e02ac72f4505922a0d142828e5f01622e22282c9150b62002c0549151038a26843d28529078e20242824c3b8e464ad461d8e9c971302b44b788a706ca206e13582508e473a742fb800f1f3a04f4391881b07ae2e2460584ff0bfe2b526aac5f7001e302c61dc5ff09fd2b562fb854d001e302c1eb84ff000e151c91181f118763ea47be8fc71f6a2b5441284d5050e264261dc0070a8e488c2fb800f181600bc30091652282447403982ad22ba26844d483a7096a4682611c8250d4913fe7f484ff214e13f485b4b89a07e047227fc4ff0a06428a525c2af056a42b240dc723023a152c81f475b9fd242bc76f4723823a1c8c1eb83f11c511c8e7ce8e9d1fa2003c09e875b10361d6c83187230c1604747ce8e9d1fa2003c09e8c231712292c7c24c23a0c61c8c305811d1f3a3a747e8800f027a292c7cf4b89855e3ef4525c64f1d05206e3598f088eb73e74465906313623a7439189a10c22182c10b811d1fa2003c09e875b0c9e26923adc1f1078e3e7c7ba8c3b098a1bca391d063023a3e7474e8fd1001e04f400386d10e7e1c8c37186eb0b7a0c442928543158210043ad88cb136226a44d9899f05b20c6c2cc8cdc8eb717dc3508fe91f7e098c50d881b14121d6c50586b3043a1a147de86131f69206e7df881b09a60abc7da4a1b9f4e0abc7e447239d3a3e747e8811d001e04f439f8fe920c6001c00585f503e21c8c5c484250846150c56084010caa109c5258fbf04c6355425a88db143625f416586b304163ea46118f7c9aab28243ad88d70d660b3410e8fa91847019c5228fb494973fa40f88915135a26a461184b505063de47dd8fb114963552391cfe9001607c476f90ad055e24544d6872318be19542e3864f090a150c200860d018e308c171827504553efe7e382af1f451c8e7f4800703e224544d287230622150c56084011352308c25a82831ef23efc7dd8fb11aaa101c5255063823a3e7474e8fd1001e04f4803903f8e460c42803c5f7001e001c0f885490a8a2b0436383d709962b5414e8b731322469c5b6473f801e2dfc6c5873e9fa344c480288c09f3b003c7ce82df02720afa7cecf9d02393f362a58ba09d1b3a343084e9d823a003c74e8f71827a0d8453c4f6d8c2212ac3064f639ec60abc7b64f6b8c721832779cc0514053b36766813e9d3b04fc74e82bf13563b3615682b521953a7674e82bf13553a767c88ce5827e0abc7cc4ccd9ee230c68d38ecc823b04742ff813e8d5b261435689808fc3273435689c88f171f843c54c23857e26a44c391311196041c56a4b9f973e0a1c1448f44973f2e7c7794a7783e2387c76381f1050e387a447c99d0d5a266242ac449077d1b9e35686b31369141e51586b7136113de7cf82b5211d11c61eb8549186d0e4e6118e80854f0b8c418411d8a0e3f5c00786d1023a425442a813d1f5240141c9811f054e236450b91871122485c27b84711ebd13de292854d0d86284a1c9c11d001e215409e8fa90a0e26ac8988393200e30a489684fd223a0f5c2a584708727141c08e8855001e04f47d4888f0da226d44d591310bee056c3e588f102be26b437386c9136644742d084fd09ee0e4c896848718161cfa447c9ab226217dc2fa86ef0dee267c364911d09fa44b4614900702ba323c4784855823a17dc00785f5057e04e416f91a30dee003c09c86c90e3b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29416e813b06fe0c445fb81dd185219fc0728451158231cc6488885117617f45cf48bb85ba2144618813f05ba41b4862485183e22db4428902120da4122428c1f116da29dc428906d1dd522164c9898710a7292c27f485183e23b1c5b6828b20da40b2423c38f045203e22bbc007001e0b8c16e813b016a085c0f88387071e08fc1bf8053023a002c04e85770b9207744e982ff108e141c7108df71c0e37a46f182ad098915de005800703e20e1c1c7823f013a0dfc029811d0bea214422a84250cfe15dc0ec4851a396002c00381f1070e0e3c11f809d016a047417f88470a0e381c3008e34908f17dc0f886d10d9a056c5f78f750d461c8e6e88a811cda37c2029c7230942014c2314815870e0dfc2fb85f50dde1bb40bf83068e47014c391811c85fb0bf446a47e38eda323a3d5c5f70bea31ac13786ef06720c3a295c1f106fa2c9217fc52b05fe256a119c5f504651db62fb85f502de05b437b47238bea196432b846f06c6127c12882690c1d1b9e1af8c608a0f1b9c2838a128e070a1c59f46e78dce285c35789aa8cc30d7c541406785b2019a17ec1f111b2234417e88c48c8f38143008e328c4f003c00586268c5340244ac46278dc61b940c445238082148a2d6c8eb12a6040c46244399292189c49a42ff8a5610e4475416192ca255447589571142254c4b1873304ca0d040f1816105fd15ce2fa86430016001c04e800f031207c4669852b0ae5164e4f48a190c4e384a2b9ce0f1c1238442b38ca68a5715cc03c852a8ae7226c03e88f88a63229c13d88a8887717dc2fa816f087514ae21c88ac89f718a432344b183e238146f9821d1a2910e665e807f114106a60f88241035227fa0dfccbd037d0c9645080431189097e0f8827500ae08aa0cfc199033e340a11bc1f111d6400c28841a983e228544b482fd13bd03860f88945126a250c17e893e80a719c408e836701c202d41c785f500a602a42c9405381c202d40298a2104be0e1c1c785f90bee07c40d48967047e090c3108077198106a607080b500a6288412f81a90fa227b20d4c07d0c4e3302029c25f03ce038405a8c27023a0d9c3918387071e179c243800f000e002c0f8843910b649a402a8325084e1984054846f09621c0c029852b18522dfc2b986e3047e02840d489090ed9014e070825f0872216c02a83250cc202a4381811d187611bc213926903ce02d461383670e4608dc1c3838f256a179c2438007001614c43d580770142014c11689fb09f616b457247ab884e079c2fa81f1195a08f438b8e430b3a1db63f785ad12ba27ec03e80528e070e1c1c781f11422014c03b807d047a2582298c52b0a6213bc5014661823a0d9c07080b5071e17d42c9c2510cb6127c30543258872216c12f81e701c202d4613811d06ce1c8c11b8387071e179c24385f7001e17d40f883250b26256c4f3823f0a5618fc37184cf13d21694423858f09de27922c9c0b50fa10c964299273023a0d9c391823701c202d41c386d10fa20c9221dc16d0de90c961168007001617d44f580a10c861c5c4f78625064a069c38388f90b264af44f4443984be10e49338a108873097c070852b0872499c05a87d113d510e612f80e1016a309c08e83670e4608dc1c3838f087210ec2138387071e07c427d87df0c46188411f871712d113ee1c3838f0bea07c44b28a191ec208fa21dc427000e002c2fa822d00fa028432187170c52384a21cc42703ce4ad424385f7001e001c00585f503e215442d28591099e4abc3f78815087208b403e80a10c86144438b84fb0c520e9421d443983e210e4310823f0e2e191e4b2862312d110e62c885e7090e17e42fb87df12ca090c03b843b08720e9420384eb13f6281c24f83a713b5097e070811d06ce17843918237070e0e3c2f384870bf217dc2fa81f10da222cc45b825f114208fc1218621089a18fc45686e3116a16942c8864710b61982323c0b51172309c243864711320ba47b6425f816a22e445b8387090e17d4116825f0e0622ec38b86210c86199424e84a510a2196c45788ab239a48d405484648e0707c431283251782214c93987030d0a0a744524723895e3a7211bc0e1070e047495a8007001617d411b84a1094e12ac328866d1a6a108405083bf019647cc61483770e4625844f389f712f601f40578ced1b991c8e391895912ba254480480af1d251c8e00383bf0bea002c21085f703e2144427d89cf078e278a27dc07d19da13ea1bbc1f11166228445788ab05fb0f1c28842f582321d6a11bc0e1046e003c2fb86e3099e02d42f3860d0c160b8c1fb8a3685830b0431389bb094a26e2160c31704ca079c1a0827b06ee1f8c17e423781c202d42fb86a305c63db2070c5e1023a0d9c00786d1057619c474e83750d020bd48f98bf7015211bc076830f0e461c3444292b5090e07c4252860f045600d411b87ab034a0ccc19680770582038406e8a1113f6276c3b691cd08c90b062fa86411166229c45b88bb115e22a445588a1114a0f1c312827b223108de5b28237116e226c45d88af11561ccc0f185a1058216b42948cc4846f03844828a2313f6276c2d082c10e5e08da2f9c89b19ea22ea17ac11d06ce19c474e85f505ea127425287d10cb6183c1348251038e17ca17ac11d06ea0d9c3388e9d000e002c2fa81f105ea3e1c187870d066e18fc04f82409f0f) (ReplayFast.packedGroup 6 0x284c4d58a1713ee0b341a685b30565078e511811d02a2017c0e681e3164a17dc2fa8305061e1c3c37741e3823a05443b68a23039a017c0e382b90cfe30a40ad8053029e0c4400386d103c6114422a8b7714be488457841e3a39613fc2838525000e002c0528b3912ca0bfc05c81e312ce241c03f89ec83c7001c00580a5239613fc4b285250e620b344f1895d11d625444ad896b0b66078c1a484890b3e48f24f1d1cb03e214444f190030a960bd445f49e383c60c8c03f89e312ea27c42d9834904aa2fd259cc9b1134a26d4478895513461cc42d98489072105460f8829d02a12a0652589659bd20ab47104963855a2eda2bbca13136213fc5258ecd1f3105460a8814f00a60c442bb854b0c1515de511811d029e073402f81c705722a0421d91cb1852014c18885770de31bc42a74151823a017c51181cd029e071c15c8a8108762c94182830f067a472c6148053062207c432889650482464c743861102a2150c378c9630de12596328824692c7258c4b24b25801617d41268bf0950317d4313833b061e1c5c1268cfe9447014c0a78311023a288c0f68a81025623e2540c11d144607b41b3805f001e29de15d813a8f13163c3c44a378e463d4c4644a23823a014c0a7831100be2e5c47c81dd06c63cb250dc6a513dd23e6007813b171e15345d048bb8a9a1b9c283414f80be014c08e85f7001e001c00585f503e2177c2e485bf0b9623e48e58425099e1bb41ac832f060e05b491581cb04a60ae40a785070d9e1a6c34c870b110a077c2ab860304f218e49118f2f013a114411b837705fa0bfc098414f8bea195c003800b04f218e404e814f05fe18dc22a414f8a2a38ea02fc053023a17d41bf838f00be053c50d854b1175286e02f80b505d218420a7c05f070e0dfc029811d186623e4188814f03b1197e110889f20e6230a02fc65f070e04741bf800f186623e45fb80b51796017a3e1c99111ae23f4391831f198e1f0a45dc8bb0621197e05a865f030a017a40ac8c911ae22fc17988e08cbf30a402f80b5023a001c16e82e30cbe20543b685070e1627bc0c384f1077e18dc30549ef801e04ec4b289ef11be232446b88cb0d0e1c8c64b49ef93de26c44c389a90d0e041c7ad49ef83e204647c78f3b21323d4c4774965801e04ec50989ab1406264c3438ed7192d197e00782dd027602d41718c2900be014c08e85cb03da0c443ba865f0a8607fc3788963142626ac50189930d0e041c64b496385ea26c44c389a90d0e041c7a28ed90a063d6a39fc47b0cfd1bc6007813b11b2237c46488d7119613fc34386b322de45ec27e8a1a8cbf02d4420805e87f33ef484c8b3e80bf02d41bf8053023a003c00586d100be1bc432f85cb0ca2193c1fc831105ba0b8c303852502762fdc0f6815b185205bc33f80cb17921cfc0f289630e0625924b1c9b1135a268c3988be713491c0e8e584ff03e2292c08c8fbd1efa3ea43818f3a8e7f003c09d91cb11b2234446a88cb078e3b347c9465f823a1f8c40a43f980a602d437886110e7e017c1c3811d0bee003c36885cb0ca2193c18891cb0a4a150c578896302b605bc21d867f0e2e114435282db02760fe432f89d391b2104c27f465fa396079432f89659426283c4fb896513cd197e0f284ff0cbe0bd44d889ad134625963988be687f3003c09d83f892c70e1c92046f180be0e1c05a837f023a003c3788717102a10ec2e58bf71fbe1832378c05f070e0dfc08e800f12c60b74378876d186623e45fb46f18bee02d417186a500a604742e583110aef150c30543f9918624ec4a2900d0eb5017e1c380b500a604742fb857700be0b6c1fc85c90622259440a86f10e2d25961fc85770c9e258e05a860c8c4b2374462862511c1241605d8bb88de324143524439887225021fcc05f05b615dc1c380b500a604742fb86f118660fe435288f91293241418848f98bee17d42df85cb0ded0fe608e83870de230cc02f82db0aee07c41c7823f016a0b1402985f70bea1b4438b8c7b0622149430883f90e7e150c47c891d933223bc4cd8b391322166c66e48f9870e1c5c434c91d0fd2211e05a82c511fa282c50485a10d0a1d62391ced72002235a378c053023a02d402f86f1062219fc0ad800705b615dc0f88387071e08fc1bf85f700161b4415f81c704a23cb45f786a30c2210041fc80f710d2114417f87231ee91bc60e582be80bf0e1c1c7837f023a17dc2fa88f90aee02d417781f1070e0e3c11f837f00a60474007800700160c445fb88470cfe017c378854300ca03e40528cab08a11bc6007813b06fe04740ee805f01722fdc4238577016a0bbc2fb85f503e20a743508bef0cb9017e08e837f001e2fdc423867f239630a409d81dd00a60c4405a857703e20e1c1c7823f000e002c04e805f0196115417f89090a860f0c30686510a0e37a46f18e411a2e38ac3788e34921302d430848478aee07c40298311016a0bbc2fb829d108e1a84482c5430c21211e0f88577016a001c007813b06fe04740ee80bb00be002c1c3838f047e02740628bf700a60c445f78507108e116417f8e071bd2378c68b81410825211e05a8af08aef0dfc08e800f05ba04ec2bb88470b922cf2423c387071e04741bf85f70bea211c47cc5bf0b961bdc18388bb839e09446584847a396001c0f88387071e08fc005811d00a6003c1718577108e)) (q (ReplayFast.packedGroup 6 0x3c0f88447053a04242a58543171e2fdc0d4837d24821bc2223c11d00be2e5c18180e100a6053c18885f7001e17d40f8844709921c3461982970d4a151c5fe813b08f61b3456f44c98bee003c0f886a10d46151c14b837d17ed042608e805f172e0384029814f06220424223c8f9072b17d436687bb03b1042618180e1029e04742fb85f502120e5437786f523e611ec2c34395823a017c5cb80e100a6053c188800f06b22b645d08bf68213038408e8c8f02120d643ed410987ae047402f8b9700a6053c18883950a9e2e84084439586060384029814f062204742fb800f000e17d42a384f102760efc3668fc50ded0c0e0708053029e0c4402f811d0bee003c2fa84cb1816362c2728545172e04ec5fb86cd15b20df437788410e2d022e5cf911b0116411217ac1f1053a236446f88c911a2238446a8685078e2e7c88d40bf9412241c45c89670b3602fa16ac035008e010c49c88a504ea48820d4c5f50bee047407086cd029e2b6437b81d700a60c442fc800f2472274426440e1823a03843b6836700be06a419b830f04de10ec31c8053029e0c4416a85490c1d0b5608e80e10eda0d9c02f81a9066e0c3c1378f6b087503860d48053029e0c4402f811d0bee003c0f882d501c215242a192b30d4a0bd45cb813b13de07b428342f580a6053c18880e10a86152402f81a903e20b54959811d038e1dd417a42b39d0e1842070c2d500be047400780e1039229da070c1a900be0b5400380e1023a0f5c27b80bb00c23a1c307864f05650b56029814f0622152c1eb8303021106a6029814f062206a416a83038a9a3f3216ac00f023a06a40e4805f14ed06a6029814f06221cec0d48053029e0c4402f85f703e20b542a585490a860bd414e82970e1a1a8217ac05f023a13dc0e682b91852014c0a783110bee1a9437842d585aa002c00381a901c2047427b80bb013a30a4029814f0622017c00781f1172e0bd42a292230aee06241818297072a0bfc39f8aca872b001c030800b013a0e5422381bb110a1c8c0998dd68aef001c029814f0622038408e81a909ee02ec17a85452446017c5cb82d500c2002c04e8c290b06114c17f8395088e15dc60a81bb91e225544d089a9114e1264082859b008606ea2bbc5fd1bcd13de070814f00a6003c00584850b063b2217ac11d05ea017c5cb850705aa001c0308c9088ab22fc46280791131111e1ca8de91a2e05046f142f5867a038216ac1a902110ad62a68e8c8213014c0a783110a8e1534412805f023a2e5c17a85f70d4a284c4d588ff1406264c084823b8d0e325a0d4c0e11852014c0a7831100be04742fb80070bea1db40b6843b03c60d9c1878253035215342a585471fa60f5c91186a50e2e188416a82b903ba125c054873f0c9e190c8358077027e111c15a8ad51356280c5088bc704750ad60f8888510a20ad48368e1f051e42444d4444780a6053c188811d06ce017c15c80070a96151c91183d716e6280c17acd5515a90b560e38485166206aa0d4c11d0eda06a4029814f06220b542a18549023a1db41b3805f03c60c3c129816d02de0384614815b0da2071c05d80c505721dd43278577184e0bf417a845511b10bd616c844705ea25844e0831706821e2a223c9ab12aa267c4b789af135a229c4d48317068616942c7849b088d11564658ecd0eb50e5646c88cb06f72a0427f42fd83ce0bf216ac11d0eda078c21d816d01c2014c0a7831103e206a40e3837b0a9e1a6c16a437b8a8a0cf6327860a85ab014c0a783110a9e06ac03b864f023a0d9c02f82b9017602a4187825300a6053c18886c70e2e188484482d5198208ec17ec1e511310b5650888dd0232401a11dc7330cc6330493488a5014622a20d4c05f023a003c0f6819f972e04ea070c05f023a288c0e680e102a32c9418740e18712017c5118053029e0c440a885490a9a06a40f8867f023a073407081e30c4e08ec12082012442001c00585452446114404f80b900ee4acc18981c7057202a48e58c2902b6274c2fb86a705aa3d4c0cf8797239a0bf44d58a151406264c3448c9685fb1c0c4d2846513410b5647f870311e108ee00385490a8a488c2a6800b0bea08ec565863f0c0a019407c82378ca2032a0d4c053029e0c440a88545023a078c0708627060607c40d4833d03fe0a720f1c33b087506a633f800700a6053c18881510a921514911845106060c4c070854d2396056c00581f10da2189c052833d03520bf411b829d0d0233d427b8105198d03860038053029e0c440a885490a8a488c2a6811d1446073433f8c290bea07c43b683850d36078c1c483390e1a0cbc387845101c2181432b40e1a396001c00580a505fa07c403280e101f20b541bd82ff191a10620f1c00700a6053c18885490a8a488c02f85f5061e078c5bb8acb072a19dc32143958d8e1c5a0f1c00b04e2099c065415183c6054434085f7023a288c0e6805f038e0ae48e58c2900a6053c188852503e21b44592830f0f8a0c4c386816f0d461a842a3854308aa08ac1ca820105fa08dc0d485a10aee0b643ac445580a6053c0a885f7023a288c0e6805f164a0c3c38689490d41078e0a885f7023a288c0e6805f164a0c3c19c83310d45054602f85f502a2078c32b82b38bee17d431c8273060a1bba0f1c11d1446073402f81c7057205442838053029e0c4429286d103c6) (q (ReplayFast.packedGroup 6 0x26411540a3913222fc03c825d11a21264003806105fa23240a7822111860384910837f070e02d40ed8c3311be02a4466873101be1d4c05140e1871230cc466827b1c1101ee03a800700c2042402985c503e2056c03d80b50a7e0c4409a81031196226445f88c9058e0c7c0b0822d04ba01e40a7822111861814115826911ba0e244638733069220fc20184470c4a1a6407041618206001c03a807b026a01840f888c502c209041c2870b05a9040e003807500f604d402980610212040c0b081a907090b5605a800700c20b0431c8e870c1d0b06003806103e225644a98325191906a6029853f016a056c08485c503e21b3c41c870b18d214cc120851d12aa254c475895f02220b2c18f85d482c3014c2e2853f0622121c05a815b00ea17dc007800b0bea07c43688ad70c4e1a047ac86a7220619c48078e870456190410284e711d625a4129845706dd04d6029853f0b8a07c414e869d18d23d6428c41038b8a14fc1888487016a001c03082fd0206262c4c388ef114a0b54165807902632fb41604103816a056c00380610262040c47b80791155040e2e2853f062208b417f849d094e0b4424382fd06da14dc081804320be35f2081c31d02b6226c45b88af02061ccc78a853102fe22d42ca85a7242a0672098c31d05a2001c03081f1026a0db40a780470086227c44d822b0206094c098414f83e235f468582871a1104d618e82d1134223dc455810304ba04c66018f151ba60aac41f407b82b601d40038061021217e42fb86d1029e06a403d8b9304ee0e1c1718243064604c44ee88d1134223dc455898b00f2040c78a80671ba504c608480750da2056c0a781a900f6001c0308b9305c617dc2fc8277070e090c191813511be22e44838161133209740984135821201d400380610da2056c0a781a900f62e4c16282e30bee17e413b838704860c8c1b682fd0e6214d41f684c911321154464825d1ee223340bf88db1a92238c31381350d0a2382264c043113622940818f15027e019e15682af00cd0db646588a711e2261c081836c87db04fc6be85350e620bf41938899117e12641604327855a0abc55a4323800e01840f8895512ce25642d68953118a0c9469b8d391a7a0a2415686f280f7001c03082fd03e2252c49d893f1186227c474873105b2010c24c82c1126a01ec12042c18646097403c80e31a1a3974688407b8c4218e431d894d1282167419381a700f619220d4c07524fd05860f888b9120e01ec03c89ed1106259a0a7c60b00eb014c2fa81730b8a14f418884ab0cb6014c2e2853d062206a40a781c7039201d43df8250829f17cc264814f00a6171429e8311095601d461383ed035204b42fa800b02e61294210848707b604242fb81f10da213dc61986f50dee47cc05480cb195a4ac438b82ff02c21a9470785730b26139c2d085ed0cc633b44d182c1131913de2e2853d06220e241c384f724423db22f9c14f0b3706940f181aa8993053c03a83ed00a606a409685f50b8a14f418884a5095617dc26486e30c7e1a8c2cd816f0349166e0f8824105fe15dc2238dd48aef12fc0c3414f80a617d400585c50a7a0c4425284ab000e027c0a7863f0fc6001c00580530b8a14f418884a50142053c25585f50c7e188403b8075184e06a409682fd090e05cc1b386e30aee076c054859b0cc6330451088dd13f617cc4f5466385fa22e444c88af115a17ce29c85a715c917b62d08cc1115e101c45645a193f6101c4f5459b916a330450c457786ce17d40e384b181aa196a181c25904ca228a0a7c0070016014c2e2853d06221294050809f066e12ac0b985f503e20c0a03ac5f50016014c0b985c50a7a0c4425284ab000e07c403a809f01420cdc0a78303847e099c32d414f816a014c1198ad680eb014c2fa81730b8a14f418884a5095607c403a8cad0cb501d60a7838903e2090405a83ed00a606a409685f5001605cc2e2853d0622129421084ab0da22b5c340865b01da0ffc1fb8bb10c1231b4181926502b631a441c81ab05fe01d468780410be5053e0f88241016a0fb402981a9025a17d400581730b8a14f418884a5084212ac27b922109920d9c56b830f0d02196c1fb870d1fc20c0c0e381a505fe01d4258814f1a1d132602985c50a7a0c4425581730aad053e05a81f100a617140d4812d09ee488412085f5001605cc29e8311094a1084255836715ae0c3c1fb870d029e0c0a1f6c053035204b42fa800b02e6171429e8311094a1084255800703e20fb405a869b0c7e1324050829d01322c4434e82ff078613dc9108d0f0606384c0a7c5ed09f6053a27bc53d07fe0c42264c1f125650fb626480530bea002c0b985c50a7a0c442528421095617dc0f8865706ce0a741f686a1071a308460843ed83e2014c2e2853d062217d40b984ab0cae0a742fb800f0d3e1b8c26683ed201d13260d481c70392014c2fa81730b8a14f418884ab01322bf2181c1f10482231446188d306062262223c723146e23ba181c07d19da12c20d4c0530b8a14f418883ed0a41053e02088ac826b238467a88be823b014c2e285f70bea075c0f686dd182d04260298135057d038600387bd10aa1c5a02fc46d07a9014e08e805300be053c18881090a9a2e5c18180e1029e04742fb800f0bea2ff409d86cd15b20e5423d8ade8213047402f8b9706060384029814f0622) (ReplayFast.packedGroup 6 0x128c18880f300ce327c8d781db23e614341be86ef24823f147d580a480cf001c02985c5008a039c25180f302e61ffc1888075001617d42c1816f214a143c24b8067196a196431c919d014901d6073804500a6171403a84a302e60c4429f80ed0332107c30540ed800e014c2e2804501ce01d425180f3062203b42fa876d0126125c42f850f2149066600380530b8a01140738075094603cc077819906221504638853f0a7603b42fb800f00163b240c4850f065e0c1424282e3061a1a9438b4199800e014c2e2804501ce01d425180f3062214ec076800f0bee133429f852502e61ffc00585f50da20e1437a843b0d42125c18280790a1e121421180950fd22cec423899081e70c442a080f281f301e422385f70d421fa459d819911f901d607380f9008a0d9c029839901da171400381bb083e09e4638822900e906ee07c80e7008a0d9c40d8cba81f3011407385f50bee1bdc1ac881b1e5903ce07a80f304ea31c2076c0e700a617142fb85f503b647cc1ac86f681cf014c07680f90a8214f410080e70a7e14ec2fb8611028e2e4c3528387023b460c38b4109855a2dcc4c8827b137d039e02980ed0a7e150429e80f904022e640f8805301da14ec2fb853f0d420a74073853d0b8a04741b38f97000e179c59185250da20e1c1628109038e490418388691239042602980ed008a171408e83671f2e02ec43a40e780a603b402280f901ce07c40849183047d042602980ed0a8214fc07c853d04020e1c5cc40f980a603b429d85f70a7e03e435085c5023a0d9c7cb853d000e179c591854103e20a742cd81090353111c0a8c1f11dda1fa453e8990821301e409a40f980a603b408e8367008a02ec2a0853b01f204240a8833b066a04d62238f14821303e402280bb023a0d9c084833502a1042602280bb0bea002c08e86e3084a1b9402985c501da0d9c7cb85410a7e14ec084859b194e111c31386cd022204fc09a82af1362232c4c389a90d0e1bca07cc04500a603b429e85c5000e179c59180bb0bea002c08e86e3084a2f6c1b38f970a8214fc29d85250bee07c41c78387058a03e45e8803518e20b8c352859b105e1fa43e141359dd23d3c2b38f54823b011405d80b91e5903b602280b900a6171461d831080eb003c005830f060a078c0c4404580a6171403a8045025a150418880ed00be1482076c053008a150409685c5023a147206ec0dd19821dbc4ed8a0713d61fd40b54067870a014c2e285f70bea1b3456c86ee808b01d402985c50bee17d40f8804500ce0ccc0d480b50a7e04d434d831119321bbc1b391f301da0c3a0d4c075000e0184033814796b22e62098cdbf1b860abc6e740df800e002c31c86370141019e022807500a617142fb80670676037c0988c6903521a9438b814723060c420d4c53f1eb2403a098c04500ce0cec03a80530b8a2c6c0988717028e069e05a8ad6828f19d4305413180a601142e2806716360cec03a86990356001c00581310fa20282098c6390c15037e0228c8f00cf011403a800700c2014c2e285f70bea07c421d80670a760c4406f86a3016a1f2c37791f301da08ac88140df8876037a03dc53b00f5037e029853b0bee001c2fa81a50f9613cc37a8751077d019e003806100a617dc0f886a724820e241c3822b0145011603a800700c2014c2e2800b03e2011404f809d00ce09cc31d84a7047e0c441c3853f0565019e03380bf84de183a03cc5f703e21a8414e404583e2011403c829c80f712fc1c684eb087a0efa03cc04500ea001c03080df03e201e434d861080f3014c2e2807b008a326403a800700c2037c2fb800b0bea1bbc37a91f30c1e01e435086e1071a1284253842080f314fc18886511875019e0038066808b0114098800700ea019e03081f10c1602d46124045800e01ec03a80530b8a17dc00585f5008a14ec18884a1094e10841df8beb071a13cc03386a30e1a30cc37b823723e5019e02985f50016171429d8311094e1284210838d0bee003c34c86f50dda08dc8f1404580f208b402985c50bee111c02286a51baa14fc8bb82fe808b011403c822d021201d40dd82cb000e111c78a813100c217dc2fa81f100ce0df41bf835906ce08ac37787170c6e0bfc6e8841880cf111c03c822d00a617140338311094e0bfc6ea406780f6014c2e281d9022201e41168045021201d40dd853f1f2e143c93f8447059614cc0a3878523a608b405f80071e2a488c03081f100ce1bcc69c8eeb1e0e3c1478582890c2504c603d807500a61714005838103b604c413b826d019612840b0c311029f14fc308413180f6014c2e2838103b601d4305853f01da0c42081c00700c22e6203cc075020601e413782730c1d040e0228075000e01844ac88eb064a040c06f81f1053a34ec082866912bd040e2d68d3a81c3014c2fa870b03fe2d24320853b22ed01e603a800700c2014c2fc85f70bea07c412082431af60e1c387822b0dea01e4051cad70c2101e602981ff22061b82022c07b00ea001c03082fd0212014c2e285f90bee07c436888cb11a2226445f8079118a090431080a311920b1c18f8045048635ec1c3870f119a08ac470834111861cbc0d3826118810116129826f04ce09cc4618413008a2372051c1f10662026411e407991a2226424c88bf000e018417e80790146037c4618221059204c206fc1f105c6)))) (q (q (ReplayFast.packedGroup 6 0x355c07c42d580f6028c0228053001617d42a082e901d2341c07c823b1fb21964163c3571ecd08ee02985f50b820c3416a82c681d3028c02280530b861c941b7831080f7014c074831f0a7a150429f85f50bee1bdc377800f001601140c081f7014601d4003807b073204dc11d83ed070a161a1f6c04500a6003c00582050822039a1ccca8306fa047218fc1f7014601140298311063e0df41c4836c870b003c00385f70e9a002c2fa85e70a7e142c2868385047606648ce8c0f013908ee15f81f1053a08dc1cc89be846f001c00580a5057e07c414e823700fe25544b3823b12a501fe15f81f1053a3c54099898711e201fc6e84399932226a413d8f14871b001c00580a512be23f44f2807f1ba90e162f385f5090a19747f0811c81d301140fb80a300a61c941b783110a7e14f4074860a82a307c414e81511e2903a602981f7008a028c392836f0622003c5418541026e002c3278651019e0e1407480f0870b39642ff8e4886e3133443a4103871e09d4081436f86da0e3c1ba436d8bce2a0c007800b0bea0dd4174813706923d6429043598e5e1cc451440a383e20a74051434982e614f41108311019212ac57e431d8662087e48f89f1043e178a051c053014605cc18e85c3028a0c341da871686630d2419881c30f4e1ea440b88950e3e28046828a1e8693248449485911a0a101c2b6881c866307841b88353069628045158a1f136a122457282df0a72238a18ec053014614f418885f5001605cc255804522a2196c91a8374829f1a2476540a381460e24881860f0cde1c5c0a28311029e014a173cc692481028e02980a30a820b9c186831c864b25540fa898685cf014c05185410bea24241878725064a0c442e082e6864b1c942fa831f06ae0c8e32c84a10cb90c7e03a85f70bea1bbc38b866d0cae127432142c7808a014c007800b0b720b1a173c1f705ab0d5c32e40a381460b54173830f00a60c340a7831da2060c42186c145065e07da177c33b03750b9e05a82ee81470dfc051805285ab014c0f5861085933d6428782be858f307c0fb407b8aee01ec37042b38b6e0712139c28f212109c64af8979124626a446b8a09141a0c7412a834b0d5e1cc40934267801e04dc48989871322232408a8b728487244c4a988ef132a057c673423783e20a744c689a3047627b2119c90f01562282110c53d095a0c420fbc0530bee17d42dc8a4281cf150409b887480eb014c2fa80e700ea05cc29e84ad0622170c110814481e324544d280b112dd03a6099809583ee3cc203ac07501ce03a407880530bea0254305853f03670c440d0c5c12161025603a80e701d20394119805301e218e40a283110a7e18441148541012214ec03c84470bee1a9404a8ac90a4a00d403b8045230614ac69a8e650f560c4c32781a1131e244c4c6899b0b6a2e220d0c007077e07c40d981a11de22d3479241b391a223dc0d989d4834333540d087970f3649ac90b8237124625e44fa89bf016216d40ae8a04846f0e9c13342338ca608ca074c0e91d0e08fc1c380b5108234d2074c07501ce08dc7bb823301d2014c30786110c7214fc0a28310846f039c121804500a6002c7ce80cf0b8208dc1884267898627b2121c2710bea107c07b84a30cb508fe74380b50c1508de29f823681cf014c073853d0a7e001c2a08061046f078c30842338bee17d406a87690e4a088631c865683c714f429f8e872306182c1c38d3481cf08b40228053001607c407386f90c720ce407c822104ce035411f82350e1605cc7ac860f0c16085c35d8233027e180486081e321c508ce7b481f1206d088602985f503e2196c32c817318be2e6c24e8f87046608fa0f1c2890bba1d5a07cc0c9090646c2073c075000e002c0f881450622039c253887d013e0cdc336823e81cf05141888075008a002c2fa80e70a5603e424e80c9096106ee2fb85f50dda1d2c37740f9801607c403a814501ce001c04f8337047e3e1c18840e78bea113431f4075808a17dc00585f503e2090403a863b0c7a051407c80e706222024064865b0ed2035207cc0e701f106665918452828b014c2fb85f50b72406a07cc1f1048201d431e85f70bea09c42548d7b18f60c42073c1f1048201d431d80e700a501d60f882410cd607c412080530bea32b403a85c10cb503b644e8921115e02ac4bb407580a601d418880e78a7e14f4305407583e209042fb85f90bea18fc19c8f870485019e48b88a9015625c2022c067008a001c02985c501ce03b407984ad07aa179c03a81450bea1d248d7865a81db019c022805301ce03b4022806700a6171407c8311095a0f5403a81458b02146207cc07700ce01d407380530b8a001c00585e70a4a14ec29f85410a7a488c0cc815b0b0205bc0dd8111039203e40528a47006a31c42f8844703c6189c564819b028a234c46f88bf1192235c35488d083371e1494a91d310e2066c4778907098623f20f1c04501ce206c0338f2c81f3014c0338075033216040dd8077008a025407c41bb8b8a21d207cc075033205bc02985410a7607c4003853d2446019c33f85e708a207fc14e84470c4216040ad853f0a4a039c02281110376107c8ce8035102a05143c291d301f106ee02280e70332072440d806719750666029806701ce0114076c5f5235e2e42033c0e700ea0b9c02280530b8a17dc003800b0bea) (q (ReplayFast.packedGroup 6 0x2a1a10fc0fd0ff50816197918e83ef150c1db41e58c3a1ba20ddc0fb027106ce120826f175d053e0028ed0828b0ac485041318a7e0c4208ec231163d03ae21980e98aca4682073c36306ba04da072c6530c1503861718296814703bc46088d111ae486c471872711a5025e16582d9136101a691a829680a7180486740458c022ab201bc053006e01a429f85f70a761a94350870d0a7a07c45ac8296806f00dc338804480eb243c4ae80ad1141011601b80750152014c2fa8311012e07da01bc0530bea06cc01b83ff0146178403a80a90bea195c392804500f648d415d8053001e2ec41f28520806f00dc30740a3806e028c0294075806e014c03a80a382e6170422f407580d20114029800b0bea01d405184a7062241c42e181f704763fdc3e4847506ae2f2413680f904a1028e03a803700a617d40d08311094a183a03ac037008a014c00585f500ea03e405181a10442183a051c00b008a01d4067824f01f22c9402986d1095e194418885a30b7207dc1868307061e056c05a831c80eb014c2fa8075062207dc0d080979fee01fe1ab85ce80eb01a403a8b490bea002c21080070ce2195c32d8725103602840f88e791d2a3a6417c8dc080f717d432d84af01d9017e1188e98806f011402985f7001617d401b805f0b820c8c18886ef0dee0dbc25184a1093a119c2a88659246a05cc003807500160284034870d01c207c47ac860b10721a6c0d582ff1b8201ec3008a5d1c0101ee0f885111cce376202fc037008a014c00585f50da2197432b82690c0a118c18885a30b7207dc186823b058e0d5c183830f015203e40ad822906623004049821e806f0114029800f0016170c3928fdf062200dc134865504a203ac8a8805f05d204dc290403780a6170c1888d4f008a014c2e183111f3a01a403a80e11fbe1c940078007001607c40b9864f09461274233846b014210dc290813705d201ec187870d012e0bfc1cb80a31baa383c28880370dd60ca4121807f1b7a0a1c6e1407fa4de13ec5304037808a002c1cb806900ea014c01b84bf00fd028e4aa8951046604c204bc069065a06942c0803680f7003c0228fdf00f604da03fcce7012e384c03f84fb123d025e00389b9137e272c1de89ba80ff057464e8e1280f70ba4113815880d3014c034807b0b86025c1c7807e80f701ec03480a3008a014c2fa831f0cba1704191407b80d2028c022826900f6025c18f823b0645025e03480a3008a025c029407b814609a4034804500a601ec04bc5c30e4a0db4188407b80a6028c134807b2482069c0ad8069008a17d4368831f0646330c18282c70b4617040a281a101521c5c31b831c80f701a41c3830d00fd01a60f8807b053a028c0228053001e001c2ef853b0a8214f422380e70e4a2a0c09b80e900c209d4034865504a221d40728c69034901a603a807b03e20a74029853b0a82040c02280ef01d200d407380a30e4a2a0c22380070a7a488c034809704ce0c4c173410392a62314083895e81df07840f288c081d3003c02280530a82039c0518725150604dc0f8807b053a14ec223853d0a7e177c5c983870c1649043278c6910e9025e07380a30e4a2a0c02985410a7e07c414e804500d2244c4c38999119225b41a581150e6209541494069801e0114029854101ce028c3928a83026e07c403d829d0a76111c29e853f0a4a177c003800b191a018411b82050a1631a40d28c8f00d2024c1ac90a501d2232c47088d711a6025c46340e9820e248c4d489d513ea25e4505834b022a122c05885050e79039e0f8807b053a014c29d8541088e053c073837f023a06ea073c00f00a6011429d81f100f60a742a08447029e490463485df01d2039c0d5853d0a7e028c0038b9300c203bc305830f060a194c1b440e98146014c2fb85f505ba468c1cc86ee80f701ec074814f0146011402985f502060c7c1918145179e06820a7c37d05dd040e029811d01d201ec2fb85f50dda330c37740e980f6028c0228053000e002c2fa85c30e4a03a41c7838706da0c441a4853b16464904634815081d3014c0d380a31fbe1c942e1807b00ea01140f8807f0a76150429e8b93053a040c01a830f0c160c4c19d865106b203a478f8143829e3b2c341899881d3257c49189a911ae25e41a58255028501fe1ba831080f7028c02280530bee003c03d82d500fe170c37580e91fbe14ec29f853d026e133411bc33d10e901fe03d80a305820d5c54182c100a6011403a80a300f60a9c16a823b064614f400385e7164601fc1ab881b017a14fc081853b001e002c0738205072e0c1c1c3922104022f6c11b838c8583014c02280a300f60b54007800b0bea19741608481070a0dfc1c382dd060e04dc1cb851e870b17d432e82c108f6014c0228075014601ec15382d504760c8c29e80070bce2c8c03f853f020614ec910820117b60e348d18237801e04dc11b42c18bea1974029804500ea028c03d82a705aa08ec191853d000e179c591807f0a7e040c2fb800b01ea02941c2837d23061c5c1604385800e01d400580a300a6011403d823b064614f416a853f0206179c1538b2300fe03d405285f50cb2107c32e85f704520c3c197918305831bb404ec41108a101fe29e853f0a76179c00780070016027403082c117260b748c1813708b201fc11b89e48647002c2fa831106de0b1c191436f88de) (ReplayFast.packedGroup 6 0x2c2fa842102e60f3442085f7000e302c2a8806101e613740c68feb1f2200a47474627937e041c4c444dd89ba04d2234c00b0bea119c21043cd801614fc29385b90a7e0c4412485f508223de21e5c6770cda00dc14f800b0bea07c41e583cd0b7211a4210863d0a7e164c3e686268c7b0f2c01b829f0cee0f34005866d0bea11a421089c90c7a1f44838463d8cee0f3401b85b90b120a7c1e589710a1a347c15f89cd133e1abc8654469806e0a7c1e58677079a16e42c484bf137e17dc00780070e9a19b4119817308ce26ec4dc8311074e142c8468601220d0f3601b86770cda17dc00783cd08d216ec233858908e33034188446988d20f342fa90a908e1189e12089572066431c1188e0888e30f2c01b829f137a270433b83cd08e226e41e390c088d319dc1e68471006e0a7c1e589c112e219b42fb800f001617d40f885bd0caa162421089bd099607dc2a289b908e61f341e38511083b09044ab43cd806e0a7c1e589710cee19b42fb800f001617d41e685bd0caa19442c48421099607dc30543cd806e0a7c1e589c112e219dc33687e1079a16ec23385890622362c07243cd9ee642521e5c6770cda002c2fa83cb083a11a4210831d0b7e0f343138c63057e141c8654627801619b42fa8421063a17843138037016a155c30186690c6e1c5420a837d057618f2334d1cb006e0a7c33180370b4219fc36a8669142919fe50b83c713c118f605a8677001e07c434d8aa11f6604d21e6c037083a11a48e585a112ee0f344bd4469883a0f2c33b866d0c4e00dc2fb800f0b7608cc2c484cb0c7a261436a89830cfe151434c83110e221284234467f883a25ec1e586ad219518f601b86770cda16ec00785f70b12132c258846706221514072441d8cee19b431380370bee003c00385b90b1212fc3a6841d0cfe08cc0b9863d08ce0c4429f80e48cff19dc33685f7006e002c2fa842118de0f542d085f922e10f2e33b80370b7a347c005866d0bea19dc1e586270bee00dc2de8589001e001c25f874d083a19fc21081ef19fa24447f58e8f02ba03b447684a9012603ca33fc0370b7a162425f82330caa05cc31ec97512f20e9c4b943cb8cee00dc2de85890cda17dc007800b0bea132c84f85a1063a108432a897b09620f2c4b944b1893e12c218ec0370cee162400785f70996427c2d0863d0cda07c420881f70d1611cc3e6867f0c4a0c74120823120111a2e01b8677001e17dc265909f0b4207c4272829d0c7e2cfa33fc03703e211cc3e68625063a090458b46778cda002c7b4855b0cda0eb43138037053e3ff42d091170ad2270a1d6c5f7001e002c2fa83ad099d19d623e85a08cdf00dc473466da18604fc2ff85148cd300dc14f89cb13be0f1c2d04663937a280436a89fe8c93001c91183c30a7a0eda31fce370c7b07c4819463b83e20a7400780070016262448c89c1119e045c66646358c021682201c1f1053a00dc14f85a1011626221fdc007001617d411b844519e6108c1f383fb080518be2fb800f181614345fe81388c4f00dc8664625a18e2b6c7fa4619884e134420691dd24a1184e5718b2d0be713d422d8cfa8be308e421b45ef83960c422f6c6f90c7d178e17d827e88d318641e7440388d2100a257c4af0195177618f83e70cb9149e30e84210846119c29345d5806e43aa2e7cc57027916b6254875c8b473d2477182fb1e4d16868608aed1fdd131e273867b098d167605d80608b3736b40a08f468b2b00dc91845938c3210fc83887c88b0f00dc622405182fa01bc3a780c904d601422c1cb2d0d5611fa2c0d2b51dea0f5a2bbc50f062115ce2ff8eb08adb17fc76145338bfe44b2295c72904a21972293c571062111ce21f8310883b47dc7f642818bfe453a006cc4b050218742398b37001a0f5429e8bb1062211642dc841c8a3b0a3c76343d99a9635cc0118d5a80bf370402f8e78848f0f548e58517076d0036239861d048e0ed433583d91a3e003436f863f087e3bd41ea43d988e618740d085bd07b113de1f4888085b310b4317414985b20522279c53f0c1513ae6658704899313bc91144c384de2b4a0cec92b033912de2b38a27096d12c62a183108913122430085ee8913381c2fe8dfe88f33f8432d4373805600cc6e3432189ae2d1a169c4750852496c3f5921724e60c84361837305a61c1c34843218d1e1a2c190870688eb1cbc398868a88c72da45334015802a2c1222fc4d50ace329222bc7430a0220344018c3c88ab1504838445186ae2e72226c529232d015e174805723c9013e02780571192004a0e1c5b5038510f62da81c0887701bc067430785ba0c1a21bc61510dd10660f78b1d0315100e23c831087db11dc18843e598fa22345a843c1878244bc2b591208783159c2b49128877b06cc031439989ea2d421cbc7f10d1d0e3651e8adc870b10cc31843758ace2b72087cb0b021d0516156814486db17fc82c435f884e20821a4c037073e221a198c5c917f90c7e2a18b0e863b37b470482fb1c2d0c6e25f8bea861b2f8c3ef430784d208aa182c01907810be6293878881130b2c04442ef8636222a0a8c4f102a10b5616a8f62859f16bc6fa425b859e096a173c5e118b5012e012804a85ab044431a414389a2050a159c35305650b0626891b4854f32a47ff429389ce2e12121c35f136d08ee07d8c94846f00744f942338b76))) (q (ReplayFast.packedGroup 6 0x108421280d312e205a42398377088210fc02f841c88e70f6400585f5084a034c2de865c86ef00dc2fb800f0b12302c188405f845a472c00585f5084207c422084a9087e129402f837682d3002c0f884550a82164c22084a9048222a44ab805f815e017a069c5f500160f642128421006e0a7c4de807503e23f843a0895701a6195c0b484a708a9034e007800b006e0a7c00380d3123217dc0f885bd06ca162440d8c0b11521f3423980ad00bd05a601b829f1382003c00580070bea0f6421280d3123200a40b4899f027a047c67243d9806e0a7c4de8075001e001c00584dd12320f642c5831d0d9216f44e089cd0a4e05a44cf813d023e1adc7bd452787b200dc2c585bd1e590f6603a852707b2170c2d685411a9e0c422d6c5c3006e347a1ecc0750a4e150401b829f138626f4007800b000e137448c85b5139a3cb41a9923502d2267c21e88950f520f640aa443d806e0a7c4e180290bee003c38f91d70da60abc35789cb0f8e272455084cc87b304447f08353006e0a7c21e815f07b1149e03a800f09ba17dc26780cb027a0b7c63182bb06c23cb226ec037053e12fc4e18075035e0ede2fb800f076e04b426740758bea01d416784118822197225fc0370b7e162a208c00f0bea039c32542cf806e003c8f98139177e04da0eac65d02d317d47f092350d1a195a03ac075006e0a7c0078007001617d40ea84b3076e05a446789190822270c2c5831d0b7a27044e681170a5a19741e582cf133d1046007800b006e0a7c1db8007123226f4208897101623a7c737856b1d2910462a88037053e0edc7f083cb133e104416a802888233aa41ecd24111e50f3601b8f951eca15ac7cd416983aa0edc03a8029006e05a40fb83cd079604fc15689a5122a058c7f88e6f1ff2117436c85a1136a3b9c68f43cd83ee003c2fb8551099e0edc01480370bea04fc15683cd05f639bc56280f0879b07dc014813f055a0edc01b8e9f057e03c20fbc029006e3d9417d8f9a82d307541db807502d2397c0fb831d13f224a405688b5079a02c44be43cd8bea0f3453a881a879b48d47f08029006e0a7c0f8826d0d1a09445ff8ca6863b00dc88241f783aa12cc03a80370bee003c2fa84cf2396162c2d085bd1e5a3f8491a86570d1a07dc300891a83ef003c003800b13ee269c50088d50a5a0b3a0b4c1d5076e01d401480370bea07dc2c585e10b7a16e40b4831d03490f2e06c8afa83ef07541db80370bee003c2fa84cf11b624a408a89ad01b22efc0fb43b78bee003c3cf8c9f099d075603a85f5019647cc3dd81d4819700dc2c6829f01960eda1e4c037053e16341dbc9c3035f00dc0c68cf71ff1063685a8037149d032e01b858d0052032c17d90f121f23e6c74f8567035e24a2065c13f006e16340148ff31ff23d947f88e6f0aca0ab44fc8929135a02c406c8d0080eb04fc1db8075006e002c2fa80cb10e6003c21285890b7e04e401481a503190ede01b800b0bea032c439800f084a16242df81390b7a0c7606c81f795f619720c6c037001617d443991cb084a16242de8f2d1fc248d432b868d0c06141c7864075806e002c2fa80cb084a16242de8657001617d42108007031a01842128037019616242f0807504ea03d42228873001e16fc09c91cb0b7a00a430282bf0a0e07dc85090b71f1e008c7f341f7801e04e415f80291e1a069680282ad1fa229a20c6c075006e002c2fa80cb084a16242de81f11ede197203ac037001617d406584250b1216f4210800700ca01d42d68f2c80eb001c0328037001617d40658873001e10942c485bf0272472c2a881f10cbe184430780b50cd606940c68237048201d402f86291a5101d60f88241239603b403a8fe10d1a144409f826302c906968e58029006e0a7c68e83d901da3f843468263133e05942d0418d805200dc6f58d9d1ade35448d98da0819717d40058425084215c406583b7000e0c44254806103e2129c3078f6f1a9d04d632f8d1a819717d40058421006e17dc00781f101961394265853f0d4a1a8419a8715052e18dc80b40cb9b160f5401b85f5001610942b8862f0196168401481f1053a04d459f827b057e05967c589a4826b07c414e85f5001610942b8862f0196362c01b84bf026a111c920837d071214aa09ac2bf07aa00dc2d08029026626941e489a08197362c1ea85f5001610940148037053e003c00381f11372233c4de80cb053a100c4c483c7138212fc4df82bf020e04cc4cf40cb805200dc14f85f7001e139426589bf0a7e0afc350899f191e04cc08288f2805300dc14f85f7001e002c2fa866d0cee0f2c1248029019604d4210865b0cba129c2de91f30622162418e8c0b0c5e132c272863a826b032c01486770cda00dc2fb800f001607c42dd82330b12149c2658c0b09ca18bc5fe829d0c7e264c4648913022e3e42065c66d08f600a400785f70cee00dc1e58249026a1624265866d0bea2d5414f800b0842032c18e81f7095226e44de89c106220f1c2728402826b002c8b340298cda19dc0148411079600dc2dc8589097e09242fa81f10cb6197425384550e520df41bf8297248204d2014c66d02ca19dc01b85b90b1217dc00783cb08d20c44605800b0bea10840b983cd097e001c30586110ce600a40a381e301ee02840d28134805300dc33686770b72162425f800f079611a4188850d02ca) (q (ReplayFast.packedGroup 6 0xa7c07780e700be17040398467062214ec4df8173000e1ffc005855b00ce003c46780cb193e246408b899f022a26e4014851f1f320eb415782331f060e9c4dd411781960afa077c073006e17e42fb800b0bea156c8b885a081cf01cc02f847700e6019c02f8037053e17dc007800700162ff407780e7031a12cc1d684cb0aa208cc25881a9138224644dd8117137216c42488067006e0a7c003800b001e233c29680cb005204fc7c98f6518ca00cc3a387430faa1e3c8d481670b3e4b5a0d4c03701ce034a08bc00f000e002c08b88ce831b00dc2c480e7001e019c5fe80cb00520a7c15f816303ee270c4cf89c105aa13fc7df82af0ad23f2a0b1d0051fa22362073cb3700e5032e033805f001e06bc02f816302e63e840b1805f0b82019c00780e7026e076c1c0837f02e60c44482853f0195058e02f85c100ce003c073813703b60e041bf837d02e600a42fb800703e208ac0308c8909460c4414b92410c5e14ec29f86a50351039e02f817300ce001c07384a30942018430782dd24420e0454140e780be17040b983110a1e14fc07382dd0c21039e02f85c1062214fc29d85f703e20aec1be82970d4a3da420140cb80ce001c0f8806104561842039c06700e6032c2f08c6d01ce058c09f40e7a46a003c0738bd682c7017c03980cb08d6127c2518067005200dc14f83cb02c60ab431a899e819701cc02f8653019605cc2e084f30621032e09f803700be01cc0338029053e003c06585c902720f2c0d281f711261e52065c13f00be01cc32a80670052003c2428bfd07ae318c15f848d034a141c76f407380ce017c0078073027e032c0c681af866204e20c6c5c10aee1212065c07300be19bc014818d055a06bc0b985c1090a0c4428582c9019506be01b805f031a00a4156866f0bee003c64381af057e26b208bc9c1022e24620c6c05f0cde00dc14f81f7079a270a065c1af135901ce02f8067005200dc2f085e70946127c03980cb059e32dc5de81630a42069409f4163800e018401b829f001e002c0fb8d4d02bb233c4dc80431151032e02f84a100f717d432c407380be12842fa91f30cb1019e02f85f500ce17248f98c6d00e6058c250865880e7019c8f9805f0b92075c0968243001e44940398007001617d423383770622108c2a3854b117605342139223203240443ee8d5e80cf01cc02f806708ce0fb409f85410a960f5c3008fee80cf00dc14f805f0cde032c4e1807b00e639bc0d7806700ea128c0b140cb80f6017c3378073005200dc2fb81f1027e032c0b184a302ba3f3c1f78b3303ee0a4431a415d80be19bc73781af125225f405588b48197017c01b8f690ce901ee02f803700f6032c069cf690b41032e23e846b02c501ee01b829f00be003c0058007123201ec4dd849d02c601d41e4407b806e0a7c02f8655139a0d4c0f08653138e19bc4e185910926032c03d88a8819719544e692351fc2128c5ad89c502c626e44cf85c1089a270203dc037053e3f8402f8653138e01ec33789c30b2219544e683530b5648d42fb800f0792321c266817313720f4418685350da6272455089ca80f700dc31086230e2a272a039c02900be00dc14f813f019601cc33780d3031a270c17d90f11d3e43e401582f902c617247548901248601ec0ae42f9806e0a7c4e18007093e12744ec83bf13d237ac1d38a3a82c70c4424285410a960f5a039c0cb027e00a402f8037000e002c2fa816306ee108c21382f905f643e41db83110a82151c2a583d7244616846f580730fba07dc0a69056876f11dc02f42f980be032c0b18377006e0a7c4e183ed01962e9c09f8029006e0a7c00385410a8e152c2a683d7138226fc91189b9139212d486987311d2e437c53183dd15c21f548d482f886ef16ec1bb4163806e002c2fa85e10b124aba065c05f006e17dc0078c0b00ea0c4406584670b15032e02f85f7001e302c03a8311093a00dc14f800b0bea07c495784cd076e3aa406980cb02ba0b5c92182e52566202447988eb193a18920aec9891226058c4ca40d3805200dc14f81f11752410481c856b1385032e0148037053e0a1c06582fb138615ac78d40cb806e3c8a03ac5f7001e33aa02fc029006e07c402f80d3019601d45d482fb07b212fc490815d11f6490c4c7807b850e3c8a03ac0cb00f6034c03a8037083a16340d789f8883b00dc7fc81f11f9e00a414f85f7001e3b941f7898f05ae1f643318513164d01a60f88fe100d10fbe1438ee08197017c01b80cb0b42034c01483ef1cde11747f843ef806e0bec878845d1d3d032e03d80d31dce472c2e28517019501ee069805f00ea00a401b841d00f60bec8788e9f08ba2bb42e88bb1062101ee20e803701a6162c03a85f7001e10fc60583b70622034c02f8075006e39bc7f8845d0b420f5492a83ef00f648d40ab443f883a034c02f8037027e3fcc0d78e6f1fe200ac22e85a115d6472a20ec03701a6162c4fc81af006e034c2c583d913f2017c01485f7001e13342678ff9006e003c003800b0db21b5c50089ff177e0b5c4d3827b131d0f664fc80d300be01d40b181af076e2482069c5f50016109402f8075006e034c22a8377239615c42de85bf0b4207540b4c029001e04f40fb81690d8226aa0b4c4fd0a0643da069c5f50016108401b85e1094e32ec68f865680bf01d401b829f001617d40f889bd07b2) (ReplayFast.packedGroup 6 0x34e0738355057101ce1a5811502f21f02020cf690081017e0f8826901ca02d4115405b8a1611fa024c5c100bd010609f84810082016c00381f1009225c4069859d00ca0184100807304ea35ec4a891830a21039e01b80e681a702a42e0802902b600dc0038541062201cc250849d094607340bf816d12fe018c451830912fa23b474182e918d60c4c0df4049800e002c06280bd00c2150407c404188de0afc2e080370bea0c442a0804916aa142c020858501a625cc463896f04c6011c0218937114609d491080e786fe0e1c18440d3806e031464940498b820c4429d853f0bee07c4024405b857e016a068c6450621016e2e0805b00bf15048d8405b8b8246c417880411f2614fc29d805b01ca25ba02dc05b017a02ec46381151221016e2fb800703e20184024c14701ca25b4352808a808317040148037001e001c2fa8b5508fe142c2c28541057e497406280bb0b3a25cc463896f1146010c1314029827e010402f80e7027e010401b81af029204fc0208037005208740b3824501a500a60b480ef00be002c0f881a5005220dc18381d300b500a60d280ef04d207140b48149049204fc0208029177607dc01782ad042a232c3db87d30bd206a405a82e31362261c29c8287009217fc1b54049827e00a402081a501de09a40e28169177607dc1568249005e08543dc875f07b6017c303804901a2265a0d4c041034a03bc134813f006e06a491041c585d233220d2c169027e010402f80a90052003c4a181c5121a0d140d282a3055a0abc69081f70f5204f444a85c323b2253a0d2c169034a177c09f8041006e24ec0eb81f7048e18d20ebc111057d071609f804100be00a40e981f7057e0ab449d41a59282002c2fa8421128605a42ef813f008200a401b81a505f607120d2c13f008200dc0d28ff0838b43c40d2c407128e0c7461b863482cf0104014803702cd05a60b480ef00be093c0d28037008204fc0d7c3d50c69063601b85f50319069601b85f50c0e0636394865682d3010401b8169016a3db4308831107e2034a0b4c0ef00be093c1268041006e001c00585f503e20c3c0b480b9072a06941888671220612943c38cad048218940c68438834b03bc02f824f001e0694308853f0a9a0aec5fb41a5801e2e5c5c7416981de017c127800b0192069418882bb02d10696256910282d303bc09f8041005205a429f854d18c606940fb4169808200dc30883f10442362c0b485a08353091431a418d827e0104014803702920874306860f0a920c441ff8167a0ae35720a4c041005200dc0f88ba91f9d03be005805f01de033c01b85f5027307bc32e4117866a01e2077c04100be04fc073c037090218d2033c00b094212ba020c05f005200dc14f85f7001e17d40f8804103de27340338971196230ec32e8351062211ec05d85250cde22a44e181e704ae03bc4cf8203172e270464382c5016a0b6c55b89c90fc2039c4c440ef806e0a7c02081ef139a17d4033865d00be11ec33789c30b5225c46588c3b062214941a88659005204fc15782a50416475c49e88910c0a485c36189c880cf010402f8029006e0a7c2fb800f06c6019c08882bf03b2267c2e285bf055a27043ba84cf09fd019e01b829f0082017c06289bd017222a424780a9001e001c00580670dce2e5c33088cf016a24f44e482610a45019e01b829f0082017c06289bd017207bc4e680a9001e002c4cf80ef1206045c1888b8f1372019c4e0872118ee1192033c037053e01040f789cd069a003c003800b025a019c4674117806e0a7c02081ef139a0d3402f80c5137a02e4454848f03ce16cc2fa86570e5a02a400584ab094e26e421089bb097e270c2c88ae5089a14dc4e0812d119903be01b829f008207bc4e6805f001617142df81d313824a6c35b8794808300a401b829f0bee003c003800b123201044e680ef0caa347c1b285df0b8616f471489c10196318c267929b133e13fc08f82af0f2903be01b829f00822734007800b000e246402f802912e2033c0638f9d08f6120c3278c5f0cde2ef439489c70a4a270c4cf837f070209642d586c1006e0a7c4cf8971069e017c0548029001e001c00581f1038a1e943d382950f9e092c152820b127a097c1158cb9119d0106007800b006e0a7c003891900be02a42fa87190b6e0d4c0778117133e0afc08882b30f4e1ea43e788950e3e01044b880cf1f3a196423d84830cde0c444e186d3139618e44ab8255049605244e081390a9a1f820a4c05f09060c4401b829f08f619bc4e184810a1a336a020c00f001600dc14f80071232017c05480ef022e267c15f811105661e9414a87a906a61cb40f081f106ba318c12682bb150604bc1c380b505b624f446789c9131214e40a4825b18ce01044ab88f31152024411e4117801e002c01b829f000e24641a985b70e32017c05480290bea0ac435b86af056627044e487a90a7e02d444a807301f20dbc05e83110b724a6c21e40ef801e002c01b829f000e24641a985b700be02a401491d7112a1ea41598111057e1b044cf40e78e620a2414284088197003c53c82be81130a5c35240738016033c7ce85c10621019e0888029006e0a7c292850f0a1a14ec29f853d0b1219244e489b913861abc033808900e640448aa8569229d022680c91730ad24592039c2cb07be0c9a033c08921420f7c853405f806e))))) (q (q (q (ReplayFast.packedGroup 6 0xdc2dd8c93001600a40078183008602942fa81930126108c32c860500f7141c3ca4067809e034c02080430946019c18880a30dba01ea051c04f01a6010407980a503e2010c13a822b00ce001c2ce807b82c602f407c404f81e602940f8804304ea08ac03380d9057e01ec051804e817b0afc0b1800703e215143639223053a040a027c08704ea07740c98251009d01ee1be80d90086128c043831101e602940f882750456019c02083d7005200dc2fb82bf00f60394305854f06d2073424287490cd60fec38a91a509e101ee15f837d01b2010c2518087062203cc05281f100ce010400386050a8a1b1c911829900f602f43b881630207099c5b99099140626a435b8a0c81b3010c2518087062203cc0f8806700820f5c0148037001e001c005849703160a9c1df805f06fa0d840b1864f0c161514363829916e604fc1338a031352292c84c405f806e1ca2021c0f3014a001c0309221070200dc1c4830901b209dc129805f00ce010408180990085040e0038061001e002c08180ef02ba09ec09f90c5219641b47c8410385fa25bc4d088cb133e229c4d7849905a20d0c5464043800e01844c3898b1192229402180ee81e7029402080b505ba00dc1bf80e7010e1ca428382291921028e0438029006e003c003800b0b3a0502033c0f30c8a17dc02080a502060b7417180a3001e133c014857f099601d41eb81f1090a0c44272806701de088a033c0e7070e00a400780070016019a081c0f3001e01042fb84cf005215fc03a80a507ae001c5c980610c16128c242859d0c9e0afc0b180f98a0e3e62079c0a3014a01041eb8037000e002c2fa80b50c0a040c24e84a300c2488474383890c86028438a809d1aea18046d540a380ea029401a805f01e602d43029221070200dc2fa80a281e7029401a80411726182c16e864f0a0e3242052c0f901e6029402081490c2202d408182b906ba3e720a4c0f3014a052401440f981e6034c0528029001e03e492e8149839a242415c40f9814a03cc0698087006e03e20a0c18b01f311ec2c240f38082029407980bb02c6128c003806507ae184407c81070206049c27f8a4b1f31049e4a288d9008e275a081c5f7001e01d423840f982c63532079c0a5000e0194005865f0c22183c0798653018d03ce250802903e2073c07940a5800e0194052865f00820f5c30784a1057e184407c81631aa618046a540f983e21724079c3110d8e03bc14e8222814b00dc2fa84a31eee03dc20f838107120c2404380a38e521962043c029001e002c2dd85c9031501062e0804102c23e84020c087008102762fa864309f613a2020c041000e17040148037001e002c0f8809d0622128424e84a300c208fc30580a1016a08ac1c0838903ba0c24668409d8a7614fc29285e7057e01040038c890b8200a40ad80370bee003c00581f1013a2e4c01a806101ca182c07980770c9e028c0ee833f06fa0a5c352871302063b2422380f9014a2b2469a819b0c42052440a410386b217dc3528029001e05bc26084cd02a2040c3f48979141a282446b89a9167609543578126814700dc2e0853f013a2e4c305864f000e01042f3806101e601dc11380e5006a14ec15f8c890bee003c0f8804f05e205041be82970d4a1c4c0518cc309821334133827116e639c447a827315c23bda051c53b0a7e1494014815b006e003c0058183088e03e456480a30336052604b814a828300a401b800f000e002c1878c6b065a060c05280f987d6142c153404f8052003c005818106d2013a04ec53f0bce01040038c890b8200a4007800b06fe0e3c1c380e703ba062c0c081ab045203dc305866b03c6027405040498c02022a020c2bf0092170407c83110a7e01045cc4107a026232a077c26301de35b2027c1a3061d01062e080f90622150429f804900820924003859d0c16013c083864f06d1041e1be83110a82080401a81f106b60a5c188853b0a8214fc29280a90052056c01b85f7001e001c00586a503561c4c0c18447028212cc2bf81990146025c0a581490f0601cc935927b1369013e2e080f90622150400380650092089c100859d006a14ec29f8525015200a401b800f00161ca41878313009e0ca4197832d0306111c0a084b30afe066456481070147235c0a180a2820f00a40ad8097029215bc03988f0809f01242e080f9062215040038065044e0c3c01b87290402167401a853b0a7e1494020824901523224014815b001e002c92e8181170e0ccc19d8141096615fc0cc873919c6013c04b814900e626c44c389a9020e26ca0a4c00f000e002c4978913124a24c4083c1071069013e003806100ca17e4007800b119a234446588d7009e0e9c13d90be828300dc2fa851f16aa1612024c5c10052003c003800b070e039c02480f906221504033c59d04023342024c0b50092019c46f88cb01ce23341bf85c1006e17dc39480f911c60c44357853b11ae184417188c90d4a09ec343913480cf02d4033861081f317042f3846d0a4103be131906f1a95019e07380b5070e010412485c1006e17dc171860b00ce193c18885250a761a94389813f01f2098c08a80ef02823e4208ad01516ea3cea07cc387006e02d42fb86a50e26039c16289b1133e261c4da89a913660c5434386d50b321d62077c0370c4e03bc4c3899d13360ab415786d51f9503be13d81071351) (q (ReplayFast.packedGroup 6 0x2e3c0e48a82809f01040078b8f0a8607c402782db022e0a5a033c03706520c22027c173001e01045c780290a9608ec0dd81c900ce013c07391a280cf48d415d404f8a8617dc3528041005205cc2a581bb001e2e3c01b860d0c9e2e5c1c38713009e019c03ac1431d961a1450440678bee1a9402ec1f11e3e4324143903c809f264c4c4899112da223c4ce899b02860d0c2cc82ee80830afc020817300ba085c02780670a92141c327860c80cf013c020849f02e600dc2fa8c5f0622141c2dd80e4809f010401b85f5009e123430185bb0b92171c06c404f80ba013c020817300ce01d42ef8d8b02961004062407580ce0174020849f02e60c442e4807502c6083c7c740758082127c188808701ce0552033c04f0082127c01b800b00ce041418885bb0b9201d404380c3135a324c48a80e700b225bc06388a701e602ac25a8ec2820b1004020406780ba26c40278041093e05cc014815b006e019c46580c30622150c6c589a9018a3f440f789b50206267c08f89ad054e05bc73a88f1020a0c640ce411f8db212d48be4103805200dc2fb817f02da33c450d40c583e23e3c7be821d1ab1030e02081730b92058c08140678082127c2a581570622039c043405d8082127c0b9811f127618240a485070206019c18885c9010e058c073805d02ad019e0208173023e24ec30481490a0e040c02789b10bbe152c03388cb1fa2077405d80c5114e25bc12b8607135e126c0614149893e00dc2e38c5f00ce1ca208fc04f0082127c0b98037023e17240f783110292040c6c5814b8b0205064b184fe823f013c0208173005200dc007800b023e16ec2e3808703060cb418483810282040c0a4c5070d6e18244a7414182c607147d3411f809e010424f8173006e1234188854b1fa2040c28386b30e52019c4a541039dbe0102033c1f106fe0e04033404f8082127c0b9803703e2013c50b85c718be1234394864f06fe0e0466c894500cf1004115404f808205cc01b85f50e32013c0338507091a039630185c901b3021c649865880cf01040b98067128a013c4d5849f006e002c06c80a50a960c4404385c901ce324c4938a7f12f622cc063820b01563a2a06cca0f005200dc007800b03e206246788aa713260cac1978961142a07d4369907880cf013c02081730e32019c3048507014a152c02e8abc814b283c4d58037014a270436c9137217a0ab47e540a5941e16a44d5834d0052056c0b68163124e1afc0e04067893e00a401b800f001607c40c48aa70306039c1c485c904561004188404f808205cc38c89ab093e16ec24683110a0e152c2a188d91406013c47f81051e624054788404f805205bc021c1631f310106014815b000e0104021804f00ce0ba412f82bf014a03646b380e5077e040c4eb88b3142e279c4b084950e5a047c2dd817f02ee249c47f8fd707221494191411f85d2097c45989e700fa1cb424a81e7001617d42118a0f19da16a452b8ef28207359c2fb82e904be0f5c0078103136a27c44f088bd12d61244294807d023e133c1bd411f8052056c0bf81771266242c2d8811f180e0e42081cd6705d2097c1eb802902061adc0a0817705fe259470341418d6e17dc007800b0bea133c21184ff12c61e52081c5af0e5a001c1df802902b6002c2fa89a1114e268c4aa85290922079c03e839111e203cc0bb8a57084633b2072c06700860ba407240d98086019c17480d901cb055415f804300ce0ba412f804f008200dc2fb800f0a4a153460585470a0e0a9c4128ad513ae22cc50b8a131406264c507849903ce1cb43d0858f0b52461206cc0a50086019c174825f00820f5c0148007001617d46b1924502da05dc80e80c7084642940aa40a5857e010c03382e904be013c0208029006e17dc003800b03e203640528787248a3f4c0d98155180a077c35286210a4a141c3898ad5142a284c4c985051059036604382bf0086019c174825f009e010401b85f7001e001c24e83110a4a153460585470a0e0a9c911882515aa283c35289d71166285c4e08a03178e12641c540a5809e17dc02082bf0086019c174825f07ae003c00383bf014a039426882c10996040c2cb814101b222ac453849119bd050627f89b513c2292c1d39111055a3ed206cc2c101b2267c4dc834d0281036616085f707ae003c26884cb09fe0d1c0a089a10d6e03641568f98828316bc3968379100a12540f38597074e05042838acc82830bb401a83e28207013c2fb8041057e003c26884cb0582021c021806705d2097c01b85f5139e268c45689bb13e2126435b81e707162b544f4831108d21612072c04300ce0ba402780e5180a2832072c2bf0086019c17480e501e730144d440e5814a010415f804300ce1adc56a81b081b31adc38e40a5809e010415f804300ce0ba412f89ab142e270477988b313ae12644f38007077e00a40ad800b03e20b042cb83a7014a258413781b323ea08f45f083390c42264c47f82f31429029639681e7006e01f412e83171c5637f4716871b0551019e30881df0085013e021804f00ce028e2a6861080cf010c2e3804f00be0dfc003831123824792027c043009e317c2a6833c809f010c17485e702a9010e02780430b8e0d6c02f4043809e07c405280f3008609d41158029001e002c03385bb0b92060c19680a3040206aa051c04f01a6010403385c902c6) (ReplayFast.packedGroup 6 0x6ec1be838106fe013c020800f001606ac0c0845106aa0d6c06781630a0e03d40768e6a811300dc1be871306fe013c2fb81f1011102ae127843a814300dc1be871500820d9c1b1817080c700dc1be8713009e00a403181d100ba0c42031c03706fa1c4c38a837f009e0104014800f0016017418880a1180a018c0c585b90b7a04f41ae817080c70dfc01b837d0e2a0e04020845100c5028601b837d0e2617dc611406386b605c202ec5f70a8e308a02ac029039600dc007800b0141013e027869900aa00dc38a805d0a920c4403e8ee50c060104014800f0016018c18484192521018e01b805500c61c52050c3090576062c2dc813c80c7010411a405d806e015438a805d00c61ad204fc029006e003c005809e80c702d40208062813f0d6c20c407d808200a400585f50a3501765d6803700aa1c54027805d03561b1c188807d0126024421b408780820f5407781651aa501f602080370e2a001c2fa81f100c2037c03b8fb10c1d01de02080290016073c064405d800e010401b80550e2a02d402e806500c7089c11a830e80bb00a402081f10d36013c34c84470d8e0c442bd80b5001e001c911803700aa1c5400585f500ba488413a86051d0e0e0490e86430612114c2bc818880bb001c005860f083e18e431b809f05fe02aa02ac04f0052003c005833b065e06040c485bf1439013e0208029006e17dc007800b0bea1c4c388837d06760cbc0c081890b7e0c4429f854509961614210863703190106014800f0082013c05a805d00aa01dc061806300fa017402a800700ee013c0f880870d3602d401b85f50942127425180a10c86018417f87110e2a1a641c48447045602ae32f8d0880fb017402a800700ee021c06180370c720ce438980ab0622128c030807c8157013c020800f0a7e1b2a043c0770186017402a804f016a0104014800f010e02ac4048062815701dc061805d00aa013c05a80410052003c0f8824100c6028603b80070016127476940878142202404340a180ee030c02e8055009e02d40208029001e018e188853f00c5021e03b8029000e128424e84a3248a03ca03bc08700ba015400380770b82013c29f83110946018425080b503e20e24612408780ba015400380770b82013c29f83110946018424e84a1001606ac050807d847e183a03bc05d00aa013c05a80410052003c031c19f03750176027817300ba123202ac04f0a9a01040148037001e001c00585f500c617040968311094212742518055013e060403b88090c860cbc062407780160104031812d0052003c02a81830302013c2a68205000e1704188849d009e17dc18d81050d4e069a02ac04f0a9a018c2e08311094612742508041025a00a42fb800f000e002c2fa8087031601540d1833706760ccc04e831b0c861a9c7098a8f00f90156027854d00c6170418884a3093a02d4003800b03e201540d580a1077a056202ac04f016a3f4c2a680630b820c4424e84a10bea07c43218055017e08f202ac04f0a9a018c2e083110942127405d8621008204b404384a3090e04bc0038c89016a01dc0ac803500aa22ac45888ad114a14c41d390be80ab079c02a86550156099434a40ab940e28944ed892d13d61cb42db8a5680ab037402a892d015625fa043c04f0a9a018c2e08311094201040968029006e17d40634063809e1534031831100bb021c02e832d0185018e02080e5009e153405a8029006e17dc0078007001607c4250849d09460efc03180d101ae10540d99245162206ac04e837d1c2601f454786a709da0aec267816f027901f6452895300fa263206bc0d1000e03942518063093a12842438041006a013c088802902b6003c2fa86211012190c05d833b1492130c03b833f0392318c09e8361151201545088a2513b624b44bf88b70a521cb42d780ab0b9a035a02ac3030cca216c02a881901c622ac458816b1159034600380e50946018c24e84a1001617d40f8809f01a22024321833917b90346020800700161274251809f09420f5c0148037001e17d40f8824105fe034438a837d065e06040c481c710ba3f8432c40d183e209040684105800e002c24e84a3013e128402780b503e21a6c959880901e70bfc04e8e1281cb2eb402740d1813a191a061c0410052003c00581cb0b76060a05dc49d0942013c01b85f510121a641e7405d808200a401b800f0396021c09e83550611013e072804f000e02ec03282290186010405d83f3000e013c03280d100ba09e401485f7001e03cc0e481c7061e42940c981a3046e198409d912b0a76045c22386a502a101d60a18075132103ce0208007009e02ec03281f101860fcc01485f7001e06ec09b8c890a761434541837d1fa61a9409f8049029102ee02e80d1009e0104007841f017604dc30882dd17250176061804f008200dc2fb800701e632242a0853b0a1a01840828b9316b20e1c3528713029201d402e41498fd22642082c04f0c2103ce02780410052003c07281bb0276198430840e58186013c5d0804081a3013c30540c38082013c01480c303960342061c04f0186039c07240c3809e030c072c08701a1030e02780c30b82034206cc38107120c22063c32d02ee0c24649835b0cb103166bd83810611030e020800f234604f2027c0410052003c0b9849f009e0c440e5879d010d013e014804102e6152c02781bb001e))) (q (ReplayFast.packedGroup 6 0x20aa04dc0070bea488c1e1809b0c061902044c0490d02013c04b81f1053a136c26b851d0092025c05a80890d9d025e01485f7001e13342ba81310995022602080070a9214fc1ea9223167e44ea03cc681009202d401481eb057e2e5c0dd405f930e26cc34489a8809f02d42a286ce8093013c15f80290092071c02080370bea017a027c049008200a401b85f5009e071c02fc1ef0821013e02f8049009e16fc188802902de304c01a803703de01e43708447011101e62fb86a30082472c28389ef0a860bd405080ad0232284c50a807393261a14880405f8092013c2df83110a4a00a40b78c13006a010401b800b0bea07c414e80790d0231cc27284d10dc248e42c281ef0a0e04fc02f80731f7e158c7da4073827e00dc0a082ad1382285450b86d5226d017e46589b1136626d44cf88f1012e05ea027c049006a00a401b85f7001e002c0f8805f053a1a8402783110a8601cc678818880e72d64670404f805207442e58067009d017e02480350bee003c351805f0bbe172c2e284cf0a0e013c277810280bf012401a85f7008200a401b800f03e20c440f7805f0186472c267850702da02940398edf0a8605045db920901760222061c5250bee1a8c0208037001e07bc02f91cb099e141c4f7818705ea01cc04b8a13142a285c47f8993141e1a1464d409183e20cdc0488bd080e701048e585f70d460bd438180ac809301040148037001e002c2fa80730306062c649832d00920c22039c03500e61b842fb86a103e20a7403a813f0bfe4402044c5f703e21a8414e8037027e04544d889b3133e26d44c386850daa3d72039c029037601cc15f8089005200dc007800b036e16f40c0872906fa06aa039c02903760afc039407b83e20a7402091cb1272412c0454073806a01cc01481bb0082472c007800b03e2058c061818101ce06dc03d850706223ef476d8fa91efa150c143884f167d030e2fb8163006a01cc01481bb0082472c01b81f1034602242de831f0e520dfc14b86a31f2602fe02081f102ca2cfc5b68c31234e04ca050c041239607c41fc408982c600a40dd80f880e700a40dd80370bee003c0f886a109960a7403982bf02c60224050807b0a0e16147e390991f92470c5a58990814300a40bb81f1053a010401b800f001617d42de84191a3e10848e180cf0126099c076866716d901ce01481bb057e00a40dd803702c602240d5837d00e502260f8829d0052003c005818113de06dc28340739f3233a428340638b722ed202fc0410bee003c29d8370809f0afc00780290016062c2e28507018501261ad865c808700a4007800b14d900d6031803500be172c2de8088806b013c02080290bea00d4021807301421714188853d0a8201240e38410809301042e285f70052003c0f88875099a05bc06380d1017e01041ea85f703e21a9422381150092261a068c04107aa184406884470bfa3c1a068c1f1022e0382063c13f00820f542f281f1088e02fe08b829705c61842050c04f0086141c06180bf0086013c2838073001e17dc2658041239600d403180a1005200dc18880c70a9e034435280d702de3b7c0528141133e26d44d4811f135902960528a1681af00dc08b8715008200a4007800b0bea06242c284210c6e4a42068c0370e26328419d89ee818f00dc02e854b10821c4205fc043006a00a40e588f9062101ce02180350052003c03980bf03963d5c09d40bf8086013c01a80730a0e3e64021804f006a01cc2838041239600dc16b8063014207c40618311017e150c05680b1167e031c84a902f051242ea063c1f1022a0ab489a828f2099030e03e851521dd02fe02091cb001e0c442a184e50a8e04ec05680b1167e0c0402091cb03e204cc13d828715362702058cfbd214e0ab488e40ad8082472c0f8898702ca3d1c88e828720c1010e01a8063009e00a415d82dd00860afc0e5894880e7171458d4043806e17dc1c382db0d4a1c4a01ac0630142013c01480370bee003c005818106761c4c061831100862c6c352803505b60aea01ac0370016003c01480a103020cec38985f70d4a010c2a0853d0a4a1a0420a8041018e02b403980d1006a27f43578a00806b01042fa8035015202c405f878d04a1034649786af126500d61a0802902b6070c20d803480e7272435789cc806b00a40ad80d111be01cc01a814681a30b3436240ad806e002c00780290142060419d87130d0201040ad89a5119626c44cf89b5122a16cc04b80ad140a2fec3d240ad922a01044d280a9015a03c440d88a6818f003c09b8037001600a4050818106761c4c0208681027e031c4d288cb1362267c4da82a1068e219c8fe91d8818f01041ea8f5f055a3c32021c00f019604f4283805d0085030e01b800b001e00a403180a103020cec38984150112013c2fb80070bea177c2dc857500f6032c09e8bf30d4a306c5248c0509da2bbc02c8077246a1772050c0371cf502260148037001e002c0c1818b06760c22031c04f008200a401b800f00160df41bf83810e2a018c050808906220314061807b805206ec15f807a818b00a4007800b0b7a0d6c0c540c38b72062c2288170817f26144c086af12dd02ee143898680f72eec03e816300f50226050803706fa1c4c38a838106fe0104014800f0016177c04484e5017631e42c2818b08a20d6c79640bb80c6028401480890a76) (q (ReplayFast.packedGroup 6 0x2dc3a44035800e0302014c05b07a9005600f8ed0801f0874156870880170054003c00b0ce2001a005c0070bc2010401b85f50cae347c32d40078052003c024804f00aa015c003813d029a17ba003c0570082013c8e58043009200a401b85f7001e002c2fa81f103be001c02f81ed00b20c443948c0b0a8e152c02e803506fa0d6c04f8825110a0604210808b0356024c0b2813f01da0abc1c940598bbe2d0c02c405f800e017a01ac04f00ae01240ef80350a8e152c02e882500ea028405690bb055a44d2003c04f0bee015c02481df008600d401b800f000e48d40348155180a306435185df0a9601d468f80a32446141c163813f015a042489a4061855e0ab47e14059805200dc007800b018a16f492c4057808601042fa81d500920b7c02a8029001e002c1b082b9029a04ac18885bd0316060c03c839a80ab013c0248029001e01542a383111836072c2e740558092015402b91e502ae0ad202bc5f7006a012402a82ed0d420afc027837f01ce0b9402b80750a0e440202ac04f001e17dc2658049008200a401b800b0bea01542a5831100fa072c631813d05be468c20c865c80ab012402c838107120e3c02a82b50621016602780430082003c2fa8fa5008200a401b85f503960724295404f809201040148037001e002c2fa8541062217142dc85c30316324c32e4043809201040148037001e002c0218541062217142dc843b1926062a021c0490052003c021854b0622073c03b80590b9e054a021c049008200a4021854d0622073c21d8c6303bd010e02080290016013c02181cd019d010e027835d06ca010a027c04f0092015c02182df172e032a021c5070085015e0148037001e002c0f787290b7a062a021c03500521d5403080490bee010c50980570fb21a8450186832201015e50985f70d4601ca021c0290eaa013c02091cb0092003c00581f115aa0c4403e8043039e01dc3ca809117e6062c02b85751f4e0504192920880c301048e589ff142a277c4d98a29078e1acc058404f809e01e40738049006a010401480370bee001c00585f500c2034c033865d0a0e0d5c21883090d460cb4195807b02fe073c05c8425062248742a3906b00ea0bfc723407b8082013c07380490016032412f861080cf0104014803703de06dc649843a80c3010401481c718c61d3a027c0e70092010401480370a9a0c440e7843b1926468c024800f1f65012601a80410052001c2fa81f1009202d4027806100ce181403c822b0c12091403d8201012a35ec18886410a7e15143638ac10476025c418845923460274547888522fd01ee024806700c2010430285f5058e196a03cc03701b1019e030804f009200d4020800b00f201fc188853f0a8a022403380cf010d019e044800700ca00a401b83571926019c0bb807a8113001c0328029006e05b40bf8cf100f5021e007804900fe0c4429f8061016a468c09d8545012e001c03c806500820f5436e8163010e197c093810701ee13fc135841301321c0a03fc00700f2019402083d500c2012405a85f523462eec307808900fe107c32f80ef134a229c4b780af1a523fdc0b2408980c2012405a91a3177601f4003807900ca01041ea8029006e073c21d8c93011215d40b180870f2a049c429810680f3018402485490622180c03c8095808200a401b800b0bea073c064843b192616f46074079809201843018041006e17d403c8479061101e6030804106b60d5c7964061809200a40078007001601e40c58095014a0c442e5806100ca180c04d4061809201e404a80a5016a003c014800b03160c440e781d10312001c304822700c20c3c0d180f4814b003c014800b0316010401b80070bea1524032860503de195a04ac049016a0254302922104d2010465d4095801e00a400580790316010402480b5006e025418881cb03a2073c2e585c50572472c04d8603083e197c07789b5135a267c0b286d91b5d026e0208556812b003c014800b00f2062c0c4804f009200d42fb853f099e025405a81f11766001c2a48545244601041ea853f006e17dc0f886a703de0afc797809b011632340b280bf07be0514887409b857e001c911804107aa26444648885167e166c5b94095801e14fc02085df005200dc2fa876b02762ef40ea4079809202d404480790b7e0c4404a8b9711f10256014807902de01242df8311009e00d404d407b8bee07c43538447012a01ec787821d1df5026e02080370bea04e400385450a9202d402081f10ee202e459280610456197c04a86c7053902562fb86a7088e351203cc049011202d40208029001e001c00585f5030206ec04a82b9013616f432e86570c0a09b43018065061e01e40d182e68137012404480290376025401b83110a92151404b872901790256014804101560e040148049011206ec02080070bea02542de836106ca0c440b185490cb618145dc806501da04d204ac3810052012404481bb008217d402f835d00f2195a044c5b9026101e60248605000e058c3018bb900ca197c043405f80823cb2027c04900be1a04027405f8092017c0f88681053a025c4c880b5000e1fa47fd922280bf017c03c8289012901e60f88eeb0bfe3bf202fc681009200d40208037001617d40f8829d009e111c03c805f012e0224505899105160a3c810904f20921bec547809b2086158c82392511626) (ReplayFast.packedGroup 6 0x7e41168ece810b433c55186b521c60f6c05a4023804602fc04280b91d6a3afc05181131a59028e0518dca8173021405f802300da02e41ce811321e6033c70e8d1301420a2402b8e3e819f08c406d8433019e361206dc3831b6102e67189161046200ac88b918d050e3d02042c0bf004601b404280b900da044c1f480db004a28b469540db8e8a46dc06d80df1b91036e3a291b70e8e1f543d980da81733acc6e38eb708661bf440587612316393a042c0bf004601b405c802b0e8a46dc3a387d50f66036c06f808481b7044c1ce805701be036c08e884a817302fc011806d00561d1c3ea805d017212241c2911922d615f48b440b99c5e456488a80b922b502fe05f856d017e008c06e802b1c62445c3a380010faa1de407191631ce617a48c880a11f76085c0208da881c707fc2688c391e8102fe011806d017e038c04080e587d228b2071c0bf0d250386268835e817f008c03680dd017d037e627884281bb185c1ce85950161036e6c98db30afa36d205fc0bf00561d148db8ba50faa28ec2688af303fe02f41ba8f270afa0a240508dac817f2e94057c7d502b6457488a857d2352456c17886790f45008e0368023015e02fc71391451d5a452c01580010ec2462c79c40bf817e38947118dc501af00ac51840bf817e3aac75784330dfa202c3b0918b1c9902fe01587450a0246dc40980bf21a2159c1c2910d00aa035c144915281af12f427a864d0142368a05fd139227a159c219840c815f008c057913b1d5a00ac1a4914d22160a2405dca6f055e453a057c0230ae6008c036802b015e28c45d287d522123cdc1438be5228d02be0158745236e44e451d84d103fe44fc1ba8f34810b17fc71d40818bfe3af2027c39f0b29008e027839f00da008c01580811ca6372c75d8a351d8202bc04280491d7d02be51a8ec109a202bc0ff8ebf23161d9c26f40af8ab2158451a8ec1085e30ac61786d109a213640ff8ebf231608c43b187650ec21ebc426880b03fa18b416c8849051a13aa040c02b00da02bc6e18dc91b760a1c2b3929d104620ac3d687d7010102be01580af0ace10bc946856723e2395c65284d103fe3954594915e815f00ac7528e51050e13548d6877b0efa1ec43ea808183f60166106827c8047013c0368747000214043d99195004602046ee8e1d1c720a1c533918d042e08b416180591c7902060368501102600043b08747109a1b44874842f17562d8429780810c4221248c58231152202ec206862b0916169c62882d9032e065434091c4810301b487485011026137c03690e9085e2eac2688b6100021d842b08559015e063c51a808103ce126405f81ff21e502fe2978cf904e61fbc40380d6815f3d4479581ff1c3e01ca011c06d0a02204c3a291b7009e008c05f8aa315ce02bc94e8de10692377a05fc745236e036c3a291b700021de43b080df01ba02fc118843523123c6a06fcaf9097502fe7a580bf224503765a281fe815f140405740dba53a376a011c06d0e8a46dc00087790e8e1f542b380231bb6386c26a8287021d008e2aa855f0ace1d148db8001232a1de43a388630faa0e7c06d83b1075e2a2c24880dd00460d2406f4023950a218423a8c4d1e5214a4011857d0a11037e7a68d97235903767a58c3919dd036e26a84d300ae3d3206bcc3507c1034e2688a3a809f01b4027802b06e63acc75a8e4f085e117a027c06d00021d843bc80d301ae036c7189157231628d42179161009e458a06dc56709aa38bc8d682872229035e79f85671e81034e28088130e8a46dc06980d701b30a1c03940d79e7e3d046ec8aa315ce10bc7a28f43009f013c5d540d381a600ac1b98eb31d6a393c217928c81a7445470c91171e4e10bc52d40d18c024172067c231153e0472065c0091585031e0e38fd4818b222443b406d8c0201b406040c39df213440ff8e708183003481b409180ae0242036c60100d902ee6ee8e1f15323d42048d0c521ee15f487a408d8bfe4362036c00d00d90226012916c80e30a24050406d80e20e8430f85950122438c30f80bb00da02248678289011a02846c040899fc6441a036c61f017601b404440bb8176433c00e844519e6217c1f383be817701b400484e10a02009405d40718742187c2ca80710a22438c860886d055e4392044c4d307a501c61d08089018201c4335847b03c903061d0861f0b2a024406184270886433c54e90e309a6030439a40c38cd632b404540c18fae2e342be8eb8817f135461c40bd8bfe45ba05dc02b001634a205cc28915310246048800d21bd02de18b878a816b2d9c0ff40b18cd60baa057c81309bd02b60108896815732dc12340a5979a1cdc34840a384620e0a050c0251869027e579861902e901061fe8040813b09142f9864c8137209c9284051850e09f2003c00700a102660038ed4812f001c62c4095800e138a049c00716d5024600387988117001c3f34089800e47b2043c007024901fe003817c80fb001c435407b800e0c2a03cc00723cd004e003801280ef001c2fd407580e60844109870880e746441078a6e80d3009454a406780063b4202fc3b9220a036a02ec00716a5016e35a8b951081016635a83ab086d015e0038b5e805300a41eb4055800e2d72027c4d103fd012600388868087134c14488e51db9010600c8065029a132201bc017044a09140dc8bdf1902)))) (q (q (ReplayFast.packedGroup 6 0x2bac32640bd806e02ec1708532812f00dc05d80230bb202f404b864d048a13d422d80c3018a333c77740c58022333c67d8f328187410c0088cfb2225025e1cf80971c1102f617090c4817741ec01bc0130226027481c809d017600dc05e85ff14b23d3a05ec09d228e17fc05dd081013b044c04e40b589aa2a5a04ec0130192027405e80c3018a0e7c1708191012e02d403880bb1bdd02d679180b51ba903261708bc30189030e00980c5013a030c0088be91cf1030e01580c905c20044280887b15ea10b406140c980260b84008903a81871354061409d8026032406280cb01a6027482d40d3819617fc8aa8f3d048a159405b81bc81970b8414040c9818a004c0089034818b0b8483e8191073e02f404b80c91bf23c0421780c481930b8484140bd8046176205dc42f016a2dbc26a8efe816b159421780b517b22d8a042c06f05c21ddc8e580c9039e21d2011c0231576008c840403785c217fc8ba402397d2004c1708023006e0f0496082e121260214753403780464b0401b40858056021201bc2e1006e02ec2b68e8481770bec2b582e1048a116c207919f101e00ac3e9872b075242da05cca931f7e3e2201bc2e1217217fc8be4023a5820b8463f82e10046420a00bc017050e00da05ac42f2336137a051c00d218502660069038811b0a1c2f14081850e0bec3fb404d8bfe41a201bc28b2059005e5598eea802704a41cf8017006e004a025c0cb158d00460f98010806b13445294007a2a2001a014c029029e3d02014cf4103223ce2008c6010052012c0a780350bb203ec026801100ae2e7c59980558bfe3ef2025c029006a176407d80ff009a012c02a8191157e3ce40178287017501567dd8a551e81012e01480350bb203ec026801100aa002402b80b91f5a2e7c59940358baa01b402a80290096013401a8081029e437a040c03521be06448694035806a001404080ae806b056c01a404d809a1754299404d8c0200a4026802900b3002485f404d829e4302025c06d009617fc2ea9174809700a403680090bfe451c0a7860122b900a62ea86010052015427b8aac808700945904007838e001a014c02900860134300805900963d041cf821d004a464402b8e1e80b301c46a1404da18a010e0148043009a35fc02585ff1e79013601480430c02363c012821d1e4a441c1cf87470f6631f402b910e80871804014822f009a01c41cf8d3b043a010c02b8f1e809b360478c804b804a0362014c60100aa00a45f490de805300a402a804d00aa012c02c8071816e036202cd0c101323822026c08d085e013426a8bab07621ff4401880d0fae01c41438059148901c68608859048901365f48f18805300a403686d102b62e9c86890c321d232bc05a8f1a80973c6404c8dd480531754300805500e200a427b90de8053180402a80a300960134014404b814602f403890d300aa0e7c03880571b0a009444083db000202840258e1e817b01545f480a380e2175486f407180e2176405180d301ae180405e8081804a020205ec6970e8e13d43ea8ae321ca15f405e40d780ba028a040c08101ca3602069c0a30c02015403684f721b9028e30080a300e201b42ec8055006b186c01a80d3219e02e686b8be90171034e2b380d70eea2fa444084f507b61a5c5c080d281af12cc87190b30512134c8f8866b1052109c2f640358c3619e401a8aac81a700946c440a38c0201b402a90d121ba0e7c3ba888100ae13d41ed8af9246d01c6300806d0bb2015403880a301ca2a72051c4f7222901c606985670146441c792839f0902015c122910f00e2363a051c61b0ace036c65285ff085e028c41d8d988147159c06b80a281b712cc26a8ef7009e3c9a06bc0991e4e135465284270ee5028e6eb8e1909aa028a069cf29162a4422051c3f50c9a13d425b4073804a28c2038c21d0719015602a80230bb201c407d80ff00e63a9c7298a551cd101ce02a80230bb201c407d8005001201cc0518ed10c022bdc52a8e4e8147393452a8e6280e700240028ea11da2028a038c60100e6015411785ff1d72044c1ce8d3100ae01c476240b784260844262407380e6015474880b70c02034c0178e931d2e087c72f40d39d2e161c33e84571d3102de11786011d262964725407380aa01b474a4055845e00ac06c802b00e6180478c805514f902d614384d5016a1ecc3ea8a6703fa086c10c80b6816b20048dc83b1075e12e405a84ba819f180486e40b784fa09fc15580b6817f06b42eb40b58b4a164429484910ff1028e3008ea281231804860408b88560b4a042c1bd0489008e2ea8022810305d40708af28047180404080231d2d020601190df073e00ac3a387d50121008e040802300da3a5474980e500aa3a4474c8aa51d350206011806d0c2e0204749839f0b2a03940428025145a0f6c1fa8d271a4a34c43f98d2e810b159c2808813081a103c213845b086e022c11a80d48047008c042806d0146035c05a40b9851202846bf40b5816a007476840b580da00ac3a291b7000246548688055106643b2051c02b0146007486e80af947613441e184270c61028e86e802b0a02204c8708ae7219d0216011806d010a185c1cf859501ae00ac3a387d5218643bc2be90ec810b00ac3a38085003a113c05780d3078502160158745236e00048ca87470f66437430b90cf010a2a8c335821721c6) (q (ReplayFast.packedGroup 6 0x7fc47a40e3813a41fa066d0830167002483e405b95e60ff4420854500b502b607f80c8814f17fc053800d22f1029e1f480a7006e44da053c013014b2204026402d806200b4742807f1f11027600990370022439a04dc2e1014242aa034c04d05c213dc82a4043813e3642015c66b0c2a460c0d085188027004c00680448027207c2ff90ef008a0e7c00980690092008c1e280430036027410482830bfe00ac86c80ed015a13540448b330e0232fc26a846100021d1452d855d0aa61de48db84290216043425c852d0a1100ae2ff80690086027400d8045073e004c0248023014a444400484d5012a00ac052809b226d010e02280230bfe029c02190d909aa2a5c70a40438bfe0b840598d850086434a052c2e1225901a6009804510ca011401185ff00d2029406680eb0036038c01290d909aa1c0454a90fe81c735fc07684d501c6176c6c340e381c634ca075c01310ca03ac012911109aa302404d913281d736546c78a391b3503362ff80ad85c243da053c0150089029602280cd00d301140098865008a008c00a82e1178601a46bf80251c16436c07590d480d3135454b870100d10106112820707fa2d04020402b8056029a009c045001a004a04cc0250fed004e55d85ff1e4202b404c85ff01de02b400d80a521b2432c022801301da022407890fb152a43d2078c0a501de17fc86c90cb008a004c056801b01da02240788a9521f903c651990f2814b180407782e12182433c87190e10baa136c14580a50df6439a077c0ad00363b4402240cd80363b4204cc209019a08e4171829b066a026430b8c4681db015c04a40df804a36d2056c5ff21de17fc02282e10026432c00a87e9015a385454b8d7f004a037a074c023008902b68698e11015a3612034cde51a3239140348e2c806700cc0128d4081cf00cc62940e5877e061c1e140e380562a546db400780de001a070c0091745037e78b90d70516312486c40db975a21040da81848007000c170848111021dd400382e723fd035e00f8c82800f071c1cf88810902001a069c2ad024100e601c84a90eed0306019802f1f3d028e05190c0813308e41048615013102f621780e8815b0094621400b8016008a04bc5ff001a451a020c041012d027622785f0813319ac6514097844a0ff41824041844a0102045c01d015901c6170809c80cf0b8404b40478bce011a01bc1f3006d004e202801280af0b840c8404d809a39dc2ff8e7c809b034c597804d20ba003404b404d965e0134812839f1dd601c404c806700ae4094006808b20590266812800d1dd6186c03e902d09ae022e810802305163584061902e80e301345979025001a409c81885651dd6022c811929d1056008c038408ba06200348138113017a3582038ca731ac101365979037073e013402b8099005628bc2ff9078809b2cbc81b80c100da01c4833804d20a600ac58c4071809a0304368802b01a639c45d2886306da01c42808803179a20ac25d855d097239841d885290bfe322c04540718bfe41d2026c0c100e201b40264071805601c2060cb2f018240da04fc565013d0306060802b01a6035c738809b2081035e060802b145e140457190771dfe20ac1cc40c1965e030481c40d385c22cbc81b40ab8d5602aa065c61d00ed032600e8c82818f110c37f40c5804201c205fc00d004501de1d1867b00ed02b615b8310813b4514050910a807f001413f91bb0faa1344408803e812f025c82440198032320a04bc0a120c9019e77584d5204500e601c874e80c70fdc031404789523ffc3bb403998aa1dda01bc039006e011c0508067004a01c628080be80cf0044202809d0c2636e201fcbd5081900e62ff80378072101404e8d79008e019c0a780a1165a3b440728f1108b600742ec82871c0e00dc27b8e8a806f29c404b80368073028402380e50bb201c401c803f0142011c596845b07d22b8c27a80c5015a13dc72d40ad808e3b445718b2d08b613d40508e9f003a019c0a78bd319ae15440638f9a807f184c050403980e2011c0508405013a0e7c064828707d22b8c5968ed109ea116c00e805705d60a7401f80ad03d200e41f240c980e2011c05083e915c62cb427a845b09023924062c021007d02b61f48bd3007e00847c685831d1100fe2808b47102602b201cc03f00722902061c02114e229bc5a388631fc901c60618071008d030e02380a1080a0274571805d1a7213d46bb87ed09ae2d4443f88230d620e5a05fc82b10260fa45718b2d09ea116c25c80ad8816134421383ba80e30284202809d0c263632023c047014217fc0568071017e009451785ff004a00441c1887b045a109c2168437230102fe202809d1a8d02b602385ff00220284202809d1b4a45540128a2e808f41f402380a1080a02746b580ad16123c02056ce7f004202b4280856517063c4a05dc4d3152d011e83e80bf0142011c05d8f1080771dfc01d404785c2101404e80a1073e015c27888f5002e0a7447287b30faa07ec13e86b10d722dc491b8bad008e299205fc405013a35aa042c481010902f62b280ac81770a1c26a846317061dfc01d850081430b84050903a81670b8472040a185c2420c1708405013a361478e80a0815702ac21b40978faa4a3a01bc021016602fc8cf4023806e430c009c113002602ec01b8023012e02f4004904315a2004401791130aca) (ReplayFast.packedGroup 6 0x5c0048027009a414405f87751aca13d40904029802600147688601206e006401380290c02001476882ad00a20a1c26287d5001e085c3be80331b0100a60028ed10bd50066002801920f63b44048401980b2005e00c802900c2005a014c0290032004c00b82e118b900a600c8601002e03fc1708fef0052006400b82e1013900a60148019004e00bc04040298032004401382ad005e005c07f82e10b462f1200cc0c5002f006400b90930026412200bc031002e00668628031003200ac02b90de803300c40144017806a005c02b905d0026428a00bc019002e428a00cc013003100d6013811102023c2c0098aaa80631804018401980324152018c03120523c2c01583a5019900c600990828033006401a80130c0200e200cc01305c200640188601173d00d6013802b006a0a1c01d80c5055a180413e87d50efa003c262821700660b846c0403ba0fa004401380ff05c2180480582f7228500d60158acf05c24302015c02b2216424c00286011da2445a015c02b210500ce00283fd15e600d403240319666009a015ca55004f009c07e863300560014768802b0012009c05990bf0066004c01180fb00121764018905300e63592018c0fb0012176407e8011160e00c2019c00d005500c60118011001200c460e88970faa009469f808d1b4d00c60088f371b3e452414382fb013100ae015811b0c0200ae27c80090056425c00485ff228100ae01890372182038c2b4802b1e320bec143808d0ba61f542688793238646fc706402ba1ba00c4013907f206e001400880af004a00ac021911e805700cc00280af0ace03ec0158287007d00ce00280af00223d2404f80328057004405b85a2804f01047c8803b00562ae40138faf00ae3ee2013cab9007600ac02380271f5a01c401185671aa22d5c7bf40279572009a023cab91f22011c02b80e0808f00ec0258ab900563eb43c080231aa23dfc0128011145e3eda020c0131efd00ee55c8f7f000a3b4402a402b97f2003478440278012009c02b8f92804f3e8c1708f9e802f053c84d400ba0fa28fc586400785c2028484940038082001c0208b3500b612cc02080270c2e000c846907f002e013c84384d3008e00ac02e8dfb00163c0c6b6828f007a1ecc58c8ab1007631f202ec0410006009c846861720fe013c843805d00b5011e0208003004e423430b907f009e421c02d84b3002e011c6fd805d801a02ec840405b8082001c02085d5212500ae015804180260044036804100ce175406840418022004c03680410bfe016c0118d6880b700440098c5c80830104013801100260db2020c0250a0220ac00091950022004c30b8c5d0bfe0044009804f106641d2015c0072041005e84980092119001e08d8003802e41fc170839f004e012484380eb0056008c001909b1e0a35bc1458b4f1f0603ec0038e7f00420c8427a80ee8007005c013802b20fe008c02b804100de000c03c4041873e01248439081006e0b8407586171cfe0134581866b008210bc1d887fd101a102c22d8235076a196c36f80d5188d01067018e071ba603b4686402b801a41fa00bd07f1662420401b82e10056009c075839f0092011c04d801700823dfa023c39f00d5005e817801710790106422807b009a021404780aa805741fc598802305c2009c02b80fb21363c146b78f8317a64282013c041005a017401380b1211d009e01380410baa017484380c7210200b41448037214e428c015805b1ae23c1c06d84d7107a030c7c2823b1cfd009e020802d004e0374812404180ba0044013802d0bfe02c4830403980d24172016c6010235009e616861700fa00e421380270026031c840801f073a421c0188041005a011c03f84ff01e617f42808c751e21011e9378e7e805b424c0168f0b051629bc05c8a6b00fe117473f4039803e01740724031802641fa013c8650161006617080f10196018c21380270032004c06b80fd01fe42048478f8100623f7200cc0270196430c0138063084e032c03b80f10da219ec27382e10032017c2ec8c6f099a03f40608f81211e00c60188c3e8033009c031842700ee0b8407f80ad00321af42a8840d101620343b080390a1a41c42248047009a021c6fd8d6d1d0229ec0414087804e018617080908073033c3a1402789ce2bcc0318427019601dc07886d10cf6139c013801d010e03242258751053e176407e808b05f6170c2e282bf007242040308b7916022df40af86d3155e323c5bd40398ad603da013c0f100c6109c065807709ea19ec273802705c2039c01c91a101a5039e07380f320fd034e8408f951e36034c6c140398aa2133407f85d90ad60bec8408ae11f29009e0318427019601dc07886d105c203f4289850d0d7a3ffc2a8858b0072009c3a1880d081a2aa2013c2bd004d03ce07380f280c701dc27383bb00c60a4a067c0e7149a423a03bc67b09ce131c5c5807705c203d4067908081eb0ecc07f80f109ce19ec5c584c7084e154407a85d901ef1e4442b880e81eb03c41d980fd01fe139c33d8b8b084e41ec060c2e1018230fc2ec40f380622ba2078c0f100ba422a078c2e1002603c40088c5c81e30b843008afe80ef105c03b40c585c21b6a05ac00d21023c0406280b520f903160898d6b09ee031473f40ef8e8a1dec5378c850219009e74980271a4503b614580c280d701ac09140eb89a2))) (q (ReplayFast.packedGroup 4 0x1d40014009805a00040018013206d00060018013000200547768013009a002458480a0802b000c01b8009801217fc006802301be036478d4009801a17fc00990688003000c00a80090006004c1f480a5001a000c0118d83004617fc06f80010f5a08745338f4e802b000c01b800b802601342408b2d2069000e00a907d002e000c84586db1e02420c26a80270e024202003c017210602d46fc40039e021b6c0139081000e002c0148a97004600646b58df90036001473f802114762a547ed80032109006636d8029000e009c00c908100162c3401b902a8053005483e400b802e001c00a86db004e42040758a3f00164272003c017002a1b6c0139081000e426c014886510f100a600b90b7002e3c2c36d80272102001c0118d73002a426c4329087051600f43ea886314a1009e00686da802b00b483f8015001a420427b80370099009600983c5014640cc6be8011004a02f48664019a1020e7c00180490bb21f94843401785c201140624005800a0252007c0050125002604b8052800b0014004811a800b00140078ed1001241fa007c01701660026014800f002e002478b400f8c02004c00c8027055a00a4015800f002e01443ea80110012433c014800d2372005c00480231b4e367c6598ba509ea1dd4693400f80320a1c00780268057) (q (ReplayFast.packedGroup 3 0x4c00d80068003000400690328017002c008800d203e007c0104011800242fa005c02d1656002c006c0030022005c006801d002a006486d8d7f21a215940168b571655006600c802300023822011c017003a000c0168001004a2caa00ec01501d2000a006c01d0152003200ec0150006005c0168b2b0046022400e8a2f15750076001802d16560044053400d805a2cac08980030022029c00b800d09ee3a540448a2e8033006400e8021805a3b445954019802e006401680011656000c00890bf219a1ed4051401980023c5200bc01700024312001c00320f500560068009805a2caa000c02d00023c6400482870012) (ReplayFast.packedGroup 1 0x12000400b800b001a000c0268eed001e001426a9039152e37ba001c013000500060168b2b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41910 : (runProg 6 (evenMask 217) (s41910,get4 s41910 0) p41910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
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
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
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
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h67 h74 h83 h85 h89 h110 h114 h116 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s41910 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3639,(R Z7437 u89 89),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z923,Z4646,Z923,Z923⟩,⟨(R u116 Z1864 116),(R Z6034 u74 74),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6963 u83 83),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3875,(R (R (R Z7570 u21 21) u83 83) u85 85),(R (R Z269 u2 2) u5 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5060,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2022 119),(R (R Z6354 u21 21) u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2946,(R (R Z7096 u83 83) u89 89),Z2946,Z2946⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4170,(R (R (R Z7685 u21 21) u85 85) u123 123),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1490 u21 21),Z5247,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2208,(R Z6682 u123 123),Z2208,Z2208⟩,⟨Z3179,(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z665,Z4410,(R Z7848 u123 123),Z665⟩,⟨(R u96 Z1645 96),Z5676,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2340,(R (R Z6820 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3427,(R (R Z7321 u83 83) u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R (R Z7490 u83 83) u89 89),(R u1 Z89 1)⟩,⟨(R Z1014 u52 52),Z4710,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1920,(R Z6104 u74 74),Z1920,Z1920⟩,⟨Z2734,(R (R Z6990 u89 89) u123 123),Z2734,Z2734⟩⟩,⟨⟨Z296,Z3990,(R (R Z7595 u83 83) u123 123),Z296⟩,⟨(R Z1359 u74 74),Z5101,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2064 112),(R Z6440 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2993 u114 114),(R Z7118 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z536 u9 9),Z4222,(R Z7705 u89 89),(R Z536 u9 9)⟩,⟨(R u32 Z1532 32),Z5287,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2240 u123 123),(R Z6735 u83 83),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3236 u55 55),(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z697,Z4474,Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5731,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2364 48),Z6841,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3460,(R Z7345 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3759,(R (R Z7511 u21 21) u85 85),Z158⟩,⟨(R Z1144 u85 85),Z4828,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1954,(R (R Z6184 u74 74) u83 83),Z1954,Z1954⟩,⟨(R Z2782 u114 114),(R Z7020 u123 123),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z341,Z4054,(R (R (R Z7634 u21 21) u85 85) u89 89),Z341⟩,⟨(R (R Z1411 u83 83) u123 123),Z5145,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2113,(R (R Z6492 u21 21) u85 85),Z2113,Z2113⟩,⟨Z3075,Z7155,Z3075,Z3075⟩⟩,⟨⟨Z567,Z4278,(R Z7739 u123 123),Z567⟩,⟨(R u32 Z1573 32),Z5453,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2275 112),(R Z6755 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3319,(R Z7258 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z747,Z4530,Z747,Z747⟩,⟨(R Z1762 u114 114),Z5814,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2432 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3515,Z7374,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3847,(R Z7537 u123 123),(R Z189 u67 67)⟩,⟨(R u32 Z1218 32),Z4965,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1999,Z6236,Z1999,Z1999⟩,⟨(R (R Z2861 u52 52) u55 55),(R Z7057 u89 89),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z378,Z4114,(R (R Z7655 u21 21) u85 85),Z378⟩,⟨(R u96 Z1446 96),Z5185,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2162,(R Z6564 u123 123),Z2162,Z2162⟩,⟨Z3133,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z628,Z4346,Z7777,Z628⟩,⟨(R u96 Z1605 96),Z5583,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2310,(R Z6793 u83 83),Z2310,Z2310⟩,⟨Z3372,Z7293,Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4586,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1843 u52 52),Z5879,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2474 112),(R Z6914 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3589,(R Z7416 u83 83),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3660,(R Z7443 u89 89),(R u65 Z28 65)⟩,⟨(R Z934 u114 114),Z4662,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6040,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2674 116),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z277,Z3879,(R (R (R (R Z7576 u21 21) u83 83) u85 85) u123 123),Z277⟩,⟨Z1316,Z5065,Z1316,Z1316⟩,⟨(R u48 Z2032 48),Z6390,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2965,(R Z7104 u83 83),Z2965,Z2965⟩⟩,⟨⟨Z478,Z4182,(R Z7689 u89 89),Z478⟩,⟨(R (R Z1514 u85 85) u89 89),Z5259,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2214,(R Z6714 u74 74),Z2214,Z2214⟩,⟨Z3184,(R (R Z7219 u74 74) u83 83),Z3184,Z3184⟩⟩,⟨⟨Z669,Z4426,Z669,Z669⟩,⟨(R u96 Z1649 96),Z5688,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2344 u110 110),(R (R Z6826 u21 21) u85 85),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3436,(R Z7325 u83 83),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3704,(R Z7494 u83 83),(R u1 Z99 1)⟩,⟨(R u116 Z1035 116),Z4722,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1925,(R Z6120 u83 83),Z1925,Z1925⟩,⟨Z2754,Z6996,Z2754,Z2754⟩⟩,⟨⟨Z300,Z4006,(R Z7604 u83 83),Z300⟩,⟨Z1369,Z5116,Z1369,Z1369⟩,⟨(R u112 Z2071 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2998 u114 114),(R Z7125 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z542,Z4234,(R Z7711 u89 89),Z542⟩,⟨(R u96 Z1546 96),Z5305,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),Z6739,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3260 u123 123),(R (R Z7240 u74 74) u89 89),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z721 u110 110),Z4486,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5745,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z6849,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3465,(R (R Z7351 u89 89) u123 123),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3763,(R Z7515 u89 89),(R Z164 u2 2)⟩,⟨Z1148,Z4867,Z1148,Z1148⟩,⟨Z1962,(R Z6198 u74 74),Z1962,Z1962⟩,⟨(R u119 Z2815 119),(R (R Z7040 u74 74) u83 83),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R Z348 u67 67),Z4070,(R (R (R Z7640 u21 21) u85 85) u89 89),(R Z348 u67 67)⟩,⟨(R u32 Z1418 32),Z5158,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2131,(R Z6516 u89 89),Z2131,Z2131⟩,⟨(R u116 Z3093 116),(R (R Z7175 u74 74) u83 83),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z590,Z4298,Z7747,Z590⟩,⟨(R u32 Z1577 32),Z5480,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2285 112),Z6765,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3326,(R Z7264 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z762,Z4542,Z762,Z762⟩,⟨(R u51 Z1771 51),Z5837,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2436 112),Z6893,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3533,(R Z7395 u123 123),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3859,(R Z7544 u123 123),(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),Z4996,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2007,(R Z6252 u89 89),Z2007,Z2007⟩,⟨(R Z2866 u52 52),Z7061,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z383,Z4126,(R (R Z7660 u21 21) u85 85),Z383⟩,⟨(R u96 Z1456 96),Z5192,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2176,Z6592,Z2176,Z2176⟩,⟨Z3143,(R (R Z7200 u74 74) u123 123),Z3143,Z3143⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4362,Z7788,(R (R Z644 u5 5) u9 9)⟩,⟨Z1624,Z5601,Z1624,Z1624⟩,⟨Z2314,(R Z6804 u123 123),Z2314,Z2314⟩,⟨Z3384,Z7297,Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4602,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1847 116),Z5951,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2482 112),(R Z6930 u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3613,(R Z7422 u83 83),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R Z7451 u123 123),(R u65 Z32 65)⟩,⟨(R u51 Z946 51),Z4678,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1899,(R (R Z6056 u21 21) u85 85),Z1899,Z1899⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z6975 u21 21) u85 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z287,Z3883,(R (R Z7580 u83 83) u89 89),Z287⟩,⟨Z1329,Z5070,Z1329,Z1329⟩,⟨(R u48 Z2041 48),(R (R (R Z6403 u21 21) u83 83) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7108 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z512,Z4198,(R (R Z7695 u89 89) u123 123),Z512⟩,⟨(R (R Z1518 u85 85) u89 89),Z5263,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2226,(R Z6720 u89 89),Z2226,Z2226⟩,⟨(R Z3205 u110 110),(R (R (R Z7225 u74 74) u83 83) u123 123),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z677,Z4442,Z677,Z677⟩,⟨(R u96 Z1653 96),Z5704,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2350 48),(R Z6830 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3446,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,(R Z7500 u83 83),(R u1 Z103 1)⟩,⟨Z1114,Z4750,Z1114,Z1114⟩,⟨Z1933,Z6150,Z1933,Z1933⟩,⟨Z2763,Z7002,Z2763,Z2763⟩⟩,⟨⟨Z320,Z4022,(R (R Z7610 u83 83) u123 123),Z320⟩,⟨Z1376,Z5133,Z1376,Z1376⟩,⟨Z2079,(R (R Z6464 u21 21) u85 85),Z2079,Z2079⟩,⟨(R u51 Z3008 51),(R Z7135 u123 123),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z550,Z4246,(R Z7724 u89 89),Z550⟩,⟨(R u96 Z1556 96),Z5362,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),(R Z6746 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7246 u74 74) u89 89) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z736,Z4502,Z736,Z736⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5785,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6856,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3493,Z7355,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z180,Z3826,Z7522,Z180⟩,⟨(R (R Z1195 u83 83) u85 85),Z4903,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z1971 u110 110),(R Z6205 u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u119 Z2822 119),(R Z7045 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z353,Z4082,(R (R Z7644 u21 21) u85 85),Z353⟩,⟨(R u32 Z1425 32),Z5167,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2136,Z6536,Z2136,Z2136⟩,⟨Z3105,(R Z7179 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R Z612 u74 74),Z4314,Z7753,(R Z612 u74 74)⟩,⟨(R u32 Z1581 32),Z5502,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2295,Z6769,Z2295,Z2295⟩,⟨Z3333,(R Z7273 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z766,Z4556,Z766,Z766⟩,⟨Z1796,Z5859,Z1796,Z1796⟩,⟨(R u48 Z2458 48),(R Z6903 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3553,(R Z7400 u89 89),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3863,Z7551,(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),Z5028,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2014,(R (R Z6302 u21 21) u85 85),Z2014,Z2014⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7073,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z392,Z4142,(R (R Z7666 u21 21) u85 85),Z392⟩,⟨Z1466,Z5217,Z1466,Z1466⟩,⟨(R (R Z2187 u74 74) u110 110),Z6626,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3154,(R Z7205 u74 74),Z3154,Z3154⟩⟩,⟨⟨Z650,Z4378,Z7795,Z650⟩,⟨(R u32 Z1631 32),Z5635,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2332,(R Z6809 u83 83),Z2332,Z2332⟩,⟨Z3394,(R Z7309 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4618,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u116 Z1852 116),(R Z5964 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z6948 u89 89),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3617,(R (R Z7426 u21 21) u85 85),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3677,(R Z7459 u123 123),(R u65 Z65 65)⟩,⟨Z990,Z4694,Z990,Z990⟩,⟨Z1906,Z6084,Z1906,Z1906⟩,⟨(R u113 Z2713 113),(R Z6983 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z291,Z3974,(R Z7589 u83 83),Z291⟩,⟨(R Z1355 u89 89),Z5083,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2048 48),(R Z6422 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2984,(R (R Z7113 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z522,Z4212,(R Z7700 u89 89),Z522⟩,⟨(R u32 Z1522 32),Z5267,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2236 u123 123),Z6730,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3211,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z692,Z4458,Z692,Z692⟩,⟨(R u96 Z1657 96),Z5720,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2360 48),(R (R Z6837 u89 89) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3452,(R (R (R Z7341 u21 21) u85 85) u123 123),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z147,Z3733,(R (R Z7504 u21 21) u85 85),Z147⟩,⟨Z1140,Z4767,Z1140,Z1140⟩,⟨Z1948,Z6166,Z1948,Z1948⟩,⟨Z2775,Z7009,Z2775,Z2775⟩⟩,⟨⟨Z334,Z4038,(R Z7617 u83 83),Z334⟩,⟨(R (R Z1407 u83 83) u89 89),Z5140,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6486 u21 21) u85 85) u123 123),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3019 51),(R Z7143 u123 123),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z560 u67 67),Z4262,Z7733,(R Z560 u67 67)⟩,⟨(R u96 Z1560 96),Z5432,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2261 48),(R (R Z6751 u74 74) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7250 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z740,Z4514,Z740,Z740⟩,⟨Z1756,Z5807,Z1756,Z1756⟩,⟨(R u112 Z2428 112),(R Z6883 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3505,Z7362,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z185,Z3830,(R Z7529 u123 123),Z185⟩,⟨(R u32 Z1210 32),Z4920,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1976 u110 110),(R Z6222 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7051 u74 74) u123 123),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z366,Z4098,(R (R (R Z7650 u21 21) u85 85) u123 123),Z366⟩,⟨(R u32 Z1432 32),Z5178,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2151,Z6552,Z2151,Z2151⟩,⟨Z3121,(R Z7185 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R Z617 u74 74),Z4330,Z7771,(R Z617 u74 74)⟩,⟨(R u96 Z1601 96),Z5537,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2304,(R Z6777 u123 123),Z2304,Z2304⟩,⟨Z3341,(R (R Z7285 u74 74) u123 123),Z3341,Z3341⟩⟩,⟨⟨Z773,Z4570,Z773,Z773⟩,⟨(R (R Z1817 u67 67) u115 115),Z5868,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),(R Z6908 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3564,Z7410,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z261,Z3869,(R Z7566 u123 123),Z261⟩,⟨(R u96 Z1247 96),Z5056,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2018,(R Z6344 u123 123),Z2018,Z2018⟩,⟨(R u113 Z2924 113),(R (R Z7083 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z405,Z4154,(R (R Z7672 u21 21) u85 85),Z405⟩,⟨Z1482,Z5235,Z1482,Z1482⟩,⟨Z2202,Z6643,Z2202,Z2202⟩,⟨Z3158,(R Z7210 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z657,Z4394,(R Z7817 u123 123),Z657⟩,⟨(R u32 Z1638 32),Z5658,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2336,(R (R Z6816 u83 83) u123 123),Z2336,Z2336⟩,⟨Z3412,Z7313,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4630,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1858 116),Z6018,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2520 113),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3632,(R (R Z7433 u21 21) u85 85),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7439 u89 89),(R u65 Z20 65)⟩,⟨Z926,Z4650,Z926,Z926⟩,⟨Z1866,(R Z6035 u74 74),Z1866,Z1866⟩,⟨(R u116 Z2671 116),(R Z6964 u83 83),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3876,(R (R (R Z7571 u21 21) u83 83) u85 85),(R (R Z270 u2 2) u5 5)⟩,⟨Z1307,Z5062,Z1307,Z1307⟩,⟨(R u119 Z2023 119),(R (R Z6356 u21 21) u85 85),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2958,(R Z7099 u83 83),Z2958,Z2958⟩⟩,⟨⟨Z471,Z4172,(R (R Z7686 u21 21) u85 85),Z471⟩,⟨Z1502,Z5253,Z1502,Z1502⟩,⟨Z2209,(R Z6684 u123 123),Z2209,Z2209⟩,⟨Z3180,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3180,Z3180⟩⟩,⟨⟨Z666,Z4414,Z666,Z666⟩,⟨(R u96 Z1646 96),Z5678,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2341,(R (R Z6821 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3432,(R Z7322 u83 83),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3697,(R Z7491 u83 83),(R u1 Z90 1)⟩,⟨(R Z1015 u52 52),Z4714,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1922,Z6112,Z1922,Z1922⟩,⟨Z2748,Z6992,Z2748,Z2748⟩⟩,⟨⟨Z297,Z3994,(R Z7598 u83 83),Z297⟩,⟨Z1360,Z5104,Z1360,Z1360⟩,⟨(R u112 Z2065 112),(R (R Z6444 u83 83) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2994 u114 114),(R Z7119 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z538 u9 9),Z4226,(R Z7707 u89 89),(R Z538 u9 9)⟩,⟨(R u32 Z1533 32),Z5293,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2241 u123 123),(R (R Z6736 u21 21) u85 85),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u119 Z3251 119),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z705,Z4478,Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5733,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,Z6843,Z2401,Z2401⟩,⟨Z3462,(R Z7346 u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R Z7512 u89 89),Z159⟩,⟨(R Z1145 u85 85),Z4848,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1956,(R (R (R Z6185 u21 21) u74 74) u85 85),Z1956,Z1956⟩,⟨(R Z2783 u114 114),(R Z7029 u123 123),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z342,Z4058,(R (R (R Z7635 u21 21) u85 85) u89 89),Z342⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z5146,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨Z2116,(R Z6496 u89 89),Z2116,Z2116⟩,⟨(R Z3077 u52 52),(R Z7156 u123 123),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z586,Z4282,Z7740,Z586⟩,⟨(R u32 Z1574 32),Z5459,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2279 112),(R Z6757 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3321,(R Z7260 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z748,Z4534,Z748,Z748⟩,⟨(R Z1763 u114 114),Z5815,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2433 112),(R Z6890 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3527,(R Z7375 u123 123),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3848,Z7538,(R Z190 u67 67)⟩,⟨(R u32 Z1219 32),Z4979,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2001 u55 55),(R Z6244 u83 83),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7058,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z379,Z4118,(R (R Z7657 u21 21) u85 85),Z379⟩,⟨(R u96 Z1450 96),Z5186,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2164,Z6566,Z2164,Z2164⟩,⟨Z3134,(R Z7193 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z634,Z4350,Z7779,Z634⟩,⟨(R u96 Z1606 96),Z5586,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2311,(R Z6795 u89 89),Z2311,Z2311⟩,⟨Z3375,(R Z7294 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4590,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1844 u52 52),Z5883,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2475 112),(R (R Z6915 u74 74) u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3591,(R Z7418 u83 83),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3661,Z7444,(R u65 Z29 65)⟩,⟨Z941,Z4666,Z941,Z941⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6046,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z6972 u21 21) u85 85),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z281,Z3880,(R (R (R Z7577 u21 21) u83 83) u85 85),Z281⟩,⟨Z1317,Z5066,Z1317,Z1317⟩,⟨(R u48 Z2035 48),(R Z6393 u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7105 u83 83) u123 123),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4186,(R Z7690 u89 89),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1515 u89 89),Z5260,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2217,Z6717,Z2217,Z2217⟩,⟨Z3189,(R (R Z7220 u74 74) u83 83),Z3189,Z3189⟩⟩,⟨⟨Z670,Z4430,Z670,Z670⟩,⟨(R u96 Z1650 96),Z5692,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2345 u110 110),(R (R (R Z6827 u21 21) u85 85) u123 123),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3437,(R Z7327 u83 83),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3706,(R Z7496 u83 83),(R u1 Z100 1)⟩,⟨(R Z1036 u83 83),Z4726,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1929,Z6141,Z1929,Z1929⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6999 u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z308,Z4010,(R Z7605 u83 83),Z308⟩,⟨Z1371,Z5122,Z1371,Z1371⟩,⟨(R u112 Z2073 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u51 Z3004 51),Z7129,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z544,Z4236,(R Z7715 u89 89),Z544⟩,⟨(R u96 Z1547 96),Z5306,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),Z6740,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,(R (R Z7241 u74 74) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4490,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5746,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2405 48),Z6851,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3467,(R Z7352 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3764,(R Z7517 u89 89),(R Z165 u2 2)⟩,⟨(R Z1173 u55 55),Z4875,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1963,(R Z6200 u74 74),Z1963,Z1963⟩,⟨(R u119 Z2816 119),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R Z349 u67 67),Z4074,(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123),(R Z349 u67 67)⟩,⟨(R u32 Z1419 32),Z5160,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2133,(R Z6524 u89 89),Z2133,Z2133⟩,⟨Z3094,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3094,Z3094⟩⟩,⟨⟨Z591,Z4302,Z7749,Z591⟩,⟨(R u32 Z1578 32),Z5492,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2286 112),(R Z6766 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3327,(R Z7267 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z763,Z4546,Z763,Z763⟩,⟨(R u51 Z1773 51),Z5849,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2437 112),Z6894,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3534,(R Z7397 u123 123),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3860,Z7545,(R u65 Z225 65)⟩,⟨(R u96 Z1235 96),Z5001,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2009 119),Z6276,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7066 u123 123),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z386,Z4130,(R (R Z7662 u21 21) u85 85),Z386⟩,⟨(R u96 Z1457 96),Z5197,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2183 u110 110),(R Z6596 u123 123),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3147,(R (R Z7202 u74 74) u83 83),Z3147,Z3147⟩⟩,⟨⟨Z645,Z4366,(R Z7789 u123 123),Z645⟩,⟨(R u32 Z1627 32),Z5603,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2315,(R (R (R Z6806 u21 21) u83 83) u85 85),Z2315,Z2315⟩,⟨Z3385,Z7298,Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4606,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1848,Z5954,Z1848,Z1848⟩,⟨(R u112 Z2483 112),Z6932,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3614,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3670,Z7452,(R (R u65 Z34 65) u67 67)⟩,⟨(R u51 Z956 51),Z4682,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1900,Z6062,Z1900,Z1900⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z6977 u21 21) u85 85),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z288,Z3884,(R (R Z7581 u83 83) u89 89),Z288⟩,⟨Z1330,Z5071,Z1330,Z1330⟩,⟨(R u48 Z2044 48),(R (R (R Z6404 u21 21) u83 83) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2978,(R (R Z7109 u21 21) u85 85),Z2978,Z2978⟩⟩,⟨⟨Z517,Z4202,(R Z7696 u89 89),Z517⟩,⟨Z1519,Z5264,Z1519,Z1519⟩,⟨Z2228,Z6724,Z2228,Z2228⟩,⟨(R Z3207 u110 110),(R (R Z7226 u74 74) u83 83),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z678,Z4446,Z678,Z678⟩,⟨(R u96 Z1654 96),Z5706,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2351 48),(R Z6831 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3447,(R (R Z7334 u21 21) u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R (R (R Z7501 u21 21) u85 85) u89 89),(R u1 Z104 1)⟩,⟨(R Z1119 u21 21),Z4751,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1934,Z6152,Z1934,Z1934⟩,⟨Z2768,Z7004,Z2768,Z2768⟩⟩,⟨⟨(R Z322 u5 5),Z4026,(R Z7611 u83 83),(R Z322 u5 5)⟩,⟨Z1378,Z5137,Z1378,Z1378⟩,⟨Z2083,(R (R Z6476 u21 21) u85 85),Z2083,Z2083⟩,⟨Z3009,Z7137,Z3009,Z3009⟩⟩,⟨⟨Z551,Z4250,(R Z7726 u89 89),Z551⟩,⟨(R u96 Z1557 96),Z5368,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),Z6747,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7247 u74 74) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z737,Z4506,Z737,Z737⟩,⟨Z1749,Z5788,Z1749,Z1749⟩,⟨(R u48 Z2409 48),Z6860,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3495,Z7359,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z181,Z3827,Z7523,Z181⟩,⟨Z1201,Z4904,Z1201,Z1201⟩,⟨(R Z1972 u110 110),(R Z6208 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u119 Z2823 119),(R Z7046 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z354,Z4086,(R (R Z7645 u21 21) u85 85),Z354⟩,⟨(R u32 Z1426 32),Z5173,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2144,Z6541,Z2144,Z2144⟩,⟨Z3108,(R Z7180 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R Z613 u74 74),Z4318,Z7760,(R Z613 u74 74)⟩,⟨(R u32 Z1582 32),Z5505,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2300,Z6770,Z2300,Z2300⟩,⟨Z3335,(R Z7275 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z768,Z4558,Z768,Z768⟩,⟨(R Z1812 u115 115),Z5861,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2461 48),(R (R Z6904 u74 74) u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3559,Z7401,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3864,Z7558,(R u65 Z238 65)⟩,⟨(R u96 Z1242 96),Z5046,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2015 119),(R (R Z6304 u21 21) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7074,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z401,Z4146,(R (R Z7668 u21 21) u85 85),Z401⟩,⟨Z1472,Z5221,Z1472,Z1472⟩,⟨(R (R Z2188 u74 74) u110 110),Z6628,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3155,(R Z7206 u74 74),Z3155,Z3155⟩⟩,⟨⟨Z651,Z4382,(R Z7796 u123 123),Z651⟩,⟨(R u32 Z1632 32),Z5636,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2333,(R Z6811 u83 83),Z2333,Z2333⟩,⟨Z3395,Z7310,Z3395,Z3395⟩⟩,⟨⟨Z883,Z4620,Z883,Z883⟩,⟨Z1853,Z5992,Z1853,Z1853⟩,⟨(R u113 Z2515 113),Z6954,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3618,(R (R Z7427 u21 21) u85 85),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3680,Z7460,(R u65 Z67 65)⟩,⟨Z991,Z4698,Z991,Z991⟩,⟨Z1907,Z6090,Z1907,Z1907⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6984 u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z293,Z3978,(R Z7590 u83 83),Z293⟩,⟨(R (R Z1356 u74 74) u89 89),Z5091,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2050 48),(R Z6424 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2985,(R (R Z7115 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z529,Z4214,(R Z7702 u89 89),Z529⟩,⟨(R u32 Z1523 32),Z5272,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2237,Z6732,Z2237,Z2237⟩,⟨Z3223,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3223,Z3223⟩⟩,⟨⟨Z693,Z4462,Z693,Z693⟩,⟨(R u96 Z1658 96),Z5723,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2361 48),(R Z6838 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3454,(R (R Z7342 u21 21) u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z149,Z3735,(R (R Z7505 u21 21) u85 85),Z149⟩,⟨Z1141,Z4773,Z1141,Z1141⟩,⟨Z1950,Z6168,Z1950,Z1950⟩,⟨Z2776,(R Z7014 u123 123),Z2776,Z2776⟩⟩,⟨⟨Z335,Z4042,(R (R Z7630 u83 83) u123 123),Z335⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z5141,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6488 u21 21) u85 85) u123 123),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3052,Z7145,Z3052,Z3052⟩⟩,⟨⟨(R Z562 u67 67),Z4266,Z7734,(R Z562 u67 67)⟩,⟨(R u96 Z1561 96),Z5436,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7254 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z741,Z4518,Z741,Z741⟩,⟨(R Z1759 u114 114),Z5809,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2429 112),(R Z6884 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3510,Z7363,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z186,Z3831,Z7530,Z186⟩,⟨(R u32 Z1212 32),Z4924,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,(R Z6224 u74 74),Z1977,Z1977⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7052 u74 74),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z374,Z4102,(R (R Z7651 u21 21) u85 85),Z374⟩,⟨(R u96 Z1440 96),Z5182,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2156,Z6557,Z2156,Z2156⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7186 u74 74) u123 123),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z618,Z4334,Z7773,Z618⟩,⟨(R u96 Z1602 96),Z5540,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2305,(R Z6780 u83 83),Z2305,Z2305⟩,⟨Z3351,(R (R Z7290 u74 74) u123 123),Z3351,Z3351⟩⟩,⟨⟨Z774,Z4574,Z774,Z774⟩,⟨Z1818,Z5870,Z1818,Z1818⟩,⟨(R u48 Z2468 48),(R Z6909 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3566,(R (R (R Z7411 u21 21) u83 83) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z262,Z3870,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z262⟩,⟨Z1255,Z5057,Z1255,Z1255⟩,⟨(R u119 Z2019 119),Z6348,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2927 113),Z7087,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4158,(R (R Z7679 u21 21) u85 85),(R u65 Z443 65)⟩,⟨Z1485,Z5236,Z1485,Z1485⟩,⟨Z2203,(R Z6648 u123 123),Z2203,Z2203⟩,⟨Z3163,(R Z7212 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z658,Z4398,(R Z7830 u123 123),Z658⟩,⟨(R u32 Z1642 32),Z5661,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2337,(R Z6817 u83 83),Z2337,Z2337⟩,⟨Z3417,Z7317,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4634,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1859,Z6020,Z1859,Z1859⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z6960 u83 83) u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3633,(R Z7434 u89 89),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R Z7441 u89 89),(R u65 Z21 65)⟩,⟨(R Z932 u114 114),Z4654,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1871,(R Z6036 u74 74),Z1871,Z1871⟩,⟨(R u116 Z2672 116),(R Z6966 u83 83),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3877,(R (R (R Z7573 u21 21) u83 83) u85 85),(R (R Z272 u2 2) u5 5)⟩,⟨Z1312,Z5063,Z1312,Z1312⟩,⟨Z2025,Z6368,Z2025,Z2025⟩,⟨Z2959,(R Z7100 u83 83),Z2959,Z2959⟩⟩,⟨⟨Z472,Z4174,(R (R (R Z7687 u21 21) u85 85) u123 123),Z472⟩,⟨Z1508,Z5257,Z1508,Z1508⟩,⟨Z2211,Z6686,Z2211,Z2211⟩,⟨Z3181,(R (R Z7217 u74 74) u83 83),Z3181,Z3181⟩⟩,⟨⟨Z667,Z4418,Z667,Z667⟩,⟨(R u96 Z1647 96),Z5679,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2342 u110 110),(R (R Z6822 u21 21) u85 85),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3433,(R Z7323 u83 83),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,(R Z7492 u83 83),(R u1 Z91 1)⟩,⟨(R u116 Z1031 116),Z4718,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1923,Z6114,Z1923,Z1923⟩,⟨Z2749,Z6993,Z2749,Z2749⟩⟩,⟨⟨Z298,Z3998,(R Z7602 u83 83),Z298⟩,⟨Z1362,Z5110,Z1362,Z1362⟩,⟨(R u112 Z2067 112),(R Z6448 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2996 u114 114),(R Z7120 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z539,Z4228,(R Z7709 u89 89),Z539⟩,⟨(R u32 Z1534 32),Z5303,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2242,(R Z6737 u89 89),Z2242,Z2242⟩,⟨(R u119 Z3252 119),(R (R Z7238 u74 74) u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4482,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1712,Z5743,Z1712,Z1712⟩,⟨(R u48 Z2402 48),(R Z6846 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3463,(R Z7348 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z160,Z3761,(R Z7513 u89 89),Z160⟩,⟨(R Z1146 u85 85),Z4854,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1957,(R (R Z6190 u74 74) u89 89),Z1957,Z1957⟩,⟨(R Z2785 u114 114),Z7030,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z346,Z4062,(R (R (R Z7636 u21 21) u85 85) u89 89),Z346⟩,⟨Z1413,Z5147,Z1413,Z1413⟩,⟨Z2125,(R Z6508 u89 89),Z2125,Z2125⟩,⟨(R Z3078 u52 52),(R Z7170 u123 123),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z587,Z4290,Z7741,Z587⟩,⟨(R u32 Z1575 32),Z5463,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2280 112),(R Z6761 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3323,(R Z7262 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z749,Z4536,Z749,Z749⟩,⟨Z1765,Z5816,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z6891,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3528,Z7380,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3854,Z7539,(R Z191 u67 67)⟩,⟨(R u32 Z1221 32),Z4984,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2002 u55 55),(R (R Z6247 u21 21) u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2864 u55 55),Z7059,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z380,Z4122,(R (R (R Z7658 u21 21) u85 85) u123 123),Z380⟩,⟨(R u96 Z1451 96),Z5189,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2165,Z6576,Z2165,Z2165⟩,⟨Z3135,(R Z7194 u74 74),Z3135,Z3135⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4354,(R Z7780 u123 123),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),Z5592,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2312,Z6796,Z2312,Z2312⟩,⟨Z3378,(R (R Z7295 u21 21) u85 85),Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4594,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1845,Z5934,Z1845,Z1845⟩,⟨(R u112 Z2476 112),(R Z6916 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3595,(R Z7420 u83 83),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3665,Z7445,(R u65 Z30 65)⟩,⟨Z944,Z4670,Z944,Z944⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6048,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z6973 u21 21) u85 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z282,Z3881,(R (R Z7578 u83 83) u89 89),Z282⟩,⟨Z1324,Z5068,Z1324,Z1324⟩,⟨(R u48 Z2038 48),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7106 u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4190,(R Z7692 u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1516 u85 85),Z5261,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2219,(R Z6718 u83 83),Z2219,Z2219⟩,⟨Z3191,(R (R Z7222 u74 74) u83 83),Z3191,Z3191⟩⟩,⟨⟨Z671,Z4434,Z671,Z671⟩,⟨(R u96 Z1651 96),Z5697,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2346 u110 110),(R (R Z6828 u21 21) u85 85),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3439,(R Z7329 u83 83),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,(R Z7498 u83 83),(R u1 Z101 1)⟩,⟨Z1095,Z4730,Z1095,Z1095⟩,⟨Z1930,Z6142,Z1930,Z1930⟩,⟨(R (R Z2757 u50 50) u53 53),Z7000,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z4014,(R Z7607 u83 83),Z309⟩,⟨Z1374,Z5126,Z1374,Z1374⟩,⟨(R u112 Z2074 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,Z7130,Z3005,Z3005⟩⟩,⟨⟨Z545,Z4238,(R (R Z7716 u89 89) u123 123),Z545⟩,⟨(R u96 Z1548 96),Z5309,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),Z6741,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7243 u74 74) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z724,Z4494,Z724,Z724⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5749,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R Z6854 u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3488,Z7353,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z178,Z3816,(R (R Z7520 u89 89) u123 123),Z178⟩,⟨(R u119 Z1184 119),Z4900,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1966,(R Z6201 u74 74),Z1966,Z1966⟩,⟨(R u119 Z2817 119),(R Z7043 u74 74),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R Z351 u67 67),Z4078,(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z351 u67 67)⟩,⟨(R u32 Z1420 32),Z5163,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2134,(R (R Z6525 u89 89) u123 123),Z2134,Z2134⟩,⟨(R u116 Z3098 116),(R (R Z7177 u74 74) u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z600,Z4306,Z7751,Z600⟩,⟨(R u32 Z1579 32),Z5493,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2287 112),(R (R Z6767 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3328,(R Z7269 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z764,Z4550,Z764,Z764⟩,⟨(R u51 Z1782 51),Z5851,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2456 48),Z6896,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3536,(R Z7398 u83 83),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3861,Z7549,(R u65 Z227 65)⟩,⟨(R u96 Z1236 96),Z5007,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,Z6284,Z2010,Z2010⟩,⟨(R u119 Z2869 119),(R Z7069 u83 83),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z389,Z4134,(R (R Z7664 u21 21) u85 85),Z389⟩,⟨(R u96 Z1458 96),Z5203,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2184 u74 74) u110 110),Z6612,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3152,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3152,Z3152⟩⟩,⟨⟨Z647,Z4370,Z7790,Z647⟩,⟨(R u32 Z1628 32),Z5606,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2319,(R (R Z6807 u83 83) u89 89),Z2319,Z2319⟩,⟨Z3392,(R Z7305 u123 123),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4610,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1850 116),Z5955,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2484 112),(R (R Z6934 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3615,(R (R Z7424 u21 21) u85 85),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3672,Z7453,(R u65 Z62 65)⟩,⟨(R Z957 u17 17),Z4686,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1901,Z6064,Z1901,Z1901⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R (R Z6980 u21 21) u85 85) u123 123),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z289,Z3885,(R (R (R Z7586 u83 83) u89 89) u123 123),Z289⟩,⟨Z1333,Z5072,Z1333,Z1333⟩,⟨(R u48 Z2045 48),(R (R Z6408 u83 83) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2979,(R (R Z7110 u21 21) u85 85),Z2979,Z2979⟩⟩,⟨⟨Z518,Z4206,(R Z7697 u89 89),Z518⟩,⟨(R u32 Z1520 32),Z5265,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2230,Z6726,Z2230,Z2230⟩,⟨(R Z3208 u110 110),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z679,Z4450,Z679,Z679⟩,⟨(R u96 Z1655 96),Z5707,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2352 48),(R Z6834 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3449,(R (R Z7335 u21 21) u85 85),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R (R Z7502 u21 21) u85 85),Z141⟩,⟨Z1121,Z4757,Z1121,Z1121⟩,⟨Z1943,Z6158,Z1943,Z1943⟩,⟨Z2769,(R Z7007 u123 123),Z2769,Z2769⟩⟩,⟨⟨(R Z326 u5 5),Z4030,(R Z7615 u83 83),(R Z326 u5 5)⟩,⟨Z1380,Z5138,Z1380,Z1380⟩,⟨Z2084,(R (R Z6484 u21 21) u85 85),Z2084,Z2084⟩,⟨(R u51 Z3017 51),Z7138,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z557,Z4254,(R (R Z7730 u89 89) u123 123),Z557⟩,⟨(R u96 Z1558 96),Z5414,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2259 48),(R Z6748 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7248 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z738,Z4510,Z738,Z738⟩,⟨Z1751,Z5797,Z1751,Z1751⟩,⟨(R u48 Z2410 48),(R Z6861 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3496,(R Z7360 u123 123),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z182,Z3828,Z7524,Z182⟩,⟨(R u32 Z1203 32),Z4910,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1974 u110 110),(R Z6216 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u119 Z2833 119),(R Z7048 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z356,Z4090,(R (R Z7647 u21 21) u85 85),Z356⟩,⟨(R u32 Z1430 32),Z5176,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2145,Z6542,Z2145,Z2145⟩,⟨Z3109,(R Z7181 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R Z614 u74 74),Z4322,(R Z7768 u123 123),(R Z614 u74 74)⟩,⟨(R u96 Z1599 96),Z5507,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2302,Z6772,Z2302,Z2302⟩,⟨Z3337,(R (R Z7276 u74 74) u123 123),Z3337,Z3337⟩⟩,⟨⟨Z771,Z4562,Z771,Z771⟩,⟨(R (R Z1814 u67 67) u115 115),Z5862,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2462 48),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3560,Z7403,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3866,(R Z7564 u123 123),(R Z244 u85 85)⟩,⟨(R u96 Z1244 96),Z5053,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,Z6320,Z2016,Z2016⟩,⟨(R u116 Z2878 116),(R Z7080 u123 123),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z403,Z4148,(R (R Z7670 u21 21) u85 85),Z403⟩,⟨Z1476,Z5224,Z1476,Z1476⟩,⟨Z2189,Z6636,Z2189,Z2189⟩,⟨Z3156,(R Z7207 u74 74),Z3156,Z3156⟩⟩,⟨⟨Z652,Z4386,(R Z7801 u123 123),Z652⟩,⟨(R u32 Z1633 32),Z5649,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2334,(R Z6813 u83 83),Z2334,Z2334⟩,⟨Z3397,Z7311,Z3397,Z3397⟩⟩,⟨⟨Z894,Z4622,Z894,Z894⟩,⟨(R u116 Z1854 116),Z6004,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2517 113),Z6956,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3619,(R (R Z7429 u21 21) u85 85),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3682,(R Z7466 u123 123),(R u65 Z68 65)⟩,⟨Z992,Z4702,Z992,Z992⟩,⟨Z1918,Z6100,Z1918,Z1918⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6985 u89 89),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z294,Z3982,(R Z7592 u83 83),Z294⟩,⟨(R (R Z1357 u74 74) u89 89),Z5097,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2058 112),(R Z6430 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,(R (R (R Z7116 u21 21) u85 85) u123 123),Z2988,Z2988⟩⟩,⟨⟨Z530,Z4216,(R (R Z7703 u89 89) u123 123),Z530⟩,⟨(R u32 Z1530 32),Z5280,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2238 u123 123),Z6733,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3234,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z694,Z4466,Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5724,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2362 48),Z6839,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3455,(R Z7343 u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z150,Z3756,(R (R Z7509 u21 21) u85 85),Z150⟩,⟨(R Z1142 u85 85),Z4779,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1951,(R Z6172 u74 74),Z1951,Z1951⟩,⟨Z2780,Z7017,Z2780,Z2780⟩⟩,⟨⟨Z336,Z4046,(R (R Z7632 u83 83) u123 123),Z336⟩,⟨(R (R Z1409 u89 89) u123 123),Z5143,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6490 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3055,(R Z7150 u123 123),Z3055,Z3055⟩⟩,⟨⟨(R Z564 u67 67),Z4270,Z7736,(R Z564 u67 67)⟩,⟨Z1570,Z5441,Z1570,Z1570⟩,⟨(R u112 Z2273 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3317,(R (R Z7255 u74 74) u123 123),Z3317,Z3317⟩⟩,⟨⟨Z745,Z4522,Z745,Z745⟩,⟨Z1760,Z5812,Z1760,Z1760⟩,⟨(R u112 Z2430 112),Z6887,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3512,(R Z7368 u123 123),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z187,Z3832,Z7532,Z187⟩,⟨(R u32 Z1215 32),Z4926,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,(R (R Z6226 u74 74) u123 123),Z1990,Z1990⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7055 u83 83),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z375,Z4106,(R (R Z7652 u21 21) u85 85),Z375⟩,⟨(R u96 Z1444 96),Z5183,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2158,Z6560,Z2158,Z2158⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7188 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z621,Z4338,(R Z7774 u123 123),Z621⟩,⟨(R u96 Z1603 96),Z5541,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2306,(R (R Z6781 u21 21) u85 85),Z2306,Z2306⟩,⟨Z3352,(R Z7291 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z775,Z4578,Z775,Z775⟩,⟨Z1819,Z5871,Z1819,Z1819⟩,⟨(R u48 Z2471 48),(R Z6910 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3572,(R (R Z7412 u83 83) u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z263,Z3873,(R (R (R Z7568 u21 21) u83 83) u85 85),Z263⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5058,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2020 119),(R Z6352 u83 83),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2936 113),(R Z7093 u123 123),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4162,(R (R (R Z7680 u21 21) u85 85) u123 123),(R u65 Z447 65)⟩,⟨(R Z1488 u21 21),Z5241,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2204,Z6652,Z2204,Z2204⟩,⟨Z3175,(R (R Z7213 u74 74) u123 123),Z3175,Z3175⟩⟩,⟨⟨Z659,Z4402,(R Z7832 u123 123),Z659⟩,⟨(R u96 Z1643 96),Z5662,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2338,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2338,Z2338⟩,⟨Z3418,(R Z7318 u123 123),Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4638,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1860 116),(R Z6024 u123 123),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6961 u83 83),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3635,(R Z7435 u89 89),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R (R Z7442 u89 89) u123 123),(R u65 Z22 65)⟩,⟨(R Z933 u114 114),Z4658,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1873,Z6039,Z1873,Z1873⟩,⟨(R u116 Z2673 116),(R (R Z6969 u83 83) u123 123),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z276,Z3878,(R (R (R Z7575 u21 21) u83 83) u85 85),Z276⟩,⟨Z1315,Z5064,Z1315,Z1315⟩,⟨Z2030,Z6384,Z2030,Z2030⟩,⟨Z2962,(R Z7102 u83 83),Z2962,Z2962⟩⟩,⟨⟨Z475,Z4178,(R Z7688 u89 89),Z475⟩,⟨(R (R Z1513 u85 85) u89 89),Z5258,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2212,(R Z6712 u123 123),Z2212,Z2212⟩,⟨Z3182,(R (R Z7218 u74 74) u83 83),Z3182,Z3182⟩⟩,⟨⟨Z668,Z4422,Z668,Z668⟩,⟨(R u96 Z1648 96),Z5680,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2343 u110 110),(R (R Z6824 u21 21) u85 85),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3434,(R Z7324 u83 83),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,(R Z7493 u83 83),(R u1 Z92 1)⟩,⟨(R u116 Z1034 116),Z4720,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1924,(R Z6118 u83 83),Z1924,Z1924⟩,⟨Z2750,Z6994,Z2750,Z2750⟩⟩,⟨⟨Z299,Z4002,(R (R Z7603 u83 83) u123 123),Z299⟩,⟨Z1368,Z5114,Z1368,Z1368⟩,⟨(R u112 Z2070 112),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2997 u114 114),(R Z7121 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z541,Z4230,(R (R Z7710 u89 89) u123 123),Z541⟩,⟨(R u32 Z1535 32),Z5304,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),Z6738,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3253,(R (R Z7239 u74 74) u89 89),Z3253,Z3253⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4484,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1723,Z5744,Z1723,Z1723⟩,⟨(R u48 Z2403 48),Z6847,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3464,(R Z7350 u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z161,Z3762,(R Z7514 u89 89),Z161⟩,⟨Z1147,Z4858,Z1147,Z1147⟩,⟨Z1960,(R Z6193 u74 74),Z1960,Z1960⟩,⟨(R Z2786 u114 114),(R Z7034 u123 123),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z347 u67 67),Z4066,(R (R (R Z7638 u21 21) u85 85) u89 89),(R Z347 u67 67)⟩,⟨(R u32 Z1414 32),Z5152,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2130,(R Z6514 u89 89),Z2130,Z2130⟩,⟨(R u116 Z3092 116),(R Z7174 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z588,Z4294,(R Z7746 u123 123),Z588⟩,⟨(R u32 Z1576 32),Z5476,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2281 112),(R (R Z6762 u74 74) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3325,(R (R Z7263 u74 74) u123 123),Z3325,Z3325⟩⟩,⟨⟨Z761,Z4538,Z761,Z761⟩,⟨Z1770,Z5834,Z1770,Z1770⟩,⟨(R u112 Z2435 112),Z6892,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3531,(R Z7381 u123 123),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3858,Z7543,(R Z192 u67 67)⟩,⟨(R u96 Z1229 96),Z4985,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2006 119),(R (R Z6248 u21 21) u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7060,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z382,Z4124,(R (R Z7659 u21 21) u85 85),Z382⟩,⟨(R u96 Z1452 96),Z5191,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2170,Z6584,Z2170,Z2170⟩,⟨Z3141,(R Z7197 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4358,Z7781,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),Z5597,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2313,Z6803,Z2313,Z2313⟩,⟨Z3380,(R Z7296 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4598,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1846,Z5943,Z1846,Z1846⟩,⟨(R u112 Z2481 112),Z6923,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3596,(R (R Z7421 u83 83) u123 123),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3666,Z7446,(R u65 Z31 65)⟩,⟨(R u51 Z945 51),Z4674,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6052 u83 83),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z6974 u21 21) u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z285,Z3882,(R (R Z7579 u83 83) u89 89),Z285⟩,⟨Z1327,Z5069,Z1327,Z1327⟩,⟨(R u48 Z2039 48),(R (R (R Z6402 u21 21) u83 83) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4194,(R Z7694 u89 89),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5262,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2224,(R (R Z6719 u21 21) u85 85),Z2224,Z2224⟩,⟨Z3193,(R (R Z7224 u74 74) u83 83),Z3193,Z3193⟩⟩,⟨⟨Z676,Z4438,Z676,Z676⟩,⟨(R u96 Z1652 96),Z5700,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2349 48),(R Z6829 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3445,(R (R Z7330 u83 83) u123 123),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R (R Z7499 u83 83) u123 123),(R u1 Z102 1)⟩,⟨Z1113,Z4732,Z1113,Z1113⟩,⟨Z1931,Z6143,Z1931,Z1931⟩,⟨(R (R Z2759 u50 50) u53 53),Z7001,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z4018,(R Z7609 u83 83),Z310⟩,⟨Z1375,Z5127,Z1375,Z1375⟩,⟨(R u112 Z2076 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,Z7132,Z3006,Z3006⟩⟩,⟨⟨Z548,Z4242,(R Z7717 u89 89),Z548⟩,⟨(R u96 Z1549 96),Z5312,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),Z6745,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7245 u74 74) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z735,Z4498,Z735,Z735⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5752,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6855,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3491,Z7354,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z179,Z3823,(R Z7521 u89 89),Z179⟩,⟨(R u119 Z1194 119),Z4902,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1969,(R Z6202 u74 74),Z1969,Z1969⟩,⟨(R u119 Z2821 119),(R Z7044 u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z352 u67 67),Z4080,(R (R Z7643 u21 21) u85 85),(R Z352 u67 67)⟩,⟨(R u32 Z1424 32),Z5164,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2135,(R (R Z6528 u89 89) u123 123),Z2135,Z2135⟩,⟨(R Z3101 u123 123),(R Z7178 u74 74),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z601,Z4310,(R Z7752 u123 123),Z601⟩,⟨(R u32 Z1580 32),Z5498,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2292,(R Z6768 u89 89),Z2292,Z2292⟩,⟨Z3331,(R (R Z7270 u74 74) u123 123),Z3331,Z3331⟩⟩,⟨⟨Z765,Z4554,Z765,Z765⟩,⟨Z1783,Z5852,Z1783,Z1783⟩,⟨(R u48 Z2457 48),(R Z6899 u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3540,(R (R Z7399 u21 21) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3862,(R Z7550 u123 123),(R u65 Z231 65)⟩,⟨(R u96 Z1238 96),Z5011,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2013 119),(R Z6288 u123 123),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2870 119),(R (R Z7070 u21 21) u85 85),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z391,Z4138,(R (R (R Z7665 u21 21) u85 85) u123 123),Z391⟩,⟨Z1463,Z5211,Z1463,Z1463⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6624 u123 123),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3153,(R (R Z7204 u74 74) u89 89),Z3153,Z3153⟩⟩,⟨⟨Z648,Z4374,(R Z7794 u123 123),Z648⟩,⟨(R u32 Z1629 32),Z5624,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2320,(R Z6808 u83 83),Z2320,Z2320⟩,⟨Z3393,(R Z7307 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4614,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1851,Z5956,Z1851,Z1851⟩,⟨(R u112 Z2485 112),(R (R Z6947 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3616,(R (R Z7425 u21 21) u85 85),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3675,Z7454,(R u65 Z64 65)⟩,⟨Z989,Z4690,Z989,Z989⟩,⟨Z1905,Z6076,Z1905,Z1905⟩,⟨(R u113 Z2712 113),(R (R Z6981 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z290,Z3886,(R Z7588 u83 83),Z290⟩,⟨(R (R Z1354 u74 74) u89 89),Z5077,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2047 48),(R Z6412 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2982,(R (R Z7111 u21 21) u85 85),Z2982,Z2982⟩⟩,⟨⟨Z519,Z4210,(R Z7698 u89 89),Z519⟩,⟨(R u32 Z1521 32),Z5266,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2233,(R Z6729 u123 123),Z2233,Z2233⟩,⟨(R Z3210 u110 110),(R (R (R Z7228 u21 21) u74 74) u85 85),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z680,Z4454,Z680,Z680⟩,⟨(R u96 Z1656 96),Z5712,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2359 48),(R Z6836 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3451,(R (R Z7336 u21 21) u85 85),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z146,Z3722,(R (R Z7503 u21 21) u85 85),Z146⟩,⟨Z1137,Z4763,Z1137,Z1137⟩,⟨Z1946,(R Z6162 u123 123),Z1946,Z1946⟩,⟨Z2774,Z7008,Z2774,Z2774⟩⟩,⟨⟨Z330,Z4034,(R (R Z7616 u83 83) u123 123),Z330⟩,⟨Z1385,Z5139,Z1385,Z1385⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z6485 u21 21) u85 85) u123 123),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3018,Z7140,Z3018,Z3018⟩⟩,⟨⟨(R Z559 u67 67),Z4258,(R (R Z7732 u89 89) u123 123),(R Z559 u67 67)⟩,⟨(R u96 Z1559 96),Z5417,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2260 48),(R Z6750 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7249 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z739,Z4512,Z739,Z739⟩,⟨Z1753,Z5800,Z1753,Z1753⟩,⟨(R u48 Z2411 48),Z6877,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3503,Z7361,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z184,Z3829,Z7528,Z184⟩,⟨(R u32 Z1209 32),Z4916,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1975 u110 110),(R Z6221 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7050 u74 74),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z359,Z4094,(R (R Z7649 u21 21) u85 85),Z359⟩,⟨(R u32 Z1431 32),Z5177,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2146,Z6544,Z2146,Z2146⟩,⟨Z3115,(R Z7183 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z616,Z4326,Z7769,Z616⟩,⟨(R u96 Z1600 96),Z5508,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2303,Z6776,Z2303,Z2303⟩,⟨Z3339,(R Z7284 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z772,Z4566,Z772,Z772⟩,⟨(R (R Z1815 u67 67) u115 115),Z5865,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3561,Z7404,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z247,Z3868,Z7565,Z247⟩,⟨(R u96 Z1245 96),Z5055,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2017 119),Z6324,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u116 Z2879 116),(R Z7082 u83 83),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z404,Z4150,(R (R (R Z7671 u21 21) u85 85) u123 123),Z404⟩,⟨Z1478,Z5230,Z1478,Z1478⟩,⟨Z2198,Z6641,Z2198,Z2198⟩,⟨Z3157,(R Z7208 u74 74),Z3157,Z3157⟩⟩,⟨⟨Z654,Z4390,(R Z7810 u123 123),Z654⟩,⟨(R u32 Z1636 32),Z5652,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2335,(R Z6815 u83 83),Z2335,Z2335⟩,⟨Z3399,Z7312,Z3399,Z3399⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4626,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u116 Z1856 116),Z6012,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2519 113),(R Z6957 u123 123),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,(R (R (R Z7432 u21 21) u85 85) u123 123),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3684,(R (R (R Z7489 u21 21) u83 83) u85 85),(R u65 Z71 65)⟩,⟨(R Z1011 u52 52),Z4706,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1919,(R Z6102 u74 74),Z1919,Z1919⟩,⟨(R u113 Z2724 113),(R Z6989 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z295,Z3986,(R Z7594 u83 83),Z295⟩,⟨(R (R Z1358 u74 74) u89 89),Z5100,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2061 112),(R Z6432 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2991,(R (R Z7117 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z531,Z4218,(R Z7704 u89 89),Z531⟩,⟨(R u32 Z1531 32),Z5284,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2239 u123 123),Z6734,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3235 u55 55),(R (R (R Z7235 u21 21) u74 74) u85 85),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z695,Z4470,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5727,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2363 48),Z6840,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3456,(R Z7344 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z151,Z3758,(R (R (R Z7510 u21 21) u85 85) u123 123),Z151⟩,⟨(R Z1143 u85 85),Z4812,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1953,(R (R Z6182 u74 74) u83 83),Z1953,Z1953⟩,⟨(R Z2781 u114 114),Z7019,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z340,Z4050,(R (R (R Z7633 u21 21) u85 85) u89 89),Z340⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z5144,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨Z2110,(R (R Z6491 u21 21) u85 85),Z2110,Z2110⟩,⟨Z3056,Z7153,Z3056,Z3056⟩⟩,⟨⟨Z565,Z4274,Z7738,Z565⟩,⟨Z1572,Z5445,Z1572,Z1572⟩,⟨(R u112 Z2274 112),(R Z6754 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3318,(R Z7257 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z746,Z4526,Z746,Z746⟩,⟨(R Z1761 u114 114),Z5813,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2431 112),(R Z6888 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3514,Z7370,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3842,Z7536,(R Z188 u67 67)⟩,⟨(R u32 Z1216 32),Z4932,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1992,(R Z6230 u74 74),Z1992,Z1992⟩,⟨Z2840,(R (R Z7056 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z377,Z4110,(R (R Z7653 u21 21) u85 85),Z377⟩,⟨(R u96 Z1445 96),Z5184,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2159,(R Z6561 u123 123),Z2159,Z2159⟩,⟨Z3132,(R (R Z7189 u74 74) u83 83),Z3132,Z3132⟩⟩,⟨⟨Z622,Z4342,Z7775,Z622⟩,⟨(R u96 Z1604 96),Z5580,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2308,(R Z6791 u123 123),Z2308,Z2308⟩,⟨Z3357,(R (R Z7292 u74 74) u123 123),Z3357,Z3357⟩⟩,⟨⟨Z777,Z4582,Z777,Z777⟩,⟨Z1822,Z5872,Z1822,Z1822⟩,⟨(R u112 Z2473 112),(R Z6912 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3579,(R Z7415 u83 83),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z267,Z3874,(R (R (R Z7569 u21 21) u83 83) u85 85),Z267⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5059,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2021,(R (R Z6353 u21 21) u85 85),Z2021,Z2021⟩,⟨(R (R Z2942 u89 89) u123 123),(R (R (R Z7095 u21 21) u83 83) u85 85),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),Z4166,(R (R Z7681 u21 21) u85 85),(R u65 Z450 65)⟩,⟨Z1489,Z5242,Z1489,Z1489⟩,⟨Z2205,Z6680,Z2205,Z2205⟩,⟨Z3176,(R Z7214 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z660,Z4406,(R Z7846 u123 123),Z660⟩,⟨(R u96 Z1644 96),Z5671,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2339,(R (R Z6819 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3420,(R (R (R Z7320 u21 21) u83 83) u85 85),Z3420,Z3420⟩⟩,⟨⟨Z920,Z4642,Z920,Z920⟩,⟨(R u116 Z1863 116),Z6026,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6962 u83 83),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3637,(R Z7436 u89 89),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41910 ok41910)
