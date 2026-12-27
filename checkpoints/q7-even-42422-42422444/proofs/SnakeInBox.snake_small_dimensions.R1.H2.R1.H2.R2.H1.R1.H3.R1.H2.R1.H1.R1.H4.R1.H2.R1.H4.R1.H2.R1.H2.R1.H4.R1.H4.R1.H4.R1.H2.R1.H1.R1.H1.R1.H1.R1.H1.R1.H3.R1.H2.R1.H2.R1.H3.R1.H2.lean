import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s18710 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 1157552656710696968) (lf 2113546) (lf 2113546)) (node (lf 12416639157) (lf 7305793435686459179020) (lf 12416639157) (lf 12416639157)) (lf 1712289) (lf 3178857)) (node (node (lf 97316511015049) (lf 891801246972297238) (lf 97316511015049) (lf 97316511015049)) (node (lf 178126521434181) (lf 1107963581578461198) (lf 178126521434181) (lf 178126521434181)) (lf 2023667) (lf 9372026932528314974224)) (node (node (lf 270365) (lf 141303753916526) (lf 270365) (lf 270365)) (node (lf 990906280989720716) (lf 9224416954439885979670) (lf 990906280989720716) (lf 990906280989720716)) (lf 69827243663423) (lf 7379508369780556333096)) (node (node (lf 7449485359) (lf 7305793433487435923464) (lf 7449485359) (lf 7449485359)) (node (lf 999917878962077846) (lf 891820485741428804) (lf 999917878962077846) (lf 999917878962077846)) (lf 3227941) (lf 9372062977818008420398))) (node (node (node (lf 13490266249) (lf 891789700690919436) (lf 13490266249) (lf 13490266249)) (node (lf 8389107771) (lf 78067741655054) (lf 8389107771) (lf 8389107771)) (lf 1621357445551554600) (lf 3342709)) (node (node (lf 47832447000599) (lf 17247879204) (lf 47832447000599) (lf 47832447000599)) (node (lf 118211393167559) (lf 134148203511828) (lf 118211393167559) (lf 118211393167559)) (lf 2023543) (lf 8043555118842196099096)) (node (node (lf 161631833489447) (lf 9002641686692668473352) (lf 161631833489447) (lf 161631833489447)) (node (lf 7583965261) (lf 1107976775717404708) (lf 7583965261) (lf 7583965261)) (lf 3187075) (lf 7896107278036934131756)) (node (node (lf 7583703085) (lf 1098953083654619144) (lf 7583703085) (lf 7583703085)) (node (lf 16711885001) (lf 1126027458379628648) (lf 16711885001) (lf 16711885001)) (lf 3506487) (lf 9298239979323086733370))) (node (node (node (lf 10537279629) (lf 1157532865903755278) (lf 10537279629) (lf 10537279629)) (node (lf 17114325179) (lf 9076473702282449567758) (lf 17114325179) (lf 17114325179)) (lf 2056427) (lf 3342715)) (node (node (lf 84628054252200188107194376) (lf 141298385141798) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 128106595147973) (lf 1107994367903711252) (lf 128106595147973) (lf 128106595147973)) (lf 66528440393833) (lf 7379409283991684235292)) (node (node (lf 101716168335497) (lf 747672307484491784) (lf 101716168335497) (lf 101716168335497)) (node (lf 7852499029) (lf 1108013059601661988) (lf 7852499029) (lf 7852499029)) (lf 3211529) (lf 9371900847131911159852)) (node (node (lf 16308986039) (lf 76968230027276) (lf 16308986039) (lf 16308986039)) (lf 14832853197) (lf 3260743) (lf 9372062995410194464846))) (node (node (node (lf 113811198713999) (lf 91270269943828) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564849) (lf 9076545759876487626766) (lf 1564849) (lf 1564849)) (lf 69826438094895) (lf 6198817656675055681552)) (node (node (lf 10478164998020239958036) (lf 141300532625478) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 15772377295) (lf 9076545764274534137878) (lf 15772377295) (lf 15772377295)) (lf 69827243499579) (lf 7379454321087469649950)) (node (node (lf 1342130966160048138) (lf 747672307484622856) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 5973401671) (lf 9076680881059448520742) (lf 5973401671) (lf 5973401671)) (lf 3375385) (lf 9150404811357684154414)) (node (node (lf 11437260579666835849238) (lf 747674506507878412) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 17114587295) (lf 3391829) (lf 17247862817)))) (node (node (node (node (lf 13154484360) (lf 1125988426656464904) (lf 13154484360) (lf 13154484360)) (node (lf 12416622761) (lf 9002893890470824935436) (lf 12416622761) (lf 12416622761)) (lf 1990885) (lf 3244397)) (node (node (lf 7674638256168252833928) (lf 88520753266710) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 13758963909) (lf 747680004065902612) (lf 13758963909) (lf 13758963909)) (lf 68727597867061) (lf 7379400274593406222360)) (node (node (lf 1319069) (lf 1157562559563251828) (lf 1319069) (lf 1319069)) (node (lf 61028197523471) (lf 1125982378402873366) (lf 61028197523471) (lf 61028197523471)) (lf 1153061709118423230) (lf 9371864816135868874792)) (node (node (lf 7449468943) (lf 9002893888271801679880) (lf 7449468943) (lf 7449468943)) (node (lf 1108007568553853078) (lf 107759522381892) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162407) (lf 9298239976024551850036))) (node (node (node (lf 900812294652559497) (lf 88520082178060) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8389107741) (lf 1044913185855012878) (lf 8389107741) (lf 8389107741)) (lf 1117024664621449416) (lf 3309943)) (node (node (lf 1252047979033116695) (lf 137447141048353) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 14362984647) (lf 891803990382395412) (lf 14362984647) (lf 14362984647)) (lf 69826975031351) (lf 7379508360984463310872)) (node (node (lf 11678318759) (lf 5534662808028219293704) (lf 11678318759) (lf 11678318759)) (node (lf 14027448521) (lf 107759387836452) (lf 14027448521) (lf 14027448521)) (lf 3252619) (lf 7896125292435443646508)) (node (node (lf 11879702701) (lf 5534662810227242549260) (lf 11879702701) (lf 11879702701)) (node (lf 8255168603) (lf 1126034055449444462) (lf 8255168603) (lf 8255168603)) (lf 3473729) (lf 9372026963314640552008))) (node (node (node (lf 13758603405) (lf 141296774512654) (lf 13758603405) (lf 13758603405)) (node (lf 12819226783) (lf 891790796242845710) (lf 12819226783) (lf 12819226783)) (lf 68727060930637) (lf 3359103)) (node (node (lf 7969822190145161576584) (lf 1157552660737228868) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 128106595147913) (lf 135247849947156) (lf 128106595147913) (lf 128106595147913)) (lf 113643749955258445145505848) (lf 7379481341585722294300)) (node (node (lf 1044936280432255142) (lf 74774038609928) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7852433429) (lf 137447141638180) (lf 7852433429) (lf 7852433429)) (lf 3293455) (lf 9371909854331165917228)) (node (node (lf 16241868980) (lf 1044912086343385100) (lf 16241868980) (lf 16241868980)) (lf 6376087639) (lf 3424585) (lf 9372081013107238862932))) (node (node (node (lf 113261375783055) (lf 108862456250388) (lf 113261375783055) (lf 113261375783055)) (node (lf 1548449) (lf 882783599538503694) (lf 1548449) (lf 1548449)) (lf 13503584176538449985582) (lf 9297933711458680799248)) (node (node (lf 990895282853224588) (lf 1157562556476244038) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 15705260236) (lf 882787997585014806) (lf 15705260236) (lf 15705260236)) (lf 140204713140467) (lf 7822203200455068467230)) (node (node (lf 3020201997) (lf 74774038741000) (lf 3020201997) (lf 3020201997)) (node (lf 6376054807) (lf 9002902911963730853926) (lf 6376054807) (lf 6376054807)) (lf 3490073) (lf 9150512897748741242926)) (node (node (lf 101717107859607) (lf 76973196214284) (lf 101717107859607) (lf 101717107859607)) (lf 1827033) (lf 3375457) (lf 725157614459142152)))) (node (node (node (node (lf 40134926082057) (lf 725162012774154252) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622825) (lf 891789699415851020) (lf 16711622825) (lf 16711622825)) (lf 15638241477) (lf 3309935)) (node (node (lf 46732801187861) (lf 141298384551972) (lf 46732801187861) (lf 46732801187861)) (node (lf 14295867589) (lf 1098960780235292692) (lf 14295867589) (lf 14295867589)) (lf 1675407239156768820) (lf 6420178589958019465240)) (node (node (lf 1315079681447624741) (lf 5534653800828964536328) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14966972615) (lf 9076897045045469675542) (lf 14966972615) (lf 14966972615)) (lf 1056893) (lf 7600842279266732589100)) (node (node (lf 104465417232550) (lf 891787500258377736) (lf 104465417232550) (lf 104465417232550)) (node (lf 8120901717) (lf 9076843028238220197958) (lf 8120901717) (lf 8120901717)) (lf 3326247) (lf 9371864823832450269238))) (node (node (node (lf 15944059559947) (lf 1157560353560641548) (lf 15944059559947) (lf 15944059559947)) (node (lf 12685058205) (lf 1125977980355641358) (lf 12685058205) (lf 12685058205)) (lf 1117024664621220008) (lf 3424633)) (node (node (lf 100066162573463) (lf 882796797234806822) (lf 100066162573463) (lf 100066162573463)) (node (lf 40136939708425) (lf 1098969576328445972) (lf 40136939708425) (lf 40136939708425)) (lf 1684415537855774774) (lf 7896107267041817853976)) (node (node (lf 26940786663461) (lf 8559928836122088685576) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432081) (lf 1126007667169984548) (lf 14027432081) (lf 14027432081)) (lf 3326211) (lf 9298077842039919706156)) (node (node (lf 11879686313) (lf 7305550241306580729868) (lf 11879686313) (lf 11879686313)) (lf 2056411) (lf 3178821) (lf 9372026965513663807564))) (node (node (node (lf 1171471) (lf 1157559254183215118) (lf 1171471) (lf 1171471)) (node (lf 516153) (lf 1107963581577854990) (lf 516153) (lf 516153)) (lf 13429788193594314408012) (lf 6420151563962208682000)) (node (node (lf 14698373279) (lf 1157559257807093828) (lf 14698373279) (lf 14698373279)) (node (lf 7969930299079227113608) (lf 1044917583901655062) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136905641238745) (lf 7527172387765978988572)) (node (node (lf 1044936280432255112) (lf 6124994647185017716744) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 134705007206597) (lf 1108019656671526948) (lf 134705007206597) (lf 134705007206597)) (lf 3457297) (lf 9150666019036560490540)) (node (node (lf 64325255864341) (lf 675616912335618060) (lf 64325255864341) (lf 64325255864341)) (lf 6375989279) (lf 3457357) (lf 9372081014206750490710))) (node (node (node (lf 26939175854089) (lf 17247879188) (lf 26939175854089) (lf 26939175854089)) (node (lf 2105529) (lf 9224254820455253835790) (lf 2105529) (lf 2105529)) (lf 62129856946225) (lf 7379517363785671557136)) (node (node (lf 10551960982613844549646) (lf 1157560359734657128) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12249052440094493409292) (lf 9224254824853300346902) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 140204578660539) (lf 7896107270340352737310)) (node (node (lf 90673421238059478307602444) (lf 1125974681820889096) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 65427317907479) (lf 1044926380397887526) (lf 65427317907479) (lf 65427317907479)) (lf 3473693) (lf 9371900848231422787630)) (node (node (lf 16577388711) (lf 7231871351402665394188) (lf 16577388711) (lf 16577388711)) (lf 1810649) (lf 3514795) (lf 88519813136392)))) (node (node (node (node (lf 11342585993) (lf 747686058225090572) (lf 11342585993) (lf 11342585993)) (node (lf 8254906427) (lf 9076842996352382992396) (lf 8254906427) (lf 8254906427)) (lf 66528037642281) (lf 3457393)) (node (node (lf 1243039680132513813) (lf 17247862820) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1468220762757857351) (lf 108856349065236) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 9298276040563618513076) (lf 9371657641756916432920)) (node (node (lf 1368103) (lf 7305541231908302716936) (lf 1368103) (lf 1368103)) (node (lf 999913480378695822) (lf 1044926379994693668) (lf 999913480378695822) (lf 999913480378695822)) (lf 2105597) (lf 9371729710346070769708)) (node (node (lf 104465350049934) (lf 1044909887723470856) (lf 104465350049934) (lf 104465350049934)) (node (lf 14564384969) (lf 1107994367904038982) (lf 14564384969) (lf 14564384969)) (lf 3309867) (lf 9372062982216054931510))) (node (node (node (lf 42333143965709) (lf 88520215789582) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243487) (lf 7305586271203111387150) (lf 4228243487) (lf 4228243487)) (lf 893035) (lf 3539321)) (node (node (lf 13745439023113) (lf 91266713174049) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259970569) (lf 1044943972181000212) (lf 57729259970569) (lf 57729259970569)) (lf 1144050661371822262) (lf 9371909843336049639448)) (node (node (lf 26940786647049) (lf 9076437670186895654920) (lf 26940786647049) (lf 26940786647049)) (node (lf 22683533396) (lf 1098987168514752548) (lf 22683533396) (lf 22683533396)) (lf 3482023) (lf 9371873825534146887724)) (node (node (lf 16174686353) (lf 9002650696090946486284) (lf 16174686353) (lf 16174686353)) (lf 6241820701) (lf 3342661) (lf 9371909873022863589454))) (node (node (node (lf 25840603750411) (lf 1157562552718147598) (lf 25840603750411) (lf 25840603750411)) (node (lf 499761) (lf 8560036925811680657422) (lf 499761) (lf 499761)) (lf 69826572574827) (lf 9297843639466133225488)) (node (node (lf 14631256220) (lf 1157562556342026308) (lf 14631256220) (lf 14631256220)) (node (lf 8560262142083443753096) (lf 1125982378402283542) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2056315) (lf 9372026939125384740892)) (node (node (lf 7181017099) (lf 675614718144200712) (lf 7181017099) (lf 7181017099)) (node (lf 134154915848388) (lf 8560172046994641551398) (lf 134154915848388) (lf 134154915848388)) (lf 3293461) (lf 9372062976718496792620)) (node (node (lf 16443220149) (lf 8559964867118130970636) (lf 16443220149) (lf 16443220149)) (lf 17114587355) (lf 3227987) (lf 9372081028500401651824))) (node (node (node (lf 82209907429036952849055752) (lf 88520752660502) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9445588753034933305504) (lf 9224263827654508593166) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16577896691) (lf 7822320286348798918672)) (node (node (lf 14966579343) (lf 141303619682412) (lf 14966579343) (lf 14966579343)) (node (lf 14027432077) (lf 9002902903167637831702) (lf 14027432077) (lf 14027432077)) (lf 114852675792886373586534460) (lf 7379481348182792060968)) (node (node (lf 103365905588364) (lf 747672312316477448) (lf 103365905588364) (lf 103365905588364)) (node (lf 135804250415255) (lf 9224471006431507546150) (lf 135804250415255) (lf 135804250415255)) (lf 3440927) (lf 9371927869829187059758)) (node (node (lf 8120639543) (lf 747674511339733004) (lf 8120639543) (lf 8120639543)) (lf 1777873) (lf 3228003) (lf 882780302412906504))))) (node (node (node (node (node (lf 1155209) (lf 88519813726216) (lf 1155209) (lf 1155209)) (node (lf 12416639145) (lf 8560172032700990390284) (lf 12416639145) (lf 12416639145)) (lf 9445732885817342951584) (lf 3211625)) (node (node (lf 114908697059465) (lf 891795198249058326) (lf 114908697059465) (lf 114908697059465)) (node (lf 178126521466949) (lf 9076897040647423164430) (lf 178126521466949) (lf 178126521466949)) (lf 2056435) (lf 9372080975723843518480)) (node (node (lf 270361) (lf 137449758998638) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 82470754942998) (lf 1695823) (lf 1695823)) (lf 115457138711701987074490430) (lf 9371765736944066543656)) (node (node (lf 3154436111) (lf 8560172030501967134728) (lf 3154436111) (lf 3154436111)) (node (lf 1108007568621101206) (lf 9002902928456405270596) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3260709) (lf 9371765743541136310324))) (node (node (node (lf 110511187435657) (lf 1044923633632083980) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094074909) (lf 747675606019375118) (lf 4094074909) (lf 4094074909)) (lf 1621361843598065704) (lf 3211639)) (node (node (lf 47832447049751) (lf 141303619682340) (lf 47832447049751) (lf 47832447049751)) (node (lf 117661570236615) (lf 135247849357332) (lf 117661570236615) (lf 117661570236615)) (lf 69827109511255) (lf 7379481339386699038744)) (node (node (lf 161631833538599) (lf 9076428662987640897544) (lf 161631833538599) (lf 161631833538599)) (node (lf 7583965257) (lf 1125991174495322148) (lf 7583965257) (lf 7583965257)) (lf 3195139) (lf 8855337969871575646252)) (node (node (lf 3288670225) (lf 1107960283043577864) (lf 3288670225) (lf 3288670225)) (node (lf 16711884953) (lf 135247849963628) (lf 16711884953) (lf 16711884953)) (lf 3350935) (lf 9372026955618059157562))) (node (node (node (lf 11611021453) (lf 1044923633766301710) (lf 11611021453) (lf 11611021453)) (node (lf 12819292335) (lf 9224047654872394416142) (lf 12819292335) (lf 12819292335)) (lf 68726792478797) (lf 3391869)) (node (node (lf 119307280507017) (lf 1157559255793827878) (lf 119307280507017) (lf 119307280507017)) (node (lf 110514274869385) (lf 1126008766681628692) (lf 110514274869385) (lf 110514274869385)) (lf 113643749955258445950943320) (lf 7379454319987958022172)) (node (node (lf 128105521160359) (lf 882780298318872584) (lf 128105521160359) (lf 128105521160359)) (node (lf 6241820693) (lf 1126027458379579428) (lf 6241820693) (lf 6241820693)) (lf 3293449) (lf 8855401020266358947884)) (node (node (lf 12483739828) (lf 747674506507747340) (lf 12483739828) (lf 12483739828)) (lf 14832853149) (lf 3293511) (lf 9372081009808703979598))) (node (node (node (lf 113811198828687) (lf 141298384551956) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564833) (lf 9224119712466432475150) (lf 1564833) (lf 1564833)) (lf 13503584177088541573198) (lf 7379409277394614468624)) (node (node (lf 10478164998020239958028) (lf 1157559257941311558) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 128657491869900) (lf 9224119716864478986262) (lf 128657491869900) (lf 128657491869900)) (lf 13946306041455445884986) (lf 8855193846986918133790)) (node (node (lf 1342130966965354506) (lf 882780298319003656) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 5973401623) (lf 9224254833649393369126) (lf 5973401623) (lf 5973401623)) (lf 3408153) (lf 8855274920576303972398)) (node (node (lf 12416639143) (lf 882782497342259212) (lf 12416639143) (lf 12416639143)) (lf 778329) (lf 3424597) (lf 141303753916449)))) (node (node (node (node (lf 1122313) (lf 725157614727577612) (lf 1122313) (lf 1122313)) (node (lf 12416622745) (lf 9076680866765797359628) (lf 12416622745) (lf 12416622745)) (lf 1990891) (lf 3211631)) (node (node (lf 29139004497941) (lf 141297311399958) (lf 29139004497941) (lf 29139004497941)) (node (lf 14295834821) (lf 882787994900283412) (lf 14295834821) (lf 14295834821)) (lf 66528305913909) (lf 8043483061248158040088)) (node (node (lf 1319065) (lf 1157562559697469558) (lf 1319065) (lf 1319065)) (node (lf 12322920488879407095822) (lf 1098960780236013590) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 1153061708849987774) (lf 9371909852132142661672)) (node (node (lf 61026049777679) (lf 9076680864566774104072) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401673) (lf 1126007667170312260) (lf 5973401673) (lf 5973401673)) (lf 3211559) (lf 9372026952319524274228))) (node (node (node (lf 106507) (lf 141296640311308) (lf 106507) (lf 106507)) (node (lf 12685107381) (lf 78072707710990) (lf 12685107381) (lf 12685107381)) (lf 1117024664621449384) (lf 3342711)) (node (node (lf 100615985504407) (lf 137449758998564) (lf 100615985504407) (lf 100615985504407)) (node (lf 1646665) (lf 1044926379994693652) (lf 1646665) (lf 1646665)) (lf 1684415537923154006) (lf 7379517368183718068248)) (node (node (lf 12215189671) (lf 639585916293333000) (lf 12215189671) (lf 12215189671)) (node (lf 16174948559) (lf 107759522054180) (lf 16174948559) (lf 16174948559)) (lf 3260675) (lf 8043699245025388494892)) (node (node (lf 11879702697) (lf 639588115316588556) (lf 11879702697) (lf 11879702697)) (node (lf 1558312547588472923) (lf 1126035154961088622) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 3506497) (lf 9372081006510169096264))) (node (node (node (lf 13758734477) (lf 88520216395790) (lf 13758734477) (lf 13758734477)) (node (lf 17114325167) (lf 1044913185855143950) (lf 17114325167) (lf 17114325167)) (lf 68727060930605) (lf 3383707)) (node (node (lf 972878685320454280) (lf 107762944933956) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 128106595131529) (lf 747680004066017302) (lf 128106595131529) (lf 128106595131529)) (lf 113643749955257345633878072) (lf 7379508363183486566428)) (node (node (lf 1044931881915957384) (lf 74774172827656) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 64327135043605) (lf 134148204118052) (lf 64327135043605) (lf 64327135043605)) (lf 3375377) (lf 8855419034664868462636)) (node (node (lf 16241868982) (lf 76973061865484) (lf 16241868982) (lf 16241868982)) (lf 6376087631) (lf 3457353) (lf 9298239994716249522262))) (node (node (node (lf 113261375897743) (lf 141300532297748) (lf 113261375897743) (lf 113261375897743)) (node (lf 2105533) (lf 882783599672721422) (lf 2105533) (lf 2105533)) (lf 1974385) (lf 9371720687753653223440)) (node (node (lf 1302559) (lf 141302814310504) (lf 1302559) (lf 1302559)) (node (lf 15705260238) (lf 882787997719232534) (lf 15705260238) (lf 15705260238)) (lf 140204713140459) (lf 7379508364282998194206)) (node (node (lf 7315234853) (lf 74774172958728) (lf 7315234853) (lf 7315234853)) (node (lf 7986667591) (lf 9076689888258703278118) (lf 7986667591) (lf 7986667591)) (lf 3375389) (lf 9298086850338686091310)) (node (node (lf 135802102669479) (lf 1098955282677268492) (lf 135802102669479) (lf 135802102669479)) (lf 1827025) (lf 3408225) (lf 88519813005320)))) (node (node (node (node (lf 1188972293469110281) (lf 1157507577001721868) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16711622809) (lf 9002902897670079692812) (lf 16711622809) (lf 16711622809)) (lf 16443547845) (lf 3342703)) (node (node (lf 1243022086335823893) (lf 107762944606244) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1026937276964864197) (lf 1107967979624251412) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1675407238955171892) (lf 7379409281792660979736)) (node (node (lf 160531650773029) (lf 630578717038575624) (lf 160531650773029) (lf 160531650773029)) (node (lf 13893165199) (lf 9224480004834669281302) (lf 13893165199) (lf 13893165199)) (lf 1056889) (lf 8855220876281263800364)) (node (node (lf 96768768655502) (lf 891787500392595464) (lf 96768768655502) (lf 96768768655502)) (node (lf 5973385241) (lf 108859034009670) (lf 5973385241) (lf 5973385241)) (lf 3162411) (lf 9371873831031705026614))) (node (node (node (lf 42332338626571) (lf 1125988426924900364) (lf 42332338626571) (lf 42332338626571)) (node (lf 4228341807) (lf 675618011847245838) (lf 4228341807) (lf 4228341807)) (lf 1925227) (lf 3449251)) (node (node (lf 117658348617879) (lf 1157533967026012198) (lf 117658348617879) (lf 117658348617879)) (node (lf 57729259986953) (lf 1107976775717404692) (lf 57729259986953) (lf 57729259986953)) (lf 136905775308983) (lf 9371846792941266337816)) (node (node (lf 22542605918217) (lf 639585921125171208) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399313) (lf 1044943972181000228) (lf 14027399313) (lf 14027399313)) (lf 3350935) (lf 9371864818334892130348)) (node (node (lf 16174686381) (lf 8559928838321111941132) (lf 16174686381) (lf 16174686381)) (lf 6241869909) (lf 3227973) (lf 9372062994310682837068))) (node (node (node (lf 17043571204107) (lf 1107974028549603342) (lf 17043571204107) (lf 17043571204107)) (node (lf 516145) (lf 1125977980355772430) (lf 516145) (lf 516145)) (lf 13429788193594314407980) (lf 7379382255796850196496)) (node (node (lf 12483543196) (lf 1107993271278157892) (lf 12483543196) (lf 12483543196)) (node (lf 8560226109437932765320) (lf 82470620135446) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9445854497302812229816) (lf 7822320292945868685340)) (node (node (lf 3959808045) (lf 7231799291609604079624) (lf 3959808045) (lf 3959808045)) (node (lf 1098999269854716100) (lf 1126034055449444388) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3522833) (lf 9298239971626505338924)) (node (node (lf 33538661720085) (lf 6124994649384040972300) (lf 33538661720085) (lf 33538661720085)) (lf 8523603999) (lf 3457359) (lf 9298239996915272777818))) (node (node (node (lf 44531361898505) (lf 141303619682324) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450145) (lf 8560181040999756775438) (lf 1450145) (lf 1450145)) (lf 111225898279994892218925104) (lf 9371765723749927010320)) (node (node (lf 86441664369572614550765582) (lf 1157562558757945448) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12249124504285802504204) (lf 8560181045397803286550) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 9372081034555501134042) (lf 9372026940224896368670)) (node (node (lf 103365905588364) (lf 7231871349203642138632) (lf 103365905588364) (lf 103365905588364)) (node (lf 65426780905495) (lf 1098969576329019430) (lf 65426780905495) (lf 65426780905495)) (lf 3490077) (lf 9150548926545760272430)) (node (node (lf 16577388695) (lf 7305658327697637818380) (lf 16577388695) (lf 16577388695)) (lf 1810641) (lf 3539297) (lf 747686057956655112)))) (node (node (node (node (lf 13490069641) (lf 882794047046451212) (lf 13490069641) (lf 13490069641)) (node (lf 1548475) (lf 76973196804108) (lf 1548475) (lf 1548475)) (lf 62129453998121) (lf 3482023)) (node (node (lf 1237015) (lf 7382269985) (lf 1237015) (lf 1237015)) (node (lf 179225630408775) (lf 127550328438804) (lf 179225630408775) (lf 179225630408775)) (lf 9298276040563618382004) (lf 7379454317788934766616)) (node (node (lf 30239724216359) (lf 8559919828922833928200) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465225) (lf 91266713174052) (lf 5436465225) (lf 5436465225)) (lf 2105593) (lf 9297978762848117375020)) (node (node (lf 3288719405) (lf 9076842994153359736840) (lf 3288719405) (lf 3288719405)) (node (lf 16711885015) (lf 1126008766681956422) (lf 16711885015) (lf 16711885015)) (lf 3326251) (lf 9372080996614564446262))) (node (node (node (lf 42334217707533) (lf 747686058359308302) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341855) (lf 8559964868217642598414) (lf 8523341855) (lf 8523341855)) (lf 8255299691) (lf 3187075)) (node (node (lf 31337759301641) (lf 91268123033638) (lf 31337759301641) (lf 31337759301641)) (node (lf 99135754527527676485877768) (lf 108858899480596) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1117028513516011702) (lf 9372026936926361485336)) (node (node (lf 57727112224777) (lf 9224011622776840503304) (lf 57727112224777) (lf 57727112224777)) (node (lf 22683533398) (lf 1107994367903711268) (lf 22683533398) (lf 22683533398)) (lf 3547567) (lf 8855392013067104190508)) (node (node (lf 12550856885) (lf 9076437672385918910476) (lf 12550856885) (lf 12550856885)) (lf 8389369933) (lf 3162439) (lf 9150666037728258162766))) (node (node (node (lf 9961593105864873598986) (lf 88520752545812) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 96718788214909369626001440) (lf 747675610717143054) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 69826572574799) (lf 9371630615761105649680)) (node (node (lf 14631256222) (lf 1157552660871446598) (lf 14631256222) (lf 14631256222)) (node (lf 14698537165) (lf 7231871356900223533078) (lf 14698537165) (lf 14698537165)) (lf 69827377979483) (lf 9372080982320913285148)) (node (node (lf 7181033483) (lf 9002686722688942260232) (lf 7181033483) (lf 7181033483)) (node (lf 134155184283844) (lf 882796793678037030) (lf 134155184283844) (lf 134155184283844)) (lf 3211543) (lf 9372080991117006307372)) (node (node (lf 134153036562613) (lf 675616917167456268) (lf 134153036562613) (lf 134153036562613)) (lf 14967038159) (lf 3277139) (lf 9372081032898448162936))) (node (node (node (lf 79724190736521) (lf 747686058896179222) (lf 79724190736521) (lf 79724190736521)) (node (lf 1613893) (lf 78072708431886) (lf 1613893) (lf 1613893)) (lf 16846332147) (lf 7896107262643771342864)) (node (node (lf 8191210140627843072142) (lf 141303753916524) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14832738501) (lf 9076689879462610255894) (lf 14832738501) (lf 14832738501)) (lf 1153060609606779068) (lf 7600842277067709333544)) (node (node (lf 12617883788) (lf 9002758780282980319240) (lf 12617883788) (lf 12617883788)) (node (lf 135804653068487) (lf 9224480013630762303526) (lf 135804653068487) (lf 135804653068487)) (lf 3490079) (lf 9150666020136072118318)) (node (node (lf 8120639541) (lf 9002758782482003574796) (lf 8120639541) (lf 8120639541)) (lf 2105561) (lf 3260771) (lf 1157532865501102088))))) (node (node (node (node (node (lf 1613961) (lf 141296371859464) (lf 1613961) (lf 1613961)) (node (lf 12416639129) (lf 882782500026875916) (lf 12416639129) (lf 12416639129)) (lf 2900074) (lf 3342697)) (node (node (lf 7674638256168252850316) (lf 88520753250326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 117111747322053) (lf 9224480000436622770190) (lf 117111747322053) (lf 117111747322053)) (lf 2007157) (lf 5829873772398985314328)) (node (node (lf 270353) (lf 141304022384750) (lf 270353) (lf 270353)) (node (lf 61028331806791) (lf 1098960780235997206) (lf 61028331806791) (lf 61028331806791)) (lf 1153061709118619870) (lf 7822320299542938452008)) (node (node (lf 7449468967) (lf 882780301003620360) (lf 7449468967) (lf 7449468967)) (node (lf 1108004270018969750) (lf 9076689904751377694788) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3309861) (lf 9371864822732938641460))) (node (node (node (lf 110512261177481) (lf 88520082161676) (lf 110512261177481) (lf 110512261177481)) (node (lf 8389107765) (lf 882783596853755918) (lf 8389107765) (lf 8389107765)) (lf 136904835899593) (lf 3252619)) (node (node (lf 1252047977422454807) (lf 135250735710244) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 13826064583) (lf 137447141048340) (lf 13826064583) (lf 13826064583)) (lf 69827109511223) (lf 7822203197156533583896)) (node (node (lf 100617059377319) (lf 9224002615577585745928) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965201) (lf 891820483057057828) (lf 7583965201) (lf 7583965201)) (lf 3219847) (lf 9150485875051465343020)) (node (node (lf 7583703081) (lf 1125974681821495304) (lf 7583703081) (lf 7583703081)) (node (lf 1794139) (lf 137447141654636) (lf 1794139) (lf 1794139)) (lf 3408193) (lf 9372062984415078187066))) (node (node (node (lf 13758505101) (lf 1157552657113350158) (lf 13758505101) (lf 13758505101)) (node (lf 12819292319) (lf 747675606019506190) (lf 12819292319) (lf 12819292319)) (lf 68726792478765) (lf 3416479)) (node (node (lf 828750302635278472) (lf 1157560355305472038) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 128107132035271) (lf 127550731649044) (lf 128107132035271) (lf 128107132035271)) (lf 113643749955258445950943288) (lf 9297933718055750565916)) (node (node (lf 128104447402121) (lf 891787497707831304) (lf 128104447402121) (lf 128104447402121)) (node (lf 7852433477) (lf 7382859812) (lf 7852433477) (lf 7852433477)) (lf 3326217) (lf 9150548925446248644652)) (node (node (lf 133053390700724) (lf 882782497342128140) (lf 133053390700724) (lf 133053390700724)) (lf 16980353237) (lf 3342663) (lf 9298239993616737894484))) (node (node (node (lf 95668115996815) (lf 107762944606228) (lf 95668115996815) (lf 95668115996815)) (node (lf 2105535) (lf 7305793436785970806798) (lf 2105535) (lf 2105535)) (lf 13503584177088541573166) (lf 7379454313390888255504)) (node (node (lf 85837127663781805736230924) (lf 1157560357452955718) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14631420108) (lf 7305793441184017317910) (lf 14631420108) (lf 14631420108)) (lf 13946297033705294348346) (lf 9371702681051725103134)) (node (node (lf 1342130966965370890) (lf 891787497707962376) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 6376054855) (lf 8560181054193896308774) (lf 6376054855) (lf 6376054855)) (lf 3424537) (lf 9371783754641110941742)) (node (node (lf 12416639127) (lf 891789696731217932) (lf 12416639127) (lf 12416639127)) (lf 106390194915959185433296928) (lf 3391835) (lf 725156514947497992)))) (node (node (node (node (lf 22541666230281) (lf 88520081440780) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622837) (lf 9224254819355742208012) (lf 16711622837) (lf 16711622837)) (lf 16242262244) (lf 3244399)) (node (node (lf 46731190542357) (lf 1157560354231730198) (lf 46731190542357) (lf 46731190542357)) (node (lf 15369576645) (lf 891795194289242132) (lf 15369576645) (lf 15369576645)) (lf 68727329169461) (lf 9371648634557661675544)) (node (node (lf 1319057) (lf 5239505895649074839560) (lf 1319057) (lf 1319057)) (node (lf 14027448519) (lf 1107967979624972310) (lf 14027448519) (lf 14027448519)) (lf 2105473) (lf 9372026945722454507560)) (node (node (lf 97318524477583) (lf 9224254817156718952456) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120901719) (lf 1107993268392411204) (lf 8120901719) (lf 8120901719)) (lf 3260711) (lf 9372080995515052818484))) (node (node (node (lf 122891) (lf 1157559254048997388) (lf 122891) (lf 122891)) (node (lf 12685107357) (lf 1098956382188765198) (lf 12685107357) (lf 12685107357)) (lf 1080992018976014504) (lf 3375481)) (node (node (lf 118208171548823) (lf 137447611514916) (lf 118208171548823) (lf 118208171548823)) (node (lf 48933166964805) (lf 91266713174036) (lf 48933166964805) (lf 48933166964805)) (lf 1684415537923153974) (lf 9371765728147973521432)) (node (node (lf 12215238823) (lf 7231763262812585050120) (lf 12215238823) (lf 12215238823)) (node (lf 14027432137) (lf 1098986069003108388) (lf 14027432137) (lf 14027432137)) (lf 3293443) (lf 8855355984270085161004)) (node (node (lf 11879702673) (lf 6124958620587021942796) (lf 11879702673) (lf 11879702673)) (lf 1810651) (lf 3522881) (lf 8855419052257054507084))) (node (node (node (lf 112711552966797) (lf 141296774529038) (lf 112711552966797) (lf 112711552966797)) (node (lf 17114325151) (lf 78072573624334) (lf 17114325151) (lf 17114325151)) (lf 62129722466349) (lf 5756068777307456864272)) (node (node (lf 12550660253) (lf 141300398391364) (lf 12550660253) (lf 12550660253)) (node (lf 128107132035209) (lf 882787994900398102) (lf 128107132035209) (lf 128107132035209)) (lf 136905775554793) (lf 7379517370382741323804)) (node (node (lf 1044936279962468488) (lf 1098953083653881864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102762974726248130400518164) (lf 135247849963556) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3408145) (lf 9298140892434703007788)) (node (node (lf 1482805) (lf 76973196083212) (lf 1482805) (lf 1482805)) (lf 6376087583) (lf 3490121) (lf 9372026971011221946454))) (node (node (node (lf 1187857) (lf 141302814277652) (lf 1187857) (lf 1187857)) (node (lf 1515697) (lf 9002893891570336563214) (lf 1515697) (lf 1515697)) (lf 62129856946281) (lf 7379481334988652527632)) (node (node (lf 10551816850933027094542) (lf 141302814326888) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1679437) (lf 9002893895968383074326) (lf 1679437) (lf 1679437)) (lf 139105067032763) (lf 7379517371482252951582)) (node (node (lf 7315234829) (lf 1098953083654012936) (lf 7315234829) (lf 7315234829)) (node (lf 5839052823) (lf 9224263840848648126502) (lf 5839052823) (lf 5839052823)) (lf 3391773) (lf 9371873826633658515502)) (node (node (lf 12819292327) (lf 1107962482066227212) (lf 12819292327) (lf 12819292327)) (lf 2105567) (lf 3440993) (lf 141296371138568)))) (node (node (node (node (lf 1188989886728962057) (lf 88520081571852) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1531963) (lf 9076689873965052117004) (lf 1531963) (lf 1531963)) (lf 1908841) (lf 3408241)) (node (node (lf 1243039678521868309) (lf 127554154201124) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1630279) (lf 91262015537172) (lf 1630279) (lf 1630279)) (lf 136905641205941) (lf 8043492068447412797464)) (node (node (lf 160532187643941) (lf 6124949611188743929864) (lf 160532187643941) (lf 160532187643941)) (node (lf 14966972559) (lf 882796790993436708) (lf 14966972559) (lf 14966972559)) (lf 1056881) (lf 9150368781461153497132)) (node (node (lf 104465417232526) (lf 9002902895471056437256) (lf 104465417232526) (lf 104465417232526)) (node (lf 8120901705) (lf 1107994367904022598) (lf 8120901705) (lf 8120901705)) (lf 3195179) (lf 9371900852629469298742))) (node (node (node (lf 42333143932939) (lf 88520215658510) (lf 42333143932939) (lf 42333143932939)) (node (lf 4228341791) (lf 6124994650483552600078) (lf 4228341791) (lf 4228341791)) (lf 7449976939) (lf 3473785)) (node (node (lf 117659959230615) (lf 1044926383820439590) (lf 117659959230615) (lf 117659959230615)) (node (lf 44535120437257) (lf 1125991174495322132) (lf 44535120437257) (lf 44535120437257)) (lf 140204310192311) (lf 9371864807339775852568)) (node (node (lf 57727112241189) (lf 639585921259388936) (lf 57727112241189) (lf 57727112241189)) (node (lf 185823505596500) (lf 108858899480612) (lf 185823505596500) (lf 185823505596500)) (lf 3416479) (lf 8855364991469339918380)) (node (node (lf 11879653521) (lf 639588120148426764) (lf 11879653521) (lf 11879653521)) (lf 6241869901) (lf 3260741) (lf 9372081008709192351820))) (node (node (node (lf 25839664226315) (lf 1157560353694859278) (lf 25839664226315) (lf 25839664226315)) (node (lf 516129) (lf 7231871352502177021966) (lf 516129) (lf 516129)) (lf 13429734148749316948012) (lf 8043465042451602014224)) (node (node (lf 14631026844) (lf 1157560357318737988) (lf 14631026844) (lf 14631026844)) (node (lf 8560262138234951729288) (lf 82470754353174) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9445854497302006923448) (lf 9371864809538799108124)) (node (node (lf 3154485259) (lf 7305586267904576503816) (lf 3154485259) (lf 3154485259)) (node (lf 120960776315076) (lf 1126035154961088548) (lf 120960776315076) (lf 120960776315076)) (lf 3178773) (lf 9372026947921477763116)) (node (node (lf 64324987297813) (lf 7231799293808627335180) (lf 64324987297813) (lf 64324987297813)) (lf 14967070935) (lf 3162451) (lf 9298276037806919712880))) (node (node (node (lf 44531361882121) (lf 137449758998548) (lf 44531361882121) (lf 44531361882121)) (node (lf 2105521) (lf 891790798927478798) (lf 2105521) (lf 2105521)) (lf 140753663295664) (lf 7379535378184181071888)) (node (node (lf 10671546511) (lf 10805428332) (lf 10671546511) (lf 10671546511)) (node (lf 100344827939109294114897932) (lf 891795196839772182) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2072701) (lf 9372080983420424912926)) (node (node (lf 12617908397) (lf 7305658325498614562824) (lf 12617908397) (lf 12617908397)) (node (lf 135804250415303) (lf 1098969576329035814) (lf 135804250415303) (lf 135804250415303)) (lf 3359007) (lf 9371909855430677545006)) (node (node (lf 135801968320663) (lf 8560036924712169029644) (lf 135801968320663) (lf 135801968320663)) (lf 2105565) (lf 3162467) (lf 882780298318979080)))) (node (node (node (node (lf 11342651529) (lf 891789696731193356) (lf 11342651529) (lf 11342651529)) (node (lf 1564859) (lf 1098955282677858316) (lf 1564859) (lf 1564859)) (lf 66527500509225) (lf 3178869)) (node (node (lf 30238650343447) (lf 10805428260) (lf 30238650343447) (lf 30238650343447)) (node (lf 179226167279687) (lf 7248052244) (lf 179226167279687) (lf 179226167279687)) (lf 9150688575524852891828) (lf 6420241640352802766872)) (node (node (lf 1324087980348211239) (lf 630578721870413832) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7583965263) (lf 91266847391780) (lf 7583965263) (lf 7583965263)) (lf 2105585) (lf 9371765739143089799212)) (node (node (lf 3288719377) (lf 74774173548552) (lf 3288719377) (lf 3288719377)) (node (lf 14564384921) (lf 9076897071433748742214) (lf 14564384921) (lf 14564384921)) (lf 3391789) (lf 7896134307331279798330))) (node (node (node (lf 42334217805837) (lf 1157516373229092878) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819325111) (lf 675618016679084046) (lf 12819325111) (lf 12819325111)) (lf 909419) (lf 3219847)) (node (node (lf 84628054252200188107210772) (lf 141298385125414) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 99135754527527676485861384) (lf 108859033698324) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1144050111280234678) (lf 9372080980121890029592)) (node (node (lf 97318121824393) (lf 675614712372822024) (lf 97318121824393) (lf 97318121824393)) (node (lf 1744981) (lf 1126008766681628708) (lf 1744981) (lf 1744981)) (lf 3383707) (lf 9150539918246993887276)) (node (node (lf 16308953269) (lf 9224011624975863758860) (lf 16308953269) (lf 16308953269)) (lf 6241755165) (lf 3211591) (lf 9298239990318203011150))) (node (node (node (lf 96217938927759) (lf 10804822036) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564861) (lf 747675610851360782) (lf 1564861) (lf 1564861)) (lf 69826572574767) (lf 7379400270195359711248)) (node (node (lf 1286173) (lf 108862456561734) (lf 1286173) (lf 1286173)) (node (lf 15772278989) (lf 7305658333195195957270) (lf 15772278989) (lf 15772278989)) (lf 69827377979451) (lf 6346436652957855711262)) (node (node (lf 1342104577880981514) (lf 9076473698983914684424) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1098999269854716100) (lf 882796793812254758) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3277079) (lf 7379508373079091216430)) (node (node (lf 1499191) (lf 675616917301673996) (lf 1499191) (lf 1499191)) (lf 17114587351) (lf 3293523) (lf 141296371245064))) (node (node (node (lf 97316511015053) (lf 882794047717539862) (lf 97316511015053) (lf 97316511015053)) (node (lf 46734412161093) (lf 1107963581578444814) (lf 46734412161093) (lf 46734412161093)) (lf 2007283) (lf 9371846788543219826704)) (node (node (lf 1318945) (lf 141304022384748) (lf 1318945) (lf 1318945)) (node (lf 13758931085) (lf 9224263832052555104278) (lf 13758931085) (lf 13758931085)) (lf 69827243729007) (lf 8855220874082240544808)) (node (node (lf 103365905588364) (lf 9076545756577952743432) (lf 103365905588364) (lf 103365905588364)) (node (lf 135804116066455) (lf 8560181070686570725444) (lf 135804116066455) (lf 135804116066455)) (lf 3178789) (lf 9298239972726016966702)) (node (node (lf 8120639529) (lf 9076545758776975998988) (lf 8120639529) (lf 8120639529)) (lf 1777825) (lf 3309923) (lf 891801246032773128))))) (node (node (node (node (node (lf 1613965) (lf 141296371875848) (lf 1613965) (lf 1613965)) (node (lf 16711622839) (lf 882782500161093644) (lf 16711622839) (lf 16711622839)) (lf 1925349) (lf 3178861)) (node (node (lf 7674638256168252850312) (lf 141297311383574) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 125907840344261) (lf 82465788182548) (lf 125907840344261) (lf 125907840344261)) (lf 68727597867093) (lf 6420169582758764707864)) (node (node (lf 1319071) (lf 1157560360539963508) (lf 1319071) (lf 1319071)) (node (lf 61029271330887) (lf 1107967979624955926) (lf 61029271330887) (lf 61029271330887)) (lf 9445881521099733975230) (lf 9371846801737359360040)) (node (node (lf 7449600047) (lf 882780301137838088) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061472918) (lf 9224263857341322543172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326245) (lf 9371909858729212428340))) (node (node (node (lf 110512261243017) (lf 141296640294924) (lf 110512261243017) (lf 110512261243017)) (node (lf 8389107757) (lf 891790796242714638) (lf 8389107757) (lf 8389107757)) (lf 128108474212521) (lf 3277175)) (node (node (lf 1252047979033067543) (lf 141303753916452) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 14362935495) (lf 882796790993436692) (lf 14362935495) (lf 14362935495)) (lf 66528440148023) (lf 8043564126041450856472)) (node (node (lf 100067236446375) (lf 639585915219591176) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027448525) (lf 1044942872669356068) (lf 14027448525) (lf 14027448525)) (lf 3227907) (lf 9298059827641410191404)) (node (node (lf 7583703057) (lf 639588114242846732) (lf 7583703057) (lf 7583703057)) (node (lf 8255152219) (lf 1108019656671527022) (lf 8255152219) (lf 8255152219)) (lf 3440961) (lf 9371864833728054919240))) (node (node (node (lf 112711552868493) (lf 88520216379406) (lf 112711552868493) (lf 112711552868493)) (node (lf 17114325175) (lf 882783596853886990) (lf 17114325175) (lf 17114325175)) (lf 59930564993069) (lf 3473789)) (node (node (lf 972878685320454294) (lf 891820489163980868) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 128107668906183) (lf 7382859796) (lf 128107668906183) (lf 128107668906183)) (lf 113643749955258445950812216) (lf 9371720694350722990108)) (node (node (lf 828759099802173576) (lf 1044909887320129544) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5704818709) (lf 135247849947172) (lf 5704818709) (lf 5704818709)) (lf 3326221) (lf 9298122878036193493036)) (node (node (lf 16241836212) (lf 891789696731086860) (lf 16241836212) (lf 16241836212)) (lf 14832738461) (lf 3375433) (lf 9372026969911710318676))) (node (node (node (lf 113260302041231) (lf 141300398063636) (lf 113260302041231) (lf 113260302041231)) (node (lf 1548465) (lf 8560172033800502018062) (lf 1548465) (lf 1548465)) (lf 13503521126143666798638) (lf 7822194185559232315408)) (node (node (lf 14832345229) (lf 1126008769299300422) (lf 14832345229) (lf 14832345229)) (node (lf 15705161932) (lf 8560172038198548529174) (lf 15705161932) (lf 15705161932)) (lf 13946306040904549089338) (lf 7379481342685233922078)) (node (node (lf 1417261) (lf 1044909887320260616) (lf 1417261) (lf 1417261)) (node (lf 7986733143) (lf 891803992932794406) (lf 7986733143) (lf 7986733143)) (lf 3473689) (lf 9298077843139431333934)) (node (node (lf 16577405111) (lf 1044912086343516172) (lf 16577405111) (lf 16577405111)) (lf 1827037) (lf 3318163) (lf 1157502079175065608)))) (node (node (node (node (lf 40133852274697) (lf 141296639574028) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524441) (lf 891789699281633292) (lf 12416524441) (lf 12416524441)) (lf 16443580645) (lf 3285391)) (node (node (lf 46732801155093) (lf 91270269943844) (lf 46732801155093) (lf 46732801155093)) (node (lf 125908377247941) (lf 82470754238484) (lf 125908377247941) (lf 125908377247941)) (lf 1675407239156768852) (lf 6346391613663047041048)) (node (node (lf 29140078370853) (lf 630578715964833800) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448463) (lf 1125982378402889750) (lf 14027448463) (lf 14027448463)) (lf 1056895) (lf 9372080988917983051816)) (node (node (lf 105015105872015) (lf 8560181037701221892104) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973385289) (lf 1126007667170328644) (lf 5973385289) (lf 5973385289)) (lf 3309863) (lf 9371846809433940754486))) (node (node (node (lf 1155085) (lf 1107974028415385612) (lf 1155085) (lf 1155085)) (node (lf 12685058221) (lf 1107963581577723918) (lf 12685058221) (lf 12685058221)) (lf 1117020815994978472) (lf 3408249)) (node (node (lf 118209782161559) (lf 141304022384676) (lf 118209782161559) (lf 118209782161559)) (node (lf 57729259987013) (lf 91266847391764) (lf 57729259987013) (lf 57729259987013)) (lf 1684412239320891446) (lf 7822320290746845429784)) (node (node (lf 1384489) (lf 7305550239107557474312) (lf 1384489) (lf 1384489)) (node (lf 16174948557) (lf 1107993268392067108) (lf 16174948557) (lf 16174948557)) (lf 3318163) (lf 9150503889449974857772)) (node (node (lf 16174686383) (lf 7231763265011608305676) (lf 16174686383) (lf 16174686383)) (lf 1827035) (lf 3547567) (lf 9298140910026889052236))) (node (node (node (lf 918828892453732493) (lf 1098966829294845966) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 516157) (lf 78072707842062) (lf 516157) (lf 516157)) (lf 68726792233005) (lf 6346364587667236257808)) (node (node (lf 14698143901) (lf 141300398407748) (lf 14698143901) (lf 14698143901)) (node (lf 8560262142083443769540) (lf 891795194289356822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136905775456441) (lf 9371765730346996776988)) (node (node (lf 8560118009301034123400) (lf 675614713312362504) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 134704738771141) (lf 137447141654564) (lf 134704738771141) (lf 134704738771141)) (lf 3440913) (lf 9371927868729675431980)) (node (node (lf 31339638464533) (lf 1098955282677137420) (lf 31339638464533) (lf 31339638464533)) (lf 8523604055) (lf 3391821) (lf 9372062999808240975958))) (node (node (node (lf 26939175854093) (lf 17247862804) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515681) (lf 9076680867865308987406) (lf 1515681) (lf 1515681)) (lf 62129856946257) (lf 7379508356586416799760)) (node (node (lf 10551960982613844549654) (lf 1157559260223012968) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 59928551661581) (lf 9076680872263355498518) (lf 59928551661581) (lf 59928551661581)) (lf 140204578791611) (lf 9371765731446508404766)) (node (node (lf 59926403915789) (lf 1107960283042971656) (lf 59926403915789) (lf 59926403915789)) (node (lf 7986667543) (lf 1044926380263669798) (lf 7986667543) (lf 7986667543)) (lf 3440925) (lf 9298113871936450363438)) (node (node (lf 12282290327) (lf 1125976880844144652) (lf 12282290327) (lf 12282290327)) (lf 1826977) (lf 3473761) (lf 725162012505718792)))) (node (node (node (node (lf 10268844169) (lf 141296639705100) (lf 10268844169) (lf 10268844169)) (node (lf 8254890043) (lf 9224263826554996965388) (lf 8254890043) (lf 8254890043)) (lf 66528037642313) (lf 3441009)) (node (node (lf 1243039680132481045) (lf 141302814277668) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 47834058006599) (lf 107756703219732) (lf 47834058006599) (lf 47834058006599)) (lf 9298276040563618513108) (lf 8855148807692109463576)) (node (node (lf 160532187676709) (lf 7231754255613330292744) (lf 160532187676709) (lf 160532187676709)) (node (lf 122609439662223) (lf 891803990382395428) (lf 122609439662223) (lf 122609439662223)) (lf 2105599) (lf 9297942734051098345516)) (node (node (lf 855780697969049742) (lf 9076689871766028861448) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120901657) (lf 1098987168515080262) (lf 8120901657) (lf 8120901657)) (lf 3244331) (lf 9372026953419035902006))) (node (node (node (lf 24740957921293) (lf 725162012908371982) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228309023) (lf 7231799294908138962958) (lf 4228309023) (lf 4228309023)) (lf 8255283307) (lf 3506553)) (node (node (lf 117659959279767) (lf 1157552658723962918) (lf 117659959279767) (lf 117659959279767)) (node (lf 48933166948361) (lf 891820483057057812) (lf 48933166948361) (lf 48933166948361)) (lf 1144050661371822294) (lf 9371873814539030609944)) (node (node (lf 57727112241161) (lf 9002650693891923230728) (lf 57727112241161) (lf 57727112241161)) (node (lf 22683500628) (lf 108859033698340) (lf 22683500628) (lf 22683500628)) (lf 3449251) (lf 9298086849239174463532)) (node (node (lf 16174686377) (lf 639588120282644492) (lf 16174686377) (lf 16174686377)) (lf 8389369941) (lf 3293509) (lf 9298122896727891165262))) (node (node (node (lf 25840603766799) (lf 1125988427059118094) (lf 25840603766799) (lf 25840603766799)) (node (lf 499769) (lf 7305658328797149446158) (lf 499769) (lf 499769)) (lf 13429788191944845393964) (lf 8855121781696298680336)) (node (node (lf 119859250970780) (lf 1126007669787672644) (lf 119859250970780) (lf 119859250970780)) (node (lf 8560262142083443769480) (lf 1107967979624366102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9445854496202495295672) (lf 9371900838335818137628)) (node (node (lf 7181033517) (lf 8559964864919107715080) (lf 7181033517) (lf 7181033517)) (node (lf 134155184308437) (lf 7305793449980110340134) (lf 134155184308437) (lf 134155184308437)) (lf 3277077) (lf 9298276000423524368428)) (node (node (lf 16443187381) (lf 7305586270103599759372) (lf 16443187381) (lf 16443187381)) (lf 14967070927) (lf 3195219) (lf 9372063014101892137072))) (node (node (node (lf 82209907429036952849072140) (lf 141304022384660) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105505) (lf 9076689875064563744782) (lf 2105505) (lf 2105505)) (lf 1153054011328954544) (lf 7527172381168909221904)) (node (node (lf 12819095695) (lf 17247879276) (lf 12819095695) (lf 12819095695)) (node (lf 14027432133) (lf 891795196973989910) (lf 14027432133) (lf 14027432133)) (lf 68727732084845) (lf 9297933724652820332584)) (node (node (lf 11812577420) (lf 747672312182259720) (lf 11812577420) (lf 11812577420)) (node (lf 119311441649815) (lf 9076897053841562697766) (lf 119311441649815) (lf 119311441649815)) (lf 3408159) (lf 9298140893534214635566)) (node (node (lf 3825655833) (lf 747674511205515276) (lf 3825655833) (lf 3825655833)) (lf 1810593) (lf 3195235) (lf 882794046778015752)))) (node (node (node (node (lf 13490135177) (lf 891801246301208588) (lf 13490135177) (lf 13490135177)) (node (lf 2056379) (lf 1107962482066817036) (lf 2056379) (lf 2056379)) (lf 1621361844068098120) (lf 3277173)) (node (node (lf 47830836387863) (lf 8657944612) (lf 47830836387863) (lf 47830836387863)) (node (lf 179226167328839) (lf 7382269972) (lf 179226167328839) (lf 179226167328839)) (lf 9298276040562678857908) (lf 7895981166252251250712)) (node (node (lf 161631296618535) (lf 630578722004631560) (lf 161631296618535) (lf 161631296618535)) (node (lf 5436448841) (lf 1098969576328445988) (lf 5436448841) (lf 5436448841)) (lf 3162371) (lf 9371783753541599313964)) (node (node (lf 3288702993) (lf 1107960283043561480) (lf 3288702993) (lf 3288702993)) (node (lf 16711885013) (lf 1099005860212752488) (lf 16711885013) (lf 16711885013)) (lf 3359031) (lf 9371900854828492554298))) (node (node (node (lf 9887652997286160605194) (lf 882794047180668942) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12819325103) (lf 675618016813301774) (lf 12819325103) (lf 12819325103)) (lf 1007723) (lf 3244411)) (node (node (lf 84628054252200188107210760) (lf 91270270533670) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 114912455614661) (lf 1098987168514752532) (lf 114912455614661) (lf 114912455614661)) (lf 2039929) (lf 6198817663272125448220)) (node (node (lf 128104984289447) (lf 74769206771720) (lf 128104984289447) (lf 128104984289447)) (node (lf 5973385285) (lf 127550731649060) (lf 5973385285) (lf 5973385285)) (lf 3178761) (lf 9298113870836938735660)) (node (node (lf 16308986037) (lf 675616911396077580) (lf 16308986037) (lf 16308986037)) (lf 8389369885) (lf 3227975) (lf 9372026966613175435342))) (node (node (node (lf 113810124972175) (lf 17247272980) (lf 113810124972175) (lf 113810124972175)) (node (lf 1564857) (lf 9002758783581515202574) (lf 1564857) (lf 1564857)) (lf 62129856700463) (lf 9371648630159615164432)) (node (node (lf 10478164982626875768844) (lf 141300532609094) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15772377293) (lf 9002758787979561713686) (lf 15772377293) (lf 15772377293)) (lf 68727731871803) (lf 6420223629252828135454)) (node (node (lf 1342130966965370924) (lf 9224047651573859532808) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1761367) (lf 9002893904764476096550) (lf 1761367) (lf 1761367)) (lf 3293463) (lf 7896026214343152943150)) (node (node (lf 65424633159703) (lf 9076473701182937939980) (lf 65424633159703) (lf 65424633159703)) (lf 17114587343) (lf 3342675) (lf 10805583892))) (node (node (node (lf 114908697059469) (lf 891795194289332246) (lf 114908697059469) (lf 114908697059469)) (node (lf 178125984563269) (lf 1125977980356362254) (lf 178125984563269) (lf 178125984563269)) (lf 16846348531) (lf 9371864802941729341456)) (node (node (lf 270367) (lf 141303619682414) (lf 270367) (lf 270367)) (node (lf 14832738445) (lf 9076843001849941131286) (lf 14832738445) (lf 14832738445)) (lf 69827243663455) (lf 9371729708147047514152)) (node (node (lf 1433647) (lf 9224119709167897591816) (lf 1433647) (lf 1433647)) (node (lf 1108007568621101254) (lf 891820485607211076) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3195173) (lf 9372026949020989390894)) (node (node (lf 8120639513) (lf 9224119711366920847372) (lf 8120639513) (lf 8120639513)) (lf 2105553) (lf 3342691) (lf 1044923633363648520))))))
set_option maxRecDepth 524288 in
private def p18710 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173c2e885350a721854323847304b213e424284890f050176356827b0a2e14743cb85190f36161c3c884490fc20c841dd807b0016146c3cc850d04ea09c413282c111d61064381814f025a1e4c01782f5189a173c29a854d0bd60f9402e8673034e312403b405d8a2e0ffc13b8275010e018402e83d08f27145c2c3879100f6002c1ff827704ea022462b86728d5b0fec1fa83548b0f01ec005851d0a360ffc1fd83f50b0e1ab414282d90856103c1ae46ad8a2e14743cb85870e0601ec00585190f360fec13b82710d5a112c627871c8d5b146428b879b0a361e643ca84870a3a1e5c2c38703083223ac47c840f18b5161e03d800b07fe0fec2c3841505120b622c3c5870d5a23e447584270f26316e28d851918ab11f424b479387f60fd462a46ad8a2e146c3cc85190f360fec1fa8485090e1e54142835c8b0f01ec00585170a3a1e5c28c879b07fe0fec1fa844b18b61c742c386730d5a0c0416c802f009a10543678c5d0f2a31343c98c52989b01ec00585170a361e641fd827704e20e5c6264c538a32145c3cd8229077e041428d87990a1a314a62ec5190a2e1e6c11483bf020a146c3cc850d090e0e44629c4cb18ba18ba356c5170a3a1e5c28c879b08961c7462d807b0016146c3cc850d07f60fd413b827104d609ec1428795090e0e441db8c61082a132c31785350bc20d3406586ad011a314a630c07b0016316613a827102a101ee28b851b0f3214743cb827504e201ec20a84190e0631640a84c5f8a6a173c1794c578a2e14743cb85190f361124413803918ad316628b851d0f2e146c3cc807b083200843814c57987e1b3a165c27504d605f203dc5170a3a1e5c28c879b07fe0fd403d844b08921c743c88c5b18ae3164180802f008e013433986cf020a069c1df82290596153462ec5350ada038a62dc5170a361e641fd827704e207fc62f8c4c98af145c28d87990f2a0e4428c879b090e14743cb807b08921e44225871d0a1a09d413584cb0c6214dc2a78c5b0b0e19cc0d38c5698b7145c28d87990f2a0e4428c879b090e143426586310a6e153c28e879700f611243c8844b0e3a09d41358c5b18af05f4165c02f008e19cc0828c5680f7145c28d87990a3a1e5c28c879b0a1a201447582c90596316c03d86170a6e18c462f8c5d0f2a121c1c884ca98bb145c28d8799100a317c47582c90596233446f82ab067a31741c6829d050216ee5e985ba98bf07f40ff8703004e1ab262ec80511d60b2416585170a3a1e5c62d807b0c2e14dc318851b0f3214341fd83f509961e4e242835c80f7145c28e87970a1a0ffc1fa83ed08e60c8418e83250f221e4c339830100f60c6262dc1a5034e1c0c012867298b3145c28e87970a321e6c14287910892201416588ea98af0c9403c4c55850a0d52112c22509f1314e367804d01d1314611483bf099613e431786450c85313e2c38673001a313606586ac8b0f0ffc13b8275008e0222088c8971192161c0884c4b8b0a30562f385b68f07076c3c145878b0e30541414c4980a20652377c3bf0452038a1e8c79307a21bba623c27f188b10142d88c438c7617d2620c82702d2226261fc3f504ee09ac0744c3d905a145c13a826b114605cc0b4871c987723dc0c288bc8bb70cec295c0010bb6183c2954c39843e034a61bc3ff07f6001c00182d88a7f18ec29f45bd97c6048a2c8c5910b7a0a7261ac1d5022d217e084822d047a09e223bc51d08ed217642f885d04f12ece2028bb302c130ce2368466986304b40a34c2f8a7617ca616c5370c6130ae32285e08c93192c324455b8c7a156a26ac3a109a9205640b881504f106c60d8822f02e522ae45588af04f130a608580c907f609e2431c47f0819031608580c490c321844318278980b120c20640c9821603222c5cc050b150da61b4836307c9140e28785028c3319142b645a984b6186430d85a88a2b144428a8452984f191430a45d98bb23096312863e9847120420646078c76181a610cbe3023d17de2fb84048f8716342aec60f0ab91ef628e85190a2e1f0c22e87bc8ecf14645e78766983f09d41328190983b09d4135800702f93036606829a8b87179c2e145338b220cec29985de983700b40c1816498332f642c44c178a66166a60ac5330b71304e2968598982314cc2c84c0f8b220a7c2dec5330b89149629285bd053d30362e185e70b1d302e295800098130a7c19d8c078b7a301631e85d698070a0c600c5b10a42147e28f800097ff10d42024bfd868a2faa5fdc5330b0d2fe621e8bba97ef2ed40af4bf597b2164a5f9cbd30ba9155631d855497e30d244384bef8bce17722fdc5fb08092fb62468beb880a0ce42fdc5fb17d3183c2ed4be7858210a25f2c11d17c710142c5863d0bed2f860c5812297bf241c1a288d497bb023c4394bdb8bf610125ecc63b0af92f5e5da816297a312a43c04bcf8a3a14645e88bce8a4f149c0004bd583ba048a5e9c63b0b612f4628e8519089a113c3be4bc39786162a5e7c71708921c4a5e6c4050bfa14b6297852d00012f2e000857d0c76147a5e4c16b11412f1e14f8bc58b7a2f0e29285238a4600025e0c405053e2efe2fb8bbd8c7a16f25ddc405176605922cbc6250b2d14a62948bb98bf210125dbc4b703e60e023e9c44d089e1f4a5dac4051767165c5d8c6250bf12ebe31e858a975b0ffc1fd82a1059d) (ReplayFast.packedGroup 6 0x1e2c00e86bb072e07fc05f800b01121a04006870d0a1a09d4138826b03b605442428415099500761fd827704e2031c28b851b0a3a1f5c00f81fd003a1c3200fc5170a3a01bc3c580710f9a145c28e850d0c5e146c3eb838d07f609dc138826b0196007c0ed84850995007613b827107f6007406540718a2e14742d285190fb208a4080851b0fae143405680af0de6011c0fc823704b6145c28e806f0f1615dc080804307fe09dc13a80710d02021402880ec80e3010c28e85170346067c38681b10ea901be2d285770ac6146428b851d0fb208a408080430a361f5c28683ff04ee09d40fd82210d76089c1f1838d072a1f343d486d5015a02bc3798047046e096c0798051010a1a04038851d0a2e0fec1388253034601bc38680f3004e1bcc05680c880e3145c28e851b0fae089c1ca87a9071a1f341f1856304421aec0fd85a50aee14643ec82290202010c2868813015a02bc3798047046e096c07981a300e21c3401387e6844f145c28e851b0fae158c11086bb03f614643ec84890c5e14341fd827704e2132c065801f803e007431c422183f604041cb808b0179067628d851703e2066e24084b8819b18cc2b240438a2e146c28e87d70e061aec003819b090a07fc1cb850d04ea000c138861502a2105426586310a6e169c316853d0b3e089c06686f30e3a04640218047013a08dc0f0419b8a32145c28e87d90a361f5c1fd83f504e209ac29740cd8a2e147400387030d7614643ec851b0fae0fec1fa827104d614bc3c1847d090a145c28d851d0fae1c0c35d81ff072e143413a8271000618540a88415099618bc31885350a6e15b42d380430396145c28e87030d76040c01785190fb2033437786d880871c7428b851b0a3a1f5c38186bb03fe040c28c87d90a1a06ec09287a30efe0884119825b033a066c34080430ea9185600187030a3a146c30a8c37081e10aa3c1c47d0a3614641fd83f50096126420983548e3b145c28e87030d7614643ec851b0fae0fec1fa827504e209ac0018007028e185461b842b081e14be1ae81db0f8e14bc3c547098206030403c85650c66153a383c18911811c0e1fd827704e2000c06546d584ee09c41fd80c68c8f08a407242258912089231cc51d0a2e18e420b86468c73147428b86390f511b3e1f280770bde14e629c85508d6b192c2ba46238c7a188a356c0870b6d185e46f836b11f516de28e85190a2e16dc30b87d88cff102c24b467381121a02323c41d0e1918e620c87068c2f11343ad45b78a3a145c2db46158a3a146c21885170fae1aec38687a9083a004440045b78892113c3aa453b8a3a146c1ff83fb05a210a2297c48917b9126e625811487a3147428d814508550bd605c886e82e3185428b85190f6a14743d8851b07ea09dc13a826b02e20bd40be87330896209c40280e90daa00dc33f8019003610c217ac1710c2a105428d85170f6614643da851d0f6214341fd827704e200bc001849b100a1f74065844b0d6a1ccc1cb81ff0086132c33f8639034e0c9403c853b0aa505c630a84150a36145c3d985190f6a14743d8850d07f609dc138826b001618d406586b5072e07fc0b8867f0086010439986d5089621bc628808b090a0f420b8c51b0a2e1ecc13b827100160fec31a80cb0d6a07fc1cb8007005e185417a84150a321ed428e87b1034e0c940078171010e1cca0b8c50d089605c423988cd0c2e09fc29b85b70c6214bc26585850912045231ac2750a2e14643da851d0f6209ac0be87330896310217ac00b0a2e0ffc1fd827704ea09c431a808905e918d628d85170f6607f4097800b0c2a105428c87b50a3a1ec428683fb04ee09c413580cb0d6a10ac1cb800d081e19fc0ed804300821e1439986d50912112c6284615810e145c28d87b30a321ed428e87b104ea09c4399844b11d6105c20c87a70e1200840a845cb977e10122cec3b109e5089e28d851907f60fd40d0c355009505c60d0844b044e05c42398c270b39161e62282828a9b17d4202449f868e232217ac67f001a0bd224dc51b0a2e1ecc28c87b504e209ac242848907a3076c3c243bb8ada19142b142f581961ad2088c27104d612140ed408784ea09ac0ba405d89960af431a804d8c36172a025c49f0812126a023c04700960fec1fa8356808f011c207851b0a3a01742144047890a012c19e85170a3a1e5c28d879900ba1e3c20b83950a321e6c1ff83f511d6112c224871d0f22021c180802f008e013433986cf18a607f40fd8110810f145c28e87970a321e6c28d879900ba1e3c20b88eb08921e4417e85170a3a1e5c28d879900ba1e3c20b85190f3623ac22582cb0e39012e28b851d0f2e146c3cc805d0f1e105c28c879b0f2a121c0258007183a30f438e82f5089623aa025c5190a2e1e6c28d87990f2a121c28e879700ba1e3c20b83ff07ea09c413580870f220c04017804b05ea23e4225871d008e013433986cf18ba07ec3c1404b87ea0ffc28b85190f3614743cb805d0f1e021c3c883010a361e6420b88eb0896012c38e42f58a3a146c2078428810f112413e88cc80bb145c28d87990a3a1e5c28c879b0b0e1e44224805d0f2a121c47c806100f723341a3886e80c3146c28c841318a901761ff807b00160fec02e82d7082a1ab413d85170a3a1e5c2c38791064214643cd84490776146c3cc850d04e209ac3c9802f05ea)) (q (ReplayFast.packedGroup 6 0x4820fdc76309ba1df20d8c4fd08d101e628d851700f206c425284a30ebd06c628b851b00f2011c2538774834f03d403541a388d2067e31e860a82fb303c09141118bfe1012079c4e109be003a074c517001e1de426f876481c31c4c22d87108193118422f801c81831ebc3d6844b0e5502be2028bbf053502ae1ec850a80f31d845e8877280c3119420c84ac80bb0b4c1fc82d4804f03c42ba864b0a9615ac03b825901c5009619683c10805008608480e8803f1ad42b0401184d20fdc13b84ed09f5003e008800f00060082008c00f0022146428b827504d605cc00f875b114605a4416400f8022146428b851b0fb609dc1ff83fb07ea09d4138826b000a001c074808903b6032c36d86830f1a1af404588730fda122c00787c905161eaa011c5910241008600885190a2e09dc1fd83f504e209ac0ed80cb003e0d743c686bd10e6023c3e4401f8022146428b851b0fb60fec1fa827104d6076c1ae878d09161f22008c0210a32146c1fd83f5003e00441458060803f11f41aa84968023146c00880210a3a10a2008c5190a2e146c3ed801d04ee0fec1fa827104d60044074801f01961af401187ab082e200400780410d05008e13b826b07ea004461b80e8803f09ac1fa82770022000c07440118a2e146428d87db003a0ffc1fd8011003e0b6402e401f8022145c28c86db0a361f6c00e83fb07ea002c01381ff072e008c20b84190f561c3c012801f0d0600bc0d383250e1202341aa87c88047004401140278022146428b851b0fb6007435e8079004e1c3c20c802280f3145c28c80110a361f6c00e805d8f56105c011c5190a2e0fec1fa835501921f22008c5170a321b6c08084850a361f6c00e850d04ee0fec138827b00461eac1918417072a0044005805d057a09440fc81ff0b8e17343cd86bd0c9617c406385750c6e026c05780ab09861f4437a836701dd004600e85190a2e146c3ed841704ee0fec13a82710196200435e801102a21c3a011c27b0a2e146436d84850a361f6c00e850d04ee0fec138802301961af400f81ff072e00bc17e87b506420ef462c870f0832132c31786450b9e0bc2011c5190a2e146c3ed802303fa07fc38780270d79008e161800b090a146428b851b0fb6007428683fb07da008c35e839701e6106438780250d06069c19280c1098e12841bf87d100f21ed414287c9011a0384435407982020ef401c80790aa615442d7861b0be6159c1f28371017d030600e8325034e146428b851b0fb60e5c08086310c6e18cc2f8854f0ad201e40608039011a1ed414287c881e7146428b851b0fb6008c35e83970586002c0808485003a14341fd83ed10da132c04686310c6e1f2431985f1050a17b42b487b5017e0c841de809b06d20e043e840238586002c0808021090a146428b851b0fb600742868023004e1a0c38781a7064a106446d80e111e2131423c8631092e18cc142854f0f6a00e403c40e18a32145c1fd83ed09420dac1bf87d080bb0c8c20b839500b9008620784130a32145c28d87db003a0ffc1fd83f506aa1f24064841708321eac387802105b1032624f886c815b11e4042c40f081900f60b58896803f0b2c28b83ff07ea09dc13a826b01d202140b8801f00760224002803c803f007c0b84085810a104c28d851908fa0a4424b403d8b6e21bc28b83fb07ea0d5446683470dae00f43a0408587fe0fd418040718be215ca037c4130819010e20c81fd0b5211ca01dc03b0cbe00f4335403b807200ec363401d8a3a145c1fa827704d6010c00e80e90db1007e2db8826803b007404d85190a2e14743ec8229077e146c3eb83fb04ee09c400f800b00de1f1c0388391020207fc04680c107760382037c01f07f60fd40028354803f147428b801f00de1f1a00fc5170a3614743eb827504ca09ac138801d013630a435d81ff072e0ffc13b804301121a0428c87d904520efc080850d07f6121c046801f01c214d42b785630c5e14dc06084cb0bc6003c20a834d0f5209ec16c406f867a145c28e827504ca09ac138801d013630a435d83ff04ee010c0448681010a02b43d4800f0fce00e419c86350baa01bc29087fb0b620a0a056c3fb07ea0a2c1aa4085803a026c28b851d07f60fb413b8265010a0f2c1e683c90f7e1bcc3e680fb06260e02042c3a501ba03641d2801d01360374021851d0a2e0fec1f6827704e2099406a80fb018e021435d808b011a1e2c3e381bb037e011c05087cd0a36145c1ff83fb07ea0fb425c838706260b94152828b0601021600e809b0086147428b83fb04ee09c4063880f0d76145c28d851d0fae07fc1cb85190fb208a41df8101008614341ff827704ea03842b685350ac617ac06083e5001601d43394071818e1aea037c51d0a2e001414482910f521f1c0378070803b010c28e851704ea09c4135826502fa1d5400e808502d62052042c01d0a2e1474021826b04ea05f4042401d8a2e147400e85350c8614643ec8229077e146c3eb850d044a13e4088878a810b05b43aa40718a2e14741ff827504ee010c044868107f609c406587ed001e1aea00fc5170a3a0ffc13a82770086022434085e10ada14643ec83bf0202146c3eb83f5090e0e440378647069a00e413d801e80df147428b83fb04ee09c404680cb0d75007e1808634803b145c28e81010086146c3eb83ff04ee09d42b1862f00de) (ReplayFast.packedGroup 6 0x103c484407b874a011c03cc4350812146c28b84b706be0892023c0470b3a23f2023c07b110e0f3426c8409079623ec27e807906be185c15483130e32011c0ee81ef117a2f8c5f0404786be146c28b827504d6011c05a84a70e0605d4383875880f3102403d888700f20f2e28d851703e612e203cc3cd081223ec27e80790396077412cc645096101e61f683fb00f6221c26c83cd11f613f403c837f080e085412c83a505d617dc1818313033e11a40c4871880f323ec13a82650bee188c25881dd0466065438c818900f101ee204851b0a2e0fec1f6809b0e720f2c1c188fb0b3a23f41e684fd001e1f3c5ed8be9066e121c47c841300f5167620484070a32145c2ce43cb8812146c28b84b90796077447e83cd033a22f42fb8baf1876048a39cc51b0a2e0d7c1b784b711f51cd61b782248e3b2f6408b47199092216442a84fd003a003c23684f7108a103c428471382ea013a388cbd305051c3e46f88cd0562201230bc3bd0c2d066e28d851703351c361b8884c8e1309d4138826b04ca23f40b588aa8e0f31040b5816d102d1bfe27e88fe895713f425546fd8bca115a37dc135023d1be6609862e8def075408a46f5868a0d2443346f3826a044c60c811e8ddf047c302cc110c091b6e0ee81cd038d1b6628e85190dee10643a946d78aea0a7a057c2af015d1b5660a84588d8f10f43174227844e0592321c3030626190c0d846bd891a0cb235dc3450a8d1a0e0c5811e8bdf17bc1404681988a0a02339c51d0a2e1bfc37e845b0df519ae0c2811e83f7147428c81fa8c67130447f42cb8c66147428d85170595197e60881228c970614091464788b61df2322c39717b5190e0c488508c7f23cc27e88f088b31164202463d868e21c231dcbc3024118e60c481851079038628e851701c118de015852c8c6b06145d946338192147428d85170ef6116c3c040e18c62038438c46318192147428b873508ba1ce2317c02b02c118b60b484728c4f0abc62341af835e11d2312c193032a06ac095461f88da18762f284548c3720fc42084028c2b0aac216460f80d6019c306c1ad011115660bf85588c170aac15346098162180e1ce80ca88c70dbc19b441f88da107c25184628c030c0c14f422f845e06a413c45ff8982108a2fec345092517ee1a28ab08b1b0e5c2c645f981620e741bf45f586d60a722f9c30306be0a8a2f8c3370bdf0aac1af82a68bdb0d7c14f4207840e131a2f5c27f0bd3312c08942bd857a01341f245e7926e30d449345e58c0e15322f1cbd90b991786600827e8bbb050c0f4812a8bb30cac23a45d388da108209fc13f0251039e06a810901ce100a2e8c349066d173e16082a48b9b04cc08945c9831205822dfc189176516de0ef81228b63060c09145af85820a9a2d6c5cb053916ae1cd84c68b530e9419d45a7882210322d2c1331841168e10a81dd0395167e0c181608b3705ac08b457d85660a722bdc12f0255151e2a384048aeb301c19b45738172029c2ae8c0a8adf03d4032456d868a0a0a122c3e5009a0aea07dc24501f515a60b5855e8acf0ac414e456586d60dbc5674563868a0d2454b4561965a0d1c550455f8276044a2acc1dd0259155e293851f0b2e2f640b181a5822e08540d24553825e04a22a8cbef0b09150e1a385428a9f044c0b0812f08f705fc094406f88f601ba257c5f70c4612ba2a5c345066d1526241821f0391151e5f783368a8b148c5de829c8a870cdc5f98282834b07340e440278202009a021c1a50085132628984c881c7040407140df8202037a072c10101c901de0828076817b040c05e40bf820602fa2a0c5f10af500062d180008a7b168c2a3453b8b46151229bc5e70abd14d62f385588a63179c2a1452f8c36174a294c61b0ba1148631985c88a1719142f245098c1e187a283c60f0aad1416312860889f718f430144f98c7a1502276c63b0c39139e31d8600880b17f420243e58bde0f92270c5ed07c9137e2f583e484b717a41f240ff8b56096a000c531000103be07f80ee81e303fc07840ed81fe03b21e5c441079502ae28b80aa89ab146c26a44d781921ef2044c10d011103ee08380fa88eb147423a40cb8216032a063c10b018d134e28d84d68997145c28544c78a36134a262c5170a11130e28b8506894b145c282449f8a3213ea23fc25b07ca30bc2d64473880a0bc42fa426181ea019a0ccc405176218320c9c19304c206621e8c3d10a7506c621d81b088c32ef42bf43bd8a36145c1fd83ed07790b5e00282d688bf146428b87b70f3a13743dc4277887613f413b43e389ee23ba169c0f505a603521e6c437087623da1e5c5190a2e0ec423f84f28783146c28b84b9096e07741af817c877f179c2a443bd89022edc25c42cf87fe0fec14382ce85a70b4c05843978c1e189a1cac43d18410d761ae8900871b23a41b5890a86e3060c3834369826e1be21b3c29f177a16521aec36b11c10cb608b8325880a310c2be432385fa16fa190c43b09ee2ffc2728c250bf10bf6312860c85e318ec2be811285ab0aac097843084ef139c294863e84431c0c13b83ff04ea0882169c703187d0a461b5829085971f043b4845d0f750b0e1b68bc685230db4446428b8b860a7a12cc4e70bb20cea119c0f5016d08a607a80da844f166c27385a30c8108962fd833a8443005c04441ff8bce177419d41fd97c6))) (q (q (ReplayFast.packedGroup 6 0x222c0d380f505c2035201cc0c104fa10dc13a826b02ea2f240b885190e620fec1fa8039000e233c438834706aa1cfa01cc51907fe09d441582ef119e0cd400286c5011200e433441998182085413e80f3179207240e6827104d622840ed803d0a36146424b833d022e154419c417185da1bf2060c03d081a09f406080f30332136c00e844b02e20b7413e843704ea09ac0ba863117ed066613e80c101e610dc13a826503320a440c880e105ba1d9c0b38bf68523066413e80c101e60674147c27d001e13f421b804717ed066613e800f09fa10dc28e851907f60fb40bf818508ba062406484d70332067442a831311ca04b40f7838705221f2a0ccc51b0a2e231414784b706260d7c5e088b281c3135c20f40c184ea09940cc819d0322146c28b84b903ba12dc1af803d081a09ac0ba80c101c205ac44881850a66048a0ccc27d007a10341b884fd086e146c28c827504d6229c0ba8047018218c40cc84f709ba241c0af84990b26073438e41998a32066439b43718a2e09d4135801d001e05c40ba844b05be1d3a0fdc1fb0039030616e82e101810d7624d828084fb09d4138826b04ca22ac47e843906ba24240888bfb02d609f21aec47d11fa10e401e851b0a3212644578709039a0cb219ac3f504d6001c01043258a7215c20b8c6ad02e1030628e851901821cac3a684490e9503060b3851d0a321f4c06042e3826e047a167c03d07a2001c38342a182d6044a147c6390e190a3647d816d10610a1e5e585cc84fb30d443b40c18a3a146406041ff83de02c20d0c3250229066628e8519001e116c3a94153833206c203dc17f025230ea03cc3450501012e32284aa807b021c01e8153120206840258411082618cc476404b880e012c01e807b00f223dc21c851d119e0a1c0ff872d0e862f6c5f482e705d20a841d2872304fa0cd20ffc519007a101c02588f700f601e4143828d119e10e417382e9074a0a840ff851908921c9c5ed827d17d20cd2146c74708921ca2143c03d119e01ec17681fe834300f403d807911ee147428d85190eae1d44224828d007a23dc21c81a10a9a2f6403c851b0a3a1d4428c875708921cbc476828711421c9420d811282a701e401e88f70872147428d851902a61d5c3a884490e5e0b3c209828f114223fc35e873c859f00f447b815300f601e428d851d0ea214643ab8449051b233c0ffc54310e1068603c803d0a360fec1fa8411081e233c1a988ff068a1cf20a9c03d00f601e428c83fb07ea054c4768411081e233c1a988ff11420d1419b873f0baa122438e4153807a01ec03c88f70872054c20988ff0a8e105413a8271090e1b640ce814882a700f4467863d007a233c47b843900f2228420a81530342107423941a1880e00f446784090a2e146c25b807b00f223dc21c851d0e460a045d685b30b6a14145f48455066a0bb41d282e282a7105c20c85e9050101ee01e88f71792101c025803d06be102428b851b096e24041548313109a00b447b84390a3201ec25186ad02e22ee416d859709e61d3c0b180f3120901ee025827504ca0d7c01e851b05520c4c0ca884d054e0aac47b84390e2a0dc42a6812909ce04bc213842311d9012e1de803d0a3a23dc21c807b07f60fb41bf835d0a9a2f4c025874308921ca40a98411081e233c2b688fe82a7146c3a2851d0e8623b416784170e4101ee01e8079077a14641fd83ed06fe0d743a34079807a012e5e488f6808f068447d403d809601ec0238435080e00f423680791772141417e8c2508a20bb417482e706060e94233815309c901e603d8047007a11b400e84fd009601e40d0c16b114d01e6236801d09b601e201ec07b0096011c204851b0a2e00f4208840f0342112c27b844f003a234427e8907096e0d7c14641a180f6003c27e83f5007a103c1fd841106a6012c02384350a3a14640d0890711aa0d143e2854d089a1c420d0c3bd008e10d420485170a3612e40ee803d03fe067408883e30342197a0ffc19d034207fc60f841f801e147428c86470ed507fe0d083f5081e0fec20883530a3209d41328313032e1bd43b741a189ae0c4c31c403d809600f4023404b80f6011c0ff86ad009601ec02381ff001e13dc35684090a2e146c0d084b706be104420788d1051b150c43941ff834201ec0238435051a07fc26d86fc83ff146c28b8409096e0d7c21a81ff0c390f8e45b840f11850a3613a826b02ea101c17682e70342011c0ce83bd183e0c4c31c8bce83ff07fc22c41a180f6011c14686ad09fa10d428c83fb07ea09d413581a1120e13dc16a841111aa0d4c1a281750e7d0b5621a88f108da179422941a18a3614641fd83f50826229c19681cd03410a3621a851d0a360a3427e800f09ee012c208840f11a2228c2a68bd917a6044c16a827e8097007423684350a3614641c684131192225c2a68bd917a6045c14181cd067a012a1c6c01d001e11b41f1428d886a153430f860711e2115c20784f7120d01ee20485170a32101c03d84f3008e09d413582e905da1c241c6817505190e3621a841107190a3628b85190812101c03d84f3008e0ba41768709086a0a34207838d8c3e23ca146c8d90a3a145c1fd83f512120d4c1a287410e761b54141407b80f60e9402384350b3a242c2a685f717b6139c0cf8be906760ce41af838d054e0aa414682ab0606236420f834511e6) (ReplayFast.packedGroup 6 0xb3e08581090d12041c36080b10d9a027440842cb8212041c360810d0cba019416986c8851b001400387e504c609cc1378269102a0b2c0978133051a2062165c005000e1f9440682cb01720b3a169c05710150b3e0038811000a09ec142c19d05090b2e00280070fca0ff41f7826f021a041c08482730216194c34d8693028e0674408801509f2148c029880b00ce019406a81250d56028c358829185c20b6c1108380851b001c131827304de09a440a811908020a3409d882308220a3e23a842c851b2034085869b034302e40d0428584de041c084826904e6098c0858285000e20540a3880d0fca206409986c30d3602e404588110e02034c0dd80b0850b0ff4137810907ee09cc08588b10fee224c0a3886502661b0c34d808d006b0d543824033821a042401980350cb909f615c82af0ff909e6102812a84ef0824100812a84eb086c01c4021878600820bdc2c9054905de0bb826702f509c618482af053509ae1c483e907090996205812d0256071c0e5823f035608240ec8038845f0cdc112cbf30501088618982e684330db419b4217865e06ba0ccc345033107fe1ec84f1098500961ea802483f70f1c01040b586fa02d20fcc3df0989070629d85b8837f083c05841bd828a04a2055c4b5015500961cc802483432064408819d820e042c0ff419983320a0a0cdc02d000106665f9833882eb0db460441718266047c2f1858881e70f6c01e40e989060722073c4b3040d038621c862e81930eec05e40c18746134a04cc14303d604aa007c00f045d011e00780e6804b003c0124043801e217a01ec00f080500e60078278803b3004140400f801e110401e8c04801f00e423e8047001e09f41e680390816010c00e82150382120404c84f711f6030413b8153074a0c0c17540c182fe04b461d4099803a00e4240821504fa011c0078043079a102c01e851d0a3623e4483838d085209dc5dc85f705560e9417e8bbd05d60c0c321829b11c5007613e8047001e010c00e83cd007a147428d809911f2112c1c6842b025e04445fd81131145026613e8047001e010c04c80f3079a00e413a826509ee120447d80c10192064407088eb0982054c025830306be0aa430b40e1807a147428d842b025e049444c81c3039a0682064c27d008e003c02184f7079a00e4205803d0a3a146c28b83fb07ea1e0424384c102a61dc4475830306a610a414282e68183011c007827d09ee00e424088fb079a145c1fd83ed02fe30ec09681bd03de0e0c443836f17da1e1a021c04311ed0266023800f003a145c13a826b013223e422581750e3d026628d8517008e1e9400783fb07ea121c1ab879e808f00e42408046810f0bb403dc30305cd011e13e83cd0072102c02388f71202021c23e809909ee01ec5dc83a50a0a0ba41768bc908ad021e0238039010e11f447f4087808e23dc13e83cd09ee15342768bf1091d01ee2518224808f09f401c84fd008e11f4483404784fa13f447d851d0a3213dc03d8087008e1d4a03dc27d0182085c10a84fd11f613dc28084ff079a00f428e851b0a3209d4135845d08de11c403d85f70a9a10ac5d784ed025e03240e181dd023a23140928175008e1c5a064c039090a23ec13e84f70fc61464286827504d607340de849309220e445ef834108fe001c0fc8179051a1c6a060c03904fa13f447d84f70a3a146406081bf01d21e82060c27d09fa23ec27b80c101920384074c45d051d038628e851b0a321f543c4848b0f89032601e851d0a3610a424288fb0072102c13e83fb07ea0d4c14282e9074a0c82060c27d09fa23ec02382d481331bfc483407b88da18fa021c4f711fd00e601c88f704fa145c04c804302fe30ec0c480c900f6067442488fb09fa04b403481ef0442006444386b705ea2012021c099007223dc13e843f0fc2145c286827504ca030410a8219042e072c0ee80e9032222f416581fb01c213743b6831d00862f92074c8f704fa0fec1f6819d03de23ec27e80e907060aa2074c01d110e23ec3f0851b0a2e14341fd83ed11be0e1c1b9845f0f9e1dd418e812500861c2a060c099007223dc13e843f018205942ca8593175e188c5ec80e9033a23ec27e8227074a05c4443827d0072067447d84fd03320774258835f06e60aa446f41998072071c09581cd025e045444c417184ea09940f7812d05a60652074c03d11ee147428d827504ca064445e82cb01d2221c1e581a711f6212427e8683003a04bc20c842b11d503a609181dd03be066c47d40c191ee09f421f827504ca00ac41380030182064445e880504ea09c444c8147026619ca060c27d033a23ec00388cd04ee10141d28c1505ca0bb413f82ab054a1c3a04cc03d081a0b8401c88f704fa146413a826b02ea026400784fd11f6067460f8c3b0eee1c5c0798170813300e401e840d113209ac13a817505c209f404c80c102e2307c61d821509ba03a20b8c039060623dc13e843f176a030445e8c3b1836054c424804706260f0446f40c18e0e0c0c47b843f04ea09c40ce88fb02a6062403d88490626000c1678150813309f421f80c1176a0262060c51701e613743a7409982be01ec0978472807309f401e851b0a3210dc060840d033200e427b88ff092e126419e81cd1792228443881170b0a160429a859702be058c0bf802d0056026404b884d1056037400188070172)) (q (ReplayFast.packedGroup 6 0x100408580b3102221f400182d10fde0ac401840bb8176023402c8072817700cc16d808b821a042413482730e2501ce015881e806704340838067074a00cc046800700e600bc04583fd0802000c16c800d01760a8c1af833b0baa2f6401688430fd2211c2b48838817709f4016884280670434084826904e60b7c0198713011900c6018800c815700ac408408b811602462078090814310dc202409188fa1032045c08b021a041c033808d805600b4405408b85ce0bb40868107074a001c0338073033200b4427407387fa0fbc20083f7005a186a038c35f055100ce086810700cd00c60868109006619dc01886d080b3043408380538626019a01ac2b1001900762668498801b0434084810b051a003432e8653003a023416a8678803b0434083800d0cc6042c32981090cba0a34131801d01460b5401a867910b60ee41c980b100a601c407783d301a6016433e40718aee15e430c80cd01ca095c05e4059896a07fa029c24f04a20324072403584de00d4134826304e6217400187eb001a0a34432805302662184097812902fe04e408681070cc6042c32980bb0fbe042432e80fd05aa19e41dc80590a4e0b3c2cb8223021e039403880ff046a057202cc109021a003432e828d003a0b5433c83b904c6041c331810b0ca6027433880df0ad61ad401680ab0cfa01561e9823b01e1014e08681070cc6042c329809d0ce209a4137827304c62174332808b028e0494032866d00b220d200ec10d020e198c0858653016619ec04f885a801b041c08480d5006a000c00e87eb00e60034134826f04e6098c42e828d10ca041c02986e1028e022c1fe83ef021a041c0858055024a02c4376885b01421bc401688350522019a02ac10d020e019437380551069014e432826904de09cc131885d021a041c084808b00a620d403380910bd6059c16d804e81230434084826904e60bb4389408b821a042428f85e117b20bb4142811280e7007408581090d120a3401a83fd07ee0d5435783b901be1864432833f020e034c10a80d5074a1a4c3ef80030fd603f41d88875087e022c02b805300e6089c1e984de8117041c084801d01aa0ec4069810b0d260fbc0868263106a019c04884c5065d007601a828d07fa0fbc086810708020fdc085808b0d26007402980e303c2186c08e806710fa0c4c463838106da1ac2071c10b01160a3418e407781c60c9403b40918216041c34982630ad61ad407883d30d6613c40fc401d820e042406980030292042c0848689023a0684048801c83430854137826904e6042c35481db08fa06ec0d088790fde0b2c097815118620454207817f0b0210342cb843302c90b2e085869b026604ac43d41a182161aac28f853f17b2068409782cf0fe204ac447813703be225416588a4859f147c5ec810d0212178408b82ed050b059c02741a1802a04543f841498fee224c0f0811d10fa147c29f8015025e04cc458812b03ba15cc1af82a7118e0dcc0f888d2823b042c0848689020e02c416a86af012206ec35440a3820e0522045c08b051a00d400187f701720a1443e408b806a0434084800301460684045808d050216e45fd811702ce013c08e800d021a041c084819b0fd2019c16d80d4859709bc1348481038e076c14cc40f099a10ba0d0c03500060474006828d03420ff408483f703c206ec365808f06aa1b4a0f0c1070212034a0d0c109020e1b0408580b10d9a02743f7411d814609bc083810904e60c841ab86c10d86051c08c811d024a1b3404e81f7046e078428f85a10a82014c076419d88fa071a08ec109020e1b0408680650d92015c3f480b9033a20da051c26f021a041c084827302161fc405c800d10f202c405186c10d86051c0928065023a1b22051c10b020e1fc405c887901620034137810d04e6022c05187010dd6051c09280650eba047602b88388147042c08380b1021206ec0694035851a09bc0868107021209a4139826310360a6401a86630d820d4c169880c806b041c0848335101a0a640868109006a197433a80a3011619c40dd866e806b203414c828d103609bc134827304c60bd41a981a1103200d416781dd023a0d742c441a185320d4c406828d103609bc086826904e6098c08581a10fca00a440a83210596049416741a1823220340d0829886bb20541abcbd317b20a04047811486a70434085812f001a00a43f242998216042414c86888683041c0848335842a034a197c23b0d650a66086810b006a028c3558653020e1a4c17a86a3024a00a41468008814700d40ee857b0216041c0ee80b110220a3440d826f021a09a41398263102a203419086530d26028c16a86af012204542bf8585177a14b4029829910150c86046808b06b90a66086810700ce0c0c14c8313103d00d601a880c85eb043408382f4806b00d4085828d10360c7616a83470d5d0b561fe83f706a9052608480d4806b0524086810b00521f9414683fd07ee023416a800d00690b561fe810d07ee0d5433c414990320fbc137810704d209cc131810b101a0b540ee80b11022077c4178481038e072c0a481db015a133425c82e189de131216ac12f021a041c08582d50ca61a4c17082f582fe015c032880a85c30a3440d826f04d209cc1318815023a163c2c48c1517b20a04048811485ab04bc146881b04de09a4139826305a70234045835d1029) (q (ReplayFast.packedGroup 6 0x1624408887d000600d43f7401f803e03b2006c02f07fa1004003800c845f0d1c117459f826604522c8c5910245162e5e1811e8af7162c2bd88b48b1704cc09b88948b13028c083810b0b1616222cec189105116560b68846806b0ff4200829505a200d22c9c16917ad162e1af80b28b130e9401885da80df110403745838312054a2c0c3a50bb515fe21e85c88af704ec09b888e8af3212c21e81628aeb060c08f404787fa0fbc0838401008d15c624081c68adb1044217450b87b60e0a26fc1f1035704ac0d5812c899704f40c681288947090c11f825f04ba076c23e81ca8757137c28583aa8473128c26540f1847203c22b5c02b0a45158e23e81c889bb0bbc26e456183de04aa195c32b035d157e0f980b68aa72b545a68373166d150e2a18b5f06922a9a2a1c3470bf515060f2820b016114fe135838307320a9229dc481039514e61a38a9e8a670d1c5154525809207ea25bc40f096d0076207801c87c710e41f1451d830a10f42de451b874a146610a80da8a2f10f42df450d828a04aa25bc17b059212da274c3130549007623c801c886b13a421a407b8b8601ea284c43d02d20cb2277c3030dad10d65de8baf053613bc08f42578bbe16e41a2825685d311041744103972a10d45cc4101855612fc21740958202040c04a450186da151a27fcb6f05de27d227dc42f036e11d227cc36b066d13d621f8bcc89e710fc21e8b9a89e30f7425244ef825e1852126c24d0995121621e8484896710ec25944e988d6119a26ec02b1805136e05c80a6893b11e424e44d9831205921c4c3450711135e0c28bba84fb305413e449789ea125a269c347065d13261ee84c4893b133424e8499078a0d52261c313055112de26681a1085e06dc2ec42d58b6e0dbc16a44b58c0e114a259cbdb072e07d2255c175065d129e23c849c89471104431449d899a127224dc345065d124e26684b6891308f401e83ad875a0b92243c441180912162fb81df175e192a239c31302f511c625f84f5093111be204837d0975116621c845888af10e422b445f8172025a077c0ef0ba50c5e1bd831705510ba61d882e888b70d1c1fd8ac682a710ec0a9445982d6153a22bc16b0b7d009602c802488ab177c2dc838888a30d1c227cc1517de0e22110c34704421122197c36f0a8d0886155832e804b088418982a5004a0aa2226c0eb014911261a38680888f0d1c2a34445978a0a72221c5c3053910de0b6841c88630c0c2f6442782fe0382212c3450431108e0158bcc88430d1c1a289ce883f0d2410c441d8872058a20dc46d026e1bbc2104419886a2f32087c34b03aa043a20bc59902c510560168bcc80f70bb403d829a880704d408a42f585ea10121ffc439087a2e221fdc02d07810eee0b58c3485eb0db42e18bef05ea0eea1fac4f70bf90fb62e285df05fd0f8e21e843f17490f66094812d040605421e9c3d3086a10ec5a443d3968a10dc5a743d18abe05ac5bf40c9817207541a4813b012e032437b438d8abe0e3413f43cd85620f2e1a3828087270ac41a38392878f0ac414d43c38b960eea1e0c43d17990ef61a582d383aa0b4a0e0c439179900561a3813b01720ae413e81c100290eee1b6829e87730d141a38abe80670db4019821887470d242a34393850216ec14e438d889a108214ec36d05390e262f88280870f11ac218422584320ac41124385887e1532169c4f709260b4c3104377855e1a021b8c43d02210d7618182a88523172c2b3423d85f20a420f4c23d06b903fe5fd817f0aa60452079c2eb01fe03ca0dfc1e9037e04aa1aec23f0259031e10280c686b710d4202435982fe049a141c24b0989095e141825706710b4e5fd859a81cf0b4c164817b028a0c34094812b035e039c218435783de071a1a9c42509750d460f881c6869f061437d431d887a0c7219fc4c9091d0cd61588280865f0b641534327880a151c60a85ee864b0dac2a34321858e0ddc153431d887229ea17fc29f05eb0c0c2d482ea85bf30840888bcd17f6055408942d986be151a16ac58b066d0b4e16482a6859f0df415342a386b60fc41ac410f859e0a8c14185b90b6a2fec284810f022d0a8e2238443022e0a8c24942cf97b604442c3850917f6124c227811685970db409c42a38a12160a148c2ff0079009601282ea851b10fc21c8a7e84eb2fac2c38257874a095a113c345068e28b205ec4350179012e21d804a829b08f413a414b829a09b40a540e182da0382109c241044d030610980c081cf0e6c07342858bea0dac2ba427d85720a0212bc2ed05d109460e5823b8456076a11ac48103e6071a113c4f107b21312111cc5f09bd086e2768492840310f431a41499772165c0a441ff89d2169a0fac4fd09610036168800c8377043408381988343103c2668428833305fc032417d86d617420bac5630ac1059e10d81c8829300b42cf4139855e16b208ec34f06a200f2087c445092503fe174832705d503be27d857e81cb10f420240e3839208040e540df868e0ce2066c4350a9903262838582817b2ee417e8c3281770b04208842c806714942eb40318062001c046802b021a00c400380bb052a00cc18183fd07de041c085806502fe02f405980b106be0dfc0ee81f502fa206205ec02b0062001c05d803306060e940ba881080630e9401982db017600ac1818c0906be0db414a83fd020e) (ReplayFast.packedGroup 6 0x117613f840488971444289848e870305a4143427784ee071a0a1c40b080e17740a184cf09760f742178399070110de09b866a841f083c06242798dee15442e8420f841e09e2218cc0b0a0e117a214c02d17f1105e27d842884ef09dc0e54401814e1f0c09143f78276045207ec02b01f90fbe207849c874300b428b41f7874207da01ac3eb006906ee20881ba87c311e42494253881e094a116c43d04590d46016857e849b12041a8407787c20932013c077004d0f7625d83dd09710f6601589c887af00b401589a6879f0cc430643c58492090c0584329865205a40b589b4801b00f41ea800c876f0dd401e411d823a24d21cdc34706490c8e09b8b3e81e303c40b4816b1395042e085836f06da2daa08ec13314b90436086832302390de61808983026a25ca1b1c3090b05098e0f98481006e098c206434183ae076401c4329935605b452641ff89d607fa13fcc1517de0e2203dc2af0c4e01ec202426583ba09fa0d8c26503610c8e099813b15550c66546836b15250c2e1858a91068e2bb2185c349068a2a2a180c963164e04dc58a410d928e043449f41d383a611fa170cb1516320abc58b41b7948e04cc4964141836e05044bc41b7826604d44cc41a1973e0d24562418b846214920a3c4cd080e068421781b7028d02f60c580bc848312ec25c8241099109de11581e9035609dc01c42db86520ccc03342d7881212ec24a81c685370c3c1734281854e142c152427f839a0672139c5230ab60292137c2af0be9032e11980b106f2032a134c1a7086208ca132c323053d098e20582a9097a0f7c12082e084bb10ec202425b8742131a129c4cd08f2129c1e28498849f14ac19b4127831a049a116c02d09b107ee06d80d5045a07ea11ec1850d8d084607580d4810f170c60a829b010e09fa102c1ef0259003e0e480e3001d07de1fc839b054e0c620f0c25d04ce06520ddc2c10b9e16bc19083db061a01cc01e82fb052502ee2088be7017608442d585ae83530b5c1494125824a10b205fc09d03ee02fa0ccc4070cfd01de129824f00ed065e0cb8b3502da27920cbc16b02d2283a0bcc1ef02e7103c23e8057081903be09d80ef0ad1053e2e585f4829b305c1b8414196e204ec58e413d81ea02c208fc52f0615047654a81371535043609a894082172b741b58ae082130d1c54a41078266162a07ec1690df103ce08b8c4b050103c654e816d138103b60d4819081af082c06240b387ae0aa2051c0f5016502860b48116813f04f40a08038811b303c08f400d801a03ca045c00d091101d6006823c80e7003408e4059801a053202bc00d04c9003e006800e807b003401e4039801a00e201bc1f30a7500d607c860e806303d4119801181660814065400d801a001c01a80310a5a1664083810900220e9406b8215006e028401b810d020e014c018852d0b3201640b180570b29016621e843911e9015e018852d0b322eec0b1818902da23d201bc031020e04244128439006a004440f83a5006e035c10a8588806b00d41b680310b02028a008c011006300c40514037801a001c02c880a802301cc008800d020e04242938597000e207c0698c39042a239c21f816302da2372008c35f0022015c02c800d006a027c002835f04e6098c0cb85af001a0424003810701aa034c109840104e611dc137814f021a041c0848269011605cc33086df0dca1afc37180370db9015e00685af00b20034002827304c606541ec4011820e04240698215001a0424086800700b2042c0028035020e03f41398263032a02341d8821300221a34342864d0d0e143c1e7805700021fa442b80f11016177c320807506c610fc27286b506720edc12d401184260ec41398263032a08540068007020e09a4200810b002205e423a819901da1a5c34786910d3200de01b845d10510666200827308ea043408586570c9e196c328865908ba112c47a40ed84d20034003827302f2098c0ca810b01da00dc34e852700ae165c2bc40ed801a001c405805707c62eea046c00d02120434003810704d209cc08586550d2a1a2c353817900ae03b43504073811a003400380730bb50236006800700b202342ed40ed806e202a050c43711b9022e2bd87ff0fe204d43f9403b887a135a006c03b01160bb408381091872078406a821500620b6c07680030bc20aac15280a105620034401816b0fe103b601d840107ee0c02050c08b00760bb443483471805022e083810901aa232c018852d0762028446b403b85d200ea023c43b179900ee1a08047007600ac0768bba807703b40bf808b008e0fbc13184c5033206240c28857107604b40f8885309fa00bc086810904d209cc0b98839007605a4399419982fe212c0c188bf025204bc316889c8117011c1a0810d020e03b40cc808a81db10f421f8902811700ac5dd40478682041c084859d011620cc405843f03762eec01880d4801b011c0018031001a03b4158852d082e2022076c0ed11cd105e21f84168b3b0d04086810904d209cc389802d106610fc2c4c52d0b3216740b243fd86da176a076c43f17ad02ae10a81cd0ac500d62c4803501561624444858907fa20dc0c4858901d91686296859901c10ff62c4810d020e01940bf80ed806a03b440840358b1200bc00380351102016441b8889031210f40168879110a05ac5d940ed8a5a16640708884806b))))) (q (q (q (ReplayFast.packedGroup 6 0x93c2ed82ab067a0e9423d414b96422d340c28139830600ac296859909f5033606c80050682052c0668b4307ba25c2066c0cd084604e20b6c1dd00ad033600281f30826001c23e83dd12d6244c4b4836b08da03340b685470096181c195845283e710145f783dd127e05f44b6414b969a052c0c1c00713d9052e0158419168d016e02d80d907a504de0e684bf092104260f3856c80b7042402d81370006108c4f34137966604dc593814b12cd032e11a81f301ea1504065414b85621a041a38a9a826f00144b38b3f026e292c0c281111822048c0ee814b039612045a08323000e00820a5c215007600ac09cc00713cd04de06c8b43061206140888153060212045a0405b80b62cdc09b8b2b055e04e41658bb9029e0d7c56a8597169a00dc0f982150466306c5274137826e00144b54137856604dc260817f0306293c20281fd0b86077414e826915a9016e02d811118222ee42cb8185086e259400184d913c902f65988b2f08562cb202dc05b017a052c0018271055e04e4165851d0d020d7c0ee834704662a1a138c42313c5052e2c68139059614741ca835f03ba04dc119894e80bb1834130405b817a03640c9818500ba016c240814b148e0f6c528414b861202bc5988363165d016e02d84eb0056000c4d5405b830a0c24016828b060213241af836b06da17141df827100b62cbc2728acc80bb052c02e858905660da205ec0bd000a036420d89710b22120423e896f12da10ae1b5842a8837061415984370836163c2e185f50afa0a745a3835f05c62b4a2c8c00509d600ac003891285c707cc11940bd800a061405e892b0566106c52640bd830a0c2417180bd12d116364b182b30a9d162e2bc89e28b1324ac18480af12c50b8652984fd14a10426084800708462782084c2e1162a04243404087810e1012288c423123d11ee0fd851087df07341f740e189ae0a8460b812f08f603820b1c16902c514fe1a38aa285530984154806701f214fa2c1c347156916060ea8aa68a9f0bc45938b290a9e2caa2bfc9d9122227442b489da8af7077413b4579805613aa2b6c1d7038d157e2448916864704441918c1115a210dc56a432383be121419181fc8aaf258c5958b31159a0dec54b44f193de08a44f4441d96562cc4566822989fa08a20d2cbb90222165c5fd81a50839131e25986db0a11130609b8c20892b13c41db82a888af033c027442b8982012a1efc4bb16050c3618682c50549096e12d842a82a306ac0a8812a84fb09f420243d5961212cc58142d797720bf426084fd009601841af860b0bfd07ae240849481130f7c044414383d6050a0fbc3e903ed02ce1ea80b2816b0b5c05a4231805a115a05dc0bb0462176413684c68aa30fdc088454f8cd618142e9403d806a00f229dc0031289004e05c801287030e044e4452f9406000c4c1415b9336000c50c4159826a05540ac815b0de50e060018946840304d431641078402041a143c02b07010806099815502b605640b8415781e20802083cbcd050e055c083452b89762e4a292c003124d145e5e185b68a270dc421e83008a231044149450f855617ca285c43d084508f60b6823c81470d7c05144d788720442145c3090516135a283c439168913ee0708b4685ff2fbc2e1836b05fd08de5dc8237022113ae0c2851d0b462fe2272c0eb0abd136e15581dd0b2113660708b3489af10f4264c58f0b320d9a25ec185097902f618480bc82bb08d401b81cd042a045c5fa815c897b10f407e43ff87fe2f321cac18507290a8621c82a0897710e424744a7887a125e0c285a4843f04bc3164023826a0acc10f86db00450cae25f833d092d0b260b48556850711e42668282827f063409f40e7828a06f407382c902f6103c195842c894b13340ed449d86e22eec5fd8499842a04540e681c286fb077425943538a82076a167c4810482072a131c48103e60df4167835304c5125601b81f30481124e09a8c20854315345ec82a0891f05ac2ab42d786fa07cc16b8262886b067c21a448982222fec09982e908ed11fe09a81fc88ef04cc0fe43dd8566053a141c4b907ba0a0c096437b86f607d2221c44306b50d0624081f104ed01c6094812b02fe07740a984b3060601c212fc4050b8608261b5856684070d042b14061825e04a4095817f03ba01820ffc479099a02b40a3856d04be080c10483dd097200740ff84c488df0b0416740b586fa02d4131446185de161a090c1330bee15345d78bd9024209942cf40ff8876054c07f811088530ae420d42378b2e30441b340bf831210a204ecaff05662bea00fc237013a007c05f43b787be1292171c2b3181a0b8a198c23f03210afe6088bd482a3054412f862484730afc18682a48113091c11c81f88023004405b4019836a0cc402280190111066624f819886f718a429b84da86f30dec1db42318582104420b4229830a11ba010c0f50452034c0e1823100410c066088c1706cd058621f816085e30de4180846102762d620aacc210a9a05541784475839608ac0e3446f83be16dc2c684b088c304cc18043f782d200ac5fd8c170a9d0f6e157814e87630f6c03342e98db6045205ac1f30169087e1fb84610af9030609183030181062e0c28a06818305fc0d340b5816a030423740d9843e152417483b1031603621b3cc1b0b4616c2116c30906ce08b222fc36d0151) (ReplayFast.packedGroup 6 0x12aa0b9c16506de09dc0ee8557065e0d1c5528a2103ea066c3154165882a28ca0a5c1ef040a033631281e90946070a020c3d3000e02f45e6403580b6006e1a0802509860c4c20582a5055209dc1cc801b03de0e0c1d780f9006a010406a405b81b200cc11280331532052c5928347008e016c58b8b3d087606140b28b3509ba15342a3811113ca13b41af8c110006084c0918b3903ba13dc06641658066011c58b818515322c941a38b3d08762cec27e82d5159e03d40b98003035a2794181802b08d218443098bef182e037c28d816482e700cc0238b1715322c941a3818516760b545678b3d09fa10ec004807d06060c542348285057e184a0a5c033008e2c5c59e8173167612042bc814a82e700cc58b843b09fa05cc5678565045105ce0198b17030a001c4f280210ad60c0c0d14047845a00cc59e8047164a2a641a3843b02e6000c4f28461166905ce1a08b3b068e10ec4b281bf04fa2b3c2b28b3306f61aec0ee81731671011e019800713ca00ac0238b3c845f24ac5108a4714960d1c13e422d806608961fd8a4883fb0764565832f1641076654a8347162906ee29f8b2e810f29140c28086817708e42e781bb08de0c8405d41ad834e09840d68017078a06420ebcacd045e2a1a0d8c33717e60f2a02ec05d034d052e00389e481870be414d409f868a1182043ca5302a6294201cc2b1010d00ce01980390a0e2f34015800313d101de21189e8807300e40198077013e10f41e0802b01860db4093c003088e2702061c00303f9027e566836d013e2c5406c841d165e1204001858a813f0db41a08003165e278c0158001049e0fb40ba862b0882015c11d8b3080730a5401c834100b6036408f403980ee00cc01c8033013e000c1e0802d005627044f689ab068e0dac2778020813f07bc0018295013e0f0405ec02d005626aa04fc0f5016d00e600189e300560944126800313c600ac06c803905162c5201cc1ef0a1a2c9c05e819d08fa075c0ec81cb042a0874116809f0072049c52340b7816202dc061801707620dfa019c07700662cac4b5814b15aa14e4112414b806601dc06c83d301b22cac4b582b1052a2f340168a4f037e016c54f811f068e052a019c077036200ca109c481015a133408483e1059e051c12384c507d60fa4168403381b210f414a80330426016c121836d0d7609c44b8896112da08a40c2847d12de02b42668109059e136c0a34243887a090c4a74213887a0d04109836d0d7609c44b8896f12da11f41be8276847707740c14213929e097c56b403381b210f414a8acd06da00cc58a805b083a061459780d7959a258c54b80b90746100459681dd047500ce5988acd06da258c21e8295068209ac59784fd152e155c05c81dd04260c0c1db80330d7205d406b819c84272b344b18a9701720e8c596847d00ae06740e582eb01ae084c35c4271887a090e158824308922a1a121c2b10b960a720d8c0d900ee090c1388b31148e0c24016818903620946240834109d62c52121c0d900ee0a540df805b048601f408f8303062a09cc14281dd05060a7c1e38250850717042e28be91822192c141428581ea17e41194283952a2c841a384f884e72c5459881850361090e03b8008804303d40358261035a064410e8243004109c621e841512562884158844880fb03d40358261008201f419880d2836309340d88b2e84a30dac4b7424d86d62cba0dfc1ef01ea08cc0df86088477133416741ab89a2105a0c1c36b03e905b61c284f70969050e0158418826f00ac2d040cd8ae204dc16740c182da024203bc0c1052a03641e980cd082201dc24081f1049a308c0a1828304a101de0608005052a03641e980cd02ae01dc5a6896b15aa154c0038a9f0172060c4f440778182001406c83d3019a055c03b8b5515b225c40038aa501720dac4f78183805609cc075818280ef001c14a80c1000a03641e980cd02ae09ac0d589c1154600ac27e836b030601dc0bb80f10e9106ae06080d907a60334002815703560dac0fe842304760e8c23e89ea8477244c2bd837a83fb108c4e841ab92de27b456b802b06da02e41fe82c304e60e9418180eb03f60b920abc5dd03de05e40ab812d035607840ca81db043a070a0abc5dd03de03d4304823282970a145a640c1852a016c06c83d30182047c002800702962a7c4f48ad500560db422283a3055607fc5a5414b800a047c0a58a9513c22b2c015836d088a0e8c15581ff163d052e0ab8185023e1204275802b1226274405c836d08020e8c0ee89eb03961334120411f83d608d401b84cf099a08ea060c00701b2052c1e980c1163a227c44d8a9f13d22d3c1b5802b178e151412785db0002148c296838f06360d0c1d483ed175e16641f2840b06ce047a060c0d902960f4c0608aa5115222b44f7836b00562f1c2a2824f0bb60c1c182838f06860eaa060c0d9018207f41658a9504e22a1a165c02b000a0a5402d82cb021625845658c0b0172060c2ae844c85970dac145c00109d6102c1f6427186e608a20fec9e113a20dac27840c181822a540abc9c10056055a060c36309fa0a5402d80c1005607f41388a4483fb0614015836303fa09c607a818283fb00ac2d08a4c818300144f089ab06d603041d189ea818307cc0ee84b10c5218ac2e18c1101820a7a0f9c0f508fa071c11980b103ae180a0c1c36b0a8a)) (q (ReplayFast.packedGroup 6 0x11e0158592808304b4095817f025e127200cc02b02c500561a08087003213cc023804100ae016400a8abd1732134c5c0401589e60d040248b9115822e141b88015132e000c1fb8a14809313cc1b7832f0a9a2f64024800300fa0d1c4c083d116f901260888067068e0d245008b8700922e0a02cc06315ed015e0208019008e13cc1a0808704d6001c002805701060dbc0bb81970a9a0cbc5ec807d022e044c047812f0d3e04ac0f180c480af13cc57989d712aa04ec31640418032011c2798341010e04fc020805700b22e5c57b8b9909362e0202cc0870682018c09f84f300b1015e048805b00ad01661a0854d17b201cc5608b95170a05ac150810f022e04bc5ce81cd025611f40e481e300b101ce5ed8be90bee188c1b7832f00fe2adc5618073077101fe1a385d1170e2e0c039c0c103e9018e2798afd151a220c43f8ae515f60d1c03f84fd0b0e1a042fb8547074a0f241d382ed063e0e2c0cf82e5060611a407f8181030e073c0e94041800a001c00c804709e6021c1a0804115ee2af45cc8a1113260dbc01585730ab203f2020c3410032021c002820f000e011c279826b02ee065c031804100e5020e2118a148083001c1a08bb90a9a165c5ec804102260e9409787350252109c50a4073972a264455d836f0179018e2798a8d15ea275c0158509034a075423e8af8808f011c59b404988fa131a01ac02b0591006601a8087068200641f180bf0092000c0414049868202fc0248008803300640198035010e10f4031800300e6020e1b68bdb07860bd42ae8be90606102c19d8277074a077417280cf03f501ce001843d0682020c265847d04ee016e0f681e300b5018e21e83410012018c024c36d17b60f0c17a855d17d20c0c205833b04ee0e940ee82e508be01241084063887a031c2028111182a2fec0318325068e2ba4573856912a5018e577895d013a0f2a01ac007000a0064043803507c6018c288836d080a151c2e1857d00e6068201ac005000e00640438073087a0d045ed8be90aba00cc04d836d05ea0f0c19d840b06060e9413b803503ba033e075845e813710f40888bfb17b60e5c2bf809b019e07740c18a93160e0eec58840cf887a02de10f812a81372c24580856912bd01ce209847d068209dc20681ed03c6016c133818d025206d40348315061e0b7403981a905260fc426a8198810f0d040f780f5016e06fa041cbdb02222fa404d83f7137d016e02c820280330d04043826b0106016c1f18019017f2c34575839b151d016e1a0808704d6020c21e805b000602fc00c80c7927a2a2c18c8290817f02fc00cc36d0bee10141e18bbd17de0c0c14e833b05560e9417582e5080e102c00c8217024a09da05fc3410a9a2f4c05f8aef079a257205fc36b064a0d1c1858af101220df402b405b887a021c0198341001206f40a2850d0996063c02d81e300b206bc1018111080a2fec5f7809b01e2045c0e681c9081202d612d842c8137026c20f821908460d1c504409b86160c941fb89de8107021c0198007000a05dc05a820f0136020c4e640bd81721a7a04dc3e300c60db428884230172286c0b5869e80c7108c4ee4041822604bc095812903c6026c0c68063008102d621e840517de001c0438341016a0e9419d836b06da108c4ef40b5887a17dc5de8007010e0d0405e840b016a0baa05ec5f7177a001c1a08277013602d618183c3179a00ac14f836b13bd026e20882e50512006410b8124810f07bc28681be81070f8c211407f97b62fa439a80df151901f64a28ab90ad22aea035c40f0355019e1fb89c680b70fe41668083018e00a2027c2b301dd010e3408325055e266a00cc069003204a2020c0db0086035201ac06b00ce0f3c172401187ce0fc41bf8010801f036401a800f03260f4c02d804100fa01fc027805b144208dc23e8175054612040c28aa309fa026a027c05b009e050c043848109d600b41108a46810f1054528404f80b6021c240804f0a2628ca043c185179a016c05e802d000628cc11782e1148e0c841a384950ee20d5404383e707e60c0c045409b892a1dc203fc1d9162a29140c4802d00fe07f4240819b0bbe02fc6018339042a0bb41d281cb01b60b9418880fa80ff013c59081530a8e143c340407d94a62c8c598802d000213ac205847d04ae2d4a020c00f0081013e13180b480430d1c0b2400f80b600d41e9807d004204dc18b848101360f4c18984c3054a0d7c1cc82ab027205cc0c284eb0056035c0938009011601d403f82db05ca01a407b80d1019e003c02740d78626130c152813905560d7c1e989e30006035c2a74173952a07640d88b14827308e414483ad06f104de04d8137030a050c09c81bb02cb0b64261414386de08a209bc1fd000e27840a18b1a8043016c01a80211596061409b831309860a941af82ab03ad04de00389d1026e2b4a010c05b006a0c4c010407d954a2c8c189818500422b6403e8b5509020c5c26182a509d60e645a4802b13de000c003808b12e22cc41628429168501f628b82d500560d1c4f780071661008603e8020806b00d40a5834107a601040b2800302e6068c1fd8a5083470dbc0d1827703ba0fec2598a5282e72a1c56689d1068e1184569416580b60d040b2817312de06ec5978aa314a200b40cd80bf0862177c2dc8215039a0e242b18b5082e705940b981a388fa) (ReplayFast.packedGroup 6 0x12242fb840518221fd43fc8953130e2ef45f7834f06da0f0c14e821906760c1c182838f074e0af2023c0d9171e26340c2817102d62e2a000c0d9008e10145f78bb90b2e04440058423000202744e2815903ba0b3c03f84cd0a5d011e24080d9014e283401a855e804f011c5014023816e004e0098063000e001401384230045009e2118005019a001406c802702b201a4046836b018e104c083836b1236249448e82a10b5a012c0978100811b248c09982a1143d01a648f8133019d009e1e081c11435004e0318007000a02a401580130047246409982a1141d004e054800500d202fc028802b0026277424b8910802700ac240811906da031409980cf030a19ac046858f060e0c142e185310a6a14dc14e82ab03fe004c01183d8802702e420081dd038e004c05281cd012e024c1a18026819f0a8450d40c58056046448e891f0886056415581ff123502a60348481015213ac29540a9800a02fc24080c509d60f7a034c00501b202ec5e6802b0152284c4e381d5069201a2054c0a906da031c066c9cd094e243a063c0c7026609e41508a1c818f0e8c49040c58902046422284eb0a5a0aac2c281ff02820ba431d40c18266055205fc005019502ee11a803701ea08ac1a940b780662c92054c911094e2772053c489097a00d44d2409f928626244c0817d131502762fb8bcd175e00ac0c5812281370d1434082ab054901fe03f841f141102661a3808f887e023c1c286bb17fa0c94340855509da0d941b083a7063e0abc04a844b09c20f94616852905e60fd427b81d1067d02460c2846680d3285c50784f704360e12029c31300a601a412480ec811f0e141a587108107000c4c7407f95d22bac11e89d480e317dc5d7839500e101f60818b9d142a027c5ca407983be11da038c575136d01ae0018a0e80c30fe4035405b80360472021c4790211005600a804280ab041436740498556051a021c01b008302f403e401b86820364024804100360a342fb8bbd00862a041b58567126a000c2a889b68087012406c804100360a342028c1500aa016c5208551145e26ec1a3800302ae0cd4021405b851a10145f7836b06760e9427c83470bee2ef42b3814f04de0a7c1558a2906060bfc4938145037a0b942038217085901562028bef0bee2ef410c829d179a0d1c158802b124e000c02d89ba80370d041fd801b005a14b402a809b175501560cd85df0b8a00b41b584f504de152c58780551741006e0cd85df005a109400d8ba708fa12ec5d1401b805a0dac000801b179901061a080490082018453b8a7501b229e421d8071147215444d88003125e289c1a3827d02ae29ca038c4d3144d018602480d900c22a04542843b1502020c5418a7d02d604441508bfb182e04bc08b8129039a05fc2b1821502bd018602480d900c201c40a58a3e80e3052c5218071025e0a8451e4061851a0dbc02d85330a8d016e1b7832f09a6089c23e827703ba12cc518404181b20184024805b005a13cc0208af703de023a020c02d074205ac57a81ef0081018602480d900b60184016807f087a01e423e827703de123c583407f82962c3203cc14b162209fc12e8b1280c3012406c805b005a018423e827703ba07bc1f18079091e2c0a03cc189074205ac1ea8b0906be0d740a9406180f201fc030843f08b901fe0a58b0a80f300b421e83a101ca01040b58c1503ba07bc582807905560a9c1af83d480c3052c587405b805a024401685270b2e147c5ec819b08b2016c22a83471591016e01685270b2e147c5ec84590336177c22d846280930124030805b013229bc06c8a7103e21204535809d0876305c03f409981b229c41b58a6b013210ec2598a3703ba02dc4d7800302ae24b41ee8a66813303645388a6b06d610ec04e84b305ea305c0ee840b00ff072c5348215017d016e024802d07fd01260028341009101560bc8ba88093012402a8a8114fa0d6c296802b000e26ea02ac05b0829012605e807f0822121c1468055022210145fd8049000e18dc4d440558822121c146805500c101fe030831d02222fec024807f00ab0bd42058007065215ec02a4049800e0ca4024811280ff28ec1ee892880c302f4030807f14c9023e095812d025e05fc060407f94ea036453c843b179a00ac00389b080c302f406c807f00c2026406c806114d629c453780e7144a24b40a58a3706de0dec0ee80cd025901865388a6b0876299c2a685f717b2139c0cf8623068229bc27e82d700c229b408a847d039a0d5c51b836f0af6096203fc0bb017a036406280050296029c047807e814f00ac00389a8811f07741468341000e0ca402a8a7d01c226ea02ac36f0a9a17dc5ed854704b212bc5ec855b17d20e4408b80a9014e0cec2458055011e0ecc2bb8c2b069903161468bcc818315345dd8bd9093102660f8848109be026409681e1032a092c11f84b9094a071205dc30d0822173c160834101760a040fb8416817b036405e40bf82d60a840af812f06b102f60cd83e3022102765388a6b0876044204dc43f080902462798bcc810f04ec15c84050222153460a8bfb09ce0e32041c43d08b901fe0a8812c80fb003c5274073801e2a7a033c0f501a5016e21c805a802b036400a40638066003c59b405b887a2e8a02cc00f1655015e1b5836d13bd01260978560806b10fc01a401b88660fb200ac01b0029))) (q (q (ReplayFast.packedGroup 6 0x44088403380662c5a011c011064d007e01c8a5514b6008c00f8a23021e010201cca5b1446001c4d6804101b2298c0158011006e123c23e801e806f0d24169402f8056004a014cbd9004f00442a6401d88f2007412981670a92127a011c0110052295c0178a61004e29640118376805f00441cd8a228053004420284511445009e011802714ae004420784cd090e07ac2808a34804f008c021827b08fa021425b8a5b0082051c0b582ab058e0fbc0794023868e288a010c011080900060088000803f004400a800114bd005e008832c80272f34008c0d907c5003618b84c306260dd4152808b00ea0ccc16d82e500a6115a004c2b108850006004800d0002004c20a8405002e00440018451124d005e5e6822107ad004e004800d0002004c001811117f63044189809b0042005c09984a705422b1a00bc94d129625240c2816b0246099408b4013800200240068013001604445fd8021062605ec04d8017040212f45624017870227344e78159080602ac01d401388460044010890e801b0004004800d0006001c0098bcd005a06dc0aa4013800e2f340098405022205545f78c1702660c4c2618987054a26141af8399030a0b140b5833b0116057c1d280f90a31004e08c82f102a90036004800100260034002801702d212f40a48a6a802f00340028415135d004e0008009084600340028a07030a11cc2498a02801b00340098287001a004c09982a11409004e2118916801b008c006801182660b7a006c423001a1054486400d92360c4c2e7400980020024020802100e50026004800700b1002600780768003018c004800100220484009853b08462ee4282840517de14d41a3809501be161c3408547063e0ed41c583c9001a05ac1508515026a0912009c0110242108c5dc82fd080a2fbc06c8a17103a20844e3834701be161c3408547074a0e9c1d482ed063e0e2c17284e114220c0c2908091141e11b415d40118222108c20a8bb90a0a2fec0088013002e161c340827517d6151c176831f076a0aac203840b074a0e2c1e482e5091200340b582a10a2a045c0978135026207340418055038e10b421782070bb206cc1cf81b90ccd005e1a28003179a03044ca40138022120424484a10222108c5dc850518222fec13d83b90546161c340827517d6151c176831f076a0aac20383a507160f24172800d02d60a8428a8117025e04d40e682bb0106071c2e3804d085a0774044864907ca17640d9864b0e82095428140118846036450b8a13068a2ff45088587074a061417682e5060600440a9807c8023120424480d90846284c50b89c7077a00360358990801300cc000800d001211f42a68bd90242004c11b80110a4a10145f78bcd068e055434084f9025e0aac00b8299000624e200bc0031261004623e82370a9a2f640098011084610145f789a700e20d1c097868109f20aac14c89ba8023108c4d94009801a0004019847d0bee2ebc2a68bd91772165c09080130012000c008894b030a192c0ee81cb042a057c0b58948802317dc5d7840517de2f341a381550d0209d410c854709f204bc155840706be0a5c00881850c9610d40ee823312ad00464cc8299134500262118121001215345ec847d002617dc5d78bb90b2e2f340aa812f002227340c2864b03ba072c10a80f102bd00462028bef01be0d1c1d285870d0209d410c854709f20bb4155840706be0b941878011051e0a64216808100ae06bc2b7401193b20b8c0ad400d800200cc0068011003e102c01780030072105400b401f805e08dc2448003002f03644938937013224ea008c4230022102c21082748023036411b8227084626e44de808f134d003600080330bee2ebc06c8017005e000c00f840b090200e406180270072077417a802901ea08cc09e8011073a0032014c0d912b624f404c895e803f036400b8003005e17dc5d78489003e009e32589a1134a02644a5401f891215345ec8017000610142e1811903ba072c0e38475043a07340ed811704da08340b5819104d2007c4ce8959090a267a00fc0d9059d005e20285c3001200a40ee801f081610242408037004e03d40588233002e0d7c3008260806f01ec5dc82fd080a170c2fb8185097a10842c382ed05ce0c0c14f8469086a12a450c40298bee2ebc20285c30c96048c0bf802701ea069c0328303002e028c14f4027880a2fbc21184210432277200fc00b04f60a8c028811903ba2f340e581c708ea00ac0aa821d03b61084097811b04da082c2c3868103221a9417682ab055a007c01486e901a2017c172400984f60022000c001004e1054534804102d6135c5fd8c110082289408b8c35039a29b40ce81dd0c9629aa013c001082a009c23e80070a9a2f6402083290b9a00142f34027808215342fb848917b22ebc01380051265009e020816b0542045c0e681c703ba192c002805a804705645e64013826a0ba423f40018026008c0008b81030a12f450080030b4a2602000c001004e000c01b8111080a30445f78047072a192c09981dd03e6027a023c107130d00de01b83950266254c242898a806f2e345758079130d009e21180d9022230445dc82fd14162834503836b029e061427e804b072a0d3c1558465097e04bc1c38a02800303640008037042a047c01380030195009e013813504020e5450340018002000c24080470222) (ReplayFast.packedGroup 5 0x1524011800d138600dc1a380df00d600240268051074a00b42b1819d06be0bb400d89f9043a077417284c3003a060c18181f913fa0f8402f400d82d600842e180390542003400e80110076000c4a082b104120a7455980cb1511004600e802117de305401c834704320cd40cd801b000600440658950801b011c2cb800d00d6010401682ab09d2006a006c003021a2abc1a8801b09d20c4c00682a9058e0b14022808b01660b92018c02b00ce01b200ec015003a00bc02a401d802a00045b380150002001c5ab8049006625d40b5803900e2005c01d8b65039a2aa408783470082002402682ab003a0d7c03080310215015600089f28067000400a8057000a2d5a008c01100020054031401180ea000403b801106d6005402a800908fa00cc4a080470b2e000c55789c3006a00642848023042a0734074406b802e00a4035807280ef015c00a897480af000c00a8aa9068e015c0284075800201d40028003002a2c5455389f102d200a406c8009004611f401a407580ea00544b94075802a25840038941122a00ac0b48029001211f425d897680db002423e84ba80d702ac00440698b362d6a031c02f00c5007e01584ba8037006c00f406380c625f2033c02717b205bc17784dd00a7045c2468052805300a461a4063800627f2027c9f913ea013c48a405f89fe017c02bc9f305de2d9a011c023005e27fa011c003000e2d8c0118b6d12fe015c0318ae280af001c5b1802316da25fc05e801f0562015c0658b7a80c70e4c55a40238b06008a024c015162d0096015800313e1002e0058067003e01240128b57054201a41788adb015a02ea024c067003e002c2208b6316ba01ac01589f1001a2d5c553804f16b2018c08f8adb006e110c024800880d7120425d406782d60e845ae40638816079c07184cf048100fe1b6804c80132dd40338b5f007e2b7c0048b7700d62ac2004c06716be00fc56f8b1f00c62dcc118801f001a000c5b4800912f5019e00380638a1627ea01fc0d916f201d401f8b6904ba2d7c2a1844e807f01d401f89fb000625ec5af82b10a86018a01fcb7900ee007c03c817f0ade01b458f816900560dc4039853d042a00fc06e806680f32c7c0b4802b16f205340b04077963e05a4015818906c605745bb405d800e001411c831300b901d6003802f13f50046008839a80e700445eb40718022021a035c01109a501a600882f48033004400c4065802205b2031c0110d01017e00880ae80b70044316405980220f0a02bc011029d015600886ba80a7004437e40518022161a026c0110a8d012e0088bda808f00445dc40438022138a020c011089100ee0cd801e8073)) (q (ReplayFast.packedGroup 3 0x3244fa401788fa004400e84bb005600b400d8007000a0c4c48a85cf054204ec4fa4011800e05ac00b847d001200a44e1816b0906008c23e800900ca11ac023859700521204204803917f6004402d8019014204bc10a81cd0386079405a80050219005e00f801100960e5c01c8bfb02d6045c0e681c7046a15240ee89fd0046060c4fc401180220024037802308fa00d420980210b8600e400b8059007e0a74181833d0556001400382930336013c17b82fb0036018401e4017800e274a008c16b00522a2401c8bfb00422fbc0b58059007e0db4181833b074a0b941768052801b05ac01880210096005c5f78397039a) (q (ReplayFast.packedGroup 2 0xf241114005800a00340b58011004a25cc55380d90016008c5b08027006e011c02582a117b20024612839705e2045c23e840f039a2d740e481c709fa08540ee84ad08e2010a008c005001a00e425d8bfb08fa01a42c08008800b005c0048011003a004c015802d0036001c02e80050626274c4e189150b9e) (ReplayFast.packedGroup 1 0x80150006005400780011639000e017800513ee00bc0028aad000a000c4bb88bb1172012c5f4800716b60d1c02080df00a2013415a82b7076a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18710 : (runProg 6 (evenMask 217) (s18710,get4 s18710 0) p18710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h41 h50 h51 h57 h67 h74 h77 h82 h85 h89 h101 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u73 := (R u89 (R u77 (R u65 Z449 65) 77) 89)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u105 := (R u41 Z2083 41)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have good : Claims4 f s18710 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z6008,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1440 96),Z6992,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2485 112),Z3793⟩,⟨⟨Z385,Z6258,Z385,Z385⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7168 u119 119),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 (R u89 Z2934 89) 113),Z4900⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6696 u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1976 u118 118),Z7387,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3226,Z5342⟩,⟨⟨(R u21 Z1152 21),Z6839,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2237 u105 105),(R Z7737 u119 119),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3491,Z5585⟩⟩,⟨⟨⟨(R u66 Z183 66),Z6067,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u32 Z1523 32),(R (R Z7039 u74 74) u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2651 u50 50) u51 51),Z3849⟩,⟨⟨Z522,(R (R Z6388 u82 82) u119 119),Z522,Z522⟩,⟨Z1796,(R (R Z7212 u74 74) u82 82),Z1796,Z1796⟩,Z2999,Z4961⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6728,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2044 48),(R Z7499 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3318,Z5467⟩,⟨⟨(R u32 Z1216 32),(R Z6878 u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2285 112),(R Z7839 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3578,Z5748⟩⟩,⟨⟨⟨(R u66 Z284 66),Z6132,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u96 Z1602 96),Z7066,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 (R u101 Z2724 101) 113),Z3872⟩,⟨⟨Z591,(R Z6436 u119 119),Z591,Z591⟩,⟨Z1847,(R Z7263 u74 74),Z1847,Z1847⟩,Z3054,Z5063⟩,⟨⟨Z1023,(R Z6751 u74 74),Z1023,Z1023⟩,⟨(R u41 Z2142 41),(R Z7555 u82 82),(R u41 Z2142 41),(R u41 Z2142 41)⟩,Z3352,Z5493⟩,⟨⟨(R u89 Z1293 89),(R (R Z6903 u74 74) u82 82),(R u89 Z1293 89),(R u89 Z1293 89)⟩,(R u112 Z2376 112),Z3647,Z5836⟩⟩,⟨⟨⟨Z336,(R Z6182 u74 74),Z336,Z336⟩,⟨(R u96 Z1645 96),Z7105,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2807,Z4768⟩,⟨⟨(R Z694 u13 13),(R Z6588 u119 119),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u101 Z1911 101),Z7330,(R u101 Z1911 101),(R u101 Z1911 101)⟩,Z3121,Z5198⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R Z6793 u82 82),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u41 Z2191 41),Z7595,(R u41 Z2191 41),(R u41 Z2191 41)⟩,Z3432,Z5529⟩,⟨⟨(R Z1381 u25 25),(R Z6946 u82 82),(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u112 Z2437 112),Z3708,(R Z5934 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u66 Z87 66) u74 74) u82 82),Z6026,(R (R (R u66 Z87 66) u74 74) u82 82),(R (R (R u66 Z87 66) u74 74) u82 82)⟩,⟨(R u96 Z1450 96),Z6998,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2508 113),Z3813⟩,⟨⟨Z405,(R Z6278 u119 119),Z405,Z405⟩,⟨(R u66 Z1751 66),(R Z7175 u74 74),(R u66 Z1751 66),(R u66 Z1751 66)⟩,Z2959,Z4911⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6708,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1996,(R Z7391 u118 118),Z1996,Z1996⟩,(R Z3261 u119 119),Z5389⟩,⟨⟨(R u21 Z1164 21),Z6845,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2241 u105 105),(R (R Z7759 u118 118) u119 119),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3498,Z5648⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6086 u119 119),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1535 32),(R Z7047 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2675 u115 115),Z3856⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6397 u82 82),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7218 u74 74),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3018,Z4981⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6732,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2061 112),(R (R Z7526 u82 82) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3322,Z5475⟩,⟨⟨(R u96 Z1229 96),Z6885,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u41 Z2307 41),(R Z7850 u119 119),(R u41 Z2307 41),(R u41 Z2307 41)⟩,Z3617,Z5785⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z6152 u118 118),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u96 Z1606 96),(R Z7086 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2748,Z3880⟩,⟨⟨Z616,Z6548,Z616,Z616⟩,⟨Z1854,(R (R Z7285 u74 74) u118 118),Z1854,Z1854⟩,Z3077,Z5105⟩,⟨⟨(R Z1037 u82 82),(R (R Z6759 u74 74) u118 118),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u41 Z2146 41),(R (R Z7560 u82 82) u118 118),(R u41 Z2146 41),(R u41 Z2146 41)⟩,Z3388,Z5498⟩,⟨⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),(R Z6911 u74 74),(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,(R u48 Z2402 48),Z3654,Z5852⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6198 u74 74),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1650 96),(R Z7132 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2813 u51 51),Z4811⟩,⟨⟨(R Z723 u74 74),Z6600,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),(R Z7357 u118 118),(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,Z3132,Z5228⟩,⟨⟨(R u21 Z1101 21),(R (R Z6801 u82 82) u118 118),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u41 Z2202 41),Z7602,(R u41 Z2202 41),(R u41 Z2202 41)⟩,Z3437,Z5563⟩,⟨⟨Z1394,(R (R Z6955 u82 82) u119 119),Z1394,Z1394⟩,(R u112 Z2473 112),Z3758,Z5958⟩⟩⟩,⟨⟨⟨⟨Z161,Z6038,Z161,Z161⟩,⟨(R u96 Z1457 96),(R Z7005 u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2551 113),Z3824⟩,⟨⟨Z478,(R Z6352 u82 82),Z478,Z478⟩,⟨(R u66 Z1756 66),(R Z7185 u74 74),(R u66 Z1756 66),(R u66 Z1756 66)⟩,(R (R Z2968 u50 50) u57 57),Z4923⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z6715,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u101 Z2014 101),Z7395,(R u101 Z2014 101),(R u101 Z2014 101)⟩,(R u48 (R u32 Z3280 32) 48),Z5423⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z6851 u118 118),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2254 48),Z7785,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3506,Z5679⟩⟩,⟨⟨⟨Z249,Z6096,Z249,Z249⟩,⟨(R u96 Z1557 96),(R Z7052 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2679 u115 115),Z3860⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6410,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1822,(R Z7224 u74 74),Z1822,Z1822⟩,(R (R Z3025 u51 51) u57 57),Z5015⟩,⟨⟨Z990,Z6742,Z990,Z990⟩,⟨(R u112 Z2071 112),(R Z7530 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3327,Z5479⟩,⟨⟨(R u96 Z1238 96),Z6892,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u101 (R u77 Z2341 77) 101),Z3632,Z5813⟩⟩,⟨⟨⟨Z300,Z6160,Z300,Z300⟩,⟨(R u32 Z1628 32),(R Z7093 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R Z2755 u50 50),Z4737⟩,⟨⟨(R u77 Z660 77),Z6560,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1866,(R Z7314 u82 82),Z1866,Z1866⟩,Z3092,Z5148⟩,⟨⟨(R Z1041 u82 82),Z6766,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2179,(R Z7564 u82 82),Z2179,Z2179⟩,Z3395,Z5503⟩,⟨⟨Z1323,(R Z6918 u82 82),Z1323,Z1323⟩,(R u48 Z2410 48),Z3675,Z5862⟩⟩,⟨⟨⟨Z359,(R (R Z6220 u74 74) u119 119),Z359,Z359⟩,⟨(R u96 Z1654 96),Z7136,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2844,Z4839⟩,⟨⟨(R Z748 u13 13),Z6668,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R Z1946 u37 37),Z7361,(R Z1946 u37 37),(R Z1946 u37 37)⟩,Z3147,Z5271⟩,⟨⟨Z1121,(R Z6805 u82 82),Z1121,Z1121⟩,⟨Z2208,(R Z7619 u119 119),Z2208,Z2208⟩,Z3455,Z5571⟩,⟨⟨(R u89 Z1401 89),Z6961,(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u112 Z2477 112),Z3763,(R Z5974 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z6050,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u21 Z1481 21),Z7025,(R u21 Z1481 21),(R u21 Z1481 21)⟩,Z2646,Z3829⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6384 u82 82) u118 118),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7206 u74 74) u82 82),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2994,Z4936⟩,⟨⟨Z936,Z6722,Z936,Z936⟩,⟨(R Z2028 u119 119),(R Z7495 u82 82),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u112 (R u96 Z3306 96) 112),Z5430⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R Z6870 u119 119),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2273 112),(R Z7792 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3524,Z5706⟩⟩,⟨⟨⟨Z262,(R Z6114 u82 82),Z262,Z262⟩,⟨(R u32 Z1580 32),Z7059,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u49 (R u21 Z2688 21) 49),Z3864⟩,⟨⟨Z567,(R Z6429 u118 118),Z567,Z567⟩,⟨Z1834,(R Z7259 u74 74),Z1834,Z1834⟩,(R Z3047 u115 115),Z5046⟩,⟨⟨Z1001,Z6746,Z1001,Z1001⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R Z7536 u82 82),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,Z3335,Z5487⟩,⟨⟨(R u96 Z1247 96),Z6898,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2361 48),Z3641,Z5827⟩⟩,⟨⟨⟨Z314,Z6168,Z314,Z314⟩,⟨(R u32 Z1633 32),Z7101,(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2789,Z4749⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z6568,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨Z1870,(R Z7319 u82 82),Z1870,Z1870⟩,Z3105,Z5189⟩,⟨⟨(R u21 Z1052 21),(R Z6774 u118 118),(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R (R Z2186 u74 74) u105 105),Z7591,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3418,Z5507⟩,⟨⟨(R u89 Z1340 89),Z6926,(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u112 Z2430 112),Z3701,Z5871⟩⟩,⟨⟨⟨Z379,(R Z6238 u82 82),Z379,Z379⟩,⟨(R u96 Z1658 96),Z7144,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2921 113),Z4861⟩,⟨⟨(R u77 Z765 77),(R Z6680 u118 118),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u101 Z1954 101),Z7367,(R u101 Z1954 101),(R u101 Z1954 101)⟩,Z3184,Z5330⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6814 u119 119),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2225,Z7631,Z2225,Z2225⟩,Z3463,Z5580⟩,⟨⟨(R u32 Z1420 32),(R Z6967 u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2481 112),Z3769,Z5991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z6010 u118 118),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u96 Z1444 96),Z6995,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2487 112),Z3794⟩,⟨⟨Z386,Z6259,Z386,Z386⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7170,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u113 (R u89 Z2937 89) 113),Z4903⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6698 u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1977,(R (R Z7388 u118 118) u119 119),Z1977,Z1977⟩,Z3236,Z5362⟩,⟨⟨(R u21 Z1160 21),Z6842,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2238 u105 105),Z7738,(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3493,Z5597⟩⟩,⟨⟨⟨Z185,Z6078,Z185,Z185⟩,⟨(R u32 Z1531 32),(R Z7040 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R Z2652 u50 50) u51 51),Z3852⟩,⟨⟨Z531,(R Z6392 u82 82),Z531,Z531⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7213 u74 74) u82 82),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z3005,Z4969⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6729,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2047 48),(R Z7500 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3319,Z5469⟩,⟨⟨(R u32 Z1218 32),(R Z6879 u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2287 112),(R (R Z7844 u118 118) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3613,Z5749⟩⟩,⟨⟨⟨(R u66 Z285 66),Z6146,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u96 Z1603 96),Z7067,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2742,Z3874⟩,⟨⟨Z600,Z6440,Z600,Z600⟩,⟨Z1848,(R Z7264 u74 74),Z1848,Z1848⟩,Z3073,Z5078⟩,⟨⟨Z1024,(R Z6754 u74 74),Z1024,Z1024⟩,⟨(R u41 Z2143 41),(R Z7556 u82 82),(R u41 Z2143 41),(R u41 Z2143 41)⟩,Z3357,Z5495⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6904 u74 74),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u112 Z2378 112),Z3649,Z5837⟩⟩,⟨⟨⟨Z346,(R Z6184 u74 74),Z346,Z346⟩,⟨(R u96 Z1646 96),Z7106,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2808 u51 51),Z4774⟩,⟨⟨(R Z695 u13 13),Z6592,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u101 (R Z1918 u97 97) 101),Z7331,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,(R Z3127 u57 57),Z5204⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R Z6796 u82 82),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u41 Z2193 41),Z7596,(R u41 Z2193 41),(R u41 Z2193 41)⟩,Z3433,Z5538⟩,⟨⟨(R u89 Z1388 89),(R Z6949 u82 82),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u48 Z2457 48),Z3710,Z5946⟩⟩⟩,⟨⟨⟨⟨Z141,Z6030,Z141,Z141⟩,⟨(R u96 Z1451 96),Z6999,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2515 113),Z3820⟩,⟨⟨Z471,(R Z6280 u119 119),Z471,Z471⟩,⟨(R u66 Z1753 66),(R Z7178 u74 74),(R u66 Z1753 66),(R u66 Z1753 66)⟩,Z2962,Z4916⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6712,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z2001 u37 37),(R Z7392 u119 119),(R Z2001 u37 37),(R Z2001 u37 37)⟩,(R Z3262 u119 119),Z5407⟩,⟨⟨Z1167,Z6846,Z1167,Z1167⟩,⟨(R u48 Z2247 48),(R Z7762 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3500,Z5649⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z6088 u119 119),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1546 96),(R (R Z7049 u74 74) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z2676 u115 115),Z3857⟩,⟨⟨Z544,(R Z6398 u82 82),Z544,Z544⟩,⟨Z1818,(R Z7221 u74 74),Z1818,Z1818⟩,(R (R Z3020 u51 51) u57 57),Z4992⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6734 u82 82),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2064 112),(R (R Z7527 u82 82) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3323,Z5476⟩,⟨⟨(R u96 Z1232 96),(R Z6887 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2319 u13 13) u37 37),(R Z7851 u119 119),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,Z3618,Z5788⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z6154 u119 119),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u96 Z1607 96),(R Z7089 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2749,Z3881⟩,⟨⟨(R Z617 u74 74),(R Z6550 u118 118),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1860,(R Z7307 u82 82),Z1860,Z1860⟩,Z3078,Z5117⟩,⟨⟨(R Z1038 u82 82),(R (R Z6760 u74 74) u119 119),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z2156,(R (R Z7561 u82 82) u119 119),Z2156,Z2156⟩,Z3392,Z5499⟩,⟨⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),(R (R Z6912 u74 74) u118 118),(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,(R u48 Z2403 48),Z3656,Z5858⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6200 u74 74),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1651 96),(R Z7133 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2840,Z4812⟩,⟨⟨Z724,(R Z6656 u118 118),Z724,Z724⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),(R Z7358 u119 119),(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,Z3133,Z5237⟩,⟨⟨(R u21 Z1102 21),(R (R Z6802 u82 82) u119 119),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u41 Z2203 41),Z7603,(R u41 Z2203 41),(R u41 Z2203 41)⟩,Z3451,Z5564⟩,⟨⟨Z1395,(R Z6956 u82 82),Z1395,Z1395⟩,(R u112 Z2474 112),Z3759,(R Z5962 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z6040,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1458 96),Z7006,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2556 113),Z3825⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6362 u82 82),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1759 u97 97),(R Z7186 u74 74),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R (R Z2971 u50 50) u57 57),Z4927⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6717 u82 82),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u101 Z2016 101),Z7397,(R u101 Z2016 101),(R u101 Z2016 101)⟩,(R u48 (R u32 Z3283 32) 48),Z5427⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R Z6852 u119 119),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2255 48),(R (R Z7787 u118 118) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3517,Z5686⟩⟩,⟨⟨⟨Z251,Z6098,Z251,Z251⟩,⟨(R u32 Z1574 32),(R Z7054 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2681,Z3861⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z6416,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1828,(R Z7225 u74 74),Z1828,Z1828⟩,Z3035,Z5020⟩,⟨⟨Z992,(R Z6743 u118 118),Z992,Z992⟩,⟨(R u112 Z2074 112),(R Z7533 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3328,Z5480⟩,⟨⟨(R u96 Z1242 96),Z6895,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2349 48),Z3635,Z5815⟩⟩,⟨⟨⟨Z302,Z6162,Z302,Z302⟩,⟨(R u32 Z1629 32),(R Z7094 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2756 u50 50),Z4741⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z6562,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨Z1867,(R (R Z7315 u82 82) u118 118),Z1867,Z1867⟩,Z3101,Z5150⟩,⟨⟨(R u21 Z1044 21),Z6769,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2183 u105 105),(R Z7565 u82 82),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3399,Z5504⟩,⟨⟨Z1324,Z6919,Z1324,Z1324⟩,(R u48 Z2411 48),Z3684,Z5864⟩⟩,⟨⟨⟨Z360,(R Z6224 u74 74),Z360,Z360⟩,⟨(R u96 Z1655 96),Z7139,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2866,Z4848⟩,⟨⟨Z749,Z6672,Z749,Z749⟩,⟨(R Z1948 u37 37),Z7364,(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z3152,Z5309⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z6808,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2209,(R Z7624 u118 118),Z2209,Z2209⟩,Z3456,Z5574⟩,⟨⟨(R u89 Z1402 89),Z6962,(R u89 Z1402 89),(R u89 Z1402 89)⟩,(R u112 Z2478 112),Z3764,Z5978⟩⟩⟩,⟨⟨⟨⟨(R u66 Z180 66),Z6062,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u89 (R u77 Z1498 77) 89),(R (R Z7027 u118 118) u119 119),(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,Z2647,Z3830⟩,⟨⟨Z512,(R (R Z6385 u82 82) u119 119),Z512,Z512⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7209 u74 74) u82 82),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2995,Z4942⟩,⟨⟨Z941,Z6725,Z941,Z941⟩,⟨(R u48 Z2035 48),(R (R Z7496 u82 82) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5452⟩,⟨⟨(R u32 Z1203 32),Z6872,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2274 112),(R Z7793 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3525,Z5707⟩⟩,⟨⟨⟨Z263,Z6118,Z263,Z263⟩,⟨(R u32 Z1582 32),Z7062,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u49 Z2692 49),Z3866⟩,⟨⟨Z573,(R Z6431 u118 118),Z573,Z573⟩,⟨Z1843,(R (R Z7260 u74 74) u118 118),Z1843,Z1843⟩,(R Z3049 u115 115),Z5053⟩,⟨⟨Z1005,Z6747,Z1005,Z1005⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R Z7537 u82 82),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,Z3339,Z5490⟩,⟨⟨(R u89 Z1281 89),Z6899,(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u48 Z2362 48),Z3642,Z5832⟩⟩,⟨⟨⟨(R Z326 u3 3),(R Z6170 u74 74),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1642 32),(R Z7102 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2795,Z4750⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z6580,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u101 Z1899 101),Z7322,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3108,Z5192⟩,⟨⟨(R u21 Z1058 21),Z6776,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z7592 u118 118),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3424,Z5508⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R Z6927 u118 118),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,(R u112 Z2432 112),Z3703,Z5872⟩⟩,⟨⟨⟨Z380,Z6242,Z380,Z380⟩,⟨Z1712,(R (R Z7163 u118 118) u119 119),Z1712,Z1712⟩,(R u113 Z2924 113),Z4862⟩,⟨⟨Z775,(R Z6684 u118 118),Z775,Z775⟩,⟨(R u101 Z1955 101),Z7368,(R u101 Z1955 101),(R u101 Z1955 101)⟩,(R Z3208 u118 118),Z5332⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z6815,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2232,Z7632,Z2232,Z2232⟩,Z3465,Z5581⟩,⟨⟨(R u32 Z1426 32),Z6968,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2482 112),Z3771,Z5992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z6012 u118 118),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u96 Z1445 96),(R Z6996 u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3800⟩,⟨⟨Z403,(R Z6274 u118 118),Z403,Z403⟩,⟨Z1749,Z7172,Z1749,Z1749⟩,Z2946,Z4904⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6700 u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1983,(R Z7389 u118 118),Z1983,Z1983⟩,(R Z3258 u119 119),Z5375⟩,⟨⟨(R u21 Z1161 21),(R Z6843 u118 118),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2239 u105 105),Z7739,(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3495,Z5624⟩⟩,⟨⟨⟨Z186,(R Z6082 u118 118),Z186,Z186⟩,⟨(R u32 Z1532 32),(R Z7043 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2668,Z3854⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6394 u82 82),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7214 u74 74) u82 82),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z3006,Z4972⟩,⟨⟨Z967,Z6730,Z967,Z967⟩,⟨(R u48 Z2050 48),(R Z7522 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3320,Z5470⟩,⟨⟨(R u32 Z1219 32),(R Z6880 u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2295,(R (R Z7845 u118 118) u119 119),Z2295,Z2295⟩,Z3615,Z5751⟩⟩,⟨⟨⟨(R u66 Z286 66),Z6148,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u96 Z1604 96),(R Z7082 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2743,Z3875⟩,⟨⟨(R Z612 u74 74),Z6444,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1850,(R (R Z7279 u74 74) u119 119),Z1850,Z1850⟩,Z3074,Z5100⟩,⟨⟨Z1025,(R Z6755 u74 74),Z1025,Z1025⟩,⟨(R u41 Z2144 41),(R (R (R Z7557 u82 82) u118 118) u119 119),(R u41 Z2144 41),(R u41 Z2144 41)⟩,Z3359,Z5496⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R Z6907 u74 74),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,(R u112 Z2386 112),Z3651,Z5848⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6194 u74 74),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1647 96),Z7128,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z2809 u51 51),Z4789⟩,⟨⟨Z697,Z6596,Z697,Z697⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z7353,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,(R Z3130 u57 57),Z5207⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R Z6797 u82 82),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u41 Z2200 41),Z7599,(R u41 Z2200 41),(R u41 Z2200 41)⟩,Z3434,Z5541⟩,⟨⟨(R u89 Z1389 89),(R Z6950 u82 82),(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R u48 Z2471 48),Z3735,Z5954⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6034 u74 74),Z158,Z158⟩,⟨(R u96 Z1452 96),Z7000,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3821⟩,⟨⟨Z472,Z6288,Z472,Z472⟩,⟨(R u66 Z1754 66),(R Z7179 u74 74),(R u66 Z1754 66),(R u66 Z1754 66)⟩,Z2965,Z4920⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6713,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u101 Z2004 101),(R Z7393 u119 119),(R u101 Z2004 101),(R u101 Z2004 101)⟩,Z3264,Z5414⟩,⟨⟨Z1180,Z6847,Z1180,Z1180⟩,⟨(R u48 Z2248 48),(R Z7764 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3503,Z5652⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z6092,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1548 96),(R Z7050 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z2677 u115 115),Z3858⟩,⟨⟨Z545,(R Z6399 u82 82),Z545,Z545⟩,⟨Z1820,(R (R Z7222 u74 74) u118 118),Z1820,Z1820⟩,(R (R Z3021 u51 51) u57 57),Z5001⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6738,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2067 112),(R Z7528 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3325,Z5477⟩,⟨⟨(R u96 Z1235 96),Z6888,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u101 (R u77 Z2330 77) 101),Z3619,Z5807⟩⟩,⟨⟨⟨Z293,(R Z6156 u119 119),Z293,Z293⟩,⟨(R u96 Z1608 96),(R (R Z7090 u82 82) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2750,Z4733⟩,⟨⟨(R u77 Z647 77),(R Z6552 u118 118),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1863,(R Z7310 u82 82),Z1863,Z1863⟩,Z3080,Z5128⟩,⟨⟨(R Z1039 u82 82),(R Z6761 u74 74),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2162,(R (R Z7562 u82 82) u119 119),Z2162,Z2162⟩,Z3393,Z5501⟩,⟨⟨Z1307,(R (R Z6913 u74 74) u119 119),Z1307,Z1307⟩,(R u48 Z2405 48),Z3658,Z5859⟩⟩,⟨⟨⟨Z353,(R Z6212 u74 74),Z353,Z353⟩,⟨(R u96 Z1652 96),Z7134,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2841,Z4816⟩,⟨⟨(R Z745 u13 13),(R Z6660 u119 119),(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1924,Z7359,Z1924,Z1924⟩,Z3141,Z5248⟩,⟨⟨(R u21 Z1105 21),(R Z6803 u82 82),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u41 Z2204 41),Z7604,(R u41 Z2204 41),(R u41 Z2204 41)⟩,Z3452,Z5565⟩,⟨⟨(R u89 Z1397 89),(R Z6957 u82 82),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2475 112),Z3760,(R Z5964 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6046 u82 82),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1466,Z7007,Z1466,Z1466⟩,Z2628,Z3827⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z6378 u82 82),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1765,(R (R Z7202 u74 74) u82 82),Z1765,Z1765⟩,Z2987,Z4932⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6718,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u101 Z2018 101),(R Z7491 u82 82),(R u101 Z2018 101),(R u101 Z2018 101)⟩,(R u48 (R u32 Z3284 32) 48),Z5428⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6853,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2259 48),(R Z7789 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3519,Z5692⟩⟩,⟨⟨⟨Z256,(R Z6102 u74 74),Z256,Z256⟩,⟨(R u32 Z1575 32),Z7055,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u49 Z2682 49),Z3862⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6426,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1831,(R Z7226 u74 74),Z1831,Z1831⟩,Z3044,Z5028⟩,⟨⟨Z993,(R Z6744 u119 119),Z993,Z993⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),(R (R Z7534 u82 82) u118 118),(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,Z3331,Z5484⟩,⟨⟨(R u96 Z1244 96),(R Z6896 u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2350 48),Z3637,Z5816⟩⟩,⟨⟨⟨Z303,Z6164,Z303,Z303⟩,⟨(R u32 Z1630 32),Z7097,(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R Z2757 u50 50),Z4746⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z6564,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z1868,(R (R Z7316 u82 82) u119 119),Z1868,Z1868⟩,Z3103,Z5164⟩,⟨⟨(R u21 Z1045 21),Z6770,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7566 u82 82),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3412,Z5505⟩,⟨⟨Z1327,Z6922,Z1327,Z1327⟩,(R u112 Z2428 112),Z3697,Z5869⟩⟩,⟨⟨⟨Z366,(R Z6230 u74 74),Z366,Z366⟩,⟨(R u96 Z1656 96),(R Z7141 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2890 u118 118) u119 119),Z4849⟩,⟨⟨(R u77 Z761 77),(R (R Z6674 u118 118) u119 119),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1950,(R Z7365 u118 118),Z1950,Z1950⟩,Z3158,Z5312⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z6809,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2223,(R Z7627 u119 119),Z2223,Z2223⟩,Z3460,Z5576⟩,⟨⟨Z1406,Z6965,Z1406,Z1406⟩,(R u112 Z2479 112),Z3765,Z5989⟩⟩⟩,⟨⟨⟨⟨(R u66 Z181 66),Z6065,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u89 (R u77 Z1504 77) 89),(R Z7028 u118 118),(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,Z2648,Z3842⟩,⟨⟨Z518,(R (R Z6386 u82 82) u119 119),Z518,Z518⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z7210 u74 74) u82 82) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2996,Z4952⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6726 u118 118),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u48 Z2038 48),(R (R Z7497 u82 82) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5453⟩,⟨⟨(R u32 Z1209 32),(R (R Z6874 u118 118) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2275 112),Z7794,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3528,Z5726⟩⟩,⟨⟨⟨Z267,Z6120,Z267,Z267⟩,⟨(R u96 Z1599 96),(R Z7063 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u49 (R u21 Z2694 21) 49),Z3868⟩,⟨⟨Z588,(R Z6432 u118 118),Z588,Z588⟩,⟨Z1844,(R (R Z7261 u74 74) u119 119),Z1844,Z1844⟩,(R Z3051 u115 115),Z5056⟩,⟨⟨Z1021,(R Z6748 u74 74),Z1021,Z1021⟩,⟨Z2136,(R Z7538 u82 82),Z2136,Z2136⟩,Z3341,Z5491⟩,⟨⟨(R u89 Z1284 89),Z6900,(R u89 Z1284 89),(R u89 Z1284 89)⟩,(R u48 Z2363 48),Z3644,Z5833⟩⟩,⟨⟨⟨Z334,(R (R Z6178 u74 74) u82 82),Z334,Z334⟩,⟨(R u96 Z1643 96),(R Z7103 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2796,Z4758⟩,⟨⟨Z671,(R Z6582 u118 118),Z671,Z671⟩,⟨(R u101 Z1900 101),Z7323,(R u101 Z1900 101),(R u101 Z1900 101)⟩,Z3109,Z5193⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z6777,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z2188 u74 74),(R Z7593 u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3427,Z5511⟩,⟨⟨Z1360,(R Z6928 u119 119),Z1360,Z1360⟩,(R u112 Z2433 112),Z3704,Z5874⟩⟩,⟨⟨⟨Z382,Z6254,Z382,Z382⟩,⟨Z1723,(R Z7165 u118 118),Z1723,Z1723⟩,(R u113 (R u89 Z2928 89) 113),Z4867⟩,⟨⟨Z777,(R Z6688 u118 118),Z777,Z777⟩,⟨(R u101 Z1957 101),Z7369,(R u101 Z1957 101),(R u101 Z1957 101)⟩,Z3222,Z5336⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z6816,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2235,Z7735,Z2235,Z2235⟩,Z3488,Z5582⟩,⟨⟨(R u32 Z1431 32),Z6969,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2483 112),Z3773,Z5994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z6016 u119 119),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u96 Z1446 96),(R Z6997 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u113 Z2507 113),Z3810⟩,⟨⟨Z404,(R Z6276 u118 118),Z404,Z404⟩,⟨Z1750,(R (R Z7174 u74 74) u82 82),Z1750,Z1750⟩,Z2958,Z4907⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6704,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1994,(R Z7390 u118 118),Z1994,Z1994⟩,Z3260,Z5381⟩,⟨⟨(R u21 Z1163 21),(R Z6844 u119 119),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2240,Z7740,Z2240,Z2240⟩,Z3496,Z5642⟩⟩,⟨⟨⟨Z187,(R Z6084 u118 118),Z187,Z187⟩,⟨(R u32 Z1534 32),(R Z7044 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2670,Z3855⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6396 u82 82),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7217 u74 74),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3009,Z4974⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6731 u74 74),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u112 Z2058 112),(R Z7525 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3321,Z5471⟩,⟨⟨(R u32 Z1221 32),(R Z6884 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u41 Z2301 41),(R Z7849 u119 119),(R u41 Z2301 41),(R u41 Z2301 41)⟩,Z3616,Z5760⟩⟩,⟨⟨⟨Z289,(R Z6150 u118 118),Z289,Z289⟩,⟨(R u96 Z1605 96),(R Z7085 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2744,Z3877⟩,⟨⟨(R Z614 u74 74),Z6534,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1852,(R (R (R Z7283 u74 74) u118 118) u119 119),Z1852,Z1852⟩,Z3075,Z5101⟩,⟨⟨(R Z1036 u82 82),(R Z6758 u74 74),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u41 Z2145 41),(R (R Z7559 u82 82) u118 118),(R u41 Z2145 41),(R u41 Z2145 41)⟩,Z3380,Z5497⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),(R Z6908 u74 74),(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,(R u112 Z2389 112),Z3652,Z5849⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6196 u74 74),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1649 96),Z7131,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2810 u51 51),Z4806⟩,⟨⟨(R u77 Z706 77),Z6598,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),Z7356,(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,(R Z3131 u57 57),Z5225⟩,⟨⟨Z1095,(R Z6800 u82 82),Z1095,Z1095⟩,⟨(R u41 Z2201 41),(R Z7600 u118 118),(R u41 Z2201 41),(R u41 Z2201 41)⟩,Z3436,Z5557⟩,⟨⟨(R u89 Z1390 89),(R Z6953 u82 82),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u112 Z2472 112),Z3756,Z5956⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6036 u74 74),Z159,Z159⟩,⟨(R u96 Z1456 96),(R Z7004 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2550 113),Z3823⟩,⟨⟨Z475,(R Z6350 u82 82),Z475,Z475⟩,⟨Z1755,(R (R Z7184 u74 74) u119 119),Z1755,Z1755⟩,(R (R Z2967 u50 50) u57 57),Z4922⟩,⟨⟨Z894,(R Z6714 u74 74),Z894,Z894⟩,⟨(R u101 Z2007 101),(R Z7394 u119 119),(R u101 Z2007 101),(R u101 Z2007 101)⟩,(R u48 (R u32 Z3274 32) 48),Z5417⟩,⟨⟨Z1191,Z6850,Z1191,Z1191⟩,⟨(R u48 Z2253 48),(R Z7765 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3505,Z5671⟩⟩,⟨⟨⟨Z247,Z6094,Z247,Z247⟩,⟨(R u96 Z1556 96),(R Z7051 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2678 u115 115),Z3859⟩,⟨⟨Z548,(R Z6400 u82 82),Z548,Z548⟩,⟨Z1821,(R (R Z7223 u74 74) u119 119),Z1821,Z1821⟩,(R (R Z3023 u51 51) u57 57),Z5014⟩,⟨⟨Z989,Z6739,Z989,Z989⟩,⟨(R u112 Z2070 112),(R Z7529 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3326,Z5478⟩,⟨⟨(R u96 Z1236 96),Z6891,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u101 (R u77 Z2336 77) 101),Z3620,Z5809⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6158,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1627 32),(R (R Z7091 u82 82) u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2754,Z4736⟩,⟨⟨(R u77 Z648 77),(R Z6556 u119 119),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1865,(R Z7311 u82 82),Z1865,Z1865⟩,Z3087,Z5137⟩,⟨⟨Z1040,(R Z6765 u82 82),Z1040,Z1040⟩,⟨Z2176,(R (R Z7563 u82 82) u119 119),Z2176,Z2176⟩,Z3394,Z5502⟩,⟨⟨Z1321,(R Z6914 u74 74),Z1321,Z1321⟩,(R u48 Z2407 48),Z3672,Z5861⟩⟩,⟨⟨⟨Z356,(R (R Z6216 u74 74) u118 118),Z356,Z356⟩,⟨(R u96 Z1653 96),Z7135,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2843,Z4828⟩,⟨⟨(R Z747 u13 13),Z6664,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1943,Z7360,Z1943,Z1943⟩,Z3146,Z5257⟩,⟨⟨Z1114,(R Z6804 u82 82),Z1114,Z1114⟩,⟨(R u41 Z2205 41),(R Z7618 u118 118),(R u41 Z2205 41),(R u41 Z2205 41)⟩,Z3454,Z5570⟩,⟨⟨(R u89 Z1400 89),(R Z6958 u82 82),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u112 Z2476 112),Z3761,Z5966⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),(R Z6048 u82 82),(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u21 Z1475 21),Z7008,(R u21 Z1475 21),(R u21 Z1475 21)⟩,Z2645,Z3828⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z6380 u82 82),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1770,(R (R Z7205 u74 74) u82 82),Z1770,Z1770⟩,Z2993,Z4933⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6721,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2021,(R Z7492 u82 82),Z2021,Z2021⟩,(R u112 (R u96 Z3300 96) 112),Z5429⟩,⟨⟨(R Z1199 u119 119),Z6854,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2261 48),(R Z7791 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3521,Z5704⟩⟩,⟨⟨⟨Z261,Z6106,Z261,Z261⟩,⟨(R u32 Z1578 32),Z7058,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u49 Z2686 49),Z3863⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6428,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1833,(R Z7248 u74 74),Z1833,Z1833⟩,(R Z3046 u115 115),Z5035⟩,⟨⟨Z999,Z6745,Z999,Z999⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R Z7535 u82 82) u119 119),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,Z3333,Z5486⟩,⟨⟨(R u96 Z1245 96),(R Z6897 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2360 48),Z3639,Z5826⟩⟩,⟨⟨⟨Z308,Z6166,Z308,Z308⟩,⟨(R u32 Z1632 32),Z7098,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R Z2759 u50 50),Z4747⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z6566,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1869,(R Z7318 u82 82),Z1869,Z1869⟩,Z3104,Z5177⟩,⟨⟨(R u21 Z1046 21),Z6773,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z2185 u74 74) u105 105),Z7588,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3417,Z5506⟩,⟨⟨(R u89 Z1337 89),Z6923,(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2429 112),Z3699,Z5870⟩⟩,⟨⟨⟨Z377,(R Z6232 u74 74),Z377,Z377⟩,⟨(R u96 Z1657 96),Z7143,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z2892 u118 118),Z4859⟩,⟨⟨(R u77 Z764 77),(R (R Z6676 u118 118) u119 119),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u101 Z1951 101),(R Z7366 u119 119),(R u101 Z1951 101),(R u101 Z1951 101)⟩,Z3163,Z5325⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z6813 u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2224,Z7630,Z2224,Z2224⟩,Z3462,Z5579⟩,⟨⟨(R u32 Z1419 32),(R Z6966 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2480 112),Z3767,Z5990⟩⟩⟩,⟨⟨⟨⟨(R u66 Z182 66),Z6066,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u89 (R u77 Z1511 77) 89),(R Z7029 u118 118),(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,(R (R Z2649 u50 50) u51 51),Z3847⟩,⟨⟨Z519,(R (R Z6387 u82 82) u119 119),Z519,Z519⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z7211 u74 74) u82 82) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2998,Z4960⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6727 u119 119),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2041 48),(R Z7498 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3317,Z5463⟩,⟨⟨(R u32 Z1215 32),(R Z6876 u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2280 112),(R Z7837 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3572,Z5737⟩⟩,⟨⟨⟨(R Z268 u2 2),Z6130,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1600 96),(R Z7064 u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u49 (R u21 Z2699 21) 49),Z3869⟩,⟨⟨Z590,(R Z6434 u119 119),Z590,Z590⟩,⟨Z1845,(R Z7262 u74 74),Z1845,Z1845⟩,Z3052,Z5057⟩,⟨⟨Z1022,(R (R Z6750 u74 74) u82 82),Z1022,Z1022⟩,⟨(R u41 Z2138 41),(R (R Z7553 u82 82) u119 119),(R u41 Z2138 41),(R u41 Z2138 41)⟩,Z3351,Z5492⟩,⟨⟨(R u89 Z1287 89),(R Z6901 u74 74),(R u89 Z1287 89),(R u89 Z1287 89)⟩,(R u48 Z2364 48),Z3645,Z5834⟩⟩,⟨⟨⟨Z335,(R (R Z6180 u74 74) u82 82),Z335,Z335⟩,⟨(R u96 Z1644 96),Z7104,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2797,Z4767⟩,⟨⟨(R Z693 u13 13),(R Z6584 u118 118),(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u101 Z1905 101),Z7329,(R u101 Z1905 101),(R u101 Z1905 101)⟩,Z3115,Z5194⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z6778,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2189,Z7594,Z2189,Z2189⟩,Z3428,Z5526⟩,⟨⟨Z1380,Z6930,Z1380,Z1380⟩,(R u112 Z2435 112),Z3706,(R Z5887 u74 74)⟩⟩,⟨⟨⟨Z383,Z6257,Z383,Z383⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7166 u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2930 113),Z4875⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6692 u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u101 Z1959 101),Z7386,(R u101 Z1959 101),(R u101 Z1959 101)⟩,Z3225,Z5339⟩,⟨⟨Z1148,Z6817,Z1148,Z1148⟩,⟨(R Z2236 u105 105),(R Z7736 u118 118),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3489,Z5583⟩,⟨⟨(R u32 Z1432 32),Z6970,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2484 112),Z3774,Z6006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18710 ok18710)
