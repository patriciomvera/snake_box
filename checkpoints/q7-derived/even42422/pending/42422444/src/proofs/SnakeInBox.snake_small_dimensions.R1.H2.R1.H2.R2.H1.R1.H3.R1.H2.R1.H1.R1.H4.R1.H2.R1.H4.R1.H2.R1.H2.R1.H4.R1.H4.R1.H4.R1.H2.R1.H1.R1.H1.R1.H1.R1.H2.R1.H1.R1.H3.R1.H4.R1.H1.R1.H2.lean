import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s15735 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 882795697723179044) (lf 548875) (lf 548875)) (node (lf 104465954168982) (lf 111056177938470) (lf 104465954168982) (lf 104465954168982)) (lf 16980582613) (lf 6862999529118679597084)) (node (node (lf 43432789811215) (lf 738665108229881864) (lf 43432789811215) (lf 43432789811215)) (lf 1515681) (lf 3260675) (lf 9371846801737359360040)) (node (node (lf 10404224882845128286218) (lf 78072573640718) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1695823) (lf 3195205) (lf 9372026955618059157562)) (node (node (lf 57727112241189) (lf 966764) (lf 57727112241189) (lf 57727112241189)) (lf 999920078253801626) (lf 3539325) (lf 1125988426924900364))) (node (node (node (lf 22541666230281) (lf 17247862822) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622825) (lf 909834883848290372) (lf 16711622825) (lf 16711622825)) (lf 13872528070709319761976) (lf 8855419025868775440412)) (node (node (lf 44531361882121) (lf 639588118403596300) (lf 44531361882121) (lf 44531361882121)) (lf 117111478853765) (lf 3457297) (lf 8043618180232095678508)) (node (node (lf 10478164998020239958028) (lf 90170288537626) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 14027399313) (lf 3293523) (lf 9371927891819419615318)) (node (node (lf 1417261) (lf 738675005982015514) (lf 1417261) (lf 1417261)) (lf 8523604059) (lf 7600770206279531741200) (lf 78073983582222))) (node (node (node (lf 7379382255801213173892) (lf 17247830086) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094009373) (lf 111057654399050) (lf 4094009373) (lf 4094009373)) (lf 140204578660539) (lf 7896044219945569435678)) (node (node (lf 1252047977422454807) (lf 693631316348059660) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 114912455598217) (lf 3522847) (lf 9297996782744185028662)) (node (node (lf 122606218043535) (lf 137449960325156) (lf 122606218043535) (lf 122606218043535)) (lf 65426781003847) (lf 3195235) (lf 10805641224)) (node (node (lf 1564847) (lf 84669375332378) (lf 1564847) (lf 1564847)) (lf 1826977) (lf 8043483061248158040088) (lf 1318994))) (node (node (node (lf 42333143965709) (lf 17247944808) (lf 42333143965709) (lf 42333143965709)) (lf 8523341855) (lf 1153061709118423230) (lf 8855220874082240544808)) (node (node (lf 10330573028833030774792) (lf 107761669537806) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 120410416455883) (lf 3277107) (lf 9372080996614564446262)) (node (node (lf 1351717) (lf 852038) (lf 1351717) (lf 1351717)) (lf 16711885013) (lf 3309943) (lf 88519813808136)) (node (node (lf 20535754804) (lf 909817292601770020) (lf 20535754804) (lf 20535754804)) (lf 8255283307) (lf 9371864807339775852568) (lf 141297311170582)))) (node (node (node (node (lf 1204359) (lf 90170758889508) (lf 1204359) (lf 1204359)) (node (lf 104465954168982) (lf 1126010965704917030) (lf 104465954168982) (lf 104465954168982)) (lf 16913465556) (lf 7822257242551085383708)) (node (node (lf 43433863536651) (lf 909801896485896200) (lf 43433863536651) (lf 43433863536651)) (lf 2105505) (lf 3326211) (lf 8855401018067335692328)) (node (node (lf 102815008776339) (lf 78072305467406) (lf 102815008776339) (lf 102815008776339)) (lf 14966972619) (lf 3211591) (lf 8855401035659521736776)) (node (node (lf 57727649128457) (lf 738672806958759958) (lf 57727649128457) (lf 57727649128457)) (lf 6241869853) (lf 3506559) (lf 725164211931660302))) (node (node (node (lf 1188989886728896521) (lf 141304022384678) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8254873627) (lf 1126007667170099268) (lf 8254873627) (lf 8254873627)) (lf 69827377979483) (lf 9372026939125384740892)) (node (node (lf 82209907429036952849055752) (lf 107761535320076) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 116561924366468) (lf 3293463) (lf 7600878309163263246382)) (node (node (lf 17044242358287) (lf 111061009776666) (lf 17044242358287) (lf 17044242358287)) (lf 1522266157712302146) (lf 3539285) (lf 9150666044325327929434)) (node (node (lf 11068532865973856010252) (lf 738675008532152346) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 8523603999) (lf 7895963147455695224848) (lf 10805755926))) (node (node (node (lf 7379454317793767399556) (lf 17247944774) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12685107373) (lf 7248609362) (lf 12685107373) (lf 12685107373)) (lf 138555311210682) (lf 9297996769550045495326)) (node (node (lf 118207768879251) (lf 76970511876108) (lf 118207768879251) (lf 118207768879251)) (lf 118761216090248) (lf 3326245) (lf 7896125297933001785398)) (node (node (lf 8191210140627843104918) (lf 671782) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 65426780905495) (lf 3342691) (lf 725164211529007112)) (node (node (lf 7583703087) (lf 90165456715812) (lf 7583703087) (lf 7583703087)) (lf 1810593) (lf 7895918115857467949080) (lf 1319020))) (node (node (node (lf 112711552868493) (lf 141304022384748) (lf 112711552868493) (lf 112711552868493)) (lf 17114325167) (lf 1056889) (lf 7896026211044618059816)) (node (node (lf 972878685320454280) (lf 9530310670) (lf 972878685320454280) (lf 972878685320454280)) (lf 1679437) (lf 3424565) (lf 8043708259921224646714)) (node (node (lf 95119098552453) (lf 13556662346) (lf 95119098552453) (lf 95119098552453)) (lf 67626206978131) (lf 3424633) (lf 17248124940)) (node (node (lf 4094074917) (lf 90167872995364) (lf 4094074917) (lf 4094074917)) (lf 68727060930637) (lf 6862900449926877265948) (lf 738678859909857306)))) (node (node (node (node (lf 13221568645) (lf 10805100582) (lf 13221568645) (lf 13221568645)) (node (lf 3825639465) (lf 137447141425190) (lf 3825639465) (lf 3825639465)) (lf 138555109834932) (lf 9297996768450533867548)) (node (node (lf 113811198828687) (lf 74772294189064) (lf 113811198828687) (lf 113811198828687)) (lf 614467) (lf 3482023) (lf 9371927866530652176424)) (node (node (lf 837756402579759250) (lf 90170020102166) (lf 837756402579759250) (lf 837756402579759250)) (lf 5436465225) (lf 3195211) (lf 9372026963314640552008)) (node (node (lf 828759099802157192) (lf 909809593067290646) (lf 828759099802157192) (lf 828759099802157192)) (lf 8389369885) (lf 1144046255204073539) (lf 88520216068110))) (node (node (node (lf 84122371432581) (lf 107762944933956) (lf 84122371432581) (lf 84122371432581)) (node (lf 16845889723) (lf 111058593857606) (lf 16845889723) (lf 16845889723)) (lf 68727731871803) (lf 7895963155152276619294)) (node (node (lf 7674638256168252833928) (lf 9396092940) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1468220762355195970) (lf 3522841) (lf 9150485876150976970798)) (node (node (lf 52228882915343) (lf 10335731738) (lf 52228882915343) (lf 52228882915343)) (lf 51132995625029) (lf 3375457) (lf 9298276037806919712880)) (node (node (lf 11611185293) (lf 84669374971930) (lf 11611185293) (lf 11611185293)) (lf 14967070879) (lf 9371765723749927010320) (lf 17248321572))) (node (node (node (lf 1812062219) (lf 111061479899210) (lf 1812062219) (lf 1812062219)) (node (lf 16980091053) (lf 7919730792) (lf 16980091053) (lf 16980091053)) (lf 14020102025499227422780) (lf 8043735266125826129950)) (node (node (lf 100615985488019) (lf 1125976880844161036) (lf 100615985488019) (lf 100615985488019)) (lf 43435877294091) (lf 3309863) (lf 8043744286519220420662)) (node (node (lf 270367) (lf 16778215462) (lf 270367) (lf 270367)) (lf 122060287959190) (lf 3342697) (lf 141296371548168)) (node (node (lf 7583703057) (lf 882795693897973796) (lf 7583703057) (lf 7583703057)) (lf 1712289) (lf 7895990173451506008088) (lf 16778535034))) (node (node (node (lf 918828891648401540) (lf 639585916427550728) (lf 918828891648401540) (lf 918828891648401540)) (lf 96718788214909369626001440) (lf 2105593) (lf 7379535391378320605224)) (node (node (lf 50029859676187) (lf 693632410490978318) (lf 50029859676187) (lf 50029859676187)) (lf 59928551661581) (lf 3375425) (lf 8043744288718243676218)) (node (node (lf 30239724216359) (lf 137452510462026) (lf 30239724216359) (lf 30239724216359)) (lf 50033349713947) (lf 3539321) (lf 88520081588236)) (node (node (lf 1499191) (lf 1125990074984349732) (lf 1499191) (lf 1499191)) (lf 2089167) (lf 8855148809891132719132) (lf 141297579507738)))) (node (node (node (node (lf 9597689991) (lf 17247649830) (lf 9597689991) (lf 9597689991)) (node (lf 8120639513) (lf 7919730726) (lf 8120639513) (lf 8120639513)) (lf 1684412239320891446) (lf 8043699236229295472668)) (node (node (lf 927837191354318991) (lf 5682236762817187397644) (lf 927837191354318991) (lf 927837191354318991)) (lf 1459212463588810818) (lf 3244301) (lf 9372062974519473537064)) (node (node (lf 51129237069837) (lf 10067181590) (lf 51129237069837) (lf 51129237069837)) (lf 14027448521) (lf 3162451) (lf 9372062994310682837068)) (node (node (lf 12550791341) (lf 82471291240470) (lf 12550791341) (lf 12550791341)) (lf 16980353237) (lf 6862891436130552741904) (lf 141296774299662))) (node (node (node (lf 110511187435657) (lf 141300800766022) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094124061) (lf 7919697990) (lf 4094124061) (lf 4094124061)) (lf 67627146502203) (lf 8043600158137004769310)) (node (node (lf 30238650343447) (lf 675616917838544908) (lf 30238650343447) (lf 30238650343447)) (lf 40136939708425) (lf 3440925) (lf 9371864822732938641460)) (node (node (lf 86441664369572614550798350) (lf 111061680865316) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 14832804037) (lf 3490145) (lf 1319041)) (node (node (lf 11142112670088899641358) (lf 882790194863439898) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 1827037) (lf 9372026932528314974224) (lf 1318982))) (node (node (node (lf 15944059559947) (lf 10805493842) (lf 15944059559947) (lf 15944059559947)) (lf 4228309023) (lf 2089087) (lf 9371927861033094037534)) (node (node (lf 7896026205551489900690) (lf 82472901722126) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 58829979607051) (lf 3359023) (lf 9298140897932261146678)) (node (node (lf 1319071) (lf 13154222148) (lf 1319071) (lf 1319071)) (lf 8120901657) (lf 3506545) (lf 88519813693448)) (node (node (lf 11879686289) (lf 90165456977956) (lf 11879686289) (lf 11879686289)) (lf 66528037642281) (lf 8043618169236979400728) (lf 141297310810134))) (node (node (node (lf 17043571204107) (lf 111059801817096) (lf 17043571204107) (lf 17043571204107)) (lf 2105535) (lf 3195139) (lf 9150422822457658785832)) (node (node (lf 32437673615371) (lf 738668412133474318) (lf 32437673615371) (lf 32437673615371)) (lf 112713566560397) (lf 3506497) (lf 9150566947541339553850)) (node (node (lf 161631833538599) (lf 16778215506) (lf 161631833538599) (lf 161631833538599)) (lf 138003542139083) (lf 3277179) (lf 88520081948684)) (node (node (lf 7986405415) (lf 6979895334) (lf 7986405415) (lf 7986405415)) (lf 139654084542638) (lf 7379454319987958022172) (lf 88521021767706))))) (node (node (node (node (node (lf 17314627594) (lf 90170758578212) (lf 17314627594) (lf 17314627594)) (node (lf 12752191671) (lf 111057654333478) (lf 12752191671) (lf 12752191671)) (lf 16980582581) (lf 8043591149838238384156)) (node (node (lf 43433863553039) (lf 738665111182671880) (lf 43433863553039) (lf 43433863553039)) (lf 2105529) (lf 3285391) (lf 9371864816135868874792)) (node (node (lf 10404368998033204142090) (lf 78073244729358) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 43435743043599) (lf 3293509) (lf 9372080998813587701818)) (node (node (lf 57727649128487) (lf 16778215542) (lf 57727649128487) (lf 57727649128487)) (lf 1126021967399051418) (lf 3359103) (lf 10805690382))) (node (node (node (lf 40133852274697) (lf 10805493798) (lf 40133852274697) (lf 40133852274697)) (node (lf 1531963) (lf 9224281871739832057924) (lf 1531963) (lf 1531963)) (lf 140754200232120) (lf 9150566931048665137180)) (node (node (lf 82208726765350394861289480) (lf 639588120819515404) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 954875284611965060) (lf 3490065) (lf 9371864818334892130348)) (node (node (lf 990895282853224602) (lf 10335076378) (lf 990895282853224602) (lf 990895282853224602)) (lf 16174948497) (lf 3342675) (lf 9150666042126304673878)) (node (node (lf 59926403915789) (lf 7453223280784909303834) (lf 59926403915789) (lf 59926403915789)) (lf 6376087583) (lf 7895918111459421437968) (lf 141296774594574))) (node (node (node (lf 7379454313395251101828) (lf 10805411910) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8389107757) (lf 111058593923146) (lf 8389107757) (lf 8389107757)) (lf 139654890217690) (lf 8043618172535514284062)) (node (node (lf 1252047979033116695) (lf 738667307253137420) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 119310502109321) (lf 3178789) (lf 8855337975369133785142)) (node (node (lf 122608365592727) (lf 13153894438) (lf 122608365592727) (lf 122608365592727)) (lf 47834326425623) (lf 3228003) (lf 17248092168)) (node (node (lf 1433743) (lf 84669643767834) (lf 1433743) (lf 1433743)) (lf 1810649) (lf 6420178589958019465240) (lf 2105426))) (node (node (node (lf 9887797121270329483274) (lf 141304022384744) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12819325103) (lf 2105473) (lf 9297942731852075089960)) (node (node (lf 101715094462601) (lf 9530032142) (lf 101715094462601) (lf 101715094462601)) (lf 13826097355) (lf 3309875) (lf 8855337977568157040698)) (node (node (lf 160531650773029) (lf 884806) (lf 160531650773029) (lf 160531650773029)) (lf 16711885001) (lf 3342711) (lf 141296371941384)) (node (node (lf 20535787572) (lf 9224281854147646013476) (lf 20535787572) (lf 20535787572)) (lf 7315742795) (lf 9372026936926361485336) (lf 141297311350806)))) (node (node (node (node (lf 9798992004) (lf 141298250989604) (lf 9798992004) (lf 9798992004)) (node (lf 12752183446) (lf 6979993638) (lf 12752183446) (lf 12752183446)) (lf 16913465524) (lf 8043618171436002656284)) (node (node (lf 9961593105864873598986) (lf 74772293926920) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 9445588753034933305504) (lf 3350935) (lf 9150548923247225389096)) (node (node (lf 120407194820755) (lf 78073244991502) (lf 120407194820755) (lf 120407194820755)) (lf 122609439694991) (lf 3260743) (lf 9150548940839411433544)) (node (node (lf 89464347826477860678565896) (lf 738672807764066326) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8389369941) (lf 711654507528044572) (lf 738678859104550926))) (node (node (node (lf 92918464454791) (lf 107762944622660) (lf 92918464454791) (lf 92918464454791)) (node (lf 11585104751533025091610) (lf 107760059220036) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 69827377979451) (lf 9372080982320913285148)) (node (node (lf 79724190736521) (lf 9395814412) (lf 79724190736521) (lf 79724190736521)) (lf 47834058006599) (lf 3408153) (lf 7896026214343152943150)) (node (node (lf 34636696870935) (lf 10335436826) (lf 34636696870935) (lf 34636696870935)) (lf 1522266157846519874) (lf 3359067) (lf 9372026973210245202010)) (node (node (lf 11879686309) (lf 738675009203240986) (lf 11879686309) (lf 11879686309)) (lf 14967070935) (lf 9297915697060171284496) (lf 17248206870))) (node (node (node (lf 1006739467) (lf 141304022384710) (lf 1006739467) (lf 1006739467)) (node (lf 12685058221) (lf 7919698002) (lf 12685058221) (lf 12685058221)) (lf 139654822838458) (lf 9371783745845017919518)) (node (node (lf 118208171548823) (lf 76972793577484) (lf 118208171548823) (lf 118208171548823)) (lf 972891882211803272) (lf 3162407) (lf 9371864823832450269238)) (node (node (lf 8191210140627843104910) (lf 852006) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14899937495) (lf 3178857) (lf 88519813152776)) (node (node (lf 3288702993) (lf 882795691616272420) (lf 3288702993) (lf 3288702993)) (lf 2105561) (lf 8043492068447412797464) (lf 2105452))) (node (node (node (lf 112711552966797) (lf 141304022384758) (lf 112711552966797) (lf 112711552966797)) (lf 17114325151) (lf 1056881) (lf 8855256902879259574312)) (node (node (lf 1269787) (lf 9530425358) (lf 1269787) (lf 1269787)) (lf 59928551710789) (lf 3522871) (lf 9150512904345811009594)) (node (node (lf 94569275629700) (lf 13556842570) (lf 94569275629700) (lf 94569275629700)) (lf 51133398278171) (lf 3449251) (lf 725162012774154252)) (node (node (lf 1387141674337476644) (lf 1125990074984054820) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 68727060930605) (lf 7600770212876601507868) (lf 88521021112346)))) (node (node (node (node (lf 11074117765) (lf 17247551526) (lf 11074117765) (lf 11074117765)) (node (lf 3825639449) (lf 7248609318) (lf 3825639449) (lf 3825639449)) (lf 66528440148023) (lf 9371783744745506291740)) (node (node (lf 783713206245908614) (lf 74773770584072) (lf 783713206245908614) (lf 783713206245908614)) (lf 680003) (lf 3514795) (lf 9298239969427482083368)) (node (node (lf 981871590655615122) (lf 10066640918) (lf 981871590655615122) (lf 981871590655615122)) (lf 5436416017) (lf 3244363) (lf 9372062992111659581512)) (node (node (lf 101166882300068) (lf 82468875321366) (lf 101166882300068) (lf 101166882300068)) (lf 14832853205) (lf 5829855753602429288464) (lf 141296774201358))) (node (node (node (lf 92919001325701) (lf 141300398473284) (lf 92919001325701) (lf 92919001325701)) (node (lf 16845856923) (lf 1126010965704917062) (lf 16845856923) (lf 16845856923)) (lf 69827243630683) (lf 6715398556030482104350)) (node (node (lf 10403111059) (lf 9396125708) (lf 10403111059) (lf 10403111059)) (lf 1468220762757849154) (lf 3244315) (lf 9150666020136072118318)) (node (node (lf 52231030431771) (lf 137449289236506) (lf 52231030431771) (lf 52231030431771)) (lf 12544200349672429731908) (lf 3408225) (lf 9372063014101892137072)) (node (node (lf 846773498580074636) (lf 84669643407386) (lf 846773498580074636) (lf 846773498580074636)) (lf 14967038159) (lf 8043618164838932889616) (lf 1318950))) (node (node (node (lf 5033287691) (lf 141300801126474) (lf 5033287691) (lf 5033287691)) (lf 4228341815) (lf 14020102025498287898684) (lf 8855419026968287068190)) (node (node (lf 118208171532435) (lf 76972793839628) (lf 118208171532435) (lf 118208171532435)) (lf 58829979639883) (lf 3326247) (lf 8855401025763917086774)) (node (node (lf 270365) (lf 13153910852) (lf 270365) (lf 270365)) (lf 8120901719) (lf 3285391) (lf 909815644542287880)) (node (node (lf 11879702701) (lf 882795694837497892) (lf 11879702701) (lf 11879702701)) (lf 9445732885817342951584) (lf 7896026202248525037592) (lf 725164212468531222))) (node (node (node (lf 918828892453732493) (lf 90169080578056) (lf 918828892453732493) (lf 918828892453732493)) (lf 1564857) (lf 2105585) (lf 7600896320263237877800)) (node (node (lf 32437539397643) (lf 693632413443768334) (lf 32437539397643) (lf 32437539397643)) (lf 114912724082885) (lf 3408193) (lf 9298122885732774887482)) (node (node (lf 1324087980348211239) (lf 852050) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 67626072694811) (lf 3187075) (lf 882794047046451212)) (node (node (lf 3825655847) (lf 107757643005990) (lf 3825655847) (lf 3825655847)) (lf 2089135) (lf 9150296715071022415900) (lf 909815645750247450)))) (node (node (node (node (lf 10134560903) (lf 10805379110) (lf 10134560903) (lf 10134560903)) (node (lf 12416639145) (lf 137447141638182) (lf 12416639145) (lf 12416639145)) (lf 1684415537855774774) (lf 9371864809538799108124)) (node (node (lf 927837191354310790) (lf 6051171644292049518604) (lf 927837191354310790) (lf 927837191354310790)) (lf 1459212463857246274) (lf 3244303) (lf 9372080988917983051816)) (node (node (lf 10478164982626875817996) (lf 10067214358) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 14027432137) (lf 3195219) (lf 9372081008709192351820)) (node (node (lf 1425580) (lf 82470351978518) (lf 1425580) (lf 1425580)) (lf 16980353229) (lf 7379400270195359711248) (lf 88520216346638))) (node (node (node (lf 110512261177481) (lf 10805198918) (lf 110512261177481) (lf 110512261177481)) (node (lf 8389107771) (lf 7919730758) (lf 8389107771) (lf 8389107771)) (lf 13946297033705294348346) (lf 9371765731446508404766)) (node (node (lf 47830836387863) (lf 6051225687487578062860) (lf 47830836387863) (lf 47830836387863)) (lf 57729796874311) (lf 3490077) (lf 9372026952319524274228)) (node (node (lf 86441664369572614550765582) (lf 11006525476) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 120960776315076) (lf 3514795) (lf 17247944737)) (node (node (lf 11879702671) (lf 84667898839066) (lf 11879702671) (lf 11879702671)) (lf 1827033) (lf 6862891440528599253016) (lf 2105414))) (node (node (node (lf 42332338626571) (lf 17247944786) (lf 42332338626571) (lf 42332338626571)) (lf 8523341879) (lf 14093889002893577273406) (lf 9372026940224896368670)) (node (node (lf 7896026205551489900678) (lf 84671925010446) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 99740291179273090748661770) (lf 3506479) (lf 9150666024534118629430)) (node (node (lf 1319069) (lf 13154304068) (lf 1319069) (lf 1319069)) (lf 14564384981) (lf 3211639) (lf 141296371826696)) (node (node (lf 16174686381) (lf 90167872897060) (lf 16174686381) (lf 16174686381)) (lf 62129453998121) (lf 7600959361861928157208) (lf 88520752939030))) (node (node (node (lf 25839664226315) (lf 9127657480) (lf 25839664226315) (lf 25839664226315)) (lf 1548449) (lf 3219847) (lf 7896107275837910876200)) (node (node (lf 50029859659787) (lf 78070023503886) (lf 50029859659787) (lf 50029859659787)) (lf 990906280989769924) (lf 3522881) (lf 9298140900131284402234)) (node (node (lf 1384489) (lf 884840) (lf 1384489) (lf 1384489)) (lf 138003676356811) (lf 3391869) (lf 141296640081932)) (node (node (lf 7986405399) (lf 7248330790) (lf 7986405399) (lf 7986405399)) (lf 13577380161132188794928) (lf 8043537106642709839900) (lf 141297579900954))))) (node (node (node (node (node (lf 1106053) (lf 90165456699425) (lf 1106053) (lf 1106053)) (node (lf 104465954168982) (lf 111057922768934) (lf 104465954168982) (lf 104465954168982)) (lf 16711852213) (lf 6863008536317934354460)) (node (node (lf 25840603750411) (lf 738665113598590984) (lf 25840603750411) (lf 25840603750411)) (lf 1450145) (lf 3293443) (lf 7896134297435675148328)) (node (node (lf 10404369013426501148682) (lf 909805195021041678) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 14027448523) (lf 3342661) (lf 9371864833728054919240)) (node (node (lf 57727112241161) (lf 6051225692985136201750) (lf 57727112241161) (lf 57727112241161)) (lf 9224371956933029609626) (lf 3383707) (lf 725162012908371982))) (node (node (node (lf 40134926016521) (lf 17247944742) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094124059) (lf 107759119515716) (lf 4094124059) (lf 4094124059)) (lf 2056315) (lf 9298140883638609985564)) (node (node (lf 82209907429036952849072140) (lf 82472767504396) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 112163609419908) (lf 3211543) (lf 9372026947921477763116)) (node (node (lf 990895282853224588) (lf 107762474844186) (lf 990895282853224588) (lf 990895282853224588)) (lf 12470404365078758056002) (lf 3391829) (lf 9372026971011221946454)) (node (node (lf 11068316686594672459788) (lf 738675006787321882) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 8523604055) (lf 8043492064049366286352) (lf 1125988427059118094))) (node (node (node (lf 7379454317793297612932) (lf 17247862854) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8389107741) (lf 111058594103370) (lf 8389107741) (lf 8389107741)) (lf 139654890217658) (lf 8855274911780210950174)) (node (node (lf 87421443301523) (lf 738667309400621068) (lf 87421443301523) (lf 87421443301523)) (lf 118761216090308) (lf 3195173) (lf 9150485880549023481910)) (node (node (lf 7010483411371519295630) (lf 573478) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 65426781003799) (lf 3260771) (lf 725162012505718792)) (node (node (lf 3288719405) (lf 84670314856474) (lf 3288719405) (lf 3288719405)) (lf 1810641) (lf 6862900447727854010392) (lf 1319016))) (node (node (node (lf 95118293082253) (lf 10805493868) (lf 95118293082253) (lf 95118293082253)) (lf 12819325087) (lf 1056895) (lf 9371729708147047514152)) (node (node (lf 972878685320454294) (lf 111060204470286) (lf 972878685320454294) (lf 972878685320454294)) (lf 14631403723) (lf 3326259) (lf 9150485882748046737466)) (node (node (lf 160532187643941) (lf 966726) (lf 160532187643941) (lf 160532187643941)) (lf 14564270233) (lf 3375481) (lf 725157614727577612)) (node (node (lf 20535787574) (lf 90166933471268) (lf 20535787574) (lf 20535787574)) (lf 8255266891) (lf 9372080980121890029592) (lf 88520753332246)))) (node (node (node (node (lf 9463472261) (lf 1125990077601628196) (lf 9463472261) (lf 9463472261)) (node (lf 3825655833) (lf 7248429094) (lf 3825655833) (lf 3825655833)) (lf 16644735156) (lf 8855274910680699322396)) (node (node (lf 96216999387271) (lf 74774038757384) (lf 96216999387271) (lf 96216999387271)) (lf 565315) (lf 3416479) (lf 8855419032465845207080)) (node (node (lf 120409073901723) (lf 909805195557945358) (lf 120409073901723) (lf 120409073901723)) (lf 13893197967) (lf 3293511) (lf 8855419050058031251528)) (node (node (lf 97318121808009) (lf 738672810179985430) (lf 97318121808009) (lf 97318121808009)) (lf 6241820701) (lf 837755297094647836) (lf 88520215805966))) (node (node (node (lf 110510650499207) (lf 909834887673495620) (lf 110510650499207) (lf 110510650499207)) (node (lf 16845873339) (lf 1126007667170279492) (lf 16845873339) (lf 16845873339)) (lf 68727732002907) (lf 6420223629252828135454)) (node (node (lf 7674638256168252850316) (lf 111060070252556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12027664488512367419458) (lf 3424537) (lf 8043618181331607306286)) (node (node (lf 52228882915351) (lf 10335617050) (lf 52228882915351) (lf 52228882915351)) (lf 1744981) (lf 3539291) (lf 9372063002007264231514)) (node (node (lf 11879686285) (lf 84667093270554) (lf 11879686285) (lf 11879686285)) (lf 14967070927) (lf 6715398548333900709904) (lf 10805788698))) (node (node (node (lf 1812045835) (lf 111061479604298) (lf 1812045835) (lf 1812045835)) (node (lf 16980091061) (lf 137447141605458) (lf 16980091061) (lf 16980091061)) (lf 2072701) (lf 8043681222930297585694)) (node (node (lf 118207768879239) (lf 76973062012940) (lf 118207768879239) (lf 118207768879239)) (lf 1663051) (lf 3211559) (lf 7896134305132256542774)) (node (node (lf 8191210140627843072142) (lf 884774) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 122060287959190) (lf 3211625) (lf 1157532865501102088)) (node (node (lf 3288670225) (lf 7453367401470543560740) (lf 3288670225) (lf 3288670225)) (lf 1777825) (lf 7895963151853741735960) (lf 1319030))) (node (node (node (lf 774704907479523460) (lf 630578717172793352) (lf 774704907479523460) (lf 774704907479523460)) (lf 516157) (lf 2105599) (lf 9150404808059149271080)) (node (node (lf 17044376608779) (lf 137448483930126) (lf 17044376608779) (lf 17044376608779)) (lf 42336231399437) (lf 3359035) (lf 9298086856935755857978)) (node (node (lf 98967322140804) (lf 13556875338) (lf 98967322140804) (lf 98967322140804)) (lf 52232909905947) (lf 3473785) (lf 1157507577001721868)) (node (node (lf 12416622757) (lf 90167873175588) (lf 12416622757) (lf 12416622757)) (lf 62129722466349) (lf 7895918118056491204636) (lf 882794047985975322)))) (node (node (node (node (lf 13221601413) (lf 111061479538726) (lf 13221601413) (lf 13221601413)) (node (lf 8120639541) (lf 7919697958) (lf 8120639541) (lf 8120639541)) (lf 69826975031351) (lf 7527172387765978988572)) (node (node (lf 927828394321764486) (lf 74773770682376) (lf 927828394321764486) (lf 927828394321764486)) (lf 1613893) (lf 3547567) (lf 9372026945722454507560)) (node (node (lf 981886983952629915) (lf 10066903062) (lf 981886983952629915) (lf 981886983952629915)) (lf 7583965201) (lf 3293515) (lf 9372081006510169096264)) (node (node (lf 101166882300040) (lf 82470351716374) (lf 101166882300040) (lf 101166882300040)) (lf 14832853197) (lf 7895891089861657165840) (lf 909815644944941070))) (node (node (node (lf 110511187370117) (lf 1126007669787672644) (lf 110511187370117) (lf 110511187370117)) (node (lf 1126004373065261210) (lf 7248429126) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 69827243630651) (lf 7895990176750040891422)) (node (node (lf 10335994003) (lf 9396207628) (lf 10335994003) (lf 10335994003)) (lf 1646665) (lf 3277083) (lf 9372026949020989390894)) (node (node (lf 52231030431767) (lf 11006165028) (lf 52231030431767) (lf 52231030431767)) (lf 1531274456747122756) (lf 3440993) (lf 9372081028500401651824)) (node (node (lf 1433647) (lf 84670314496026) (lf 1433647) (lf 1433647)) (lf 17114587295) (lf 7527172381168909221904) (lf 2105382))) (node (node (node (lf 5033385995) (lf 17247830098) (lf 5033385995) (lf 5033385995)) (lf 4228341791) (lf 16980598973) (lf 9150566932148176764958)) (node (node (lf 6715326495144419672198) (lf 76973733363724) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 50033081278475) (lf 3457321) (lf 9150548930943806783542)) (node (node (lf 270361) (lf 111063828348996) (lf 270361) (lf 270361)) (lf 8120901717) (lf 3457393) (lf 88519813513224)) (node (node (lf 11879702697) (lf 9224254832549881741348) (lf 11879702697) (lf 11879702697)) (lf 23757406274) (lf 9371765728147973521432) (lf 1157515274254319638))) (node (node (node (lf 918828892453707908) (lf 9127116808) (lf 918828892453707908) (lf 918828892453707908)) (lf 1564849) (lf 3162371) (lf 8043618178033072422952)) (node (node (lf 50029725442059) (lf 738668408912248846) (lf 50029725442059) (lf 50029725442059)) (lf 114912724082829) (lf 3440961) (lf 9371909862027747311674)) (node (node (lf 161631296618535) (lf 884818) (lf 161631296618535) (lf 161631296618535)) (lf 67626072629275) (lf 3219847) (lf 88520081850380)) (node (node (lf 4228309031) (lf 111055641034790) (lf 4228309031) (lf 4228309031)) (lf 1695919) (lf 9297870667660967264284) (lf 88521021472794)))) (node (node (node (node (lf 10134610055) (lf 17247830054) (lf 10134610055) (lf 10134610055)) (node (lf 12416622761) (lf 107759119417412) (lf 12416622761) (lf 12416622761)) (lf 2039929) (lf 8043708243428550230044)) (node (node (lf 1187857) (lf 639588115450806284) (lf 1187857) (lf 1187857)) (lf 117111747322053) (lf 3408145) (lf 7896026213243641315372)) (node (node (lf 10478164998020239958042) (lf 10067296278) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 16174948557) (lf 3227987) (lf 9372026969911710318676)) (node (node (lf 1523884) (lf 738675003834531866) (lf 1523884) (lf 1523884)) (lf 6376087639) (lf 8043483056850111528976) (lf 88520216379406))) (node (node (node (lf 110512261243017) (lf 17247649862) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094074909) (lf 137447141638214) (lf 4094074909) (lf 4094074909)) (lf 13946306040904549089338) (lf 7379535385880762466334)) (node (node (lf 47832447000599) (lf 693631310979350540) (lf 47832447000599) (lf 47832447000599)) (lf 57729259986953) (lf 3359007) (lf 7896044233139708969014)) (node (node (lf 87421577519247) (lf 11006705700) (lf 87421577519247) (lf 87421577519247)) (lf 1761367) (lf 3539297) (lf 1157502079175065608)) (node (node (lf 1450159) (lf 84669643669530) (lf 1450159) (lf 1450159)) (lf 1827025) (lf 7379400274593406222360) (lf 13557309514))) (node (node (node (lf 42333143932939) (lf 141304022384722) (lf 42333143932939) (lf 42333143932939)) (lf 4228243487) (lf 14093889002893308837950) (lf 9372080983420424912926)) (node (node (lf 10330573028833030774806) (lf 90169483231246) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 99740291233316286277107722) (lf 3162419) (lf 9372026953419035902006)) (node (node (lf 1319065) (lf 13556596806) (lf 1319065) (lf 1319065)) (lf 14564384969) (lf 3252619) (lf 88519813726216)) (node (node (lf 16174686353) (lf 909817290185850916) (lf 16174686353) (lf 16174686353)) (lf 66527500509225) (lf 7822320290746845429784) (lf 141297311072278))) (node (node (node (lf 43431850270731) (lf 9127772168) (lf 43431850270731) (lf 43431850270731)) (lf 2105533) (lf 3227907) (lf 8043681228427855724584)) (node (node (lf 50031738740763) (lf 78070828810254) (lf 50031738740763) (lf 50031738740763)) (lf 990906280989769868) (lf 3547567) (lf 9371927876426256826426)) (node (node (lf 26940786663461) (lf 966760) (lf 26940786663461) (lf 26940786663461)) (lf 138003407790235) (lf 3416479) (lf 88520082161676)) (node (node (lf 65424633159703) (lf 7919419430) (lf 65424633159703) (lf 65424633159703)) (lf 13577380161131920359472) (lf 6862972507520915324956) (lf 90170758316068))))) (node (node (node (node (node (lf 1204357) (lf 90170758856740) (lf 1204357) (lf 1204357)) (node (lf 12349530262) (lf 111058593857574) (lf 12349530262) (lf 12349530262)) (lf 16980287669) (lf 9371765730346996776988)) (node (node (lf 43432789794827) (lf 74771488620552) (lf 43432789794827) (lf 43432789794827)) (lf 2105521) (lf 3318163) (lf 9298086847040151207976)) (node (node (lf 87421711769747) (lf 78070829072398) (lf 87421711769747) (lf 87421711769747)) (lf 114912858300559) (lf 3162439) (lf 9298086864632337252424)) (node (node (lf 57727112224777) (lf 7231862349700968775702) (lf 57727112224777) (lf 57727112224777)) (lf 8389369947) (lf 3408255) (lf 1157507577135939598))) (node (node (node (lf 40134926082057) (lf 137449758998566) (lf 40134926082057) (lf 40134926082057)) (node (lf 8254890043) (lf 107759387951172) (lf 8254890043) (lf 8254890043)) (lf 69827377979499) (lf 9371927859933582409756)) (node (node (lf 82209907429036952849072136) (lf 84671790792716) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 116561655931012) (lf 3277079) (lf 9372080991117006307372)) (node (node (lf 1302559) (lf 10335338522) (lf 1302559) (lf 1302559)) (lf 1522263958689046594) (lf 3424597) (lf 9372081014206750490710)) (node (node (lf 11068532865974057410572) (lf 738675008263716890) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 6376054815) (lf 7379454313390888255504) (lf 1157562552718147598))) (node (node (node (lf 7379454317793767399558) (lf 10805493830) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12685107381) (lf 1126010965705162826) (lf 12685107381) (lf 12685107381)) (lf 1144052860663316666) (lf 9150422816960100646942)) (node (node (lf 100615582834835) (lf 738667310205927436) (lf 100615582834835) (lf 100615582834835)) (lf 972891882211803272) (lf 3309861) (lf 9371846809433940754486)) (node (node (lf 8191075032088930599054) (lf 13556596774) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 65427317907527) (lf 3309923) (lf 1157507576733286408)) (node (node (lf 3288719377) (lf 909817289648685092) (lf 3288719377) (lf 3288719377)) (lf 2105565) (lf 7379409281792660979736) (lf 2105448))) (node (node (node (lf 112710479126669) (lf 17247944812) (lf 112710479126669) (lf 112710479126669)) (lf 17114325179) (lf 1056893) (lf 7379517376979811090472)) (node (node (lf 7969822190145161576584) (lf 9530130446) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 14631420107) (lf 3391797) (lf 8043699252721969889338)) (node (node (lf 99517413531813) (lf 16778215494) (lf 99517413531813) (lf 99517413531813)) (lf 1794139) (lf 3408249) (lf 10805673996)) (node (node (lf 1482805) (lf 90167201906724) (lf 1482805) (lf 1482805)) (lf 68726792478765) (lf 6420178592157042720796) (lf 141297311465494)))) (node (node (node (node (lf 11074084997) (lf 107762944606246) (lf 11074084997) (lf 11074084997)) (node (lf 8120639543) (lf 7919517734) (lf 8120639543) (lf 8120639543)) (lf 16913170612) (lf 9150422815860589019164)) (node (node (lf 113809185431687) (lf 1125974681820905480) (lf 113809185431687) (lf 113809185431687)) (lf 581699) (lf 3449251) (lf 9150566937645734903848)) (node (node (lf 120409073868947) (lf 78073245270030) (lf 120409073868947) (lf 120409073868947)) (lf 999913480378728590) (lf 3342663) (lf 9298239987019668127816)) (node (node (lf 101716168319113) (lf 82468070014998) (lf 101716168319113) (lf 101716168319113)) (lf 6241755165) (lf 981871586225709086) (lf 141296773939214))) (node (node (node (lf 110512261111943) (lf 107762944720964) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819325083) (lf 111057922768966) (lf 12819325083) (lf 12819325083)) (lf 68727732002875) (lf 7379454321087469649950)) (node (node (lf 7674638256168252850312) (lf 9395912716) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1468216364308684866) (lf 3490073) (lf 8855337970971087274030)) (node (node (lf 34636696870927) (lf 10335649818) (lf 34636696870927) (lf 34636696870927)) (lf 48933972369477) (lf 3318163) (lf 9372081016405773746266)) (node (node (lf 12684992677) (lf 84667898576922) (lf 12684992677) (lf 12684992677)) (lf 17114587355) (lf 7896026197850478526480) (lf 11007172644))) (node (node (node (lf 5033271307) (lf 111057654333473) (lf 5033271307) (lf 5033271307)) (node (lf 12684992669) (lf 137447141720146) (lf 12684992669) (lf 12684992669)) (lf 14020102025499227553852) (lf 8043699237328807100446)) (node (node (lf 118209782161559) (lf 76973733101580) (lf 118209782161559) (lf 118209782161559)) (lf 58829174317131) (lf 3260711) (lf 9371900852629469298742)) (node (node (lf 1318945) (lf 966694) (lf 1318945) (lf 1318945)) (lf 122060287959190) (lf 3309929) (lf 88519813414920)) (node (node (lf 7583703081) (lf 882795692421578788) (lf 7583703081) (lf 7583703081)) (lf 2105553) (lf 7379481339386699038744) (lf 2105462))) (node (node (node (lf 918820095555379332) (lf 78074452492296) (lf 918820095555379332) (lf 918820095555379332)) (lf 1056831) (lf 2105597) (lf 9371765736944066543656)) (node (node (lf 32437673631771) (lf 6051225688587089690638) (lf 32437673631771) (lf 32437673631771)) (lf 59928551710733) (lf 3350935) (lf 9371873833230728282170)) (node (node (lf 98967590576260) (lf 13556957258) (lf 98967590576260) (lf 98967590576260)) (lf 67626072694859) (lf 3506553) (lf 725164211797442572)) (node (node (lf 12685058213) (lf 90167873208356) (lf 12685058213) (lf 12685058213)) (lf 68726792233005) (lf 8043492070646436053020) (lf 88521021374490)))) (node (node (node (node (lf 13221798021) (lf 10805198886) (lf 13221798021) (lf 13221798021)) (node (lf 8120639529) (lf 137447141605414) (lf 8120639529) (lf 8120639529)) (lf 1684415537923153974) (lf 8043681221830785957916)) (node (node (lf 927837190414786694) (lf 78074720927756) (lf 927837190414786694) (lf 927837190414786694)) (lf 1459208065542299714) (lf 3178761) (lf 9298275998224501112872)) (node (node (lf 33537051025421) (lf 111060741341206) (lf 33537051025421) (lf 33537051025421)) (lf 14027448525) (lf 3342667) (lf 9372026965513663807564)) (node (node (lf 828759099802157192) (lf 82470620151830) (lf 828759099802157192) (lf 828759099802157192)) (lf 14832804045) (lf 5829873768000938803216) (lf 88520216166414))) (node (node (node (lf 92919001391241) (lf 111061479538758) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094124085) (lf 137447141425222) (lf 4094124085) (lf 4094124085)) (lf 69827243499579) (lf 7896026205547059920926)) (node (node (lf 1237015) (lf 137448349712396) (lf 1237015) (lf 1237015)) (lf 57729259987013) (lf 3391773) (lf 8043618184630142189620)) (node (node (lf 86441664369572614550798358) (lf 11006427172) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14564368581) (lf 3473761) (lf 9372081032898448162936)) (node (node (lf 1360121175547961358) (lf 1125984577425555482) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 106390194915959185433296928) (lf 9371864802941729341456) (lf 13154656324))) (node (node (node (lf 1155085) (lf 17247862866) (lf 1155085) (lf 1155085)) (lf 8523341883) (lf 1153060609606779068) (lf 9298140884738121613342)) (node (node (lf 7895918115861830975622) (lf 76973733462028) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 58829174300683) (lf 3391789) (lf 9298122883533751631926)) (node (node (lf 270353) (lf 13154009156) (lf 270353) (lf 270353)) (lf 5973385241) (lf 3482023) (lf 141296371646472)) (node (node (lf 11879686313) (lf 909817289648947236) (lf 11879686313) (lf 11879686313)) (lf 66528037642313) (lf 7379535382582227583000) (lf 88520752676886))) (node (node (node (lf 1171471) (lf 9127378952) (lf 1171471) (lf 1171471)) (lf 1564833) (lf 3187075) (lf 8855274917277769089064)) (node (node (lf 50031738724379) (lf 738668409717555214) (lf 50031738724379) (lf 50031738724379)) (lf 121509793849541) (lf 3473729) (lf 8855419042361449857082)) (node (node (lf 161631833489447) (lf 966738) (lf 161631833489447) (lf 161631833489447)) (lf 104576584825608357357895706) (lf 3244411) (lf 909815644810723340)) (node (node (lf 3691307031) (lf 5503500326) (lf 3691307031) (lf 3691307031)) (lf 17114456239) (lf 9371657643955939688476) (lf 88521021685786)))) (node (node (node (node (lf 1122313) (lf 10805411878) (lf 1122313) (lf 1122313)) (node (lf 16711622837) (lf 1126007667170000964) (lf 16711622837) (lf 16711622837)) (lf 13872528070710259286072) (lf 8043735265026314502172)) (node (node (lf 9346855575561) (lf 639588117598289932) (lf 9346855575561) (lf 9346855575561)) (lf 112713432342661) (lf 3440913) (lf 9371765739143089799212)) (node (node (lf 85837127663781805736280076) (lf 137449020801046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 14027432081) (lf 3277139) (lf 9298140915524447191126)) (node (node (lf 1523886) (lf 7231862351899992031258) (lf 1523886) (lf 1523886)) (lf 6376087631) (lf 6862900443329807499280) (lf 88520216461326))) (node (node (node (lf 6198790635083801870468) (lf 10805379142) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8389107765) (lf 137447141720134) (lf 8389107765) (lf 8389107765)) (lf 139105067032763) (lf 7600896314765679738910)) (node (node (lf 47832447049751) (lf 693631313932140556) (lf 47832447049751) (lf 47832447049751)) (lf 57729259970569) (lf 3490079) (lf 8043618185729653817398)) (node (node (lf 105014031999119) (lf 11006820388) (lf 105014031999119) (lf 105014031999119)) (lf 52232641470535) (lf 3162467) (lf 725157614459142152)) (node (node (lf 12819226767) (lf 84670314758170) (lf 12819226767) (lf 12819226767)) (lf 2105567) (lf 7895909108658213191704) (lf 17248632906))) (node (node (node (lf 24740957921293) (lf 17247862888) (lf 24740957921293) (lf 24740957921293)) (lf 8523341871) (lf 17114816703) (lf 8043564134837543878696)) (node (node (lf 84628054252200188107210760) (lf 9529769998) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 99740291233317385788735498) (lf 3195187) (lf 9372062982216054931510)) (node (node (lf 1319057) (lf 671814) (lf 1319057) (lf 1319057)) (lf 14564368585) (lf 3277175) (lf 141296371859464)) (node (node (lf 3959873589) (lf 909817291662245924) (lf 3959873589) (lf 3959873589)) (lf 1621361843598065704) (lf 9298059816646293913624) (lf 88520753037334))) (node (node (node (lf 25840603766799) (lf 6051225685288554807304) (lf 25840603766799) (lf 25840603766799)) (lf 1515697) (lf 3252619) (lf 9298059825442386935848)) (node (node (lf 50031738707979) (lf 78072305205262) (lf 50031738707979) (lf 50031738707979)) (lf 990906280989720716) (lf 3178821) (lf 9150666026733141884986)) (node (node (lf 22542605918217) (lf 16778215528) (lf 22542605918217) (lf 22542605918217)) (lf 1126021967399051466) (lf 3506557) (lf 141296640294924)) (node (node (lf 93696104730989123407757334) (lf 137447141326886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 140753663295664) (lf 8043564128240474112028) (lf 141298250334244))))))
set_option maxRecDepth 524288 in
private def p15735 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c6c13e828700ca06cc0d344ed89da159204ec47108da1c642398717013a1a0c1ec87c6813b019414382830325019627b801300ca05ac0d884f680eb29641ea406589ee004c02b816108e211b438c846f0e3602742db80650c3601d41c8824502ce1ae410a81530f65019627b846d08de1c6c239871700ca069e35183eb0f95027604e84f70026069a27bc16108e211b438c846f0e3611cc38b83cf07961f1c1eb83d90e0a1a0c29b85b702ae13dc0b386b9047e0b2410a801f007a17841ac80e103d62aa4255453f850e0a0c017819489ef11b4238871908e61c5c3e383d70e0a0f6434185370b6e11bc38d83c7051209f435183eb0efe017c27b4537879e0a24143803b016113de092861a89ab11bc23681f910d61114250c2330999127629f83d489272b440b14491896e15f42554411850e0a0c0c98195001e298209ac46d08e61b7423886df026a1b1c1fdc3d70f8d069e0d88070831702cc0054135826a007c1e783cb059104d623684710dbe11cc36e846f0dc20f3c1e582870506062c1ec866f026a1d7c165819707d60fa434f86cb02ce0a74208413588da11cc36e84710dbe062c1ec866f08de1b842318adb007a00ec2ea85b102aa0c5409a86cb07d2069c02b80a90946124c2ac83fa834f11b423986dd08de1b841f4877f00c2127209ac46d08e61b7423886df03160f64337803b0b6200f42ea8add15b60f3c1e3813505fe0a740d384910d3e017c24ecac90c0d124623684730dba11c436f83d90cde11bc143827d0366059c20841a788de11b4370847108e61b74143827d0efe0fac208869f02ce06ca09ac46d08e61b7418a84710dbe0d640aa846f0dc2015c054849d093e1284246848f092212dc26b84ad09ee14dc06f81350c0e01ac34f83eb0486069a09ac0b708de11b43708463077e0a2413c8391048a0edc08f8271026a03ac0a4863a83170f2c1e384d503162b6419d44d588da11c436f83cb05120a0c10c8add15a5062e3ad846d08e21b7c367835508de1b8423184210ada124426a8569091e127c23986dd10be0fa436583eb0d3e0a1c13e8adb15ae06cc0b0818b0822059c3374ad780ae01a42d8815715ad2b7610b82190cde00f42ea4adb839e0744337803b0b612b6623684730dba11bc370829d0d960fa442f4ad7862a02a256ac57d0af52b4e07485d495a3131c281c52f0a0512c624a84b0959f0a5c566c3d509fe15cc29f4acb87960a2414180e5003603a2564c3c7051209f40924ac784fa09e42668234958b0a4402982da9587060434a451f86561206001851f0aa61202560c46f08da1112405c3cf0796005400682ca892f15cc24b44d389a6202c1584abf83ee20ca55ec1d702ce064255dc46906a60e741db4ab986362ac20a5c279077e052a55bc15b02452ac614e82c68f630c641d687b115620f4c170835f05512ad61df83c105150ffe23983fe8f630e4c1ca82a88f5f1ec43d7828a95670b841874ab186320c3a557c4950a7914e62498539076d2ab62c28582894b15d42524aa98afa139a259c55d0965039e0ae80e707960a2a3d9c12103d612e4274c56b09d11cbe3d987b50515039e0ae80e6828b056413281448aaf144c28e44ed8b0a13b22aac46b07fa09c42aa855709ed1c0e0d8806c8cf32a340ba45418a820f52253c553094d042e1e383bf02160e0a33bc3cf078e006c0058011001a0bfa21ac28704fa005c00a81b2885f0f3c144828700d202b2216c46f08da10b4217843508721cba338c47308e219e433883d70ced10b6237846d15521bf42168702955310cc21386fa8a1b14bc2864aa38986132a093c12702091c8e23984710e45122e24584d29017122c287447b88f60a3c284c50905651f3e1498aa2899b11cc237846d099a0fe40da8445044620cc0fc87ce8ec705ec0c281810ec6202c007816a90672a0c0bc44cd88de11b4266844289c3143429784d0899b0c0413c828304062aa418682e109c20a3c26687fb0f46014423c847b0a120abc43087f1856a0adc15e88330ec6004415244cd88de11b40fc84cd08f6137c55681e4899b0a3c266850902ee0acc15783410db62152270c83d10921fc43c9805109c211bc2368aad84461112270c29314f6120e2708483155712040014aa9878e0efc1c04aa78022002a36dc47308e20f6c1ee86da954b0a4c552472387b60f743914aa586822a8e159832b154314242ba851a8a2715742894a9f89fe11dc23ac4750005132624584c8953b005417c82a895370a4c1944a9983f22a5e1a08a8a952b006c0054a938a5e14822a2c54507a92a461ea83290a8b1514547c5530a3d2a361ea84cd0aea1502545c29306560794544c5210a5e138a543c18102ed2a160fc8a7387aa29cc0f24a83899a11ec26f81e49503078426f8a7f88f613340bb4a7d83ee1f9a53dc1f903c929e62a283d494ef1374261c573098529d614883e308fd29ce2a28a718aa6138223ec55d08f9295652a82de8a2b14bc28a4a6f85220bac16e447f85ba144c23f8a6d88fa000a52aca550a25144652b851094d715cc27f4a6985220f52533c17914b7296c266448787aa151c242c487090a000a532c01d0015298e00184c30ae611d2530c0190015297e1598a5d8a12296e23d847988f2000a52cc54114af15d42844a5588fe150c1ea4a538aea133241cc28f052220e2192c2930649) (q (ReplayFast.packedGroup 6 0x2dc07385e3079e0a2401580b10b7200d400580af00ca008429f406588da11cc1e78287051200ac05885b907961cf40308ab900c902be2368473050e09e413e8283016e039c2f183cf051200ac05885b907960efc38880230eae0d342d88750806b0cb42368473050e09e413e8283006602dc07385e3079e0a2401580b10b7202842c880af0e22008c39e875700c20ca40328519006a11dc3a684ff053502be1e583c705420cea050c47308da02841ce8725006602dc1e583bf0699028605180eb006602dc015847308da0f2c144828301ca1da42f1846d08e211cc399821906b211bc39a82450722054c0158463079e0a24143811d096e1234255853301c20edc00f80a10ac9028e01980b708da11cc1e582890506017a047c033016e16da02fc05f00cf03942f1405f88da11cc13c83bf006602dc14481490cb60f2c05d8066807302dc05a403588e611b4008829f007100ce0478033091a00ac239846d079e0f1c17f805f0eda028c33b8037006a1c7414e8710814711bc23684730e6a00cc24684b700561db40ff80a30bc5017e062846d08e600ac13e8287015e06cc35283cf011e0a2402f81a30b721f540588677033a02cc56387fe818b11b42398033091a15ec2378735048a0e442318452815f02bc019848d0a4a11bc23684730e6a0e4401584710e660f3c1e3808f05fe0a5414e871d06aa0cd2047c033091a02742bd84b708de11b42398735048a0e440a98463078e0efc2288453084a023c177811d01d61efc1c182e4811f1094237846d08e61cd4122839102a609f413c811f01d608d404740af88da11cc2378735006612342388733048a139c0b080af0d7603140b383ed0f8d0316237846d08e61cd41228033091a0e440a984b7023a03ac3da8ac7033902be10a81ea80731c442368473079e0a1c144802b016216e41e5828301d21d0c01185e2806f11b423983cf050e0a2401580b10b72149425b846f0e6a0e440a984710e660f1c1aa8537066a018414a82ff00c900d62368473079e0a1c144802b016216e41e582830e7a008c07485e2806711b4239815308e21ccc25580330bc60d6410c80dc80670f2c144828301ca00ac236847108e61ccc1e78289050e00cc2dc8037016100ce236847108e61ccc01c8725006a085c0198694806b11b423980390e4a11b423984630ace11c4399835307960a2414180e9015e00d421040af959611b423884730e660d4c231800b015e107a019c28905060f2c0748acb08da11c4239873306a614cc23787350722054c231803d00661c4418983b7074e196c062800a807311b423984f308de1cd4122815308e21ccc23180cb0192033c066865b026a083c12c827108da11cc238873307960a2414180e9007216e401bc0370f8d00e6239846d039a1a54019800a806f00dc01c83ec815f11b423884730e6603240638725082604d201ac03500660fb2051c155072214da046c56b095900ee27a8270805b0f1c144827d020e048a015c02b08e611b42388733007600b400580b3011a196c06880d3026a1c9420987fb104a1334563886b011f08a4380408d88de11b4239873504fa00b401d802b001602cc1e38289024618a412284eb0bc602dc238873304320d640aa8463050e0a0c13c808d091a12ac279856701be108400f819504061a5409a81890ad90236237846d08e61cd413e802d007600ac00580b3078e0a240918629048a0e4427585e302aa015c23183bf096e15ec08f845101e210941c1872a805b11b423984eb0bc615c40164067869a1c9201dc4eb050e0a0c009800d0322202c27b402d88da11c4239873309d6178c10c835902aa023400f80df095a123c29a84ab091a135c25b83bf04f20a24016814d0cb61e1c3ee87d9050e0a0c3f1803b03262b0c3ea403b88da11c4239873309d6178c1ac815500ae11bc39a846302c206c43528243034a06a40e58183011e16e434a809d0076019c388862905760e4408f8131076d023627585d4805b070c23684730d6a00b403b846d08e211cc39984eb0bc608641ac815500ae007c05580df0b7212b40e3848f093e028a016c02d0362066a016c7470fb211cc2368287050606443ea817f0d2900ae236847309d6178c303808d08da11c42398733079e0efc1448287050609e4057801b005a00ac0a683ed0cb61f8c30dc0b9040204d2303c46d08e616e4236847309d6178c3038743003615c43d5453f8a7e1a52303c46d08e6008434a80230a7e1c42054c15501c202a42f0c4ad0ad6127a2eac3cf07960a1c1418195059213da2b8c47308da0f2c1df828304f20d441048725017a04d2275cacb0b6e17840ffc0b708e611b4238873308c603142ea80c9018e02cc32d86290e4a04d41a98413041e09643fd80ef0e02107c563857103fe125427545e180160f2c1448283001a03a22eac3c7051209f42db80b3024516de1448283079603922d8c3430e4915f629d84ae8adb09641384537848a04821f6c47308da0fb41eb853687db11cc23683ed0e2112f62c284bc8ad3106c26f855b8aea156a0d3c84510ae0d04433408f88e611bc23681a7011e1cd22b2c0b10b7114de1ee869487db0f64340408f87da1a9a046c08d011e0fe20d3c47308da069a27bc47308e211b439985e30d2a1c441ee80270eb50fbe53e8824834f0fa41f786a480cb11b4239871708de) (ReplayFast.packedGroup 6 0x80c018807708e611b41e783bf04fa06d41fc819b033e0c0418780ad016e0ca411a831701660c4c0b48131021203a4064841510490426420886106822152064c3a504be03ac018807708c60efc0748171082a1cec424885b08ba21ac2c185890b0a14ec29884bf026e0aec08480c9021a1fc4317410988e2042215dc47108de10a41b4867f0d2e0aec55d432988de11b4221823306ce2b1c409832910490c5e111827d04f208d40598313031205a61438283032606540b48a94831309e4141820307960efc1a5846f0262034c4318033031210a436b4313879e0f2c16282c9086a2a52056c1c9006201dc1df828904f205340d481b5033e088c0cd828304060f2c1a5847308e20f3c14383170da61b5421780ad05ca06c41b3819306260622084c1090d1e0f5c33e412590260d0440c40d388e204940694329954a206218bc5af00fe18da189c3d90cd1083e1a0885c824b11c4107872302490b2e14782ae81a7083c38583d90cf50276111847108de0272015c47108da00ac39683d90d2100b6069802d08de04d4069842b0db10a7e01680d303f21fec1ba8852806311bc2368031088a08cc266829f0f1d027604e81e2853f11b423784450466110c239846d078e0efc0e183f9061a0e02121c68707b61c1a09ec4710279085e00b816a827b04f40ff80a4821f11bc236810f005a1bd421486f28247294c280410f88de11b409186f0821311cc238870d0e520f7434640a588e611c405240e787b21b92018c2790506080c165847308da0f2c1df827d03860fe40cf8301061a088c11a883901d600c4059810f02120d440d4813501ce07260e4829f10910726121821681cf1aac36986370da2097c0e48151074604e40db84bf0a76136a018c2790506080c20880e7006206a4074881d10c21f8c53d84df0aea21041a4850885971e9c3c9828f0f1e11bc1e583bf050609e410187a303f204d41a5879906821b5c215842714e50a860da8832853f20f41a287dc84870d041a487e0841f11cc10741a983521f640fd83ee831321044308033152e2152098c1890261042e0c4847308e2042c21586710dfe0f74371410b88e611c4237810a842f216c1a187e6841f1a243918708831311c4236802b07da06241ed871283ff0f641ed86b0827b11bc23686650cc610a432f40a58d6619841ee86ae806304f400e80310149072e1478a5e838f151419540e988e611c407486db0d860f6436241a983f20fba074c47308e219ac33683d70ccd035654681768063002c14483cb0506035401880e8834b10ac36b418988e211b41f6869882cf007409e809a82630a0c13c8203006604d2092c3d70d15048e38f842b0e41047e2a483d4823b105421e410b8e621a4c1ee870e81cf0f3c1e582c50592039600c8aa681a711bc09a86bf08521b02016c437086200b2068c0150549033e237846d0dd21bbc21486ec819b150c534408b87c219e2024c1290116000c23e849a808f012400280468197076405640c9862e2aca063c31b072a0f4a062c46b07f902ee1dc83bd05f902be1ae83b306320f4a052c01d012501860ab8061071e0482051c01d031502862698176811f0be403740678a76128a017c1d1062a0292016c46f08da11c439b802b01460f2c01683cf059100b6017827d078e0a240508125024611bc236800d001600b405980670cb900be144846f08da11c439b802b077e0a0c13c8acb0bca02bc00d8019029a1974017871507ae1f8c05c82010dc100be057801b08de11b4238873700560f2c1df802f0d360d341ec808e815f11b423783cf079602bc1648714815f11b423784710e6e0fec01540a188da11bc238873700560284051c3fb0e290286236846f0c560f3c1e582c908de11b423887370142085c10c869b007a1792050c01f08de11b4238873708c6028c2f28359015e107c3e180a10f7502be237846d08e21cdc1ac81530ade14ec25780e0814711bc23684710e6e00ac01e869b07b221544208861014311bc23683cb077e0d041a58726813b079c205408f908221543f183430e4d019e237846d08e21cdc1e583bf050609e41a782050e4e04d420980bf0fcd019629d84ba806b00d4313861301fa17da01ac0350c9603c437e405f87d221a201bc495098100d607b80ef0cb100ce40e81f910c100ae239846d078e0a2413e802b006604943144033805611b423983cf05120a1c01980b10b7200d404e80610ed100d61e7802b006a0f1c17e403388de11b42398735048a0e442388733003e00cc04785e306b20192019c033016e11cc23683cb05120a0c075805e806b00cc05b846f08da11cc39a8245072211c439983cb05120a0c05180eb006a007c01b871d00ce0d54032c15304320384248811c806f00d4051847308da0284395803307960f1c01b833b016e11cc23683cb077e0a2414182790022002c00c814d069a196c39280bb00cd00de1be80b708e611b41e58289050609e408580e50cb6186c2f14035814611cc23680a10e560df401980b7050e0a0c13e827901ce178c01a810b0c36196a01ac47308da028c0758037006a1c7201bc46d08e211cc399828704f209f41418033016e039c2f1821906b20f3c144802b016216e42378735048a0e440a983cb006e047424684b90956123c070852700460cd43888295059500d62368473050e09e413e82830066))) (q (q (ReplayFast.packedGroup 6 0xd6e1d583d306ba0d6c0a640af815e0ecc0a6835b07a5113e00b844e89ab0eac26a44718382067400981b108e21364275816e888f08cc1fb844689df06740cd816b02de087412384ee89d7091c27544ef84c613ae0ea828a843b05bc10e816a89cf003c0c7816a89cb0afc14b44d98362004c238821d02dd113e227830d099a0b92107c341041d135e0cf8249033513561ae80c689a7067c0cd81d704920a2a132c3430f9d028614780a0831714342a7413d8036062a086c2650762043409e441385222952127ca5314ae0a1c2098176849707dc22b407181560034038806f049e2ada06dc19f033609240ec81b281b3036400480da805700ac125434f80560d3a063c02b018d02be01580ae899b00ac3d843d380560f4a145c02b051513061a08288897f04a40fd863689770ba425cc30105c512de111819e896b0d9c173448f891e195a257c0f10c2112b60bd816c89570dc423144a98bda02e42df44a3955a0aaa250c6190c9e03bc373449f8466067224dc3e309330a4424340a1869207f405044958c621a1404085a889270ad4165449194c60f3a247c6fb01de1892038c00d00e109c602a8270891b29e453881e08913124c14c447d836a066a23bc28f090d11ce17c82e2819b0f8c06643c780a60f1a238c1b1002605aa18bc1fb062d11be0c0817488db06040b18aa302e9118e148847e883f05ec20f43a5874a0b9a230c05109091176566829888b70dbc0ab40638096018a22cc16314fe131222bca5b02ed114e15b82cb07da141a228c2b7159d113e00b82a488932a4c0ab4443868a055a09fc13f013510f61a28188886b07e40bb4431860205a2217c1fb03c910b655582270205092e12581d30515109e3bd87790515108e0fc8172884307e40f0441f83ce05b220ac1f9082305dc13ec17b04fa05b21eac34507a90ff61a0828685b707b40b6427389260a5a105c30305b5081e1058273040d0b6e16d82ca87f70adc14b43ef830a05da1f6ca6b052d0fae54f829684fb079c0f040cd84fa144c066420f86e2083a1edc32d15350f560fe80c2879f05fc0b143cb865a2a3c0c443c7852212121dfc1fd02f10ee625280c2855f00c415743b780ea0a1a1d3c2e9065a0aa21d2c36702ad0e7615a832d054d0e3e20c83dd02ed0dd615e828685bf0b7c0e44369860609f4288816886ab0a9415482b5065a0a1c550818886a7121427181e0869f112c224845f08aa0a2a19acad505050cae18181ca8653079c2064327830e058a107c2710aae0aca031c09f14da083c03143178a82156c20c431384460aba16fca9303110b7600b816e85b709f415a82e905490aee23c8a57050d0ace1b8815685630c0c0b442af8836055c22c836708950a6e146829a855b11a4210411b82a6046a090c15302410aae232845a85330a3414c4297851a0a5a14fc467089d0a2614782ac850f0a3c15840e182aa038206ec15501b9037e0aa80de8507119c228427d85220b6a13cc29105b909c614882de800713bc001425f89de139212dc52f0951090e2c2852a844f154c25a420f8aba12620ffc5750a99073e2b9854a8393151c1ea41a98a7a0eda0d3c531076d069627c827080071224001418985260c9a0abc293065504e60a88138814f055c0534169851e0aca09dc1510275032e0af80ca811f0054047414d802e0a9a017c157005d052e10e8abc8293004c38140b182be02c20a3c159029904f60ac8148826f11c4211413182b2051a092c46d08c104762378456821f09c41db8aaf09f5042e2788270821309c427e84fa80e302ac03840e987aa29cc2a385430a5e15742908577023a0caa073c05505d629d2069c28f0141033e2c284d881930be40d940ad94ae1312052c2230342067204ec233033d01de52e82ae80bf0d2415940498c6e02042d7403380a20122018c5530abd00b62a98578805709e4141820308de11b423180ad019200cc084807700be067c22283f5013a00ac0598169035204c4074810b082a0e9412d873b109211740f985830b0a13c401682ab0062089c2158271039e19fa018c47101ce19c2016c10b08e211bc121842b0ce60f64375402b88da11bc222809d006201dc08482790506080c1e383bf07060b9c41c802d085a00ac0bd8678813b212c107886a80570a7c015841510921fec42982290606033a02fc03300ee128402f4077824a209202fc0330212032405b80ad04f20a0c101846304fa08d407580b302d206a409880e9082a0e9412d873b10922094435845d051e162429d84bf026e017c0cc87630116069a02fc471014a04f40ff810d0c5900ce06483cb077e0d2c1e3809d158200cc40e8829021e0e0c05981690352034a019c3cb077e0d2c13c8283040602b4064809d158211bc02f80b302d206a409880d30312218c01981a480bf09e41418203006201dc14483c7077e0e0c0a5810f09aa017a04ec46f08da0724221823306ce2b1c4098819051e0cac290852f09c602720e4c22304fa09e411a80b302d206240d4c2870506064c0ca8171801e2a520b4c3cf07960b14164813580222a52064c0ad04f20a0c10183cb077e0d2c0188077051206a40a681c900bf04d4018807708e611bc35586d30dae18dc1fa86cd010216bc064819d15821af4217842b00be1b22064c6ab08de1b5c23986d30446066434e83eb10662082056c2790506) (ReplayFast.packedGroup 6 0x3bc0af81590b4a00ec0e880648077053c03c80ef019e08e401d808d04c2018407040f380460382067c15908d60196247865280c3056403c80ef07a20a14030846b07fe194a030c07902b203bc2c7826102be169407980030a46008c326801f04720f340a7815b07a2042401d81a50a52023403280dd00c212840678ab10ca1033e1e883c9071a048402b82ff052a0ccc3dc834302ad01e6130828102be05640a7815b050a17bc2ce8255053e189406784030802180c30f823704260d5c39c80790bf6123c31081d10076023427480e103d6007c0b0819680f300840e6807901c1033e0ad81590bde095413083d1050a188c1ff8621071608940ad815f0b3a074410c846902b217bc0a7810b019e06dc03f80810bfe0fdc30e41b782b606dc1f985fe87d3007c164438b82b60a7c31283c904f6112c08e429f82b2056c2f7825504c208ec12286230432119c0ad815f0b3a053c1e8828507fe18840e88315021215542c08125053e056c14283d107fe18841eb86170b02056409283e909420a0c1e6815b07a20e2c30f829d058909161e68281026d04961e08277084a049412243b782b2056c32380f10c1d0ea60ac815b076d0e460ac815b02ba16ec07885c484c305640ad815d0b9603bc2e04245879209ec212811d02be05640ad83d1050a00d421584290b6609140e884fe848b056c30583c904f6109408e86fb072209140ac86430752098423283d1050a12bc24984ff87fe1bda249c14f02ba17640af85b3079a0a0418a810f06b2124a257c15d0bb20f341408219092704dc37c448f87a20a141ff442b82b2056c21b842b091d10a60ac815b08520ede257864883a7074c0d9415582aa05441a180c083b30a3c15b83b68163076405843e780a2000a19ec33706720f4a19dc1bf03760a2a192c297059e0b2a170c00d14c1016e1498a9080030f241e0800107020dfc02d81938386027206bc00700dd016e00087bd00a61e0a002c0050096014c3bb40058f2a013c3b240018f820f341e4836700020c0417087b900b60cb40028a9b0a36295c19d808b89260a92002c3670f8200043dc805b065a0c040028007011613e4192405b80021ee418087c106ce016c0028007011613e43e7408b82b205740c980d680b7000417082a9067a1ee400082e1079a057c0ad83d1011601bc00682c700b61edc15c8740864b05a45508324867b0c340004193867a1f3a03ec07d009601443b7407d8eca01343c4400182361f143e0815f02b600041b3807d011e064c3b2879d009a1e241be87a507c2150408f8a7914a6097c5478157067a1e341f384b782f2079424ac1b5096d0f9e0ac815d03e207dc06c8784832701f40af815b011e1f040ac815d00020d9c0258051010a1df43b7837d0f020f842a08a7914a62a3c0ab833d0ee205e40f881f701b21daa03ec07d01171e0c025876680fb1e0c042815f02b6052417182e900fa2024418808b052e1404529846f103d022e41882bf008e1d7203ec08500a2057c0ad814905c60ba4045849507c201f4413837d0fd501f61408285032601443e083e700f91256000849d14d613fa1f3c3cd0782057c0ac837d0ff21fa41a581810fde0d0424a407d87c202140af827b07920474406846f0302132c03e84c307ce058a045c00110021fb4407837d0302022c41a44ff852e011c275405b80b6017227ec345151513ee1408277040513e61a083430fc913de0af815902b6057427b40898eea012c3c8408582be0564042808900f6168227bc4a900b2037a02dc15f02b6016c2da80590c29046e0af815903860c3404c4047879a057c1e8815d058a046c023407d8d0e01f42d544f582fe09ca279c7ef05721d22278c2b900b9024e0e1809289df07dc0bc443f8386067a08dc281050a064a07ac0dd00f3023401d405d85021d9c13d8277050a004c3d7800d0e82017403c817f0e5d01e60af8281050a06442d3405d800e1d9c009800d023613bc3a0802104f60a0414282770f5e01743db815902b613c403c81130c9a1eb407a843e89e3001c3b38013001a046c2778741004201743db827b05020a1413b87af02b2056c03c8113087e03b43d644ef8e820084140815b050a06442fc40798ece00343a0811b00420a04009828500ba001c002815900f2064431740798f6e09ec140828504ee1ebc0af815902b60f441e4843f00f203b43c187ad012a024c08884ef04e6068403982e105f513be0af815b05d20664039443f851a057c0ad847507d6130c17484ef02c5046e3b3805d0f6e05740ad85bd02b2171c08d80ed01de175c002843f051a057c0cc807305d20faa21fc15d02b2171c0af80930b9e01fc3c1411b800e056c0ac87670f5a0444089815d0b8e16f402e83cd0782057c1e4833b0bba0e3408d80650afe10fc1bf84f100fe02042e785db03320b84039443f884a10fc2ef8245050513c60ac800502be1e0c186809489df068403944838906079202ec0150ecd016e0af815b00b601742cd44eb857e0adc3a740cb807e011419080ca81bf168c05c8594814f08641ac80df0bc2029a1dac07f04ba04ea10dc21b03aa06520a3c3b5028d034617c80d0892f0c341714029892e00a226cc343031111c60d884710335113e0d882fe875f0ebc220812484d309a4133819e86c30d8c1b0814c87670fdc22543ab802e13ba1aec44f05c5)) (q (ReplayFast.packedGroup 6 0x247a125ca7104fa092a234c1f9051a001c24284d109c611a2250c9dd07ca27aa249c05500a22432144c1e70512103207ac23501e90f5624584c904cd00fe0048007007d0ed61da83d488c3014409484611555123e19683288913055c21b841a88fb02cc49943b780a204a41db8aaa88d71f3423888b488d305dc20f842088cf24c4059891c865310741944461894e030a22ec81508e1115e245810880bb103402e840a88a312b40bb442b951a10aa226c471036207aa215c1f7091a107c0bb442983f20d52202c44d03ce103a201c1f714cd100618681c301b6025a1fbc1f709050fc61be82e484cf060413343ed8242058a1f5c1a1036a11b21f4c49500650f66055806e87af014406240e786e2039a1dcc0bf03c90ede11381048297052c0cd43b581f6055a052c18103ee038426584cf098629c40b180a503c90ece02a837107c629ba0d4c05503510b561a182d4876307dc2428354875f2694059898a866b08c40cf42d5851e07242868a930432055c16a8486824f070c0934261866a244a093c009033e026c1118126828b0b4c0ab413184c2079201cc0eb007101e6098814500f2112a1d4c0c301fa07921d2c2b7042506e6147800303710e8e1478a5d04250e8649480b3122d0e661478450872f0f844b84393809e0a821c8c28f07c60bac228438d8916097c25b438b844610fa17ac12905e90e2602888be870f01fc14d436b85e2031214cc29904d50da602588ee86b301340014357825607dc1aac4d109c612da030c06100ed0d3e0ed83fe866b02cc4914333914a02cc453432b85e20fea18ac04d09090a6615b850d0a060a6217ac34901850b7e0348096821f043c08f42ab86fa0b9a150c2b701890a7e17484b905950a6e15b850f0a0a0a6616584bb07f509161be8244851310741ef4283851e1182136c18102c909ae0c084c709a2099e0b1812108dd03860c080e082570d0c2868a930256086211dc009061a08ec173412f89be04bc27142618772137a01fc0ab007d097614783e6847b0adc11e420d922202cc49040e183ee05da060c0c101860834070425987ce094a12ac00304a7143c291812c848b027411983b2848324bc059891a847f0d0c1128212847b2464059892c847710fc0e18239821a026a07cc51b1516129407c80c2844b2a840ab4179890a05e210dc3e3023d053e1a1828f029d08661a18168835b0d0c15b8213035a141c17483ec80c30c0403080c482330adc0c0811902421222109c343050d04be52b812e841f0d9c28382e514d60ba41fd420b85162ad41e6834c83d7056c0af806c83a30a3422e41cd951206220dcc4870a1e141419241b7857203120d6c2e505c60d9c180815715420a220cbc3e3032d04c61d8813083530dc413c41a5851a065e02a848682f3131c0b2417587260e5c172414f828e148c159414b84460a820a3c055000504ce18282f505c504be549812d82d204ae18083a4824b003454a412382fe0f3c0ba8121834211f208cc2b708de048c14c4117823e07dc087c48b14e6042624a817881eb0e0c00f40f3835a06f40cd40ef8686062428d851914ae29ac14d84bb02d10376029820a819f0a4c16f40c5851a0faa054c0530655029e02a820e811b014c1b44083803e0d3a03fc28f0005017e147805e80f309ac0a3406784ce0eba032c24f07bd018617482e280bb09441cc811c80770bcc152831905c500d61a08354805f0c3417340218fda0f341e884f3058e017200fc15b02b2007c08a87ac803f05640ad827b0792049400f802101fa03dc017803b006a112c12b811d055617d42c3838704760cd201dc15b003e008407e815901ee123c2f880ff02b6057c0ac85970b160f3414083f307e204dc2f380990bd617cc041879f0f221e6c3c683d707b2093c23c402f82b6007c01080f701fa05641cf85eb07420fc401a402182be05641e882850042167c01d801f072209141db8359029e05640ad80210bd20e240178061006a0e8429c857f0b12049413d83c908960aac08e826d05060ea2030c02f003e0e4412283b706b205640ad80210bd20e240a78061035212c410c815f0b3e0f341e880f30c7a0fa425880e080c3007c0ac8021073e18fc1fb819e805f056401083d1050a11ac017403b862a00be1ff86448043057c0ad801f01e21664247860d062a0564017803508ca00841d18391024a053c13d83c905561624225811d07520e1c29c8359076e161c56a8589029e056c1c382830a7208fc1ab8601080a1822017c15b003e03c41e88285005e0ffc306402f8042007c1e6828107e600bc09b83b6805f057c0ad80f10b3217f403f831503a211ac2c680fb07460e440a78359005e14e40d384db0ab212f40dc80c5076a0f6405c8456805f057c0ac836b07e202643cb402182b6007c078825909f6181200fc03b07a20a1427f815d0076176412286f906b20864030815b0c16057c2d981590c86053c0e8831500ca00bc11e8241022e1adc35080a9003e00840a5867480cb05742ec815f0b660564321812f0256097412c80a70d5a1afc00f8021043619d2017c065062a074408781a50232019c2be802f02520372032c1d1026604b407a406180760f44142846b09fd00ee0ac826100f203bc01d835900c100ee0ac807901de098401d821900c3091432a403b80f203bc0ac803b04a613ec31c403b80f2) (ReplayFast.packedGroup 6 0x18ca06bc15f02b6035a0e0c3c102b2056c1e48113022208cc1bf40f1851e0a4441b40c984f60a140644047808e00b43e04027851a057c0ac815d00a204a41eb8485098e058c3a08027004a164a023c29507a20f2422780f1052a011a078c1c101e20a541e883c9089e0ba40e640c5851a057c0ac815d018a11d426183cf02c61e343eb8025004e04a42c941cd839a00040d0874103ae0a3424841d7836e200a0e6c74b000206dc40841c1852a0f441e482fa81e30a541e883c9089e068417482e706020734174815902b6044c142828103220f4414a83cd058e05640ad81c10422075c139862f0bf219f407887e88423201c27a881a83af061c0c287fc839b1d64229874e80830a541e6815f07a2057400482c5008107062758759057220fa0dec3670446007a0cac1d7032904de1b0813683170af41ef818b050d040e1b88102836306ac0c6816a835b0a4c24241a7877202aa0d2c55b14a6295c1a081f9071e0ff208bc1c1022d062600b816c82e70ffc1fc414b846e08440854147881e10241b1821f026d04ee17c82a4825704ec0d6828d0762051c0fb80b7052a052c0d8813f038610fc18682e705c604341ca812b0131055612282aa828f04ec0fb814b034203ec49b413f91c6012c455413b86ae2582070c28f090902ae149851e80ef0a3c03b4043801a02ac00c804281a703841a180d3056e08fc1d2850b094e29c41d481f706e204844a3413186860952090c0e1035a034e07080d31295045e0de828a81ff06d420140e181c20a3407f805508fa045a07fc9f5010e28c2070c0e1051a27f41a281fb08c223ec21f830d04460b9c1b384ac81c300b4146808701c103ee0c0845881c30a340fb83b102960144026890b11aa03840d889da81c307dc07081e5044606740cf81a1036a1164236817f01f503860fb84df0242294c07080fb91a60b84449401380261132069c28d01870d0c0fb80c301a603fc07d8130818707dc1a18aab0a3e030c1fb413989760a5a090c17f09be137452984c302e604841e74117851a28c40a38517076628ea043c25b09a2138c1df8495085d00e60fc8086806f143414f402d806e00b41308037005a0c5423381f9071a143c11e83fc805b04e401c8117068200b44a382b3034a146c28c8a5714d6252c15b83fb059e130209cc11703f200e41a0802d071a143c29183fd05660adc4b54117805a25bc073898081fb142c2878a710916105206dc341027d00b606d802d0072045c0528009052a0a3409c80fd11bd04e618681c305c60b9c04b819b06f204ae18f844e81b700e408b80a501b624d208bc0db0072260449f846b06b20bc428283fb12f90186146806081f303fc0ab40db82c200e414680f9014a03f406d88de81fb0d0412c40db8012070c186819b05c6025c03480da81f3253c01c80ef853225f2052c34103f20e341294039928a25940528039009a11a449b40a592c225141da8964807324dc3dc8471115500de14680a5006e03041a1802d007225bc0fd896b074a142c5388a8f006203e201cc0a5068600e4016842501de06b4095832f09c615844be81fb085e106c20c81e104ae08541568237045503061a180c105ae0b6413240c183960b4c28f4087871a143a01bc0a5068600e40168425051a0b540678a790392121c198832f094e2a3c286815502ae0864109839f06220ae41bb852d048612c401b81a7018209bc0438138814b029401c8007126e251409d844d047502964b080a5128903e6189842e8187129c07e80c281a70d0c07c8156805b00b408b80d304f904fe09f81890a36148c529825f039a1082069c11712a2045c069894105be0d0c003828d03ee04ec21583550a1a2a4c10c815706020b5c1b382e712e1034e08b80d312a108ae276822a81a70b7c1a1811703ee25fc15b818101a50b7e08b8966848307dc20841cd83ce077c228413f8682073453d411785be00b4146811704820f84233834103921434549815706ce0dbc1d0843105cd045e16f828d027e0b7c1468116827f0d0c4a7894d03f60f840e4854114e62a4c2ad8488822f04fc08b4373856a084a09fc3e503ee0d0c1c6850f0a46086409f8157060212d44b742df805a0b7c18a423b862a02dc455804b009e238c11d895c862b249c059891485bf25140fb896307c20a34087413f868a055c21c84330ad20792074c341031100b6074813f005a254209fc02d027e00b418a835503f2260a09fc9410fa211c445b40e981d200b44a8802d051a0b7c4b88055090a04fa16fc02d001204fc141831511da22dc125c1c3061a066c16f82e2827f09ac4bf413b83ee092a074c967005b00b4202822906e603ac004828d01d20f944a3894f0682055c291825d11be070c21f823b061a135c09f823481d303a44a7405b897a04ea016c40506e608a454c802d07c22602016c37304520a3402d8a79065a00b21acc28d06b11016146822912c625141f08a8512c900b6538802d03c6101421d44ad83f613f2133ca530986099a12dc25b090909c61b88270884706840a5c14b03390fb61f2811e862b0a3418a424b851a001c1258aaa876b06041da4109821229ea1dac3b514f6088c0ce819f034206d40b18aa308450ed626f84dd14a6130c1f6842284b70d1412d8a930769115e5428457023d11f61a281fb1556147c2538a71018603f4217427d88fa)))) (q (q (ReplayFast.packedGroup 6 0xcc1b38115044600040c883f71021017e1498191000204c2002c00500da00cc1b3805e80db00140008191051e017c1b380470762205a02fc02300be087a023c191068600040554005800206440028797047a008c0ac815b06ce045417282330f2a0dbc3d24005804605640ad8005008e00cc1b3811504661f04024c36f0fa1011e01180010522000c28782cd0382001c01083030115001601180010322001411983f1003e21341b3823c800b008c000819102b2056c002803306ce0454172822301e20fdc40a400580460004010819102b2056c14780030a4600141b3811305ca001c42680470551001600282e30602000412181ca800b06444268343004d00060ac815b00460004089804901ae0024172823b00090126039802302b2056c0008113000e057c024806d000a0b9c1fa819a8093080c1e0802302b2056c00083cd069a045411180210322057c0ae819900fa0be40248089068602040f284f701be01bc03d8764810306441a1812e80fb05640ad8023000204540cc820307820a041e88277061e080410183c1079a0d343c1808500de0202039c15902b6008c000811300bf002411d40338066064441d8345108d0126010815b02be023c3cb804b0ef100ce024802102b6057c047819104060a0413d828504ee082c3ba803309ee000410086d08093008c0138233003e0004019c0ab1075009e1e083c906fe007c111819101da2a2c3e04023878209ec1e4827701ea009c01187ef047e0a3c010815b02be023c03982550fe9008e01180330f9a1ee40c8828f069207ec2304033832200840ad815f004e023c03987910f3e0a3c1a4800304a61e5a013c02101e2012400a802705d2008c03e80330f2a065c3ce403380fa03c41f3851700662144423886506060f8c5624033832203c403e805108f2129424284e300660f9c28b850f00be20dc42183e304f203dc217405f83220bd402f81fd017d01f60c887f90fde1fcc3fb878906920f8c046404983220f3410183c106a203c4140815f02b209dc011820500fa1ee40e681cb08f202e40248a57056207dc40a40b983221e7c3c48797052611f2037c19102b20574037819102b2057405e409383460c9a039c02300f9015e1ed82a2808f0cb426c402180421edc02383d107920bfc02b809303d61ee4115874080df18d405c85d080670644555822700e5008601087b6804f057c0ad806e804300cc01083f103220b94171802306ce0c04013879702421e22013c191051a009c3d640418686072a013c3e9076d00860138041018a1dbc0a6823700410316020828104f60a1413b81d703810106013804105da1fcc10481c0808300cc0118027006603143d6828d02b2056c24f8233034204441088063005a01043aa40c582b2056c3c48233022200b43cb4027804e1ef41ac85170f920ecc3e04073825204040de80fe804f03ac0c8828d0066057c0ad8023004e052403940278066008c0758191051a009c039c7770eca0edc1b88778804f00cc0af815b00e608dc0d08023051a0a0413d828504ee09140288475098608543d78051032203143a982eb004d031610183cf018a0bac40a424584061e543c5879d0e7e015417580c481d7088c00f83c1079203ac1c042158eba20241e7881e82370d1405540ff825210b2019c19102b2056c01980ff0236088c00f8111000200b40cf81b51076038426884ef102d046e01980ff0236085400083670f82064411ec0ab06861ee211ac3f7102d08560ac815b05ca044c104c02d1099046e07f8033050205640ad827b050a09dc08d8001009e044c0ebc0d7005a109a08dc0ff051a046c1758483032207dc40f411b851a06441fb882707ca11fc1b7881681ff00cc0c880ff03ae20b4407811b0412088c1fb420987820f241bf801e823705640ad8001009e044c06b877281ff0b941b382e3032220bc18082088067064413d8277046a067c0da80330fda20d41148abf101d00ce13b827b046a0f041e4801f070a067c000828d036a0b8c180811b01fe06443c680330fd503fe07f819084130994415414d82be056c0a64093801a024c11b419184061ea20a6c06f0127011c0f54059856a0532012c04b06d5008e0af8159004600640494023847a080c1e683c106a2008c26884e3004a0164076c1f703f6208a02cc38b03c9009610187e50fae0914084402382be056410a850d041209640b48287060202540048245051e0a040af815902b60a140ae80df0952008c01285c90b9a0644242814900020164076821f0edd0966122834903ee208a122c2030fca07e43eb42098a1a0a0413b82030412090c0af815d0b5e174c01182868487080c27c81cd0fbd08fe10187d306921fe211ec20310221f6c11e801f044608cc3f78847085e138c41d829304b508f64238215047a1344549836704061f6c221883a847b080c3ed881103ee0fbc41f421584061d140ac815f0e9607dc3a781c3033e02641118301042a080c3a283490ec108ee0af8159012508de0af815b001a01ba040c15f02b20202115c3cd07a20b1c27840bf817e205210fc15902b6044a10cc28f057508560f2847b09bd080e140815904ee057410a820301b108561e683c10695084600383c102b2056c1e4801f02220e020ebc28d052220b20e6c3430692216205fc3030f1902f605e80bf0b85020635485ad0102) (q (ReplayFast.packedGroup 6 0x3407980ff01f2274c1c389ec81ff003447a81f713b503ce02680511135034607f8a930a1a0d0409640c78572031a006c0d101e60032091c2b9036e12ec03b400d801a239c0068087811a25ca006c0d101e6034406f80d1010e0034470828302a50036061802d0532048c0ec825d001a21ea0ecc8d9024a21ba006c02d0536003400d891880af01dc29182b500ad034606888af01a2021c45a80f981b605641a081f90852097c0f28a9301f1034602680d1042225ca068c0d1010d06ce0fc81d881a30134068413388521434549813282a709ac0fb8a2a826703a41ce83fc82470ae4063812281a3084403f815912f9021e04380d1087e070c186802f045a019c0cd81b303b60fe2068c0d1042224240fb896481a30134028889e810f021c4af403b8076008e068801505f2008c239403b81a22a74239803b02a5021e04380f3826603cc186802f087e070c1ff806707f1021e043808d11c5021e51c808703ee266c484801d049507de02880da828b013406dc1a3085102360288210801724a4005892d124e023406d8923030205140c081bf01aa06940fb846681b700b44cf89ab133a0d040d281f909be146c53d80e904460cb4101817f0a16036a046c929125a26940fe89ae8017248c496892900160234102820b041108460d1826a841706040a2c93100f70d040d281f9028a01ea104c1bf034a24c2102c929125a002c0fec181138a07e406a83e3138502364968929001606044df81f901aa0f8c4de400b934a26ac4ce89a1011a0d040d281f909be146c53d80e904460cb4101800b0a1607f2101ca8f055d0376286851501b9080622480fe83730adc0dc419787c6014c0cb40e181c203fa0ffca57037d07f61ba887e80fb014c03e41c794d6071a0f5c1a309a107760df8267038d05d60ba83ec810305d4040417982ea05e20ecc17506a5075e0ba8402818305d4060410f82ea043a0eac1750855074e0ba83e683a305d418b41cf82ea11e20e6c17508e9072e0ba8aaa823f05d408f41c982ea29e20e3c175093907060ba81c8837f05d42a0400382ea000a031c17500c506f60ba8a72827305d41f281388377294c21a41b1868202aa0a2c51b0289069e0ba83e5068204e20d1c175090906661768392811b267c4d389a1068202320a4c1750291059e0c080d480eb0af403a41658022056e1a0816681fb05d408f849d03a213240e7832d0512059206dc2b507f9016600b80fd002e036c02c83fc81ab05d406a40ad82b60ca4056417782ea123207dc42301f502360ec83e31351002e4d2800b02ee26a2005c011054e298454e88bb011a002c15a801b074626120bbc1750022268c1f181c90a1a0ac453088ee80f701ec0bb419782ea121a0c8c88b112a06044414151860a0542010c307004104762068409049a04720c5c31b0589011600d8044830f004c17e406d855201b4153417f800e0a9a06fc01501bd040617b810082eb0a3c149895e82cf033c1ce807482bf012c02888a682bb1154205414184260e7426c409b892e00bc186839502ce026c0a0838282970d04158402b837606fc015814a8263014444e40ad826202b41ba415b830e062a0acc34104a5048e26384d102450036006800a8137007404d410d84a2074a04cc473060e0562002c02f092e0c3421f81c3021a066c002809882b32a74068847302a705d41af802186160082084c1f9021105461848020829b0f8c138414b816206720a4c1f908ad04ee148821a82730dbc0e34065857a06140ff80648263061c0b240bf80a602fa07ac05301e903b60d780ec810f0a4c04340c3851e030a07bc05501ed048600781b0810b021409089fd0686283a090c345069227da045c293035a0722044c37b05cd017e04481210115012601982f305ee017c02482e6806f0a3415b8399006e0722097c055095504a60e1819b000a025a090c17f030e252a044c87b011221ca08bc46504ae128c0a54113864607741ff40bb804e0dec05d4111809e118a081c04f09310406179802081bf11cc09d8a9d0632037a07fc28f0391025618c8321012903de0a98151020501f61f2830300f9020615b808081eb0bac05f40f1856e0ff2070c05301c103b60d58269003d01a60ea827f04ea01a2075c37115360154149848081bf01cc14e837b05c90166196805881af0874000819a819b127c1f5809c8193070c0b340c78a1a140c09c82ca818b0fec14b82bf112102fe18180cc817b015402688ac81730924118801e800b0c7c00240b1848e098c00f40af855602741be84468047008c172408f85f200ca03ac28f00ea0ff2046c04d06d1022e49a8185127902260c08874810b263c4cc83411325020603a82ca80fb0dbc209407b89c205a2000c001022d01ce000833c80df000419d406d80021352034c00109a5017e000835a80930004057404780020eaa019c00106b900ae000802a804f0004063402380021332010c00107a5007e000828a800b01a405840018002064401980050f820d0c0108223003e0d9c05540218782008c10183cd069a06441a18001051e121427180210466009c02487bc804300040c88159003e19041b381a6800b06440198001051e121427184d1000a008c010815902b6017c111801f02220d9c0038047033a0324120881680bf06440198001051e08d402f80338f820a4c0ac815b0046) (ReplayFast.packedGroup 6 0xac0014045821625da015c0210053011c0d781ab00660bdc179801700ae07b416d8221081a0cdc039815101110086023803305e60d3c01081af05ee01740f6813701da046c039811c804b0014017830d087e070c09080670259008602381af00660bcc00b80bd01da046c03981008007004c001896b115a25b44ae802112aa0bc415b832b073214040228029004a003c05e802b11c900a64ae896b10f201944b74021800625a402c896e8007004c0018021116625644b1819912f5008600183e30042032c17780cb009e0f8c014808b054225ca014c0cb009e0232001c00312c625d402c898080070f8c0018021820622aa001c02905de0f8c00b80bf03aa047c010800280d3003c037402b805606ac034816a80df048405e802b805606bc037402b805605ba05ec18f05b500a61f18017017a01640ea80c1005222e446080a3025d02f606188d6804302f4027802081c704340958171122902c6090800f0336067427380b102dd032e4548391116100864528333004101161f183968043299444b401b808e06ac0d7805700660bdc00b801b01c6063c0658045053a0082085c10b01b500860108004816b020c1c083bd075a05ca02ec01705ba062405a822100b9050649983e1125d04d61f0815a818f070401b80c710f50086010810185520a9c1618100825f228c02c88a0825b0b8c0b9831d07f102e600080b8822f28fc1f08a3a8173045c0cd406f817201ba094c0a5144100861dd8020824b0f8c0ad410f824a0f8c1f28a3c8217042c087402b8056066a092ca2f07c228ca091c1bf03922a3c52b814082370c2400083f881af000406b8117833e06ac117801e807300e446e40f38682016c0794039926e00e44e480cd819a003406e89dc819b27244f589e903f203344f34039926a046c01c80e107c60c0c0438aa513dd021e166836706e2002c1198087013900e601c81168237046c00689388237046c4f189e1068207e402d85230ac6055c20d8433086e06f208dc0a5127d045e03e89f080830b5403f811b05a60102075c3e301d6070208ac3e300d5043e479804d114104364af802d12a5018e17480628217012c1c44109838e1392067c3430382033c286832d06e605fa082c04f01e903fe1ac815881f3000c0ac40398072052a07bc05501b50086010808881eb0af410c40f38a46116a075c055035901be037819e81bf0f8c4a640dd80ee00744f240d5809e126a069c3d502e903361f0810e818707e406a841f02ed02de02d8174816b05b40ca816e813f0f940b340238096008a01dc015007500760b0801c81330bb41cc4077803a01dc4e789d9001a026421f88f701ea279a04cc233001601540dc4077803a276400e8805084a27a40fc809911ee0c0c02981f9039606cc03b83c7015229c401884d1068e29ec21a818307ba045c20b409981220074006843f01ca08cc441800b07de01540f54091803a003449c801d12760244106893700aa0dc400e81b1127d024605b80b50186026404f801d012223d2061c0b7016a007404f88f70123014c048409f816e064c05a401d813e00744b9409f8186033200ec01d001a027c06980cd003a030c1b8843f04462a644be40d3803a25840c081c3087e066c1118965034229ec53b8162819b00344b580fb03f225ba061c00d0422033402a800a818304bc1d380ea81670d04100409f8326002a04cc0c105a9024604e81b503ad01fe16c82d71549007603f800d003a002c06688e8811b0f8c23b895280ff003400e800b00fe03340cb897a810f0fcc225407f819a25aa035c1ff0295016e245825f0211015e0008335003d00a606e81c0803b00a4006801d00ae124c03f81cf14a625dc21a813b0302292202bca431482124c0c081bb039d0076014800d003a239402a81cb044e03dc0d684d1098e01fc29183710362243c3d08181150e11bc0bc816303e607d40e281e903be053c159810b020a0cfc02d401d80520a0c12e850f0a2e0074181814b029a09ac528401d801a0a0c212801d04d6291200ec051039e069442782830ac2138c2688051068206c41b6801c805300a4483808700530034014890500aa0844484402980a206b427184d1011a042451c401d83f210d453d8421083605f408b400d801a007449d4023813e0af40c28029039900360118057001a0074495405786fa0fc415580570131008e00e800d00d605540488023137102464dd8299138101ae04c800d003a22fc479804b01b6271200ec1550039015e119809d093e02440358114803b015c490801d01be030a00ec09900ae007405980a5135502ce04c80571342007606980b3003a0024200401d81ca0016002801d0249034e04c80c38186015c49282991259030e02b89268167026402b80c31132057c05940c38132015c059804b11b502ce108892c815f02cc09a4099813a127c08680ae80af030c02b809901fd030e02b80ff001a03cc06980c3130e00b4170800481e7015c07f801d001a03cc07c8123024b0c34094849682470b8401689d281ff03fc061800d024603e44c6412380ae007420040d39396034c4c440ff801a23140a289da81e7003449b4057824603fc00680f3002a0be423982e506020d9c55288f900a2074c02b40f3801a03cc00680db127d048e07f812d001a03e447c80c3001a01444e9802d131a04940918884825b))) (q (q (ReplayFast.packedGroup 6 0x540068a151406045447f400d928e001c004800b002a0f8c00680e1120500361f1806b02ca003200ac9fb13ea065c47d400b802e0024003800b13f227ec4fa83e30276132400d89ad002a028c00c4015802a00444648093110d006e1f181c10a2a03040d4801505de2322005c9470012001c0058a190036007c06a88ce803f26d41f180150146048c4cc401b81d62862005c0df00120d0400381c115260acc0058a13136601d444680af01ca033c4cb400b80120d040e08a930566143400589b102d2010418080c91329002e0048001000e01d40b2815b002a21b400582ef010e044200bc0011269004e04380aa80170d0400b800b138e220408288c280170d0400580130272223a009c3410025005e1a08a03142e232c1b7804f0155004e03a807f01e9003603a887080170d0444483750a160f2c05640018012001c005800d0002004c5038a09140a005c09a4013800e0084000c01b005200340058007002e0024503800101d20cb415382a9028e0b041cd81868003002c50380070052148c12f800103ce078c0f0822303e207ec4c88027042e06ac0f78017017a007c041845f088a101c15382a90586004c05d402783de005c05e818d003e020c22f8445080e0a9c154806d0586009c01e814301b100060038017005202f409b8189081a05740c68339003e117c00080b9046202d2014c00d0016001c00b80090036281c501888906820dd42858a8f01d20cb415382a906360b241e1834106ea142c547801701d20cb415482a70636117417e401b8052001a006c00b000e27d404788c9001a221c02380050066068403188fa801b001c00589f50042001c00589f5001a26b404789fd00360014024898f010a081c03c84bf11f50036004800b13ea001c00b813d13f600340aa89fe801b0f8400c400b8016001c0048017001a27ec1f180c1135a02bc00cc1c1152627f44c7808503f6074421e848f02ed00360058009000e005c015800d008204944cb400d8682005c00680af13660acc28d8a570296240400c83e500d2286a00cc3410566146c52b814b12021474259805506e2029c180812714c9003600b83e3016601ac060836f001a02bc478400d814601a44db400b8012001c00b800b001a00ac00c8125111900ae50c83e301c2048c06089031332028c4da4019857a0b3400b803507fa142c54780e9065a0a9c18d82c90786061a006c017142a0494509400b80262324027849b13f500264a4800900060332004c973001225dc0fc8003001a059c4bc83e112e900260018009149627a4521801d01a6293a004c009003a002c52680b71481002e00e81f912d2027c4bc40098006279401f84a10291001e00580070032002400189cf003a28a451383e103b9002e003895b0012001c00c8003001600b4015801d030207e4052816700f6288a016c0031396007450f402b805600bc4ea402b800e0064001802b1399002e0038019001602dc4aa400b801200640018005076a00e2004c0070032000c5128a2b143a274400e8a2d01e604a2003c00b12e600640058007003a002451b83d5023e0f8451a400983020adc07e8299056e060408c83d5065a143c2828551064a0f7c0228a43049e1312003c00b0032000c4ec803913ca0adc004803f005a231c00382e0807f000c006807713b900b600c80030016279401c89d9000a277425080988013002c00c800313d2279401c89d91106019428080c505d2125c4ee80dd094206fa003c00313d2279401c89d9012227ac004817b030a001c0c84009800602841d781f9086a08a454140078012001c01f804306ca062c16283d9078a02540838070801700b400580190006014401c89ed000a27841c889ee80a30064016800b00a225f415b83d504d6143c28282cb07f6068c168896e80a30064016800b01dd00b600580190006276c51c801d07aa045c08f400b8032000c0168051003a003401c89d70386027407b800a80a300640168051021e0522028c019005a000c0028039009b07e407d8960808b09b40c08288806f1074206402d805a03c4287805b003100b600c8003006e00740068039005a277a01bc019006e029402283e512d5011605280db00fe291a01bc149003100be0018039005b10fc0438223153100ae00c8003004b001401c4019928a00640128943129e252c015820f01e100ae1a0822501e100964a38019005600941a0894e804b250c0128391129900964d88025046610fc05488fe805700644a1802b128d00960128a148057039c4a64025834e285a00cc02b13ee27cc50582b7000a23f401b806100a226bc0aa8a0d07c22842002c1c3087e0094002830d005e026c00c8238805727cc50089f714160e445064025800a0c3401781c3003211041fc8113012d008e01188f1009622f2011c04d0261000e0098002801f012c475400380060094011802b052a000c00780e312bd003e01180b1035e048400780bd00ae008c00780bd000602c407681af024200ac01680d7000204b4180808107c2050445b898301fe25e2011c003004600964b18981014a25d2011c02b000601640aa8025008a008c4b2813f01b5008e00180a5116a21f44be802311d5016602c88ab10ee25844b382f107c2042202cc003018e0f844c180a512f100b60018973025625cc48c802d02e100ae015800312a6256c05289568057) (ReplayFast.packedGroup 2 0xd0421a8a8109a2133c0f38a93006203a420c832d006d002e000800312ca013449b4001928a0004002894f0016001c00080090076237c07c802301a20f84025815511a1002e00380010076002450c88cd01f2012c002890080030004004800b002a00345028a1912020d0403e80530026286a006c0090016)) (q (ReplayFast.packedGroup 1 0xec001897d116a00140078210800700040018025001b001c00480010016000c006897d127e25bc00e80d313050036001800d00be0044099400d83f2) (ReplayFast.packedGroup 0 0x34000800b001202940008007001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15735 : (runProg 6 (evenMask 217) (s15735,get4 s15735 0) p15735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h50 h51 h57 h69 h74 h85 h89 h105 h115 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have good : Claims4 f s15735 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z6362,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z7605 u83 83) u105 105),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u122 Z2984 122),Z5116⟩,⟨⟨Z309,(R Z6793 u83 83),Z309,Z309⟩,(R u96 Z1653 96),Z3323,Z5381⟩,⟨⟨(R Z639 u9 9),(R (R Z7102 u83 83) u118 118),(R Z639 u9 9),(R Z639 u9 9)⟩,Z1977,Z3633,Z5749⟩,⟨⟨Z993,(R (R (R (R Z7285 u10 10) u74 74) u118 118) u123 123),Z993,Z993⟩,(R Z2343 u105 105),Z3879,Z6098⟩⟩,⟨⟨⟨Z158,(R (R Z6432 u83 83) u118 118),Z158,Z158⟩,⟨(R u96 Z1457 96),(R Z7742 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z3078 u58 58),Z5183⟩,⟨⟨Z366,(R Z6894 u105 105),Z366,Z366⟩,Z1753,Z3395,Z5459⟩,⟨⟨(R Z697 u10 10),(R (R Z7188 u10 10) u74 74),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u112 Z2074 112),Z3704,Z5856⟩,⟨⟨Z1095,(R Z7402 u99 99),Z1095,Z1095⟩,(R u48 Z2404 48),Z4776,(R Z6163 u123 123)⟩⟩,⟨⟨⟨Z189,(R (R Z6580 u99 99) u116 116),Z189,Z189⟩,⟨(R u32 Z1533 32),(R (R Z7797 u105 105) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z3147,Z5262⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6944 u123 123),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1857,Z3467,Z5661⟩,⟨⟨Z768,(R (R Z7214 u10 10) u74 74),Z768,Z768⟩,Z2203,Z3767,(R (R Z5962 u10 10) u74 74)⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R (R Z7468 u105 105) u116 116),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,(R u112 Z2476 112),Z4916,(R (R (R Z6206 u10 10) u74 74) u105 105)⟩⟩,⟨⟨⟨Z262,(R (R Z6668 u116 116) u123 123),Z262,Z262⟩,(R u32 Z1582 32),(R Z3260 u123 123),Z5336⟩,⟨⟨(R Z591 u10 10),(R (R Z7043 u10 10) u74 74),(R Z591 u10 10),(R Z591 u10 10)⟩,Z1899,Z3559,Z5707⟩,⟨⟨Z883,(R (R (R (R Z7259 u10 10) u74 74) u99 99) u116 116),Z883,Z883⟩,(R u112 Z2280 112),Z3856,(R Z6022 u123 123)⟩,⟨⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R Z7544 u123 123),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,(R u49 Z2686 49),Z5028,(R Z6268 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6382 u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1411 u83 83) u123 123),(R Z7611 u83 83),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5141⟩,⟨⟨Z316,(R Z6810 u83 83),Z316,Z316⟩,(R u96 Z1657 96),Z3327,Z5404⟩,⟨⟨Z656,(R (R Z7139 u99 99) u116 116),Z656,Z656⟩,(R u119 Z2017 119),Z3644,Z5775⟩,⟨⟨Z1008,(R Z7311 u99 99),Z1008,Z1008⟩,(R u48 Z2352 48),Z3885,Z6110⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6448 u83 83),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u25 Z1485 25),(R Z7753 u105 105),(R u25 Z1485 25),(R u25 Z1485 25)⟩,Z3108,Z5189⟩,⟨⟨Z379,(R (R Z6907 u10 10) u74 74),Z379,Z379⟩,(R (R Z1763 u97 97) u114 114),Z3428,Z5524⟩,⟨⟨Z735,(R (R Z7194 u10 10) u74 74),Z735,Z735⟩,(R (R Z2108 u9 9) u57 57),Z3715,Z5863⟩,⟨⟨(R Z1120 u21 21),(R Z7406 u118 118),(R Z1120 u21 21),(R Z1120 u21 21)⟩,(R u48 Z2411 48),Z4793,(R (R Z6170 u10 10) u74 74)⟩⟩,⟨⟨⟨Z193,(R (R Z6596 u99 99) u123 123),Z193,Z193⟩,⟨(R u96 Z1547 96),(R (R (R Z7818 u105 105) u116 116) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z3156 u117 117) u121 121),Z5266⟩,⟨⟨Z542,(R (R Z6962 u83 83) u99 99),Z542,Z542⟩,(R (R Z1869 u99 99) u116 116),Z3496,Z5674⟩,⟨⟨Z773,(R (R (R (R Z7220 u10 10) u74 74) u83 83) u105 105),Z773,Z773⟩,Z2209,Z3774,Z5970⟩,⟨⟨(R u32 Z1210 32),(R (R Z7494 u83 83) u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2480 112),Z4931,(R (R (R Z6214 u10 10) u74 74) u118 118)⟩⟩,⟨⟨⟨Z289,(R Z6688 u118 118),Z289,Z289⟩,(R u96 Z1607 96),(R u48 (R u32 Z3283 32) 48),Z5357⟩,⟨⟨(R Z617 u74 74),(R (R (R Z7047 u10 10) u74 74) u116 116),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1924,Z3566,Z5727⟩,⟨⟨Z921,(R (R (R Z7265 u10 10) u74 74) u105 105),Z921,Z921⟩,Z2301,Z3860,(R (R Z6036 u10 10) u74 74)⟩,⟨⟨(R u25 Z1312 25),(R (R Z7550 u105 105) u123 123),(R u25 Z1312 25),(R u25 Z1312 25)⟩,Z2748,Z5062,Z6294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z6414 u83 83) u99 99),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1424 32),(R (R Z7617 u83 83) u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u122 (R Z2998 u114 114) 122),Z5146⟩,⟨⟨Z346,(R (R Z6849 u99 99) u105 105),Z346,Z346⟩,(R u49 (R u1 Z1678 1) 49),Z3335,Z5411⟩,⟨⟨(R Z665 u69 69),(R (R Z7174 u10 10) u74 74),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u48 Z2035 48),Z3663,Z5785⟩,⟨⟨(R Z1036 u83 83),(R Z7324 u83 83),(R Z1036 u83 83),(R Z1036 u83 83)⟩,(R u48 Z2364 48),Z4719,(R Z6134 u99 99)⟩⟩,⟨⟨⟨Z178,(R Z6550 u118 118),Z178,Z178⟩,⟨(R u85 Z1507 85),(R (R Z7774 u99 99) u123 123),(R u85 Z1507 85),(R u85 Z1507 85)⟩,Z3115,Z5202⟩,⟨⟨Z405,(R (R (R Z6911 u10 10) u74 74) u116 116),Z405,Z405⟩,(R (R Z1789 u3 3) u51 51),Z3439,Z5548⟩,⟨⟨Z739,(R (R (R Z7200 u10 10) u74 74) u123 123),Z739,Z739⟩,Z2141,Z3758,Z5869⟩,⟨⟨(R u85 Z1127 85),(R (R Z7417 u83 83) u116 116),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u112 Z2431 112),Z4848,(R (R Z6180 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6622 u123 123),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1560 96),(R (R (R Z7835 u116 116) u118 118) u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z3181 u58 58),Z5293⟩,⟨⟨Z550,(R Z6970 u83 83),Z550,Z550⟩,Z1875,Z3505,Z5693⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7226 u10 10) u74 74) u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R Z2240 u99 99) u123 123),Z3800,(R Z5996 u99 99)⟩,⟨⟨(R u32 Z1221 32),(R Z7525 u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2485 112),Z4973,(R (R Z6230 u10 10) u74 74)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6735 u83 83),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1642 32),(R u112 (R u96 Z3309 96) 112),Z5363⟩,⟨⟨Z622,(R Z7069 u83 83),Z622,Z622⟩,Z1943,Z3614,Z5738⟩,⟨⟨Z941,(R (R Z7271 u10 10) u74 74),Z941,Z941⟩,Z2313,Z3864,(R Z6050 u83 83)⟩,⟨⟨Z1360,(R Z7566 u123 123),Z1360,Z1360⟩,(R u119 (R u115 Z2830 115) 119),Z5069,(R Z6316 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z6424 u83 83) u105 105),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1432 32),(R (R (R Z7625 u83 83) u118 118) u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R (R Z3023 u51 51) u57 57),Z5160⟩,⟨⟨(R Z350 u69 69),Z6886,(R Z350 u69 69),(R Z350 u69 69)⟩,(R (R Z1736 u2 2) u50 50),Z3375,Z5416⟩,⟨⟨Z680,(R (R (R Z7182 u10 10) u74 74) u116 116),Z680,Z680⟩,(R u112 Z2061 112),Z3697,Z5815⟩,⟨⟨(R u85 Z1070 85),(R (R Z7330 u83 83) u123 123),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u112 Z2386 112),Z4757,(R Z6144 u105 105)⟩⟩,⟨⟨⟨Z185,(R Z6572 u99 99),Z185,Z185⟩,⟨(R u32 Z1522 32),(R (R (R Z7785 u99 99) u116 116) u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z3125,Z5253⟩,⟨⟨Z518,(R Z6930 u123 123),Z518,Z518⟩,Z1822,Z3454,Z5624⟩,⟨⟨Z748,(R (R Z7207 u10 10) u74 74),Z748,Z748⟩,(R u122 Z2179 122),Z3762,(R (R Z5887 u10 10) u74 74)⟩,⟨⟨(R Z1173 u55 55),(R Z7446 u105 105),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u112 Z2472 112),Z4900,(R (R (R Z6198 u10 10) u74 74) u99 99)⟩⟩,⟨⟨⟨Z249,(R (R Z6646 u105 105) u123 123),Z249,Z249⟩,(R u32 Z1578 32),Z3211,Z5306⟩,⟨⟨Z561,(R (R Z7037 u10 10) u74 74),Z561,Z561⟩,Z1891,Z3536,Z5700⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7252 u10 10) u74 74) u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2261 48),Z3831,(R Z6006 u116 116)⟩,⟨⟨(R u96 Z1241 96),(R (R Z7532 u99 99) u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2646,Z5007,(R Z6244 u83 83)⟩⟩,⟨⟨⟨Z302,(R (R Z6756 u10 10) u74 74),Z302,Z302⟩,(R u96 Z1647 96),Z3319,Z5370⟩,⟨⟨Z632,(R Z7093 u123 123),Z632,Z632⟩,Z1957,Z3618,Z5744⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z7277 u10 10) u74 74) u105 105),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2329,Z3870,(R Z6074 u105 105)⟩,⟨⟨(R u25 Z1375 25),(R (R (R Z7599 u83 83) u99 99) u116 116),(R u25 Z1375 25),(R u25 Z1375 25)⟩,(R u119 (R Z2837 u117 117) 119),Z5078,(R Z6342 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R Z6366 u99 99),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R Z7606 u83 83) u116 116),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,(R u122 Z2985 122),Z5122⟩,⟨⟨Z310,(R Z6799 u105 105),Z310,Z310⟩,(R u96 Z1654 96),Z3324,Z5389⟩,⟨⟨(R Z640 u9 9),(R (R Z7105 u83 83) u123 123),(R Z640 u9 9),(R Z640 u9 9)⟩,Z1990,Z3639,Z5752⟩,⟨⟨Z996,(R (R (R Z7292 u10 10) u74 74) u123 123),Z996,Z996⟩,(R Z2344 u105 105),Z3880,(R (R Z6102 u10 10) u74 74)⟩⟩,⟨⟨⟨Z159,(R (R Z6442 u83 83) u123 123),Z159,Z159⟩,⟨Z1466,Z7747,Z1466,Z1466⟩,(R (R Z3103 u116 116) u123 123),Z5184⟩,⟨⟨Z374,(R Z6899 u123 123),Z374,Z374⟩,(R Z1760 u97 97),Z3397,Z5480⟩,⟨⟨(R Z720 u74 74),(R (R (R Z7189 u10 10) u74 74) u83 83),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u112 Z2076 112),Z3706,Z5857⟩,⟨⟨Z1114,Z7403,Z1114,Z1114⟩,(R u48 Z2405 48),Z4778,(R Z6164 u123 123)⟩⟩,⟨⟨⟨Z190,(R (R Z6582 u99 99) u118 118),Z190,Z190⟩,⟨(R u32 Z1534 32),(R (R Z7801 u105 105) u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z3152 u117 117) u121 121),Z5263⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6946 u83 83),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1859,Z3488,Z5668⟩,⟨⟨Z769,(R (R (R Z7217 u10 10) u74 74) u83 83),Z769,Z769⟩,Z2204,Z3769,(R (R Z5964 u10 10) u74 74)⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R (R Z7469 u105 105) u118 118),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,(R u112 Z2477 112),Z4923,(R (R (R Z6208 u10 10) u74 74) u105 105)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z6672 u116 116),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u96 Z1600 96),Z3264,Z5338⟩,⟨⟨Z599,(R (R (R Z7044 u10 10) u74 74) u99 99),Z599,Z599⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3560,Z5713⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R (R Z7260 u10 10) u74 74) u99 99) u118 118),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u112 Z2285 112),Z3857,(R Z6024 u123 123)⟩,⟨⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z7545,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,(R u49 Z2687 49),Z5053,(R Z6272 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z6396 u123 123),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z7612 u83 83) u105 105) u116 116),(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5143⟩,⟨⟨(R Z326 u3 3),(R (R Z6811 u83 83) u105 105),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1658 96),Z3328,Z5405⟩,⟨⟨Z657,(R (R Z7143 u99 99) u123 123),Z657,Z657⟩,Z2018,Z3647,Z5776⟩,⟨⟨Z1015,(R Z7313 u105 105),Z1015,Z1015⟩,(R u48 Z2360 48),Z4123,Z6114⟩⟩,⟨⟨⟨Z173,(R Z6534 u99 99),Z173,Z173⟩,⟨(R Z1490 u21 21),(R (R Z7757 u116 116) u123 123),(R Z1490 u21 21),(R Z1490 u21 21)⟩,Z3109,Z5192⟩,⟨⟨Z380,(R (R (R Z6908 u10 10) u74 74) u99 99),Z380,Z380⟩,Z1770,Z3433,Z5526⟩,⟨⟨Z736,(R (R (R Z7195 u10 10) u74 74) u105 105),Z736,Z736⟩,(R (R Z2109 u9 9) u57 57),Z3733,Z5865⟩,⟨⟨(R u85 Z1122 85),(R Z7409 u123 123),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u112 Z2428 112),Z4797,(R (R Z6172 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6600 u99 99),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1556 96),(R (R (R Z7821 u105 105) u116 116) u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z3157 u117 117) u121 121),Z5267⟩,⟨⟨Z545,(R (R Z6965 u83 83) u116 116),Z545,Z545⟩,(R Z1870 u116 116),Z3498,Z5679⟩,⟨⟨Z774,(R (R (R (R Z7221 u10 10) u74 74) u83 83) u116 116),Z774,Z774⟩,(R (R (R Z2236 u99 99) u105 105) u123 123),Z3793,(R Z5978 u83 83)⟩,⟨⟨(R u32 Z1215 32),(R Z7522 u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2482 112),Z4932,(R (R (R Z6216 u10 10) u74 74) u118 118)⟩⟩,⟨⟨⟨Z293,(R Z6712 u123 123),Z293,Z293⟩,(R u96 Z1608 96),(R u48 (R u32 Z3284 32) 48),Z5359⟩,⟨⟨Z618,(R (R (R Z7051 u10 10) u74 74) u123 123),Z618,Z618⟩,Z1930,Z3579,Z5729⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R (R Z7266 u10 10) u74 74) u116 116),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z2302,Z3861,Z6038⟩,⟨⟨(R (R Z1333 u10 10) u58 58),(R Z7551 u105 105),(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,Z2749,Z5065,(R Z6298 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z6416 u83 83) u99 99),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1425 32),(R (R (R Z7618 u83 83) u116 116) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z3009,Z5147⟩,⟨⟨(R Z347 u69 69),(R (R Z6850 u99 99) u116 116),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u49 (R u1 Z1679 1) 49),Z3337,Z5413⟩,⟨⟨(R Z666 u69 69),(R (R (R Z7175 u10 10) u74 74) u83 83),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u48 Z2048 48),Z3665,Z5787⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R (R Z7325 u83 83) u105 105),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,(R u112 Z2375 112),Z4734,(R Z6136 u99 99)⟩⟩,⟨⟨⟨Z181,(R Z6564 u123 123),Z181,Z181⟩,⟨(R u85 Z1512 85),(R Z7775 u99 99),(R u85 Z1512 85),(R u85 Z1512 85)⟩,Z3119,Z5223⟩,⟨⟨(R u65 Z443 65),(R (R (R Z6912 u10 10) u74 74) u118 118),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1791 u3 3) u51 51),Z3445,Z5581⟩,⟨⟨Z740,(R (R Z7201 u10 10) u74 74),Z740,Z740⟩,(R Z2158 u10 10),Z3759,Z5870⟩,⟨⟨(R Z1147 u118 118),(R (R Z7418 u83 83) u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u112 Z2432 112),Z4854,(R (R (R Z6182 u10 10) u74 74) u83 83)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6624 u123 123),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1573 32),(R Z3184 u58 58),Z5303⟩,⟨⟨Z551,(R (R Z7003 u99 99) u116 116),Z551,Z551⟩,Z1885,Z3506,Z5694⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7248 u10 10) u74 74) u99 99),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2248 48),Z3823,Z5998⟩,⟨⟨(R u96 Z1229 96),(R Z7529 u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2487 112),Z4996,Z6234⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z6750 u10 10) u74 74),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1644 96),(R u112 (R u96 Z3310 96) 112),Z5365⟩,⟨⟨Z626,(R Z7075 u105 105),Z626,Z626⟩,Z1951,Z3615,Z5741⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R (R (R Z7272 u10 10) u74 74) u105 105) u116 116),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2314,Z3866,Z6062⟩,⟨⟨(R u25 Z1362 25),(R (R Z7590 u83 83) u105 105),(R u25 Z1362 25),(R u25 Z1362 25)⟩,(R u119 (R u115 Z2831 115) 119),Z5070,Z6318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z6426 u83 83) u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 Z1444 96),(R (R Z7626 u83 83) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z3025 u51 51) u57 57),Z5164⟩,⟨⟨(R Z352 u69 69),Z6887,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1737 u2 2) u50 50),Z3385,Z5417⟩,⟨⟨(R Z693 u10 10),(R (R (R Z7183 u10 10) u74 74) u118 118),(R Z693 u10 10),(R Z693 u10 10)⟩,(R u112 Z2067 112),Z3699,Z5816⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z7364 u99 99) u116 116),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2388 112),Z4758,(R Z6146 u116 116)⟩⟩,⟨⟨⟨Z186,(R (R Z6574 u99 99) u105 105),Z186,Z186⟩,⟨(R u32 Z1523 32),(R (R (R Z7789 u99 99) u118 118) u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R Z3130 u57 57),Z5257⟩,⟨⟨Z519,Z6932,Z519,Z519⟩,Z1824,Z3456,Z5649⟩,⟨⟨Z749,(R (R (R Z7208 u10 10) u74 74) u105 105),Z749,Z749⟩,(R (R Z2184 u74 74) u105 105),Z3763,(R Z5946 u123 123)⟩,⟨⟨(R u85 Z1177 85),(R (R Z7454 u99 99) u105 105),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u112 Z2473 112),Z4910,(R (R (R Z6200 u10 10) u74 74) u99 99)⟩⟩,⟨⟨⟨Z251,(R (R Z6648 u105 105) u123 123),Z251,Z251⟩,(R u32 Z1579 32),(R Z3235 u55 55),Z5309⟩,⟨⟨Z563,(R (R Z7038 u10 10) u74 74),Z563,Z563⟩,Z1894,Z3542,Z5702⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7255 u10 10) u74 74) u123 123),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2269 112),Z3852,(R Z6008 u116 116)⟩,⟨⟨(R u96 Z1242 96),(R (R Z7537 u99 99) u123 123),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2647,Z5013,(R Z6258 u99 99)⟩⟩,⟨⟨⟨Z303,(R (R (R Z6758 u10 10) u74 74) u116 116),Z303,Z303⟩,(R u96 Z1650 96),Z3320,Z5376⟩,⟨⟨Z633,(R (R Z7098 u83 83) u99 99),Z633,Z633⟩,(R Z1971 u118 118),Z3619,Z5745⟩,⟨⟨Z989,(R (R (R (R Z7278 u10 10) u74 74) u116 116) u118 118),Z989,Z989⟩,Z2335,Z3874,(R Z6076 u105 105)⟩,⟨⟨(R u25 Z1376 25),(R (R (R Z7600 u83 83) u99 99) u118 118),(R u25 Z1376 25),(R u25 Z1376 25)⟩,(R Z2864 u55 55),Z5083,(R Z6344 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6373 u105 105),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1409 u89 89) u123 123),(R (R Z7607 u83 83) u118 118),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,(R u122 Z2988 122),Z5127⟩,⟨⟨Z314,(R Z6804 u123 123),Z314,Z314⟩,(R u96 Z1655 96),Z3325,Z5391⟩,⟨⟨(R Z644 u9 9),(R Z7137 u99 99),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u119 Z2006 119),Z3641,Z5760⟩,⟨⟨Z999,Z7293,Z999,Z999⟩,Z2345,Z3881,Z6106⟩⟩,⟨⟨⟨Z160,(R (R Z6444 u83 83) u123 123),Z160,Z160⟩,⟨(R u25 Z1472 25),(R (R Z7748 u105 105) u116 116),(R u25 Z1472 25),(R u25 Z1472 25)⟩,Z3105,Z5185⟩,⟨⟨Z377,(R (R Z6901 u10 10) u74 74),Z377,Z377⟩,(R (R Z1761 u97 97) u114 114),Z3424,Z5505⟩,⟨⟨(R Z723 u74 74),(R (R Z7192 u10 10) u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,(R Z2105 u9 9),Z3708,Z5859⟩,⟨⟨(R Z1116 u21 21),(R Z7404 u105 105),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R u48 Z2407 48),Z4779,Z6166⟩⟩,⟨⟨⟨Z191,(R (R Z6584 u99 99) u118 118),Z191,Z191⟩,⟨(R u32 Z1535 32),(R (R Z7806 u116 116) u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z3153 u117 117) u121 121),Z5264⟩,⟨⟨Z539,(R Z6950 u99 99),Z539,Z539⟩,(R (R Z1865 u99 99) u116 116),Z3489,Z5669⟩,⟨⟨Z771,(R (R (R (R Z7218 u10 10) u74 74) u83 83) u99 99),Z771,Z771⟩,Z2205,Z3771,Z5966⟩,⟨⟨(R u32 Z1203 32),(R (R Z7472 u105 105) u123 123),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2478 112),Z4926,(R (R (R Z6210 u10 10) u74 74) u116 116)⟩⟩,⟨⟨⟨Z287,(R (R Z6682 u118 118) u123 123),Z287,Z287⟩,(R u96 Z1601 96),(R u48 (R u32 Z3274 32) 48),Z5339⟩,⟨⟨(R Z614 u74 74),(R (R Z7045 u10 10) u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3561,Z5714⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R (R Z7263 u10 10) u74 74) u99 99) u123 123),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u112 Z2286 112),Z3858,Z6030⟩,⟨⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R Z7546 u105 105) u116 116),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,(R u49 Z2698 49),Z5056,(R Z6286 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6398,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1419 32),(R (R (R Z7613 u83 83) u105 105) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5144⟩,⟨⟨Z332,(R (R Z6813 u83 83) u118 118),Z332,Z332⟩,(R u49 (R u1 Z1669 1) 49),Z3331,Z5408⟩,⟨⟨Z660,(R Z7145 u105 105),Z660,Z660⟩,(R u119 Z2019 119),Z3649,Z5779⟩,⟨⟨Z1027,(R Z7318 u123 123),Z1027,Z1027⟩,(R u48 Z2361 48),Z4147,(R Z6118 u83 83)⟩⟩,⟨⟨⟨Z174,Z6538,Z174,Z174⟩,⟨(R u85 Z1501 85),(R Z7758 u116 116),(R u85 Z1501 85),(R u85 Z1501 85)⟩,Z3113,Z5194⟩,⟨⟨Z403,(R (R Z6909 u10 10) u74 74),Z403,Z403⟩,(R Z1787 u3 3),Z3434,Z5537⟩,⟨⟨Z737,(R (R (R Z7196 u10 10) u74 74) u116 116),Z737,Z737⟩,Z2136,Z3741,Z5867⟩,⟨⟨(R u85 Z1124 85),(R (R Z7414 u83 83) u99 99),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u112 Z2429 112),Z4814,(R (R Z6174 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6602 u105 105),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1558 96),(R (R Z7822 u105 105) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z3158,Z5272⟩,⟨⟨Z547,(R (R Z6966 u83 83) u118 118),Z547,Z547⟩,Z1871,Z3500,Z5681⟩,⟨⟨Z775,(R (R (R (R Z7222 u10 10) u74 74) u83 83) u118 118),Z775,Z775⟩,(R (R Z2237 u99 99) u105 105),Z3794,Z5992⟩,⟨⟨(R u32 Z1218 32),Z7523,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2483 112),Z4946,(R (R (R Z6226 u10 10) u74 74) u123 123)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6718 u83 83),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u32 Z1627 32),(R u112 (R u96 Z3300 96) 112),Z5360⟩,⟨⟨Z620,(R (R Z7052 u10 10) u74 74),Z620,Z620⟩,Z1931,Z3589,Z5730⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R (R Z7267 u10 10) u74 74) u118 118),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z2308,Z3862,Z6040⟩,⟨⟨(R u122 Z1348 122),(R (R Z7555 u116 116) u123 123),(R u122 Z1348 122),(R u122 Z1348 122)⟩,Z2750,Z5067,Z6310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6418 u83 83),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1426 32),(R (R (R Z7621 u83 83) u116 116) u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z3018,Z5148⟩,⟨⟨(R Z348 u69 69),(R (R Z6863 u105 105) u116 116),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1712,Z3339,Z5414⟩,⟨⟨(R Z668 u69 69),(R (R (R Z7179 u10 10) u74 74) u99 99),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u48 Z2050 48),Z3668,Z5788⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R (R Z7326 u83 83) u116 116),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,(R u112 Z2376 112),Z4745,Z6138⟩⟩,⟨⟨⟨Z182,Z6566,Z182,Z182⟩,⟨(R Z1515 u89 89),(R (R (R Z7777 u99 99) u105 105) u118 118),(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z3120,Z5229⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z6915 u10 10) u74 74) u123 123),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,Z1818,Z3446,Z5583⟩,⟨⟨Z743,(R (R (R Z7202 u10 10) u74 74) u83 83),Z743,Z743⟩,(R (R Z2162 u10 10) u58 58),Z3760,Z5871⟩,⟨⟨Z1148,(R (R Z7421 u83 83) u123 123),Z1148,Z1148⟩,(R u112 Z2437 112),Z4859,(R (R (R Z6184 u10 10) u74 74) u83 83)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z6632 u105 105) u116 116),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1575 32),(R u122 Z3191 122),Z5304⟩,⟨⟨Z559,(R (R Z7007 u99 99) u123 123),Z559,Z559⟩,Z1886,Z3512,Z5695⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7249 u10 10) u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2254 48),Z3829,(R Z6002 u105 105)⟩,⟨⟨(R u96 Z1232 96),Z7530,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z5001,Z6240⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z6751 u10 10) u74 74) u83 83),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1645 96),Z3317,Z5368⟩,⟨⟨Z627,(R Z7086 u99 99),Z627,Z627⟩,Z1954,Z3616,Z5742⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R (R Z7273 u10 10) u74 74) u105 105) u118 118),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2315,Z3868,(R Z6066 u99 99)⟩,⟨⟨(R u25 Z1371 25),(R (R Z7597 u83 83) u99 99),(R u25 Z1371 25),(R u25 Z1371 25)⟩,(R u119 (R u115 Z2832 115) 119),Z5071,(R Z6322 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z6428 u83 83) u116 116),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 Z1450 96),(R (R Z7735 u99 99) u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z3052,Z5167⟩,⟨⟨Z353,(R Z6888 u83 83),Z353,Z353⟩,Z1749,Z3393,Z5448⟩,⟨⟨(R Z694 u10 10),(R (R (R Z7186 u10 10) u74 74) u123 123),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u112 Z2070 112),Z3701,Z5849⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z7398 u83 83),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2402 48),Z4763,(R Z6150 u118 118)⟩⟩,⟨⟨⟨Z187,(R (R Z6576 u99 99) u105 105),Z187,Z187⟩,⟨(R u32 Z1531 32),(R (R Z7790 u99 99) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R Z3131 u57 57),Z5258⟩,⟨⟨Z522,(R Z6933 u83 83),Z522,Z522⟩,Z1828,Z3460,Z5657⟩,⟨⟨Z761,(R (R (R Z7209 u10 10) u74 74) u116 116),Z761,Z761⟩,Z2189,Z3764,Z5956⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R (R Z7456 u99 99) u118 118),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,(R u112 Z2474 112),Z4911,(R (R Z6202 u10 10) u74 74)⟩⟩,⟨⟨⟨Z256,(R Z6652 u105 105),Z256,Z256⟩,(R u32 Z1580 32),(R Z3236 u55 55),Z5312⟩,⟨⟨(R Z588 u10 10),(R (R Z7039 u10 10) u74 74),(R Z588 u10 10),(R Z588 u10 10)⟩,Z1896,Z3553,Z5704⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7257 u10 10) u74 74) u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2273 112),Z3854,(R Z6010 u118 118)⟩,⟨⟨(R u96 Z1247 96),(R Z7539 u105 105),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2648,Z5014,(R Z6260 u99 99)⟩⟩,⟨⟨⟨Z304,(R (R (R Z6762 u10 10) u74 74) u123 123),Z304,Z304⟩,(R u96 Z1651 96),Z3321,Z5377⟩,⟨⟨Z634,(R (R Z7100 u83 83) u105 105),Z634,Z634⟩,(R Z1974 u118 118),Z3620,Z5746⟩,⟨⟨Z990,(R (R (R (R Z7281 u10 10) u74 74) u116 116) u123 123),Z990,Z990⟩,Z2341,Z3875,(R Z6082 u118 118)⟩,⟨⟨Z1380,(R (R (R Z7603 u83 83) u99 99) u123 123),Z1380,Z1380⟩,(R Z2865 u55 55),Z5104,(R Z6350 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6378 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R Z7610 u83 83) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,(R u122 Z2991 122),Z5137⟩,⟨⟨Z315,(R (R Z6809 u83 83) u99 99),Z315,Z315⟩,(R u96 Z1656 96),Z3326,Z5395⟩,⟨⟨Z645,(R (R Z7138 u99 99) u105 105),Z645,Z645⟩,Z2007,Z3642,Z5766⟩,⟨⟨Z1005,Z7310,Z1005,Z1005⟩,(R u48 Z2351 48),Z3882,Z6108⟩⟩,⟨⟨⟨Z161,(R Z6446 u83 83),Z161,Z161⟩,⟨(R u25 Z1473 25),(R (R Z7749 u105 105) u118 118),(R u25 Z1473 25),(R u25 Z1473 25)⟩,Z3107,Z5186⟩,⟨⟨Z378,(R (R Z6902 u10 10) u74 74),Z378,Z378⟩,(R (R Z1762 u97 97) u114 114),Z3427,Z5508⟩,⟨⟨Z724,(R (R (R Z7193 u10 10) u74 74) u99 99),Z724,Z724⟩,(R (R Z2107 u9 9) u57 57),Z3710,Z5862⟩,⟨⟨(R Z1119 u21 21),(R Z7405 u116 116),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u48 Z2408 48),Z4789,Z6168⟩⟩,⟨⟨⟨Z192,(R (R Z6594 u99 99) u123 123),Z192,Z192⟩,⟨(R u96 Z1546 96),(R Z7807 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z3155 u117 117),Z5265⟩,⟨⟨Z541,(R Z6952 u105 105),Z541,Z541⟩,(R Z1866 u99 99),Z3495,Z5671⟩,⟨⟨Z772,(R (R (R Z7219 u10 10) u74 74) u83 83),Z772,Z772⟩,Z2206,Z3773,Z5968⟩,⟨⟨(R u32 Z1209 32),(R Z7493 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2479 112),Z4927,(R (R (R Z6212 u10 10) u74 74) u116 116)⟩⟩,⟨⟨⟨Z288,(R (R Z6684 u118 118) u123 123),Z288,Z288⟩,(R u96 Z1602 96),(R u48 (R u32 Z3280 32) 48),Z5353⟩,⟨⟨Z616,(R (R (R Z7046 u10 10) u74 74) u105 105),Z616,Z616⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3564,Z5720⟩,⟨⟨Z920,(R (R (R Z7264 u10 10) u74 74) u99 99),Z920,Z920⟩,Z2295,Z3859,(R (R Z6034 u10 10) u74 74)⟩,⟨⟨Z1307,(R (R Z7547 u105 105) u118 118),Z1307,Z1307⟩,Z2743,Z5059,(R Z6288 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6410 u83 83),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1420 32),(R (R (R Z7616 u83 83) u105 105) u123 123),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5145⟩,⟨⟨Z333,(R Z6817 u83 83),Z333,Z333⟩,(R u49 (R u1 Z1675 1) 49),Z3333,Z5409⟩,⟨⟨Z663,(R (R Z7161 u116 116) u123 123),Z663,Z663⟩,(R Z2025 u99 99),Z3651,Z5784⟩,⟨⟨Z1029,(R (R Z7323 u83 83) u99 99),Z1029,Z1029⟩,(R u48 Z2363 48),Z4235,(R Z6120 u83 83)⟩⟩,⟨⟨⟨Z177,(R Z6542 u105 105),Z177,Z177⟩,⟨(R u85 Z1506 85),(R (R Z7771 u99 99) u118 118),(R u85 Z1506 85),(R u85 Z1506 85)⟩,Z3114,Z5198⟩,⟨⟨Z404,(R (R (R Z6910 u10 10) u74 74) u105 105),Z404,Z404⟩,(R (R Z1788 u3 3) u51 51),Z3437,Z5547⟩,⟨⟨Z738,(R (R (R Z7197 u10 10) u74 74) u118 118),Z738,Z738⟩,Z2138,Z3756,Z5868⟩,⟨⟨(R u85 Z1126 85),(R (R Z7416 u83 83) u105 105),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u112 Z2430 112),Z4843,(R (R Z6178 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6605 u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1559 96),(R (R Z7832 u105 105) u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z3180 u58 58),Z5280⟩,⟨⟨Z548,(R (R Z6969 u83 83) u123 123),Z548,Z548⟩,Z1874,Z3503,Z5692⟩,⟨⟨Z777,(R (R (R (R Z7225 u10 10) u74 74) u83 83) u123 123),Z777,Z777⟩,(R (R Z2238 u105 105) u123 123),Z3799,(R Z5994 u99 99)⟩,⟨⟨(R u32 Z1219 32),(R Z7524 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2484 112),Z4969,(R (R (R Z6228 u10 10) u74 74) u123 123)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z6731 u10 10) u74 74),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u32 Z1631 32),(R u112 (R u96 Z3306 96) 112),Z5362⟩,⟨⟨Z621,Z7068,Z621,Z621⟩,Z1934,Z3613,Z5731⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R (R (R Z7270 u10 10) u74 74) u123 123),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z2312,Z3863,Z6042⟩,⟨⟨(R u122 Z1351 122),(R (R Z7559 u118 118) u123 123),(R u122 Z1351 122),(R u122 Z1351 122)⟩,Z2754,Z5068,(R Z6314 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z6422 u83 83) u105 105),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1431 32),(R (R Z7622 u83 83) u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R (R Z3021 u51 51) u57 57),Z5152⟩,⟨⟨(R Z349 u69 69),(R (R Z6884 u10 10) u74 74),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1735 u2 2) u50 50),Z3351,Z5415⟩,⟨⟨Z679,(R (R Z7180 u10 10) u74 74),Z679,Z679⟩,(R u112 Z2058 112),Z3670,Z5813⟩,⟨⟨(R Z1041 u116 116),(R (R Z7327 u83 83) u118 118),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u112 Z2385 112),Z4751,(R Z6142 u105 105)⟩⟩,⟨⟨⟨Z184,(R Z6570 u99 99),Z184,Z184⟩,⟨(R u32 Z1520 32),(R (R Z7781 u99 99) u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z3121,Z5252⟩,⟨⟨Z512,(R (R Z6916 u10 10) u74 74),Z512,Z512⟩,Z1821,Z3452,Z5603⟩,⟨⟨Z747,(R (R (R Z7206 u10 10) u74 74) u99 99),Z747,Z747⟩,(R u122 Z2176 122),Z3761,Z5872⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R Z7422 u83 83),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,(R u48 Z2471 48),Z4875,(R (R Z6194 u10 10) u74 74)⟩⟩,⟨⟨⟨Z247,(R (R Z6636 u105 105) u118 118),Z247,Z247⟩,(R u32 Z1576 32),(R Z3208 u118 118),Z5305⟩,⟨⟨Z560,(R (R Z7020 u105 105) u123 123),Z560,Z560⟩,Z1887,Z3528,Z5696⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7250 u10 10) u74 74) u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2255 48),Z3830,(R Z6004 u105 105)⟩,⟨⟨(R u96 Z1238 96),(R Z7531 u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2645,Z5002,(R Z6242 u83 83)⟩⟩,⟨⟨⟨Z300,(R (R (R Z6755 u10 10) u74 74) u99 99),Z300,Z300⟩,(R u96 Z1646 96),Z3318,Z5369⟩,⟨⟨Z628,(R Z7088 u105 105),Z628,Z628⟩,Z1955,Z3617,Z5743⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R (R Z7276 u10 10) u74 74) u105 105) u123 123),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2319,Z3869,Z6070⟩,⟨⟨(R u25 Z1374 25),(R (R (R Z7598 u83 83) u99 99) u105 105),(R u25 Z1374 25),(R u25 Z1374 25)⟩,(R u119 Z2833 119),Z5072,(R Z6330 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6430 u83 83) u118 118),Z141,Z141⟩,⟨(R u96 Z1452 96),(R Z7740 u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z3075 u58 58),Z5173⟩,⟨⟨Z354,(R Z6892 u99 99),Z354,Z354⟩,Z1751,Z3394,Z5453⟩,⟨⟨Z695,(R (R Z7187 u10 10) u74 74),Z695,Z695⟩,(R u112 Z2071 112),Z3703,Z5855⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z7401,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2403 48),Z4773,(R Z6162 u123 123)⟩⟩,⟨⟨⟨Z188,(R (R Z6578 u99 99) u116 116),Z188,Z188⟩,⟨(R u32 Z1532 32),(R (R Z7796 u99 99) u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z3141,Z5260⟩,⟨⟨Z531,(R Z6939 u105 105),Z531,Z531⟩,Z1834,Z3465,Z5658⟩,⟨⟨Z767,(R (R (R Z7213 u10 10) u74 74) u123 123),Z767,Z767⟩,Z2200,Z3765,Z5958⟩,⟨⟨(R u85 Z1188 85),(R (R Z7459 u99 99) u123 123),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u112 Z2475 112),Z4915,(R (R Z6204 u10 10) u74 74)⟩⟩,⟨⟨⟨Z261,(R (R Z6656 u116 116) u118 118),Z261,Z261⟩,(R u32 Z1581 32),(R u119 Z3252 119),Z5335⟩,⟨⟨Z590,(R (R (R Z7040 u10 10) u74 74) u83 83),Z590,Z590⟩,Z1897,Z3555,Z5706⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R (R Z7258 u10 10) u74 74) u99 99) u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2279 112),Z3855,(R Z6012 u118 118)⟩,⟨⟨(R u25 Z1255 25),(R Z7540 u116 116),(R u25 Z1255 25),(R u25 Z1255 25)⟩,(R (R Z2652 u50 50) u51 51),Z5019,(R Z6266 u105 105)⟩⟩,⟨⟨⟨Z308,Z6779,Z308,Z308⟩,(R u96 Z1652 96),Z3322,Z5380⟩,⟨⟨Z638,(R (R Z7101 u83 83) u116 116),Z638,Z638⟩,(R Z1976 u118 118),Z3632,Z5747⟩,⟨⟨Z992,(R (R (R Z7282 u10 10) u74 74) u116 116),Z992,Z992⟩,(R Z2342 u105 105),Z3878,(R Z6084 u118 118)⟩,⟨⟨Z1385,(R (R Z7604 u83 83) u99 99),Z1385,Z1385⟩,(R (R Z2892 u116 116) u118 118),Z5110,(R Z6352 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15735 ok15735)
