import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s29743 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 837756400431480862) (lf 1204363) (lf 1204363)) (node (lf 64324987412517) (lf 141303753916449) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 7453160223793056235534) (lf 1744981) (lf 1744981)) (node (lf 69277219209270) (lf 7453376426261984362564) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 44531361898509) (lf 927836089560449068) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058221) (lf 1157554856673509398) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 945838390622994452) (lf 14564368585) (lf 14564368585)) (lf 69826975227967)) (node (node (lf 981871590655541386) (lf 9371909858729212428340) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 1035945575462789314) (lf 1157536168196784198) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 778273) (lf 9002749780780306956310) (lf 778273) (lf 778273)) (lf 3547567)) (node (node (lf 15637881001) (lf 8855419050058031251528) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 1044912086343385100) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 8707745998485074772004) (lf 130307900154029) (lf 130307900154029)) (lf 9150666003643397701648))) (node (node (node (lf 13423149200) (lf 9150368779262130241576) (lf 13423149200) (lf 13423149200)) (node (lf 65424767508503) (lf 141296640311308) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771141) (lf 882783596854001678) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440295513) (lf 945863681269973060) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5704687637) (lf 7896026214343152943150) (lf 5704687637) (lf 5704687637)) (node (lf 12819292335) (lf 945846092506480676) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139083) (lf 1107975676205760532) (lf 138003542139083) (lf 138003542139083)) (lf 2105599)) (node (node (lf 52228882882575) (lf 8855401025763917086774) (lf 52228882882575) (lf 52228882882575)) (node (lf 128107132035271) (lf 141300801060938) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105553) (lf 8707745990788493377558) (lf 2105553) (lf 2105553)) (lf 3408225)) (node (node (lf 7315234829) (lf 1080976069077368908) (lf 7315234829) (lf 7315234829)) (node (lf 52232104501263) (lf 7453223273088327909388) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856946281) (lf 909817292064899108) (lf 62129856946281) (lf 62129856946281)) (lf 7600842268271616311320))) (node (node (node (lf 95117487743115) (lf 9150512894450206359592) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639529) (lf 1157552657113350158) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 9224254820455253835790) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 945864780781600838) (lf 2056315) (lf 2056315))) (node (node (lf 100615985488019) (lf 7896134300734210031662) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548465) (lf 107756703334433) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 1107993268392067092) (lf 6241869853) (lf 6241869853)) (lf 3424537)) (node (node (lf 1319071) (lf 8043708259921224646714) (lf 1319071) (lf 1319071)) (node (lf 6040436811) (lf 1157560359734657128) (lf 6040436811) (lf 6040436811)) (node (lf 1908841) (lf 9076707893861119770646) (lf 1908841) (lf 1908841)) (lf 3473785)) (node (node (lf 1433647) (lf 9371909876321398472788) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 7748515293456293724172) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011328954544) (lf 9003074047650059616292) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 6715326497336932417564))) (node (node (node (lf 42884040622095) (lf 7822230229749414133804) (lf 42884040622095) (lf 42884040622095)) (node (lf 8254873651) (lf 141300800765972) (lf 8254873651) (lf 8254873651)) (node (lf 9076798002144061571270) (lf 9002956941965119864846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084829) (lf 9076743951245441122378) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 972878685320454294) (lf 1080959576402952238) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 5704851525) (lf 1157533969039278148) (lf 5704851525) (lf 5704851525)) (node (lf 6376087583) (lf 1062964968028782612) (lf 6376087583) (lf 6376087583)) (lf 3522857)) (node (node (lf 12215238824) (lf 9372026955618059157562) (lf 12215238824) (lf 12215238824)) (node (lf 59929625469003) (lf 7231763265011608305676) (lf 59929625469003) (lf 59929625469003)) (node (lf 1080992019110232232) (lf 9224470997635414523926) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 1144046259834699888)) (node (node (lf 16174686383) (lf 9150666044325327929434) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 8707908114877520871436) (lf 16174948497) (lf 16174948497)) (node (lf 68177573347380) (lf 1126007667169984562) (lf 68177573347380) (lf 68177573347380)) (lf 9371900838335818137628)))) (node (node (node (node (lf 172045) (lf 8855401012569777553438) (lf 172045) (lf 172045)) (node (lf 93091568025198314593337364) (lf 88520081440780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045651) (lf 9224047654872394416142) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775308983) (lf 891820485741428804) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9731956877) (lf 9371909854331165917228) (lf 9731956877) (lf 9731956877)) (node (lf 4228341807) (lf 1157560354231730198) (lf 4228341807) (lf 4228341807)) (node (lf 14564270233) (lf 1098960780235292692) (lf 14564270233) (lf 14564270233)) (lf 115457138711704186097745982)) (node (node (lf 981886983952547978) (lf 1080962874937835572) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 48933166964805) (lf 108859033698337) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827037) (lf 891795194289471510) (lf 1827037) (lf 1827037)) (lf 3457353)) (node (node (lf 15637749925) (lf 1117002667073142856) (lf 15637749925) (lf 15637749925)) (node (lf 8707800064226900869260) (lf 1107962482066096140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994218401956012) (lf 9224254832549881741348) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1143993478646038544))) (node (node (node (lf 1155211) (lf 7896044225443127574568) (lf 1155211) (lf 1155211)) (node (lf 11437512784544570728470) (lf 88520215658510) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1098999269854716114) (lf 1044913185855258638) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528305946681) (lf 9076843027138708570180) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 47832447000599) (lf 7896044228741662457902) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 1157552658589745188) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356819) (lf 111055640870932) (lf 138003676356819) (lf 138003676356819)) (lf 3449251)) (node (node (lf 10551960982613844549654) (lf 9371927874227233570870) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 15638012103) (lf 1157552661676752978) (lf 15638012103) (lf 15638012103)) (node (lf 1990887) (lf 9224254824853300346902) (lf 1990887) (lf 1990887)) (lf 3514795)) (node (node (lf 130304007577765) (lf 1144026463994871884) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439695047) (lf 738667312084975628) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856913457) (lf 8560235096289913225252) (lf 62129856913457) (lf 62129856913457)) (lf 9371765728147973521432))) (node (node (node (lf 95118293082253) (lf 8855419032465845207080) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639129) (lf 1157560353694859278) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 8707754993589701623822) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 9003056051943247773766) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 819742003801809042) (lf 927837189072076846) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1515681) (lf 141300800766002) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 1044943972181000212) (lf 8389369933) (lf 8389369933)) (lf 3375389)) (node (node (lf 1351717) (lf 8855392020763685584954) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 1157560360003092588) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500509225) (lf 945838392502534166) (lf 66527500509225) (lf 66527500509225)) (lf 3391869)) (node (node (lf 11879702671) (lf 1117009264142909524) (lf 11879702671) (lf 11879702671)) (node (lf 7583965257) (lf 9076680866765797359628) (lf 7583965257) (lf 7583965257)) (node (lf 16846348531) (lf 1107975676206366756) (lf 16846348531) (lf 16846348531)) (lf 8855211860285916020764))) (node (node (node (lf 113810124972175) (lf 9371765739143089799212) (lf 113810124972175) (lf 113810124972175)) (node (lf 137451705696443) (lf 7382245396) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798002144061472918) (lf 1062927584767868942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366109) (lf 1098993765584846930) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643859) (lf 1144009971320455214) (lf 12550643859) (lf 12550643859)) (node (lf 112163609419970) (lf 945863679390810145) (lf 112163609419970) (lf 112163609419970)) (node (lf 6375989279) (lf 1126015363751493652) (lf 6375989279) (lf 6375989279)) (lf 3424565)) (node (node (lf 1384489) (lf 8855355999663247949896) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114897932) (lf 8559928838321111941132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 909817289648783396) (lf 15906726091) (lf 15906726091)) (lf 9371648630159615164432)) (node (node (lf 11879653521) (lf 9372063002007264231514) (lf 11879653521) (lf 11879653521)) (node (lf 5772050515) (lf 1107962482066833420) (lf 5772050515) (lf 5772050515)) (node (lf 136355885498548) (lf 1062958370958917682) (lf 136355885498548) (lf 136355885498548)) (lf 981870488995971100)))) (node (node (node (node (lf 565269) (lf 9372026940224896368670) (lf 565269) (lf 565269)) (node (lf 103366442524836) (lf 1157515273583230988) (lf 103366442524836) (lf 103366442524836)) (node (lf 64327672045637) (lf 7453223274187839537166) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372063017957968232630) (lf 7748542345840383574084) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1237139) (lf 1080958476891324460) (lf 1237139) (lf 1237139)) (node (lf 4228309023) (lf 882795697723179044) (lf 4228309023) (lf 4228309023)) (node (lf 52232909905995) (lf 882795691481792532) (lf 52232909905995) (lf 52232909905995)) (lf 9445881521099733975230)) (node (node (lf 10478164998020239958036) (lf 8043618185729653817398) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 57730333745221) (lf 1157559257941311558) (lf 57730333745221) (lf 57730333745221)) (node (lf 1826977) (lf 1062931982679687190) (lf 1826977) (lf 1826977)) (lf 3490125)) (node (node (lf 376876) (lf 927853681746493516) (lf 376876) (lf 376876)) (node (lf 1695823) (lf 7453160222693544607756) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 8707755005684329529380) (lf 69826572574767) (lf 69826572574767)) (lf 9371648634557661675544))) (node (node (node (lf 1663115) (lf 7527172394363048755240) (lf 1663115) (lf 1663115)) (node (lf 16577454263) (lf 1157515273717448718) (lf 16577454263) (lf 16577454263)) (node (lf 1761367) (lf 7305793436785970806798) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 9224434994127162933316) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47282624069655) (lf 9371783754641110941742) (lf 47282624069655) (lf 47282624069655)) (node (lf 466993) (lf 90168611422244) (lf 466993) (lf 466993)) (node (lf 138003407855819) (lf 135247849472020) (lf 138003407855819) (lf 138003407855819)) (lf 3383707)) (node (node (lf 12819095695) (lf 9372062982216054931510) (lf 12819095695) (lf 12819095695)) (node (lf 15638012101) (lf 115457378861138) (lf 15638012101) (lf 15638012101)) (node (lf 1990851) (lf 8707754997987748134934) (lf 1990851) (lf 1990851)) (lf 3457393)) (node (node (lf 130303739076749) (lf 981897976786665550) (lf 130303739076749) (lf 130303739076749)) (node (lf 999913480378728646) (lf 882782497342373900) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 111225898279995991998988336) (lf 9076743930354720194596) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 9371873814539030609944))) (node (node (node (lf 774704907479523466) (lf 9372026945722454507560) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16711622837) (lf 90170758299668) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 9224263827654508593166) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578660539) (lf 9003074066341757288518) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 963870386419851410) (lf 8855401021365870575662) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2105505) (lf 141302814277682) (lf 2105505) (lf 2105505)) (node (lf 14832853197) (lf 1107994367903711252) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 98967590600869) (lf 9150548933142830039098) (lf 98967590600869) (lf 98967590600869)) (node (lf 8634004080183119200394) (lf 141303753916526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 65977744687144) (lf 1044917584304865302) (lf 65977744687144) (lf 65977744687144)) (lf 3359103)) (node (node (lf 3288702993) (lf 981902374833176662) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 8560181039900245147660) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 891820483057057842) (lf 2007157) (lf 2007157)) (lf 7896026204447548293148))) (node (node (node (lf 113811198828687) (lf 9371846803936382615596) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074909) (lf 141304022384660) (lf 4094074909) (lf 4094074909)) (node (lf 8120901717) (lf 1125977980356378638) (lf 8120901717) (lf 8120901717)) (lf 114852675792886373586534460)) (node (node (lf 12550660243) (lf 9371783757939645825076) (lf 12550660243) (lf 12550660243)) (node (lf 47834058006599) (lf 1157554859760517188) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587355) (lf 738672805616582678) (lf 17114587355) (lf 17114587355)) (lf 3391803)) (node (node (lf 10920940896786848227364) (lf 8855365006862502707272) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 130305886871749) (lf 9224011624975863758860) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 90167335862308) (lf 68727060930637) (lf 68727060930637)) (lf 9371720687753653223440)) (node (node (lf 31889461510195) (lf 1144046255204171888) (lf 31889461510195) (lf 31889461510195)) (node (lf 133605092925651) (lf 891790796242714638) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023543) (lf 1126008766681628722) (lf 2023543) (lf 2023543)) (lf 9372062967922403770396)))) (node (node (node (node (lf 13490266257) (lf 7600842277067709333544) (lf 13490266257) (lf 13490266257)) (node (lf 134153036538020) (lf 1157536164304470028) (lf 134153036538020) (lf 134153036538020)) (node (lf 102762974726248130400518164) (lf 738668411596603406) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 9002920942854914785348) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 1144008871808827436) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341855) (lf 1157533966891794468) (lf 8523341855) (lf 8523341855)) (node (lf 12765696389844770185298) (lf 1044925280483049492) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 1056895)) (node (node (lf 14832345229) (lf 9371864823832450269238) (lf 14832345229) (lf 14832345229)) (node (lf 114912455614661) (lf 1157540566511796298) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 7305793441184017317910) (lf 1810593) (lf 1810593)) (lf 3391835)) (node (node (lf 7315267629) (lf 8855401037858544992332) (lf 7315267629) (lf 7315267629)) (node (lf 61028197556295) (lf 9076473701182937939980) (lf 61028197556295) (lf 61028197556295)) (node (lf 69276749652014) (lf 9224263839749136498724) (lf 69276749652014) (lf 69276749652014)) (lf 7527028270378879615000))) (node (node (node (lf 42333143965709) (lf 9371846801737359360040) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655849) (lf 891801246435426318) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907539) (lf 8707745986390446866446) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905641238745) (lf 8707773038774536716358) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 118207768879251) (lf 9371846805035894243374) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564849) (lf 1157559255659610148) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675210) (lf 1044942872669356052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457297)) (node (node (lf 270367) (lf 8043699252721969889338) (lf 270367) (lf 270367)) (node (lf 49483258363979) (lf 1157562557281550418) (lf 49483258363979) (lf 49483258363979)) (node (lf 1908967) (lf 8560199059796312801302) (lf 1908967) (lf 1908967)) (lf 3375481)) (node (node (lf 1062946280693858444) (lf 9372026966613175435342) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 999913480378695822) (lf 76973196328972) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 132507057856689) (lf 9003056033251550101540) (lf 132507057856689) (lf 132507057856689)) (lf 9372026936926361485336))) (node (node (node (lf 918828892453732493) (lf 8855220876281263800364) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094124083) (lf 107762944606228) (lf 4094124083) (lf 4094124083)) (node (lf 118211661586583) (lf 9002920913168100835342) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144052309766652090) (lf 1107994367904038982) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 84628054252200188107210772) (lf 9150566940944269787182) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1663171) (lf 141303619682354) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 111058056986644) (lf 1826911) (lf 1826911)) (lf 3522847)) (node (node (lf 12282355881) (lf 9150566947541339553850) (lf 12282355881) (lf 12282355881)) (node (lf 59928820162635) (lf 1157562559697469558) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803241) (lf 9076861016248450646038) (lf 136905372803241) (lf 136905372803241)) (lf 3539327)) (node (node (lf 7583703057) (lf 9372026971011221946454) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 909804097925365772) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 1062957271447273522) (lf 68727329169461) (lf 68727329169461)) (lf 9371846795140289593372))) (node (node (node (lf 927837191354318991) (lf 9150503889449974857772) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107741) (lf 1157533965952270358) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 82466727706644) (lf 14564384981) (lf 14564384981)) (lf 69827243728959)) (node (node (lf 14698373279) (lf 9371864822732938641460) (lf 14698373279) (lf 14698373279)) (node (lf 5772001351) (lf 1157559257807093828) (lf 5772001351) (lf 5772001351)) (node (lf 17114587343) (lf 7748371183765775745046) (lf 17114587343) (lf 17114587343)) (lf 3440961)) (node (node (lf 15637749925) (lf 8855401035659521736776) (lf 15637749925) (lf 15637749925)) (node (lf 130305886871693) (lf 882782497342128140) (lf 130305886871693) (lf 130305886871693)) (node (lf 68177238007884) (lf 7305793448880598712356) (lf 68177238007884) (lf 68177238007884)) (lf 9371783738148436525072)) (node (node (lf 1482805) (lf 141302814277665) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 1098956382188765198) (lf 133605361377491) (lf 133605361377491)) (node (lf 69826975031351) (lf 1062977062656868402) (lf 69826975031351) (lf 69826975031351)) (lf 6863008537417445982238))))) (node (node (node (node (node (lf 1597579) (lf 9371846796239801221150) (lf 1597579) (lf 1597579)) (node (lf 64324987412501) (lf 141304022384673) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369477) (lf 675618016813301774) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204444672231) (lf 7748524331441874059332) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 82209907429036952849072140) (lf 9371873825534146887724) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058205) (lf 88520753266710) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 1044917583901540372) (lf 16711885013) (lf 16711885013)) (lf 115457138711704186634747998)) (node (node (lf 981886983952629906) (lf 8855419039062914973748) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 1035945575865442498) (lf 1157540566243360838) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 761937) (lf 9076536757075279380502) (lf 761937) (lf 761937)) (lf 3375433)) (node (node (lf 1908905) (lf 9150666034429723279432) (lf 1908905) (lf 1908905)) (node (lf 130306960629901) (lf 1062926485121302540) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057627309) (lf 882795694300626980) (lf 132507057627309) (lf 132507057627309)) (lf 1080943083728535568))) (node (node (node (lf 13423149208) (lf 783718702461075496) (lf 13423149208) (lf 13423149208)) (node (lf 65425170161715) (lf 1157559254048997388) (lf 65425170161715) (lf 65425170161715)) (node (lf 134705007206597) (lf 891790796242960398) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440295481) (lf 9002956971651933814852) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237015) (lf 9150404811357684154414) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 945846090358997028) (lf 12819292319) (lf 12819292319)) (node (lf 14832853195) (lf 1125990074983677972) (lf 14832853195) (lf 14832853195)) (lf 2105593)) (node (node (lf 52231030431767) (lf 963870384137617462) (lf 52231030431767) (lf 52231030431767)) (node (lf 14027399367) (lf 1157559258209747018) (lf 14027399367) (lf 14027399367)) (node (lf 1712289) (lf 882787997719232534) (lf 1712289) (lf 1712289)) (lf 3440993)) (node (node (lf 59926403915789) (lf 9372026965513663807564) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 7748371178268217606156) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946257) (lf 9002920925262728740900) (lf 62129856946257) (lf 62129856946257)) (lf 7527082313574408159256))) (node (node (node (lf 112709673787531) (lf 8855401018067335692328) (lf 112709673787531) (lf 112709673787531)) (node (lf 8120639513) (lf 1157554856136638478) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907527) (lf 7453376396575170412558) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827377979483) (lf 9002956972751445442630) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118208171532435) (lf 8043708253324154880046) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548449) (lf 107760797122610) (lf 1548449) (lf 1548449)) (node (lf 6241820749) (lf 1126007667169984532) (lf 6241820749) (lf 6241820749)) (lf 3473689)) (node (node (lf 1319069) (lf 8855364999165921312826) (lf 1319069) (lf 1319069)) (node (lf 120410416455883) (lf 1157562558757945448) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 9224281846451064619030) (lf 66528037642313) (lf 66528037642313)) (lf 3506553)) (node (node (lf 7449485359) (lf 9150666041026793046100) (lf 7449485359) (lf 7449485359)) (node (lf 5436448841) (lf 8560172032700990390284) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 9076861023945032040484) (lf 16577896691) (lf 16577896691)) (lf 7895918118056491204636))) (node (node (node (lf 42884040736783) (lf 8855247897879028072492) (lf 42884040736783) (lf 42884040736783)) (node (lf 11585104751533025091634) (lf 141301337702420) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8191327264458147414166) (lf 9076743918260092289038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732084797) (lf 1044950569653698642) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10671595667) (lf 9372026949020989390894) (lf 10671595667) (lf 10671595667)) (node (lf 46184589230149) (lf 909834881834975265) (lf 46184589230149) (lf 46184589230149)) (node (lf 8523604055) (lf 115456103563284) (lf 8523604055) (lf 8523604055)) (lf 3391789)) (node (node (lf 15436464296) (lf 1116994970491748410) (lf 15436464296) (lf 15436464296)) (node (lf 59928551710733) (lf 7305550241306580729868) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020816129196200) (lf 9224480004834669281302) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 136352529088632)) (node (node (lf 11879686313) (lf 1080983765658763354) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 1044912086746726412) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 909835981346619442) (lf 134706483601589) (lf 134706483601589)) (lf 8855401011470265925660)))) (node (node (node (node (lf 303117) (lf 963857189998084126) (lf 303117) (lf 303117)) (node (lf 93091568025198314593222676) (lf 141296639574028) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158341) (lf 738668407570071566) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805995245751) (lf 9002902928456405270596) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11879456911) (lf 8855419034664868462636) (lf 11879456911) (lf 11879456911)) (node (lf 4228341791) (lf 1157562553255018518) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 1107967979624251412) (lf 16711884953) (lf 16711884953)) (lf 140204578889951)) (node (node (lf 1286173) (lf 9372026952319524274228) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 108862456578118) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827033) (lf 909809593067388950) (lf 1827033) (lf 1827033)) (lf 3490121)) (node (node (lf 3959808045) (lf 9372062992111659581512) (lf 3959808045) (lf 3959808045)) (node (lf 8707854109071898132620) (lf 1125976880844013580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307833036972) (lf 7453376408669798318116) (lf 130307833036972) (lf 130307833036972)) (lf 5829873772398985314328))) (node (node (node (lf 13624254603) (lf 8043618178033072422952) (lf 13624254603) (lf 13624254603)) (node (lf 12416639127) (lf 141296773791758) (lf 12416639127) (lf 12416639127)) (node (lf 1098997070630109380) (lf 1062927584633176078) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445950943320) (lf 9224416979728653418564) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 47832447049751) (lf 8043618181331607306286) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325151) (lf 1157554857613033508) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356811) (lf 115454224252948) (lf 138003676356811) (lf 138003676356811)) (lf 3482023)) (node (node (lf 10551960982613844549646) (lf 9150666024534118629430) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128107132035269) (lf 1157554860700041298) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892547) (lf 7453376400973216923670) (lf 1892547) (lf 1892547)) (lf 3539297)) (node (node (lf 130304007577741) (lf 8855401038958056620110) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 9002749775282748817420) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 8707809048879858073636) (lf 62129722695761) (lf 62129722695761)) (lf 8855355973274968883224))) (node (node (node (lf 112710479126669) (lf 9150566937645734903848) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622839) (lf 1157562552718147598) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748119) (lf 891790798927478798) (lf 119311441748119) (lf 119311441748119)) (node (lf 69277555056698) (lf 9076843028238220197958) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 963857191877664914) (lf 9371873826633658515502) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 2105529) (lf 115454224252961) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 1062958370958917652) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 3557138469) (lf 9371900854828492554298) (lf 3557138469) (lf 3557138469)) (node (lf 129207314800843) (lf 1157562559026380908) (lf 129207314800843) (lf 129207314800843)) (node (lf 65978214719560) (lf 9002956946363166375958) (lf 65978214719560) (lf 65978214719560)) (lf 3416479)) (node (node (lf 12819226767) (lf 9372062998708729348180) (lf 12819226767) (lf 12819226767)) (node (lf 5436416017) (lf 9224254819355742208012) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 1125990074984284196) (lf 16577880275) (lf 16577880275)) (lf 9371720694350722990108))) (node (node (node (lf 113811198713999) (lf 837764097012875308) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124085) (lf 17247879188) (lf 4094124085) (lf 4094124085)) (node (lf 9076798001593970114710) (lf 9003074035555431710734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 1108000964973805650) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698127507) (lf 9371765743541136310324) (lf 14698127507) (lf 14698127507)) (node (lf 116561655931074) (lf 945863682545041476) (lf 116561655931074) (lf 116561655931074)) (node (lf 8523603999) (lf 127550731649044) (lf 8523603999) (lf 8523603999)) (lf 3506487)) (node (node (lf 57727649128485) (lf 9150503904843137646664) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082885) (lf 8707502790911056789516) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250187) (lf 945846087204618276) (lf 16846250187) (lf 16846250187)) (lf 9371657637358869921808)) (node (node (lf 16174686377) (lf 1144034160576266330) (lf 16174686377) (lf 16174686377)) (node (lf 6040485971) (lf 675618010907705358) (lf 6040485971) (lf 6040485971)) (node (lf 1117027414004367540) (lf 108859033698354) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 9371927859933582409756)))) (node (node (node (node (lf 565285) (lf 1116979577328959518) (lf 565285) (lf 565285)) (node (lf 1098981675520925860) (lf 882794047046451212) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51132995510293) (lf 7748371179367729233934) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 8560199085085080240196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 9372026947921477763116) (lf 14161207443) (lf 14161207443)) (node (lf 8523341879) (lf 882795695575695396) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195859) (lf 891802890870751252) (lf 67626341195859) (lf 67626341195859)) (lf 1153061709118423230)) (node (node (lf 10478164998020239958028) (lf 837769594571014198) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12101460473106039095364) (lf 1107994370789785670) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1810649) (lf 82470754467862) (lf 1810649) (lf 1810649)) (lf 3375445)) (node (node (lf 475180) (lf 9371873843126332932172) (lf 475180) (lf 475180)) (node (lf 44535523139655) (lf 7748308127873434304524) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856700463) (lf 891802893555384356) (lf 62129856700463) (lf 62129856700463)) (lf 6862900447727854010392))) (node (node (node (lf 1155085) (lf 7600959370658021179432) (lf 1155085) (lf 1155085)) (node (lf 16577388695) (lf 141296774037518) (lf 16577388695) (lf 16577388695)) (node (lf 48934106587207) (lf 7453367389375915655182) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955257345633878072) (lf 1098986069003452484) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47282624118807) (lf 7600959373956556062766) (lf 47282624118807) (lf 47282624118807)) (node (lf 96718788214909369626001440) (lf 141298250924068) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14698569931) (lf 891820483057057812) (lf 14698569931) (lf 14698569931)) (lf 3375377)) (node (node (lf 14966579343) (lf 1144014369366966326) (lf 14966579343) (lf 14966579343)) (node (lf 8560262142083443769540) (lf 141301337931858) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 133056612319426) (lf 891795196973989910) (lf 133056612319426) (lf 133056612319426)) (lf 3482023)) (node (node (lf 130304812884109) (lf 9371927887421373104206) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 891789696731332620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 9224317882944665042980) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 963853891463200792))) (node (node (node (lf 918820095555379338) (lf 1144006672785571880) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416524441) (lf 90168610816020) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068499) (lf 8560199055398266290190) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144052310303654106) (lf 9076861042636729712710) (lf 1144052310303654106) (lf 1144052310303654106))) (node (node (lf 1253401) (lf 9150548926545760272430) (lf 1253401) (lf 1253401)) (node (lf 9445588753034933305504) (lf 141303082745906) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 1126008766681628692) (lf 14832804045) (lf 14832804045)) (lf 3359007)) (node (node (lf 11544101029) (lf 963872583160873018) (lf 11544101029) (lf 11544101029)) (node (lf 8634058123378647646346) (lf 141304022384750) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803303) (lf 9076843001849941131286) (lf 136905372803303) (lf 136905372803303)) (lf 3383707)) (node (node (lf 7583703085) (lf 9371927891819419615318) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 8707754992490189996044) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 909834881834975282) (lf 68727597867093) (lf 68727597867093)) (lf 9371765730346996776988))) (node (node (node (lf 783713206245908618) (lf 7600977387255553949740) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107765) (lf 1157515274254319638) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 9076897040647423164430) (lf 5973385241) (lf 5973385241)) (lf 2089087)) (node (node (lf 14698143891) (lf 7527172400960118521908) (lf 14698143891) (lf 14698143891)) (node (lf 47284235075655) (lf 107759522054177) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038159) (lf 7231862349700968775702) (lf 14967038159) (lf 14967038159)) (lf 3440955)) (node (node (lf 11879653541) (lf 9150512912042392404040) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 675616911396077580) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 1098968476816916516) (lf 68727060930605) (lf 68727060930605)) (lf 7600842263873569800208)) (node (node (lf 3624304691) (lf 1144050653250683000) (lf 3624304691) (lf 3624304691)) (node (lf 118211795902611) (lf 909805195020632078) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827109511255) (lf 111058056986674) (lf 69827109511255) (lf 69827109511255)) (lf 1144000075715805212)))) (node (node (node (node (lf 13490266265) (lf 7895990182247599030312) (lf 13490266265) (lf 13490266265)) (node (lf 1098981675520925860) (lf 1157540562351046668) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311307530437) (lf 9002749776382260445198) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393833) (lf 9076707919149887209540) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190542357) (lf 7822230230848925761582) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325111) (lf 909817295487451172) (lf 12819325111) (lf 12819325111)) (node (lf 12765696389844770185290) (lf 1062939679260966932) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 1056893)) (node (node (lf 990895282853224588) (lf 7896134305132256542774) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 119310502125765) (lf 1157552661139882058) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 7453367393773962166294) (lf 1777873) (lf 1777873)) (lf 3473755)) (node (node (lf 3020201997) (lf 8855419052257054507084) (lf 3020201997) (lf 3020201997)) (node (lf 43435743043599) (lf 738667308058443788) (lf 43435743043599) (lf 43435743043599)) (node (lf 61580100878382) (lf 7748542328248197529636) (lf 61580100878382) (lf 61580100878382)) (lf 7527046284777389129752))) (node (node (node (lf 42334217707533) (lf 9371864816135868874792) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655833) (lf 1157533965415399438) (lf 3825655833) (lf 3825655833)) (node (lf 52232641470487) (lf 882783599672721422) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905641238713) (lf 909835983762571334) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 100615985504407) (lf 8855355985369596788782) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564833) (lf 1157560355171254308) (lf 1564833) (lf 1564833)) (node (lf 6241869909) (lf 1062957271447273492) (lf 6241869909) (lf 6241869909)) (lf 3490065)) (node (node (lf 270365) (lf 9150503897146556252218) (lf 270365) (lf 270365)) (node (lf 49483258363979) (lf 1157554862176436328) (lf 49483258363979) (lf 49483258363979)) (node (lf 16577781959) (lf 8707773012386257649686) (lf 16577781959) (lf 16577781959)) (lf 3408249)) (node (node (lf 1062952877965025420) (lf 9372062995410194464846) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 999912930287337614) (lf 1098955282677383180) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153054011597586640) (lf 9076843009546522525732) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 1116976278794076184))) (node (node (node (lf 1171471) (lf 783720901484331052) (lf 1171471) (lf 1171471)) (node (lf 4228341811) (lf 141300398063636) (lf 4228341811) (lf 4228341811)) (node (lf 135804653068487) (lf 9076707889463073259534) (lf 135804653068487) (lf 135804653068487)) (node (lf 1130536563082215610) (lf 1126008766681956422) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10330573028833030774806) (lf 981880384600621102) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1728707) (lf 141303753916466) (lf 1728707) (lf 1728707)) (node (lf 6376087639) (lf 1098989367538040852) (lf 6376087639) (lf 6376087639)) (lf 3424553)) (node (node (lf 15503581353) (lf 9371927876426256826426) (lf 15503581353) (lf 15503581353)) (node (lf 51132458688581) (lf 639588114242846732) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789159081) (lf 1098960780236013590) (lf 132506789159081) (lf 132506789159081)) (lf 1144021519950659638)) (node (node (lf 11879702701) (lf 1117010363654537302) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 9076707888363561631756) (lf 14027432081) (lf 14027432081)) (node (lf 68177774944340) (lf 107759522054194) (lf 68177774944340) (lf 68177774944340)) (lf 918820094212669468))) (node (node (node (lf 927837191354310794) (lf 918828890305691692) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107381) (lf 1157536164975558678) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 882787994900283412) (lf 14564384969) (lf 14564384969)) (lf 69827243663455)) (node (node (lf 14698373267) (lf 8855364995867386429492) (lf 14698373267) (lf 14698373267)) (node (lf 118211393167559) (lf 1157560357318737988) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 8560027923010472411158) (lf 14966972575) (lf 14966972575)) (lf 3473729)) (node (node (lf 1450153) (lf 9150548940839411433544) (lf 1450153) (lf 1450153)) (node (lf 130306155323589) (lf 891789696731086860) (lf 130306155323589) (lf 130306155323589)) (node (lf 68177238007852) (lf 7453367401470543560740) (lf 68177238007852) (lf 68177238007852)) (lf 9371864802941729341456)) (node (node (lf 64325255864371) (lf 141303082745889) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 1107963581577723918) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69277286588502) (lf 129749754937394) (lf 69277286588502) (lf 69277286588502)) (lf 8855256897381701435422))))) (node (node (node (node (node (lf 1597587) (lf 9371864810638310735902) (lf 1597587) (lf 1597587)) (node (lf 64324987297813) (lf 639588115115261964) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610195) (lf 9002686725987477143566) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204444672215) (lf 8560181070686570725444) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10035389090458612408334) (lf 9371900847131911159852) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12684992669) (lf 141297311399958) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 1062931982679457812) (lf 14564368537) (lf 14564368537)) (lf 115457138711704186634747966)) (node (node (lf 981886983952629898) (lf 981883683135504436) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 1646665) (lf 1157552660871446598) (lf 1646665) (lf 1646665)) (node (lf 729169) (lf 9224110709665224228886) (lf 729169) (lf 729169)) (lf 3408201)) (node (node (lf 11879653541) (lf 1080973870054113352) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132676) (lf 76973196083212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957302051020) (lf 9002893903664964468772) (lf 131957302051020) (lf 131957302051020)) (lf 9372026932528314974224))) (node (node (node (lf 109962438312080) (lf 9371729708147047514152) (lf 109962438312080) (lf 109962438312080)) (node (lf 65424633258007) (lf 1157560353560641548) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406084) (lf 909805195020877838) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077785) (lf 9076743947946906239044) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 30238650343447) (lf 9371765740242601426990) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 1157540563961659428) (lf 17114325175) (lf 17114325175)) (node (lf 16846135515) (lf 107756703334420) (lf 16846135515) (lf 16846135515)) (lf 2105585)) (node (node (lf 10551816850933027094542) (lf 9371909859828724056118) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 128107668906183) (lf 1157560357721391178) (lf 128107668906183) (lf 128107668906183)) (node (lf 9445732885817342951584) (lf 9002893895968383074326) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473761)) (node (node (lf 90673421238059478307602444) (lf 1117004866096398412) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300615) (lf 8560027917512914272268) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856946225) (lf 9076707901557701165092) (lf 62129856946225) (lf 62129856946225)) (lf 7896026202248525037592))) (node (node (node (lf 112710479093899) (lf 9150548923247225389096) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639157) (lf 141296774529038) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907479) (lf 7748524301755060109326) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979451) (lf 9076743949046417866822) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782145171) (lf 8855364992568851546158) (lf 118209782145171) (lf 118209782145171)) (node (lf 2105533) (lf 141300398063666) (lf 2105533) (lf 2105533)) (node (lf 8389369941) (lf 909835981346619412) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 1319065) (lf 927843786141843514) (lf 1319065) (lf 1319065)) (node (lf 129206509478091) (lf 141303082762348) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642281) (lf 8560235088593331830806) (lf 66528037642281) (lf 66528037642281)) (lf 3539321)) (node (node (lf 7449600047) (lf 1080980467123880020) (lf 7449600047) (lf 7449600047)) (node (lf 7583965261) (lf 8707745985290935238668) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 9224434976534976888868) (lf 16846332147) (lf 16846332147)) (lf 9371657643955939688476))) (node (node (node (lf 96216999387275) (lf 9150395803058917769260) (lf 96216999387275) (lf 96216999387275)) (node (lf 16845873339) (lf 141302814277652) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002144061571222) (lf 9003056021156922195982) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732019293) (lf 9076843034835289964626) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12550660253) (lf 1116988373421981742) (lf 12550660253) (lf 12550660253)) (node (lf 117111747322053) (lf 909834885526011972) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 1098993765584617492) (lf 6376054815) (lf 6376054815)) (lf 3457325)) (node (node (lf 15436529832) (lf 9372062984415078187066) (lf 15436529832) (lf 15436529832)) (node (lf 59928551661581) (lf 7453124193896525578252) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621220008) (lf 882795691481907236) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 139651063988348)) (node (node (lf 11879686289) (lf 9372026973210245202010) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 9076842996352382992396) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 945864778902454322) (lf 136905641074869) (lf 136905641074869)) (lf 9371909845535072895004)))) (node (node (node (node (lf 565261) (lf 8855419026968287068190) (lf 565261) (lf 565261)) (node (lf 134702591025317) (lf 1157507577001721868) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 7231862345302922264590) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372063017957968363734) (lf 9076689904751377694788) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14026940557) (lf 9371927868729675431980) (lf 14026940557) (lf 14026940557)) (node (lf 8523341883) (lf 141298250432548) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 1125982378402168852) (lf 1794139) (lf 1794139)) (lf 140204578889919)) (node (node (lf 51129237020685) (lf 1144013269855338548) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729796874311) (lf 108860309094470) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827025) (lf 945838390623223830) (lf 1827025) (lf 1827025)) (lf 3539273)) (node (node (lf 3892690988) (lf 1144024264971616328) (lf 3892690988) (lf 3892690988)) (node (lf 8707854107422429315212) (lf 6051207673089068548108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957301805228) (lf 7748524313849688014884) (lf 131957301805228) (lf 131957301805228)) (lf 6715317487938654404632))) (node (node (node (lf 1171595) (lf 837761897989619752) (lf 1171595) (lf 1171595)) (node (lf 16577405111) (lf 1157507577135939598) (lf 16577405111) (lf 16577405111)) (node (lf 1098999269653364932) (lf 78072707956750) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643749955258445950943288) (lf 1062957271581818948) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 47281013456919) (lf 8855274920576303972398) (lf 47281013456919) (lf 47281013456919)) (node (lf 516153) (lf 90167335747617) (lf 516153) (lf 516153)) (node (lf 14967070923) (lf 7382384660) (lf 14967070923) (lf 14967070923)) (lf 3514795)) (node (node (lf 86441664369572614550765582) (lf 9372026953419035902006) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027399365) (lf 115456103563297) (lf 14027399365) (lf 14027399365)) (node (lf 1990891) (lf 7748524306153106620438) (lf 1990891) (lf 1990891)) (lf 3408241)) (node (node (lf 103915460010125) (lf 9150548944137946316878) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 9076536751577721241612) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722695729) (lf 945846089083928612) (lf 62129722695729) (lf 62129722695729)) (lf 918817895189413912))) (node (node (node (lf 112711552868493) (lf 981877086065737768) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622761) (lf 141297310679060) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 9002902898769591320590) (lf 135804250415303) (lf 135804250415303)) (node (lf 68177976049722) (lf 9224416980828165046342) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 963870386017198226) (lf 9150539919346505515054) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1450145) (lf 115459526115378) (lf 1450145) (lf 1450145)) (node (lf 8389369885) (lf 108859033698324) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 28590255439909) (lf 8043744288718243676218) (lf 28590255439909) (lf 28590255439909)) (node (lf 8634058124478226456770) (lf 134148204118049) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 65978214719528) (lf 9076743922658138800150) (lf 65978214719528) (lf 65978214719528)) (lf 3473789)) (node (node (lf 104465417232526) (lf 1144030862041382996) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965201) (lf 7453376395475658784780) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 9224471005331995918372) (lf 16846315731) (lf 16846315731)) (lf 7822230220953321111580))) (node (node (node (lf 96217938911371) (lf 9371783753541599313964) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094124061) (lf 141303619682324) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 1098956382189502478) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419772) (lf 9224480037820018114642) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643851) (lf 9150422829054728552500) (lf 12550643851) (lf 12550643851)) (node (lf 116561924366530) (lf 1157540566109143108) (lf 116561924366530) (lf 116561924366530)) (node (lf 14967070935) (lf 134148204118036) (lf 14967070935) (lf 14967070935)) (lf 3522871)) (node (node (lf 1333096279248805924) (lf 918844283468480584) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 114912724082829) (lf 639588120282644492) (lf 114912724082829) (lf 114912724082829)) (node (lf 137454793089226) (lf 1044925280483164196) (lf 137454793089226) (lf 137454793089226)) (lf 7527046280379342618640)) (node (node (lf 16174686353) (lf 1117024657305698416) (lf 16174686353) (lf 16174686353)) (node (lf 6040502355) (lf 738668406630416398) (lf 6040502355) (lf 6040502355)) (node (lf 134706416484532) (lf 1098987168514752562) (lf 134706416484532) (lf 134706416484532)) (lf 1080949680798302236)))) (node (node (node (node (lf 11342651537) (lf 1144001175227432990) (lf 11342651537) (lf 11342651537)) (node (lf 134153036562613) (lf 1157532865769537548) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327672045589) (lf 8560027918612425900046) (lf 64327672045589) (lf 64327672045589)) (node (lf 9372063017957162926262) (lf 8707773037675025088580) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1728659) (lf 1116987273910353964) (lf 1728659) (lf 1728659)) (node (lf 4228243487) (lf 891802890870751265) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195851) (lf 909817289648668692) (lf 67626341195851) (lf 67626341195851)) (lf 1153061708849987774)) (node (node (lf 85837127663781805736230924) (lf 9371783759039157452854) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12101532535098593321030) (lf 1157560357452955718) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1810641) (lf 1107967979624480790) (lf 1810641) (lf 1810641)) (lf 3391829)) (node (node (lf 475182) (lf 954875279510765644) (lf 475182) (lf 475182)) (node (lf 61028331806795) (lf 8707538819708075819020) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826438094895) (lf 9002902910864219226148) (lf 69826438094895) (lf 69826438094895)) (lf 711652312329994264))) (node (node (node (lf 3020038157) (lf 7896107275837910876200) (lf 3020038157) (lf 3020038157)) (node (lf 1107989974287310998) (lf 882794047180668942) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426915254355) (lf 7748515294555805351950) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554793) (lf 1107993268392411204) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87421443301523) (lf 8855337970971087274030) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564861) (lf 1098968476816801825) (lf 1564861) (lf 1564861)) (node (lf 16846119123) (lf 909834881834975252) (lf 16846119123) (lf 16846119123)) (lf 3408145)) (node (node (lf 14966841503) (lf 900822188377571386) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 1157559258746617938) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 9224263832052555104278) (lf 16577798375) (lf 16577798375)) (lf 3506545)) (node (node (lf 846773498580074636) (lf 9150666037728258162766) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 936862535504150670) (lf 945832893065084940) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111225898279994892218925104) (lf 8707908128071660404772) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 9371909843336049639448))) (node (node (node (lf 918828891648401546) (lf 7527055302971760164908) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16711622809) (lf 141298250317844) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 8707773007988211138574) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144052310303654074) (lf 9224434995226674561094) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 31337759301653) (lf 963865986091106350) (lf 31337759301653) (lf 31337759301653)) (node (lf 1614019) (lf 7382384673) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 945866977925742612) (lf 14832803997) (lf 14832803997)) (lf 3408159)) (node (node (lf 12080971941) (lf 9371909862027747311674) (lf 12080971941) (lf 12080971941)) (node (lf 8634058124478159274122) (lf 1157560360539963508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108608430249) (lf 9224416954439885979670) (lf 128108608430249) (lf 128108608430249)) (lf 3408255)) (node (node (lf 3288670225) (lf 9150666042126304673878) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 891789699415851020) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 945863679390810162) (lf 68727597867061) (lf 68727597867061)) (lf 837755300919853084))) (node (node (node (lf 927828394321764490) (lf 7896125292435443646508) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094009373) (lf 141297310908438) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 9224470993237368012814) (lf 8120901705) (lf 8120901705)) (lf 69827243729007)) (node (node (lf 12550660235) (lf 8855355988668131672116) (lf 12550660235) (lf 12550660235)) (node (lf 5235081287) (lf 107760797466692) (lf 5235081287) (lf 5235081287)) (node (lf 17114587351) (lf 7305649325995941199894) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 12416524453) (lf 9371873840927309676616) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629963) (lf 738667307118788620) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129722466349) (lf 1107975676205875236) (lf 62129722466349) (lf 62129722466349)) (lf 7822230214356251344912)) (node (node (lf 3892740147) (lf 141300398063649) (lf 3892740147) (lf 3892740147)) (node (lf 133605361361107) (lf 1044913185855012878) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827109511223) (lf 1044950569250865202) (lf 69827109511223) (lf 69827109511223)) (lf 7527046288075924013086)))) (node (node (node (node (lf 11275534480) (lf 8043564134837543878696) (lf 11275534480) (lf 11275534480)) (node (lf 1499191) (lf 1157552656979132428) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 9076536752677232869390) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440393817) (lf 8560235113882099269700) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 46732801155093) (lf 9150395804158429397038) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325103) (lf 1157536165915082788) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 90167335747604) (lf 121510733439179) (lf 121510733439179)) (lf 1056889)) (node (node (lf 1302559) (lf 9371873831031705026614) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 1157554860163170378) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105561) (lf 7748515298953851863062) (lf 2105561) (lf 2105561)) (lf 3539291)) (node (node (lf 7315234853) (lf 9371927886321861476428) (lf 7315234853) (lf 7315234853)) (node (lf 61029271330891) (lf 7231862344203410636812) (lf 61029271330891) (lf 61029271330891)) (node (lf 69276682272814) (lf 8560199067492894195748) (lf 69276682272814) (lf 69276682272814)) (lf 8855211858086892765208))) (node (node (node (lf 42334217805837) (lf 7896134297435675148328) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639543) (lf 1157536164438687758) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 9002893891570336563214) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 9224281872839343685702) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118208171548823) (lf 918829989817319470) (lf 118208171548823) (lf 118208171548823)) (node (lf 2105535) (lf 1125990077601628196) (lf 2105535) (lf 2105535)) (node (lf 6241869901) (lf 107759522054164) (lf 6241869901) (lf 6241869901)) (lf 3522833)) (node (node (lf 270361) (lf 918836586887086138) (lf 270361) (lf 270361)) (node (lf 5235114059) (lf 141302814326888) (lf 5235114059) (lf 5235114059)) (node (lf 2023655) (lf 909809595483504662) (lf 2023655) (lf 2023655)) (lf 3424633)) (node (node (lf 1062952877763625100) (lf 1144027563506499662) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465225) (lf 7305793435686459179020) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011597586608) (lf 9224416962136467374116) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 9372062965723380514840))) (node (node (node (lf 43432789811215) (lf 9371729710346070769708) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624193450035) (lf 141300532297748) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804653068439) (lf 8560235084195285319694) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372076526007534436538) (lf 9224471024023693590598) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10330573028833030774804) (lf 9371927869829187059758) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1613893) (lf 141304022384690) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 1107996566926999572) (lf 6376087631) (lf 6376087631)) (lf 3457321)) (node (node (lf 15503646889) (lf 9150666026733141884986) (lf 15503646889) (lf 15503646889)) (node (lf 59928551710789) (lf 6051171644292049518604) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465800) (lf 1107967979624972310) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 1144026468625399884)) (node (node (lf 11879702697) (lf 9372062999808240975958) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 8560235083095773691916) (lf 16174948553) (lf 16174948553)) (node (lf 68177774944308) (lf 1098986069003108402) (lf 68177774944308) (lf 68177774944308)) (lf 9371864809538799108124))) (node (node (node (lf 1187857) (lf 9371864818334892130348) (lf 1187857) (lf 1187857)) (node (lf 12685107373) (lf 1157540563022135318) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 891795194289242132) (lf 16711885015) (lf 16711885015)) (lf 69827243663423)) (node (node (lf 14698373259) (lf 8855392017465150701620) (lf 14698373259) (lf 14698373259)) (node (lf 963883583378350274) (lf 1157562556342026308) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587295) (lf 8707601875600417259542) (lf 17114587295) (lf 17114587295)) (lf 3506497)) (node (node (lf 15637815465) (lf 963880279742267464) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 909804095509004300) (lf 130306155323533) (lf 130306155323533)) (node (lf 61579966644268) (lf 7748515306650433257508) (lf 61579966644268) (lf 61579966644268)) (lf 9371873810140984098832)) (node (node (lf 64325524299827) (lf 17247879201) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206032956583854226) (lf 7231799294908138962958) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69277286588470) (lf 1108015258624950322) (lf 69277286588470) (lf 69277286588470)) (lf 819742001921966110))))) (node (node (node (node (node (lf 13020315786) (lf 9371900839435329765406) (lf 13020315786) (lf 13020315786)) (node (lf 93091568025198314593337380) (lf 1157503178955145228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369429) (lf 9076473702282449567758) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204444672183) (lf 8707755023276515573828) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10035389090458612408332) (lf 9150548925446248644652) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4228341815) (lf 1157559254720086038) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 82470754238484) (lf 16711885001) (lf 16711885001)) (lf 115457138711704186634616894)) (node (node (lf 981886983818330250) (lf 9150666023434607001652) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 44535120453701) (lf 1157554859894734918) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194915959185433296928) (lf 882787994900512790) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424585)) (node (node (lf 12416524453) (lf 9372026963314640552008) (lf 12416524453) (lf 12416524453)) (node (lf 8117504253868195217548) (lf 1098955282677137420) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957302050988) (lf 9076680879959936892964) (lf 131957302050988) (lf 131957302050988)) (lf 1116971880747565072))) (node (node (node (lf 9597722763) (lf 9371765736944066543656) (lf 9597722763) (lf 9597722763)) (node (lf 65425170161687) (lf 1157562552583929868) (lf 65425170161687) (lf 65425170161687)) (node (lf 990910679573217476) (lf 945833992576712718) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528306077753) (lf 1044942873072304196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 47830836387863) (lf 7600896323561772761134) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226783) (lf 1044925280483049505) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066955) (lf 108856349179924) (lf 122610245066955) (lf 122610245066955)) (lf 3416479)) (node (node (lf 10551960966121102950414) (lf 981884782647132214) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 14564270279) (lf 1157562556744679498) (lf 14564270279) (lf 14564270279)) (node (lf 1925351) (lf 9076680872263355498518) (lf 1925351) (lf 1925351)) (lf 3490145)) (node (node (lf 97318390243469) (lf 9372062994310682837068) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 8707601870102859120652) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913489) (lf 9224281854147646013476) (lf 62129856913489) (lf 62129856913489)) (lf 819738703387082776))) (node (node (node (lf 112711552835723) (lf 9371909852132142661672) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416639145) (lf 1157559254183215118) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 8560181040999756775438) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 1044943972583931974) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 118209782210711) (lf 9150512897748741242926) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515697) (lf 141300532297778) (lf 1515697) (lf 1515697)) (node (lf 6241820701) (lf 945864778902454292) (lf 6241820701) (lf 6241820701)) (lf 3522841)) (node (node (lf 1319057) (lf 9371873833230728282170) (lf 1319057) (lf 1319057)) (node (lf 113813212455051) (lf 1157559260491448428) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129453998121) (lf 8707809041183276679190) (lf 62129453998121) (lf 62129453998121)) (lf 3375485)) (node (node (lf 7449468943) (lf 9372026969911710318676) (lf 7449468943) (lf 7449468943)) (node (lf 5436448785) (lf 882782500161093644) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 1098968476817408036) (lf 16443662547) (lf 16443662547)) (lf 7527046286976412385308))) (node (node (node (lf 113809185431691) (lf 810742499248603180) (lf 113809185431691) (lf 113809185431691)) (node (lf 16845889723) (lf 141303082745876) (lf 16845889723) (lf 16845889723)) (node (lf 9076770979996205891734) (lf 9076842997451894620174) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732019261) (lf 9076861049233799479378) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698143901) (lf 9372062977818008420398) (lf 14698143901) (lf 14698143901)) (node (lf 954875284611965122) (lf 1157536168062566468) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604047) (lf 1108000964973576212) (lf 8523604047) (lf 8523604047)) (lf 3391797)) (node (node (lf 15436529838) (lf 1144016568390221882) (lf 15436529838) (lf 15436529838)) (node (lf 100344827939109294114947084) (lf 7748272099076415275020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 891802890870865956) (lf 16846266603) (lf 16846266603)) (lf 9371630615761105649680)) (node (node (lf 16174686381) (lf 1117012562677792858) (lf 16174686381) (lf 16174686381)) (node (lf 49483795300435) (lf 1098955282677874700) (lf 49483795300435) (lf 49483795300435)) (node (lf 136355885498580) (lf 1044943972181000242) (lf 136355885498580) (lf 136355885498580)) (lf 8855419025868775440412)))) (node (node (node (node (lf 303125) (lf 9150666011339979096094) (lf 303125) (lf 303125)) (node (lf 134702859460773) (lf 738678858970333196) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158293) (lf 7305649321597894688782) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372063017957968363702) (lf 9224263857341322543172) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7674638256168252850316) (lf 9150666019036560490540) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309039) (lf 882795691481792545) (lf 4228309039) (lf 4228309039)) (node (lf 51133398278219) (lf 90163309215764) (lf 51133398278219) (lf 51133398278219)) (lf 140204578693311)) (node (node (lf 51131384569877) (lf 7896044233139708969014) (lf 51131384569877) (lf 51131384569877)) (node (lf 57730333745223) (lf 141300532625478) (lf 57730333745223) (lf 57730333745223)) (node (lf 2105567) (lf 1044917583901769750) (lf 2105567) (lf 2105567)) (lf 3391821)) (node (node (lf 3892690988) (lf 8855365009061525962828) (lf 3892690988) (lf 3892690988)) (node (lf 8707854109071898083468) (lf 7305586270103599759372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574799) (lf 8560181053094384680996) (lf 69826572574799) (lf 69826572574799)) (lf 7895909108658213191704))) (node (node (node (lf 13624270987) (lf 9371783751342576058408) (lf 13624270987) (lf 13624270987)) (node (lf 12819292311) (lf 738678859104550926) (lf 12819292311) (lf 12819292311)) (node (lf 1098999269854716100) (lf 1098956382189010958) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 113643749955258445950812216) (lf 9076861041537218084932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 387339256781275159) (lf 837765196524503086) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 516145) (lf 90170758905892) (lf 516145) (lf 516145)) (node (lf 16846151899) (lf 134148203626516) (lf 16846151899) (lf 16846151899)) (lf 3547567)) (node (node (lf 10671546511) (lf 1116992771468492854) (lf 10671546511) (lf 10671546511)) (node (lf 14564270277) (lf 115459526344786) (lf 14564270277) (lf 14564270277)) (node (lf 1925315) (lf 8560181045397803286550) (lf 1925315) (lf 1925315)) (lf 3441009)) (node (node (lf 130304812884133) (lf 9371909873022863589454) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439662223) (lf 9224110704167666089996) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129722499121) (lf 9002956954059747770404) (lf 62129722499121) (lf 62129722499121)) (lf 9371864807339775852568))) (node (node (node (lf 112711552966797) (lf 9371927866530652176424) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622745) (lf 90162369667092) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 9076689875064563744782) (lf 119311441649815) (lf 119311441649815)) (node (lf 69277487677498) (lf 1062958371093446726) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 963870386419859607) (lf 954858786836348974) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 2105521) (lf 141301337702450) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 1098987168514752532) (lf 14832853205) (lf 14832853205)) (lf 3473693)) (node (node (lf 99517413531813) (lf 8855401027962940342330) (lf 99517413531813) (lf 99517413531813)) (node (lf 8043708269824413548682) (lf 141303619682414) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61579698176040) (lf 9224317875248083648534) (lf 61579698176040) (lf 61579698176040)) (lf 3506557)) (node (node (lf 7583703087) (lf 8855419057754612645974) (lf 7583703087) (lf 7583703087)) (node (lf 14027448525) (lf 7748524300655548481548) (lf 14027448525) (lf 14027448525)) (node (lf 1126035163149394130) (lf 9224480012531250675748) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 810733703155580956))) (node (node (node (lf 113811198697611) (lf 7527172396562072010796) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389107771) (lf 141303753916436) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 1107963581578461198) (lf 5973385289) (lf 5973385289)) (lf 114852675792889672658288700)) (node (node (lf 14698127499) (lf 837768495059386420) (lf 14698127499) (lf 14698127499)) (node (lf 1630279) (lf 1157552660737228868) (lf 1630279) (lf 1630279)) (node (lf 14967070927) (lf 137447141654548) (lf 14967070927) (lf 14967070927)) (lf 3359035)) (node (node (lf 1333122668064800809) (lf 9371864833728054919240) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 121509793849541) (lf 9076437672385918910476) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 1062939679261081636) (lf 1941613) (lf 1941613)) (lf 8855211853688846254096)) (node (node (lf 32439284441139) (lf 9372063014101892137072) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 882783596853755918) (lf 120410953392339) (lf 120410953392339)) (node (lf 136355885252788) (lf 1107994367903711282) (lf 136355885252788) (lf 136355885252788)) (lf 9372026939125384740892)))) (node (node (node (node (lf 13490135185) (lf 7379481348182792060968) (lf 13490135185) (lf 13490135185)) (node (lf 134152768102564) (lf 1157533965281181708) (lf 134152768102564) (lf 134152768102564)) (node (lf 64327135043605) (lf 8707601871202370748430) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 909834884250943556) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1946361877) (lf 9372062976718496792620) (lf 1946361877) (lf 1946361877)) (node (lf 8523341871) (lf 891802894830452772) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694859) (lf 945846087204503572) (lf 67626072694859) (lf 67626072694859)) (lf 2105473)) (node (node (lf 12684861581) (lf 9371846809433940754486) (lf 12684861581) (lf 12684861581)) (node (lf 12101532535098593321028) (lf 1157562556476244038) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105565) (lf 1125982378402398230) (lf 2105565) (lf 2105565)) (lf 3359067)) (node (node (lf 1417261) (lf 9371900864724097204300) (lf 1417261) (lf 1417261)) (node (lf 52232104534087) (lf 675616917301673996) (lf 52232104534087) (lf 52232104534087)) (node (lf 69276749652046) (lf 9076689887159191650340) (lf 69276749652046) (lf 69276749652046)) (lf 9371657641756916432920))) (node (node (node (lf 24740957921293) (lf 8043681228427855724584) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655861) (lf 1157532865903755278) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 8560172033800502018062) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554777) (lf 9224480030123436720196) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 100615582834835) (lf 9150485876150976970798) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564857) (lf 1098968477689872420) (lf 1564857) (lf 1564857)) (node (lf 16846119115) (lf 945863679390810132) (lf 16846119115) (lf 16846119115)) (lf 3440913)) (node (node (lf 8191210140627843072142) (lf 9371846811632964010042) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 50033081294923) (lf 1157560358258262098) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 7748542320551616135190) (lf 15638257863) (lf 15638257863)) (lf 3539313)) (node (node (lf 1062952877965025444) (lf 1080977168588996686) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 999913480378728590) (lf 1062926485121548300) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057856721) (lf 1044925280886259748) (lf 132507057856721) (lf 132507057856721)) (lf 9150666008041444212760))) (node (node (node (lf 918828892453707914) (lf 7600842279266732589100) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1531963) (lf 17247387668) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 909805197436993550) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052310303523002) (lf 1098987168515080262) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 48929945346069) (lf 9371909855430677545006) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630403) (lf 17247879218) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 1062960569982205972) (lf 14832738461) (lf 14832738461)) (lf 3490079)) (node (node (lf 12081004709) (lf 8855419042361449857082) (lf 12081004709) (lf 12081004709)) (node (lf 1679437) (lf 1157562559563251828) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 1062931982814380054) (lf 136905372803273) (lf 136905372803273)) (lf 3506559)) (node (node (lf 7583703081) (lf 1080981566635507798) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 9224263826554996965388) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 1044942872669356082) (lf 66528305913909) (lf 66528305913909)) (lf 9371783744745506291740))) (node (node (node (lf 927837190414786698) (lf 8855355984270085161004) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8389107757) (lf 1157532866440626198) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 738672804676943892) (lf 8120901657) (lf 8120901657)) (lf 69827243728991)) (node (node (lf 14698143883) (lf 918833288352202804) (lf 14698143883) (lf 14698143883)) (node (lf 5771952199) (lf 141300398407748) (lf 5771952199) (lf 5771952199)) (node (lf 14967038111) (lf 7453223278585886048278) (lf 14967038111) (lf 14967038111)) (lf 3408193)) (node (node (lf 1384613) (lf 8043744296414825070664) (lf 1384613) (lf 1384613)) (node (lf 121509793849485) (lf 76969169551372) (lf 121509793849485) (lf 121509793849485)) (node (lf 68726792233005) (lf 1125990074983792676) (lf 68726792233005) (lf 68726792233005)) (lf 9371765723749927010320)) (node (node (lf 3892756531) (lf 141300800765985) (lf 3892756531) (lf 3892756531)) (node (lf 120410819158163) (lf 78072707710990) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528440148023) (lf 115456103563314) (lf 66528440148023) (lf 66528440148023)) (lf 9371720695450234617886)))) (node (node (node (node (lf 13423018128) (lf 8855220874082240544808) (lf 13423018128) (lf 13423018128)) (node (lf 65424767508531) (lf 1157554856002420748) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470319301) (lf 9224110705267177717774) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393785) (lf 8707809066472044118084) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46732801187861) (lf 9371756733043346669614) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325179) (lf 945846087204503585) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 1098968476816801812) (lf 138003542139091) (lf 138003542139091)) (lf 1056881)) (node (node (lf 34636696838159) (lf 9371900852629469298742) (lf 34636696838159) (lf 34636696838159)) (node (lf 13490512069) (lf 111061479833674) (lf 13490512069) (lf 13490512069)) (node (lf 1777825) (lf 8560172038198548529174) (lf 1777825) (lf 1777825)) (lf 3375457)) (node (node (lf 7315365933) (lf 9150666036628746534988) (lf 7315365933) (lf 7315365933)) (node (lf 61028197556239) (lf 7305649320498383061004) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 8707773020082839044132) (lf 1974385) (lf 1974385)) (lf 9371720692151699734552))) (node (node (node (lf 342297762815148045) (lf 8855364989270316662824) (lf 342297762815148045) (lf 342297762815148045)) (node (lf 8120639541) (lf 1157540562485264398) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 9076680867865308987406) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302006923448) (lf 8707809067571555745862) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 118209782161559) (lf 9371864819434403758126) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548473) (lf 1157562554194542628) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 1098986069003108372) (lf 8389369947) (lf 8389369947)) (lf 3408153)) (node (node (lf 270353) (lf 9371864826031473524794) (lf 270353) (lf 270353)) (node (lf 6040420427) (lf 1157559260223012968) (lf 6040420427) (lf 6040420427)) (node (lf 1892551) (lf 9002920917566147346454) (lf 1892551) (lf 1892551)) (lf 3449251)) (node (node (lf 8707709976289488437388) (lf 9150548947436481200212) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965263) (lf 7453367388276404027404) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011597390000) (lf 1062939679395774500) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1143997876692549656))) (node (node (node (lf 43433863553039) (lf 7527082324569524437036) (lf 43433863553039) (lf 43433863553039)) (node (lf 8254906427) (lf 111061479538708) (lf 8254906427) (lf 8254906427)) (node (lf 135804116066455) (lf 945833994456023054) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084845) (lf 9224480031222948347974) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14563877015) (lf 9150666020136072118318) (lf 14563877015) (lf 14563877015)) (node (lf 46734412161093) (lf 891820483057057825) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 1044950569250865172) (lf 8523604059) (lf 8523604059)) (lf 3506473)) (node (node (lf 15503646895) (lf 1080966173472718906) (lf 15503646895) (lf 15503646895)) (node (lf 42336231399437) (lf 639588116256112652) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465768) (lf 1125982378402889750) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 131954482577520)) (node (node (lf 11879702673) (lf 1144031961553010774) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 945832894944395276) (lf 14027399313) (lf 14027399313)) (node (lf 65978550091828) (lf 1107993268392067122) (lf 65978550091828) (lf 65978550091828)) (lf 9371873816738053865500))) (node (node (node (lf 26939175854093) (lf 8855364991469339918380) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107357) (lf 1157552657650221078) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 909809593067159572) (lf 14564384921) (lf 14564384921)) (lf 69826975227999)) (node (node (lf 837756402579685514) (lf 954862085371232308) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 1035941177416278210) (lf 909835987185123398) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 778329) (lf 738672809643114518) (lf 778329) (lf 778329)) (lf 3522881)) (node (node (lf 1515689) (lf 9371909869724328706120) (lf 1515689) (lf 1515689)) (node (lf 121509793800333) (lf 945832893064839180) (lf 121509793800333) (lf 121509793800333)) (node (lf 68177036410924) (lf 8560172045895129923620) (lf 68177036410924) (lf 68177036410924)) (lf 9371900831738748370960)) (node (node (lf 29140480991253) (lf 141303619682337) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929206034056095482002) (lf 7305586271203111387150) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 65978684325942) (lf 134148204118066) (lf 65978684325942) (lf 65978684325942)) (lf 7896044219945569435678))))))
set_option maxRecDepth 524288 in
private def p29743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46a158cf130ade1a8435189310d4a24b44998697099a09e43388f390e920ac412082430d4e209c3d4872d0b6a006c1e489169d5f1a8435189311266147428b85d10ba63aba79cc279099a18cc3388f198e763c5e3a587488aab1a9437285850b0e3c4c2b786a10d4624c449689330d2e145c16882c50aaa209c12081d71e763c5c319873b0e7a1a9c35487490e5e16d428183cd0ce21ddc13c804d1e313c5e79c81490d4a1b942c285870d421a8c498875b0a42147416882cb08da11c423a8477124a247c48b87a907e60b940708459000e0ccc0238f169e733cec35086a5125a155441381d70d4624c41208f130ade1a5c79c86330a0a16d439786a90db605c279dc6a10d4624c449982cb058a17442ea821511d53ce635086a5125a075c351893104823c4c3a086ab0dba05c22aac6a50dca161c35182cb058a15542e38e930bd13cde554800f14c9155635085550d4a1b942c382cb058a3cdc799cf3311d53cde35086a312621a9478989330baa3cae59f8f258a7215722aac6a50dca16142c386a10d4624c4499875b05960b1415e8f251e6e155429985cd1d9623ac2ea8f291e553cde350875b0dca1a942c385851e4a3c4c351893112660b2c59f85d51d9623aa792c6a30a4214742e385e70a660b942aa8ec306653c4e37286a10d4624c4352892d0eb6148428e85410a86245c7928f130b8e16142f38ec31e5f0b941994f138d421a8c49889330d4a24b42a2882705961b942c38ecb11d6175456c81770d421a8c498893311d617547898ab89e4b1a84352892d0d4624c42a189170dca3c942c385851e5e0e041728f358d4224cc3518931123e174c78e4f2f8d421a9449686a31262151441382cb058a3cbc799c14f04353cc635786c69e5f1a843518931126623ac2ea8b350a3a145c2128af9123e10345364f258d4a1b942c38f2f0a3a145c21386a10d4624c4352892d0a8a209c16582c51e493cbe35286e50b0a161c350892d0d4624c42a189170a8a209c16582c505ca3c962f78e93829e0842372c6a305960b1429686e51d263c92793cb1b16861a8428b850f09722ca424b89288dcb0b2c1628f270dca22962e882148e9b29bc30d8a648dcb3cbc0a485690ade1a84352892d12661a5c01981b110d2074c13b81a50dc61b9435386ab0e5a1d343388503099a12fc2d887d3125222940758e7c9e5f3c9c2b385690a5a149c2b786a10d4624c4352892d12661a5c290851705a20b1408d87d3099a09e433887490d4e1cb478e85e71e5e3bd42c68919029e0f1441381d70a8a16d2793c52d0d421a8c498893311d617a42ea8f271e393cbe35082bd058a09a448a86a312621a9449689170aba150c796cad104c22d0a795c26912293ca65ab826115b13c9e019856f0d421a8c49886a5125a24cc34b851d0a2e3c940a481b110d216340e98277034a0e04372842f0d56247c3a685d3098a19c2792c6a10d4624c449982cb058a086c47585d51e472ae453681ff15b13c8675f873a9e2f1a84351893112661a942908517059e0b140da85870b1a149c29685690aba0e1c17285e7123e174c78b4f1f943e066c55548a58d421a9449685210a1e0b3c15e81cd076e22942c9891c9e3b29b40048a229e37145c16882c502353c6608d87d29e2f288c35082cf058a2ae40da819b10d13c5604a80069e2707fc5364f11962e0e645a94f0f805a0422786c26902113c2e3078b489e1311641814f07812a3c1601680069e07065c0c84f018d4213e429244db8d3a11b426d850686070b5c1814eff81da3bf607480069df7141c34387510e3d3bae11f869d04d619247754ef98b8a14ca77bc1db0375041624084288207041400081029dcf0b541e884ef1de63b9c292834309020bb250aca13142a0b4a77ac2e509a60e1a779c4cf09a20bb2778c6f705653bbe2d0859a9dcf0f4477385249ddb0b541754eeb8d0e3b6e76d82b29dd3170c3074ee786360eca30ac56d0a65184630885290c293b9601480509dc717243064ee18d5e1caa76fc6a90e793b7628386cb0e961c82393c6ad0e4e141a388c7290e213b6e37a87518ea61d4276cc74b0dcd3b5e243863e9dab0ae415a856703753b4e2b3858a9da3159c2c44a0f9422283c1694ecf83c60a040a781b4957b2af455f82d28dd31cfc3744ecd8b9214ca765c14f0502084a764c5390a653b1e14081e305a53b162b385329d8714fc2994ec185aa14ca21dc43b086e141a377c7530ddd3afe3a586ca9d7b1a6c34f857a9d771d2c3964eb98d4a1a844de8591136d22f642d88bc91d31a9435088e911c615c445f4eb787220d02758c6a50d463ac275ac39b06813ace2e285e69d63151c2a489d49d5f10a448f4ead85b20dcc1764eab85960b1410a4ea988620fb2753c20314d53a962ea81f49d47175c1f54ea18bb20faa74fc31d0ab93a761b8837915ee00345104e9b96a20e6458a4e999d1a161274bc09d14d93a5635182cb058a3a4e10885e89d23080c0fa4e8f804e01da746c357067d3a2e2fc88e69d030e641a0485b8d4a3a0442d4e8980262aca743c6a30d42115c3064e85804e022403b4e83947639f450b4e818d4a15d42bb88e090b7216c2b888589cff0e642cd4e7d8a5e39ee01380069cf30e645a74e778a5e14b422c83fe9ceb007c044838a9ce70e6417c4e718792075c2a385b29cdf148428e82fb0665) (ReplayFast.packedGroup 6 0x27fc2a1854512de20ec00c877b03b20f3404386b50d721a9c35587490df619c433682b3099a097c3ee89199dfe24fa48bc6a50d4617a4296858491d71a942c681b1117f0b2c162821090d31a8c35089a713520b2c16285d10baa086c47c48278d961d2c35f47d38d4a1634019856f0d42268c34b85210a1e0b3c15e85410b0a15a43e987dd00921dec09f81d9079a16d439a86ad0d76020c02d81cd076e22fc02f89928fa71a844d486970276133413c86710e9e1ab436881128f531aac398477785960b143adc5d104351cbe23b8f388e5b0b2c162821a8e0f0b3c16281b68dcb042c0cb8573006e016450f46dd8d4a1a8c59f8ab90312159236dc633062e1d042aac7330e110ac60d8858681d31a9435186a10d2e147428b8933125a24c40748917079211d42a186e50e5a0ac443481d30ae616d439786a90e0e1b7418b42b18d421cb4352892d0d4624c407489170a860ac449982cb058a1b6c2ea88eb0aaa24642b88b3b04361a94351814f0ac91b7616e842e8aab1a843ad87a9027a1a9449688270066013c02687d30eee07642aa86b50d4e1b2c36e48278d421a8c49889330db61754475875b0f52090c352892d01d2245c2a1847507920ac42908517059e0b141c781bf05ba05240a78317104e1c340eb817112531abc37046db8d421a8c498875b0f52090c39686a5125a03a448b854308ea0f2415889330d2e148428b8b470c6615c43a089190d561c2418b86db05ba0e3a3adc6a10d4a24b4499872d05623cec5a38571123224a4372875b0a3a145c16882cb085203840498007008e3c72494c72d0d421a9449686a3126203a448b8543056224cc16582c510d215cc59d8b470baa23ac10d891d8312054a396c6a10d4a24b4351893101d2245c2a183c912661d6c34b85d1123a21a40e9857304ee16d439686a70e9219c426684bf0fa624a4492c0eb01de001a48ec91d0d461a94074855d0a5217a42b282b1059e0b1448fc14f036d1b6e01986a10d4a24b4351893101d2245c2a1847507921a5c12186330e7a1aa436d813d0d6e1f4c024877703b2021a36dc0330d421a9449686a3126203a448b854308ea24cc34b8f390db615c43bb804d123124762e886a10d4a24b4351893101d2245c2a18475056224cc2908517167615cc2b88869123224741c78033009a013c3bb87d30db6090411f882711d6053c79b491d8d421a94496893305621a8c49880e9122e150c59d8571123215cc43485d10dca11d416582c5083e24740198373009a013c79387770fa6171436d85e904823a4c413491d8d421a9449686a3126203a448b854312660ac459d857310d20b3c16281ba8dcb1a84074875b05d61a8449986a31262247c2e986a5125a03a448b85430562148428b82cb058a247448c838f006639bc4928b470ae621a4026804f0eee1f4c3728241047e3ccc4134e6f8a2e148415886a112661a9449680e9122e247448c838f00661a8c498854305960b1459d857310d2013402787770fa61b94120823f104e3a4c47549258d4a1a8c2f385290ab924762b882df15e1245604880068db71a844998279099a04fc35189310d2e1b6a372c6a1126609e4266813f0d4624c434b85d308e21b6e3198f470e750d9e2d08b4e81d31a84352892d0d4624c436d8545104e150415889330d2e3cfc7a2801b00321ea43bb813d08ee0f340748919099215c43728033010e1ad435b86b90d761a9c35486ab0d5a1c3c36087250e6a0da41b380db0a0e16c416e839d123a39bc4928611088a2d22372c6a10d4a24b449985710562287c01c8f3481d31a84352892d0d4624c436d8545104e00643bb801b0f523cfc15885210a2e03a41c782e50dca245443480371e6b3c6c3e94eaf8062001a48ac6a10d4a24b435189310a8a209c15882cf058a06fc79a814f0bdd1b9635089330d4624c448f85d305621a9449682cf058a287c51185730bde21a40a781be81d31a84352892d079a04f415889330eb61a5c01980870d6a1a9c36587490dba1f4c027804510d2001c04a80e90ae609dc7578ad3122a098433646dd8d4224cc266827902251b6e15886a10d4a24b449985210a2e1b6c2b9857110d224647a186dd0dca0e3c019804d009e1ddc3e9813f03b2133413c85550d6a3d1e35386cb02253d0e35086a31e8a24c27a0c047000d1b7635086a31262247c23889330ba61a5c31987410d561b7439e86a90d6e1a9449686db0ae224642b988690562148428b82cf058a3cfc2aa838f037e0cc40a48b3f02e217bc0a788268aab00cc0268777027e155236dc2b10d421a8c49886a5125a24cc34b8b3b06520cc479f8f410e5e1aa439e8f450db6247c2e984710c651b6e35086a312620ac47a28b3b06520cc4352892d1e7e3d0439786a90db62bc47a184770f52006c413801302e13d161208243104e006c3d44f4385622cec19483310d421a944968f3f1e821cbc354873d0d4624c434b851d0a2e18cc2e8842e9e830ac435086a5125a1a5c29085170a1e16d41e283bf079a246448e8777071e02241dc4f3f83ae076441380190eed1b9615886a10d4a24b449982e5123215c41988b3a8aab0f3404342b18dca1a8435189310d4a147428b85850aaa0ac42388475123e245c17284269e7b07641e685b49e2709cc33842b18aaa1a9437285850b0e1a8428b82d1058a3abc15887d3009e)) (q (ReplayFast.packedGroup 6 0xb3c2fb80e9017620442728507024e016c04086b1811e1e12336c6a10d461a9435889ee84e71a8435186a513de08fc4f885d50d2e1cec31786330d7e04543dc81f904e619b453646b1817202dc4ec85f701d119b635185ef0a3a17c439087050d421a944f884cd027627bc34b850f040e0b7420f8a630cda0b944c387dd002a1e141e58507062610e4177846113b119b635086a50ec2039c1748039002e1e12139c0cf1415045611f813b08ee026406c40cf8d421a944f886a313de00cc3a287b9027a11dc12180cf121619b408a866d0d421a9441388110e8a1ee409e876100523bfc139800712c21d1c075828b0d62279436984e1025109ce35086a513e21a8c4f780cf1216175413987610d2e00a477f800712c203ac4f284bf0c8e19ba336c6a10d4a1a8c067882710221d143dc876105960af405180a7014a276407482350c1600a400380950bd219b23a6c74d14d9033e35286a31e42033c29c855e819f3c9c790874505960b1400e8eab0112084479086a10d4a1d8416582bd02a601040038f330a7a033c04882349e670b3c15e8f2a9e4f3c8479387450a42147416782bd0666007429f80891e5707340b1493f827a24fa793c74500453c8616582c502ee0842774c6a30d423ba278ec6a3083e1b962e385e6819f1a84352882710221d143dc80e9014a1a8c4f7851d0a1e14a429f853d0bce107c23089d9019e1b92789c0911d75209e01486a50d421d8416582bd104e3c4c11a80c1000d3c4e01486a10d4a1d8400386a10d4a17c435189ef0e8a1ee41218477027a00cc4f8869701c602543f7866d099a09e42e881131e4218ba413c6a10d4a1d143dc86a3104e14f430785c30b9619b635086a513e21a8c4f7851d0a2e0b2c1628215085219b2413c0e900521a8435287611e26001a08ac7ef099a026408a882701b13c4e35086a30d4a27bc28e850f1e2617dc4ec80c3012a1192789c6a10d4a1d143dc851d0a1e024404a8a8908ca02a44ec466d938e19b44854edd8652157276cc13d01ba021c360873f0d6d1d1674b80911db11bb63a282290d5e1bb276cc6a50d421d8475dc029000d3a5e16882cb0a3a0382737cedd022527fe290851700620e1a4d3c7290d89268e0e785b4933b00bc0034997960a2c6c1cc8b3c822b09e408a49938baa3c4a41cc6a50d46179c29685868fbb1a9435087dd0a8620e23eec6a50d421f744c346ab8d561ae24b7c7530da524fe06e8827022924b610e860092331a8c35085c30c1a23e621883e891d72a0456982cb057a08d45a4887d844a03a241dc6a30d4214ec30746f9960e2cac21e8b488dcf1a9435086e70df227c241cc54910a1201657d835d16491f762a288388f5f1ef42fb87b48ebb1a8c35089f30bee277a184c6a10a1e0af41688137102a1a8c4f986970a4214741998a4115de2c1453f898d02420c2428386331dbe1c8a37cc57511311b9e35286a10ae215dc44946e58bee2a22336c5d51d2d039e073866d0d421a944d189a90dca15cc383887c8dcb19b40738aab001e299a371c33105d1178e35286a30a72060c2af425d81ce19b435286a1134626a416282cf037e21f42b98f1e834b1abc35e40e781ce054c49881a504ba07e435186a1134e1a944d180e7107615144d485e315a2179c20086e50dc6149c32988eb096a2ca2372cad10d420b1415e8b4304d2098449f46e381ce3c0c354c1c102c5097675581a48417195412b8192834b0554073c6e500660524350875d0d46269c4d486a513461a5c073896f0792150c0d2887d029e23e417485d51e56081e351851d0a2e17a42f785c7084d06960e9857304ee06942da8ebb0dc5039e372803302921a844d486a5134600643bd813f03b20f3404386b50d4e1b8c07388f9029e21f42b982770349039e350801b0f5e00643bd86a3134e26a42ea86a30d42269c11f89a904e61a944d181d9027e1b940a4875d0d2e0b2c15e8477041602643ee8029125a1a9c3738749040e039c15986f90d521cf431785f11dfe001c49f809103de08d407440e78d4226a434b8919100a0394073893f133a097425f866e92331a843ae828b123124b635186a1134e08fc4d482730d4a268c0ec813f0eba1a5c37b82b31dfe001c49f80e305162012105c6a30d42269c23b823f135209cc35289a3079a076409f86e50066052434b850f05a20af410586e70d4e1ad435f86f701060364159805b0146047c09b88048dcb052435186a1134e26a435289a30a2e0b44162892d0a8615144b7883b00321dec372813f1326053c47c827302361f7411f801b0f5e11dc04c80dd04163b6435f49938d421a8c4d386a5134624b42a1896f0a8a20ec00c877b0cda26a428b82d1058a21f42b98a1f006e264a372c6a10d46269c35289a3125a150c4b78545107600643bd866d1352145c16882c50baa23e40a7887d0dca264e08d87dc925b24b4498c6a50d4614e40bc855e925b28740048a6491d71a840fa83eb04ae191c32a8b428fa711b431945e38b8e2ca4350875d14ca178c1768997081a2bba336c6a30d42269c35289a3058a0af42c6866d0fa6161429385671d9e157c41d82690a8a3cb449f47d38cda1a8435189a7135223e448b85d50fa621a60bb81548fa7288c0058ab88cdb1a942c6856f0d421d7435189a71352268c34b8033036221a43e988eb11f209cc11f8917167e) (ReplayFast.packedGroup 6 0x147407082c50a2e046c35f85d100fe1a8c350850f08ca02d433886a70ae600f43f8866d0fc91a9e35186a1112e2224336c5f70cd900f610e82910a3a143c23285d10d7e0b1428b82d102360b2c07080b50ce204f416b86a50d461a8434b803d0e0a277404d80a913962a04213858d07820b9429383008ce31a843ae866d13bd00f623b823b027a01fc35086970a3a145c38284cd04f21b6404d86710a8a150c3a4874f0d4e1ab439d86d10c5e044c2fb88891382211c4bf8037007a109c00c82e50ef502d603f86a30d421a5c3cf87910f7a1efc3da86cb04ee133411e857308da02d433846bf8102174416b86a30d421a5c28e85170a1e0b4416782cb058a06ec2b7811b000e024404a86bf01c21c543c887bd0f7e133413c86710e921a9c39d874501d20a4411e84650f6a1b2c236862e8e8b0b4416582d701021474003809101c202543a246bf81020b5c003809501221a8c16582bd14fa1afc0748235024e1cba35fc2c5059e06ec28e850f043a0a44232853f02ca3b3c48b86bf040d1c5606982c5059e0b5c04080070122025438a851705a2046c0dd856f0ba201fc35186a10d2e1474287874501d20a44054846513be27743f286d9013215144808ecf108d1d16351851d0a2e0b2c15e82350b8617a42f38ecf0daa109a38ac6a305960af452b8a4d14c614fc38a80e9046a1cbe2e189190802179a38ac21d044a0a445374705899a09e433881110e9e1bde39486d08db3090c39746d5863e008a365c6a30d421eba35fc2d70d4617bc2f482e50a520c02357c07f0d42147428782d105960af423288eb01c208d42b880e90eba277c3df866d81522a2227fc6a10b8a195a08ac6a102290f1e35786d887831a942c3403b8d4a039c2c686e700750a5603f86a30d4225942a2882e8523170c41d42738a7e02f60bb816281031a94290851705a20b3c16282bd024a00b4047811b0102039c01d89170b1a3b3c2c285271e5500ee35082cf058a287c0dd803b0ed200f43b8403b807200ec3e54081858a145c168803102361484167802d011e0b5c35286a30a3a143c15e838b070e3c741398ef50522161c04085e90a5217142e18301097209a42328103017a007a148c2d70a42143c29383b705fd020616782c5010206d2139c5170a420e1c16b80cf863e0baa03fc6a50d42145c16882c5019e01fc08d87ee84bb0c7c00f41158ace196204bc58d0dce287a03fc6a10d4a01fc3dc89f1099a09e435189ef08ee090c04b811483ab06d42c341d1858a0af4134412785960af429e8234822b04ec08886cb0d4e1afc06e407f80fe028c74b40f784f2133433780b59e3218ba03fc6a10d4a27c413c84cd0d4627bc34b82cb058a01fc353874901ee02d42b789930ce21d6c48540b581ee033c35286a1059e0b2c16282bd037e224c08a80b5033a283a05ac1150d421a9406782c5059e03dc0df80b4822b1a8435280f700fe1a9c3a489f104f2133435189ef0d2e264c3388777121503de03f86a70e921a8435289f104f2133435189ef0d2e0b2c16280f70ade264c33888a5121503de07b807f0d4e1c5435086a513e2133406786a313de148428b82cf058a04541c782dd05ca271c2e984710832026c3dc801b0376054a08ac0e7019e0b3c1628115024e287a08ac0cf0d4a1a8416782c5007a0452093c1bb0dcd04962b785210a2e0b3c162803103760e2c37380e681ef05dc07b41158376224a07bc0cf0d4a1a843b086a313de148416882cf0fba159453f8021011e03d60168914816b06844494081829e008203fc6a10d4a04ec35189ef0d7e01fc3dc84770486036a03fc51d05a20b2c070873b019e1a8435186a513de1a5c09289d908da01fc3c28127002a005c428856504822874040863080ff1a8435186a513de04944ec807f048202d4428407f8d421a9403f890b024a276437b813b0d421a944f882790d2e1cec08a82b30e4202d4165807d0d421a8c35289ef08da1d8434b82c5004203d4003866d042a174431740f58d421a8c35289ef08da27c4266813b019e1a5c290850f01ea204427282950a0e238c1e383c104ba26e44ff806f068e0c7c1d940f58d4a1a8405d80e9050e03d44b040b58d421a8c35289ef08da1c844f884cd02761d8434b801b130e0f2c28384db09ca279440880b501ee001a092c6a10d4a1bdc4f8827902761a8c4f78697017a02fc40880e9047a0a4415986a10d4a01fc48586d50276033c29082d1059e04543c2808f00b6049208ac0cf0d4a1a840ea81d110a23b3c449407f8dee1b5435f86a10d4a27c413c813b019e1a8c4f786970a420b44167823f022a1ee403f84ff08da11d44ec89871d2e02f405f881101d20a44159812d00b6023c13987848d63147416882cb01720382139c6a50d42075400d885080ff1a8435286a313de1afc08a87b9047e27c42ea81f90e761ad409d87610d2e147416882cb0c5e18cc139809f01c2271c336800700fe049c3c287050d62021a382c0cf0d4a1a841e383cb04ba261c17289fe8d63033c35286a1059e0b140e8889310d206d2093c015002e1f7203fc2d105961a8435286a313de1afc08a87b90a3a038411f89f10baa1a5c39d862f0dee1b5413c813b019e1484167808113b202f405f881101d20a4409282b300b601fc35840818e421b5435086a513e2133409d80cf0d4627bc34b852105a2))) (q (q (ReplayFast.packedGroup 6 0x11dc13a84e5139a104444c80490fe6026c26380dd04e21b1448687290e5a1b7c0a4817088231a844d4805900fe1a940cb85750b1a2d1c578841114cd139602c851d0a2e10ba13ac6a10d4627cc23b803300b2147428b804d009622643f982750d5e131e04d84c7127d0ece02c86a10d4627cc03f82d10a42147428b82cf0a0a140c1e683c50f1226a40478019002e0134025803310a61efc44c87f3048209d449f809b0d5d075e04b80c300fe1a8434b82d10a42147428782cf14820ccc582844303ae16cc1e683bf078a1e244de89a9011e0dcc1d941d7812e016459f80c30d421a8c4f982cb058a1cc439b87330e021b840eb87bf0036214c120817102920c26532821b040a24320ebc6c30e8227e458286a10d4627cc34b851d0a1e090c23b863101b617c422380a30611030e03f86a103ae076442980190f11025e02c86a10d4627cc03f8697131a0f2423a80970f7e030c59f8a41160a299420883170e161ca439a84430b6639c40ec8853002a1e22221c6a10a42143c1d186c088230164350851d0a2e0b7420b86ae81871a8c3528f24812f025c05186a10d4627cc4c6847500fe0f243528697027a090c06d86c50d8e1ca438087430e1a18cc18b82dd018615940c483a180b21a8435189f30a3a145c16582c5043610bc48685d71399030e35086a313e61a5c121898d08ea025c051813d01b61b1439487430c6217c403f83c90d8e1c0438683150e561d94290850f1482104428384e50742110c40a89bd13be030c75783b289cb1a84290851d0a1e13a427284e1137a277c4f583b3082b12cc230441180fe1a844c683c90d4627cc23a80a3027a090c06d86c70e021c3418b82dd0d2e1b1439487430c66016428e851708221aba04bc6a1131a0164168850f057a04dc40a8e970f7e025c59f8a41082a29fa04bc6a11d2e1efc4c686a50d4615940c486d10d421a8c4f9824300b201fc34b851d0a2e0b2c162821b121a1b2c04b8a6d05ba027435746d18d423a5c3df850f057a0b4409b8815131a016436e8a73082a28c2365c6a10a1e0af41688137102a08145268a2b082b048420a46c1877226f220ac1390d421a8c4f9847500fe150c1e480590d2e147428b850f0486029c4ef84690be218c439e87410e861cfc39987290e461c243628507062e037420a82dd0d5f10bc4e646718e521aea316c1d9079a020a265c1370242205202cc5e300b10c2623489de855b1a843b28f12821b170c30640818d420b2c15e867080b30b1428b82d100b2046c01485d10d421a8c4f9876500fe1a5c28e850f0596001c77f809501c603ac0488967102a27ac0708081051604e427087bf0be2170c12184770c5e179c39c84270ea60b74369809702522634053831f0d5d03665828a7f087e2ca202cc0d90d42016448686a313e61d9403f85210a3a04342a18545131a214c1998019007a3aec16582c500023a4c028410d8d4203643b282ad021a0c1e0148f14821b1a8435189f3099611dc12187f30276174434b86330e861ca436280db014603641568aef14ca1d94290851d007a28741998b05012a04344c683071e0a0c22315c365071e26a2265c0d90d421fcc09d85d10d4627cc03f869705a2148428e82cb0f7e03842658333002e006c01e878910a600cc0ec83cd0a8a090404382ad0d76116439489df0e861f4a265c6a101b21a8c4f9807f131a150c222ca6500222bba156c6a10a3a145c21386cb1399036635087f30276174435189f300fe1a5c168851d05960b7478e80d9131a0f242a184751652025c18b82ad047a090c381870b12661efc3a9872901c21b4c3a180a3017e02ec31589df102a10e409440d98d421fcc35086a313e6036421dc2410486214c00d87be81b30c7c78e85d10d421a8c4f9807f0d2e1474287862d0f7e11dc21d854510a600643c481d9079a1b0431785f108c2277c22289a905ca273404d8a6301b22972222c13b099600e404386bd0d721c04399872b0d86141c22280da8d8301fc1e681d90d421a8c4f9847702761cf43a1873f0e521adc362808701ba00e404d89a905ca273221dc6a10d4627cc31687bf08ee0c7c78e813b0ba201fc34b851d0a1e2994594863301361cf43a189cd0e7e1ca417287230d8a26a406d83c50996028c21d86af88c6277a316c31f1e3a04ec2e886a10d4627cc03f8697002e006c3c4885303b20f342a28b29160a03645a0862d0b861cf42f3873f05ca1adc4d48039010d0366350851d0a1e17c421e846113bd016635087f30ba21a8c4f9807f0d2e07e411f82070bde0b7406c87bf012e2634172891700b1025e1e4854308ea1b6a02cc2070d4617bc35087f305ca005c00d89a90f12055401c870700b2025a06cc6a303f217a42e182071e3a17bc13886a113e608fc09d807f08ee02645328543131a0b944d4891709961abc05180d90d821cfc36681108ce308d433846cb94ca2bbc2068b288d7f171c74a46718ce224ca356c5c30a6a14ca353c5210a1e0eda336c19d1551020635086a313e6147428782cb057a119411a89df01d217dc0558a88807b020416b89150079025e352809701cd00f635f803d01d20b2c15e82350b861a8c2f488bf052305dc0a940b585ae0c7c174403d8d7e0874148803d1e3a19b407386e7016a19b62908517070e0e3c2b483c0816b1a942c688ea807b087414882d10596) (ReplayFast.packedGroup 6 0x244a324c43d159d191e3248647002d1ace28289b30c8a26c2357cb4507322c1a319cf030b0d18ae29582e88a0b1a844a089470c862512281c0e7127a190c49c443b838e065201dc2cf0876016c15e81cd0076149c35285210a2e00a40188a190d4e2c840e385030b0e0e2c58e88e903421042281c03b00622c8421d84e9838e3c0a209c6a1002e237432388b0882321642c78856807710ec02d85270d4a1a8416782bd066a13a40e68029082200ec28285870a0616cc26d81c70826232c4648643118516ce35085b31105141601485270d4a0b3c16281bb0b0a0d5c281833c807710ec02d82cf05a21484014808f08220af419a81cd09d2149c35280ef01fa14142c3803b0a0616cc26d84130b6a071c45345b58316191446445b38a420cd428b838b0d4a21cc43f88570b22110a281c5030875141624680290a4e1a9416782c51d3206ea281c39f073614fc58744e58a42143c27244e98a42143c19a84e58a7e0ec2270c357067910ee016843b006228f221dc02d0875136e51081a11689110e5108363168910ee21d8029066a110a21dc0290a4e1a9416782c5037616141ab802d0875132e2ca859300fd10ee522843b0679131e0e081908887148428b85270d4a161c1c5850f140e28f4521853f06c60edc5228a3b07320eca21dc3990a7e28ea209ca270a4e1a9429085170b0e0e2c5a583630765104629485270d42195407e86528767039c352898f0b1e21cc2b989908743149c35283810b090c2645989750b2225c2156c1e5011d0a2e278869484eb13d4230427191463a2c469426d8b3215142fe424187ae134429242058d3e16ca0ebc3df011d046e0a1811a83ab07940dd4171817e0924040416f88f613cc1e8852481870b7c1e18368813b04ec1368110811708041028ca6810311fc07040598116061401040178102005c013805b0d421d9403f8089000e1e2402c813f03b20f3404287f30d663bfc07180eb0ea6259c40a89eb0da60a2c270812a81031a8478d87f300b3020402c86a10a3a145c16582c5085e273404e809f02e1027635080590a3a020428b842f139a1a8c4f982cb058a075c5364081802e1a843b286a50d46148428b82cf058a02740408027005e030a01dc5210a2e0b3c16281bb071600ea061c3310aca0ba42ae81890716149c0ea40818d421d94003809d0662027402c86a10eca1a9435182d10a3a145c16582eb0aba10a429a83f30126020407087be813b005c02d80590d421a8c4f9807f05960b140b789cd08e209042a18545131a214c00c801b01861e243df813f079a021412186b90e661b0c06e809d02e10906350816f139a1a8c4f9805904822cfa0b7c27114ca016459f86a105960b140b7427184e2005c02d80590d421a8c4f9876500fe147428b85430a8a263442982e50032030c4d480070f120f1409f80850d7a1c04395842907e60fdc4ef89eb097a136a138c02d002d05be10a8ad104062432087c6a50d4614dc74f40978a76043a01bc1b5070e163200bc01702de0ca40b78037002e016435086a313e601fc28e851705960b1410d8271121a1514429831f0036025c21787bf013a27320b7c0370d421a8c4f9807f131a150c0b7827180b22cfc55486a105960b14184416f8d46005c352827481b7291c520861b149100de0a4801700b21a8435189f30eca01fc1688521059e0b2c16280370f12023c06d898d0a861b740b7827084eb14dc2ae416f85d20134092c21502ad036e02c86a10d4627cc03f831f0652006413888530a8a2cfa01bc01700b21a8435189f300fe0b4428e8517058a036c08d87f3024a0c7c194842f04e2273459f8a6d1446027c2a28037121a214c0a78898824b1a8416880db00fe0f3403e801705de1a8c4f987650d2e1474165898d003e150c23a80e1062a024438580070e52049439a8f3c81b701fc1e681d9027e005c17786a10d4627cc01980870d7a1ae438087330e561c3436180db131a150c23a831481b7005c02c86a10d4627cc03f869705a2147428b850f057a0c7c194842f139a11c40b78271148e2cfc57c85450826214c283801b0f7e0ab412184cb01b509c635086a313e6016428e8517085e2734120c2cb058a075e2eb8171842a24320b7ca6d14b61d34205853b14c6043e2e58e8681330dcc0158052809311dc1e681d9027e150c04383170d7a1c0438640178d421a8c4f9876500fe0b4428e850f057a005c2a18545131a214c061801b00321efc3c4813d048611dc1e68049010e3b6435d86bd0d721ca438087330dfa1cac36180db014604dc40a80a713be118c18386a10a1e0af416880a3026e205434b8517058a281c08d811f02421fcc159810f0a0d0126350807f0d4627cc00b854510a605dc019807f0d421a8c4f980170a8626342a2885300361efc024809780b21a8416582c514da086c52a890d0402295a024c0590d420b4428b82cb058a046c10d87f30132243200bc6a10d4627cc04b843b012e030c0eb833107661a8400b8789027e012439486bb010a021c0b887370e021b8439887330e821a8c4f9869702de214c00d81890f7e11dc1d0863282e300cc03f86a10d2e148428b85b30b6a110c2b7862b15c10126350809703ae030c35189f30dbe060c429824102dd005e04b81d70662030c02c86a10d4627cc1688521059e023c00c80170066214c3df8241027a)) (q (ReplayFast.packedGroup 6 0x1e164a18645136d1dee5878b15160a2c5c32487778cea01fa384c6a1096e172432946df840629c236cc5d913b51b06100814c81b7111c17c403b81b600ec2958f148c932c3c2d08b068743186c2ff41278d4a049c1d085490a8a25c21d0c6a50d4626d42a3897285a312cc1aa42718d4212c432940db8a7e036a0aec6a50d46206446385451189036e06d805b007614ac29382d10a42147428782cf057a14e429e83b908c20734324875d0dbe1d940e383a10e9a0e8c1a88b1504e205740ad83330d820dcc04743a181b614f43248765038e14e43ae82cf057a016c0e6850f0a420ee429386a50d46147416288c5118e1af42d0854506661be440c81770b0e0e840da4649859e0af406d805b039a1474287853d08c214841dc803b0a56149c36c874d06aa1234324815d0e12132c1d1827116291c261f68b328c93143c293852b0a42036c02d83b90076147429e8461059e0af40e686d90e9a14a41a885390eee1a8c32486d109960ccc1728b51000e179c04887088db314f429c86a50d461a844d589af135a1b645a88b3d0bea151448d815d10791b0636080b700391dde58283a316791d9636e8b5082b71a8c0ad41278d4a1a8c0934761896e194a3adcb170eb62d623aecb05168210f459446e78d461b9a3a6c75d0e9a2c3a20ac5451685056e0ad84151042150c40b46e78dce212c2a188368e931a94462857311911b4635186d10e911d761cf83a316011d6e21e8b388dbb2c3c21e8b328da31a8c36e8eb10da11d361cd8b208e931b744bd854510691d1635186a100fe27a42a2884e8e83145c287809509711ae635c864701d21ae432289268e7f1a9403f89e30c8a255a39ec48d07d91cee32f864c8e732acc0058a2086131a9435083088e6f1a844bf89770c8625f2362c6a10d8a191c4aa864312a51c1e33a864e8d8b1a84362894c8dcf1a94351898113c21524424415b8d4a1a8c0ad46df8dbe1c1c58a46df8dce1b7a399c4310da61842391c9bb118e16444da46d98d4a1a8436c88c08e2b1a9435189d50bea2482384c51d0a2e10a43518b3d161e2ccc5358b4f0dce103c30d89be8e0f2c0c2208a788dcf10f42238a7c8dbb1a9436e40fb884e179a06dc6a10a52149c06d86530caa00ec29580fb000d1b7e59b843f15111b764218eb112f11b2e2a188b88c931a943518708882b15142a388b688271a8441288230c8620720adc8df103e152445a40db8a7e0af4165853d0dce036c16282bd04d21c1c29e85390a3a143c36f871508261b2c230872d0dba10540ad87330cea0a5439182610c922b1a399c51d0a1e118435286a3162a2b6c59b8a8904c210fc4a888290a8a253a20ac51d0a1e11841388415162a2cdc544843f1151104e16782bd039a104c524471581b60b1415e82690e0e1b7c29e85390d4a147428781c10e2a1b2c0b084610e5a1b7439986750b222c5456d8b371512098421f894e8e6714f429386a5059e0b1403f85a111d616142c383790e6305dc0da46dd8dba2d0238ac5210a1e0ee451982610e091b7e29e851d0a1e291436f86cb08c21cb2383c53d05960af45258b5315ba1c1c373c6e704691c1e29e86cb0a3a143c230853916861cb438a87068e5b024409780d08e471a8c350807f13ba1514423470796b22c5c352851d0a1e11a45458447044a248220ac5270d4a191c13084150c8a238446d858f0b42232456983430b09105629386a50d461a84290851d00fe239c2d085430e0e2b4a209c51d0a1e19d4138841508251c5629386a50e291c1e38388b88d9712cc36546df96a2147428784690dbd1c562d08b4b0b0a0dc41bc8afd001a289a384c8d31036151446847078b0a0dc4199470589961a9435089430b22251a369c21d03ed139621e83ec81b700ec29386a501b628f45938b210a7214fc29e84e516362c9433a807f0b422c742c381970da6063c1308ac88da72c9458086a10a3a143c0e084cb0d4e29ec23486d281b714f406d46e1915a191447046db8d42232c46486bb8c860d02093c83f1082150c41940db81b614e429f84e5024e1aec36d815f02b61b82381c6750b391b86350851d0a1e0b1415e82690dce11a437086dd0dbe19d414a8261158e29d41cc86d28dc33c443708adc8dcf024436046e1962e147428784691516111c112891a8db7139429f803b0a3a143c16582bd0d4e11a411a82718d461a8413846bb8a7e1aec5ac46bd8d4a1a8c46388c50a8622ca093c53f0076147428781c10d4e11a436d86bd0d461a8416282bd04d2049c36f84cb0cea03a44dd85f7135d1b7e5878a8515ae111c1308225121d1b7659e8a7f15a219d443e46bd8a7e00ec0e086a70db61aee74d82c5057a09a456d82610d7a1aec5a446db8a1e147423486a50d422d4c5ac8b171e222a2c22386d9935e16444d5427184e21b642fa85f311411b6635086a304e203a42fb88d68da7111c4d746a7825e01ea06dc5290a4e1a9435186a10a42147416782bd14961a9c5228a49039a19d403f86d3099626ec29c853f1482036c2d085430bce290c4ba8f2f0b091b4e29585290a4e1a8446583991d8628ea368c54310891b2e01d852b0a521474287809507fe042409784688d8f2d5459b8f1d15f51b164e8864513a51b0e2fc864e8d8300ec29580068d7b149c35284e189c2161235dc6a5067a064c2bb857512bd1ae607489110c86) (ReplayFast.packedGroup 6 0x96c0fa497b8bf619cc3294547926615f44bc85430a8e25ea20cc6410b8a1064293893312fb064c12b865a92f70b542a88305125a0baa01fc43d086a110421c803f1a65245e1ab809d88020bb201fcb09161a3c4c07a8bd5189606841b18191032615f419f833d00be16ac2478009007e1c7c75f809c89ff14fc27f897b0c8225f419f833d0922123c1c882ff060a25fc4bc89170c3638cc0088cec92ff14fc32084ff12f625f42e28419926610624bec36306c20d741ac8bc715e62bd411b8d23197a0fa41f68ddb080e124411286fd0c0207dc3a8828d0d1125ee218844106060e4419e836306ba2f1c11b8d2292f3214475e8191032615f42bf81c1051216ac137816302d2154430d86210c462d3437f44ff89fe259c4bbc53f12eb0cf44b9c3910a030c7c17f441990a206440c981c102ce08742ff8619083215fc137850092cf0d5c4b0c92d05d913fe29f843108820c0c1c8833d06c6253427f8be7046e356a27fc4410a7e10c41818391067a2544180835705da0c6c18c842309fd25460cb895112af05a40a944ff87220d0424682d7066a064c12b84ff12ae0edc29280f51505255e1c88341091a095c2e284f90cad255610e816902c925461ab857505d20c142a7494d86ae0bb41748401060a21024a3c61b0bbd1ca649c8e47087a1ca24a1c39b067925064348177041e058c0b282a105a524fe2f582e88e530fa420087291c4e10346754939829a09ce1398933832e0a42139c4c704e524b620083e891a709944694927841a05d40aa4921840607ca469c26705a5224e246810282d70dfc176414d91a605340b58d93087a0fa464e8401081a360c394ceed0bd70c1417b416b829a0b5c29f816b03422ea42f589170c32186c6e385c51d7602446b88cff044a10622f5c2d708823c4c67f416b8a7e05340c9819103820a240b38163043a05a40b585ff0c32186c6e385c51ae210661f481f3080209ae0fc85ea82d714fc5568ab1086210d421c830106060c141c885510a9e0d046b886230b5a16ac24782590dfd0536320819d1d7a064c0c8825703820a2413588930832149c2948729043a05840b4814d03de2b540b5441982ce087430085ff0c361884009800f07d210641f64893887a110469987138016004c5ea88931c1109ae29f816702c608740b4814d0026003c13589210c0217fc1f483ed0c36188420cc491091e106434487510e252486218843508720c041818305072215442a783410c4616b42d5848f14d21bfa469c8d31b6d246e21e844119e9245e2ff821d02ca05a42a8854d060a15d43a982fe8deb3594377c011191d140630085ff0d320a3431182630dde1bc437a87550a021a22488c40b081e3242487cd85081a327a486cd790022324a485c6731259240610e816691d710f42208d2e91d30d0421888e387220c0a46bceb705fd234e0078cea91a30d7465c48c1881e0fa245bc00b1e262f42459c30511530e4417f48a38b8a196a450c0f51a3d22660088c98912f05a43544893812221f6014887385aa001a42bc2d51df1214e13e81ba90a316b40cc857c909f1c9c3ab484b84ae1ca2424c21d0bfd211e35388150382095c0ca484583ea064c0fc8843832e055a420c61b0bb615c42a5475387220cf2379c33d0dd30c14147c35705d1028605081f2846f0b5c78942098b8a17aa0b5c28f046e09ac10482630c361bbc37a816b039e1532104c26b04c61bcc374800f04111d2e2468eb68e570e6c17c47298c020fb4339848d0cb91c56246865a8d370a3477540f78d3603da168c03105a1130e38a807e8187130c06147258d3e268a318c24d1d8d04ee34e8630822704ec089411182760442343c6990d0d1a2634c86888d071a6434146858d321a12317c69d0c5d021e09f8086810704fc04140dd827a0372337c69b0cdd16c634f85b08e171ca438546d78e521b5a38cc74b0e311c3e3a5870e8de31d2c37847178ea61c5a283c72b0a0d1c8639285068e3f1c8428346fd8e3e141a159c6fd05651bee37d82b2907b0b5473d4129827204a2095c1390255021609f8084825b04e409647098ad61c22145c6a1051518b63518ed6855b051c15641d7828e075a040c1450101130609f862c813b130404e483785aa3bca41ac3d71de920ce1268eca905f132c75c42e985aa0ba2047c147011d0d4616c8350826f050409b45c18d4a17022dfc6a50b7d16f635285bc8b771a942dd42ed85aa0bb21fdc2db07f50b9e16a82e686030b5c18042fd85ae0bf217fc2d705fd0ff616d83fc87ff0b6c1ff434d85b20d321aac2d906a903860a280e0869f0b641a7435385b20d4a34ac6a10d2918fe351863e8c7b1a8c31e4829812639da349c6a10d251a4635086908dc70b543714171828a05c2413c03b1dd11bfe15985071dc21bfa412c00f1951208e6b58821801e32aa40fc19d0321207618282f48deb1bd4159470185661c0437f481b825e01d240cc0270112015240bccf5102b02440978f0e9023022403a46c383ee1b0c1f647f3811201ca353c02d0d4d0eee21e82f8876b0eec28683b48fe3171c29947ef86ba2b823f2cb25087a2c623eec3a305f11f4e21f82f88f7f002c55947bd812608d23dcc5cd0a651ed635186a100fe26ec2a189748f5f1d341cc8a3c8d67004c57b45058a0a191c359478580fe1a943c247898cbe2cfa359c6a10d65)))) (q (q (q (ReplayFast.packedGroup 6 0x2ade0ce8a7f0a7e004c00781910382058c0b48cbd14da2ad620f8cad0d8233b2558c65b0caa0a941454aad8306008a542c24b0c79297652e8052902f17341fe83fb05ce12a440b4a7f815e29fc6d64a839afa004464b4a7f801e338a53dc39b0de50a3e29f828e94f3004c53ac00f196d29ce10e85fc94db0c7c17f8391067a0d5c17346f38de60bd2534c3fd05ce12347464a5d850a06da52dc22503ed295e21882f68e971d2c06a416b883a05aa4d4c39b1d6a0be445bc48d08620352423c35705d9210618282e8902f11ec234469d893e12a42924439863a0ba2147c31f051d101e20f82ec829b10044208cea81ab17341ff40af81aa101c0a680af067e0fa42058403091e21241cc8391002222dc21c85391926151e19482fe887321241ca839d0732190421c8a95152e363c38f85a11e2e272a21cc849072214fc17f830514aa2262203c0d5002222dc64e4221860a0bfa06ac547116e02bc06a833d07220e646bc853f05fe0c1452a884681ab151c45b8d82815f22dc2a3835d015e35e40a6869c815f151c1ae88b7029a2a4c54784390a7e324440b8cf306b20d845198199033e15d44d689a907d20fb420383370dfa1bfc2cd896f044203540e3812b015d246e08b80fe902f22dc2a3835d06c608dc5ce46a78c420c4a21cc8b70a8e0d746c1414d8a8e22dc218843d088210e40a68a571af2246c424881707220e7c0e086a7181d295e29f863a92c307e40f9414d887a22dc0a68d928c771d4c1814439887210d421e84310a8e22dc1ae8a93151e35e429f83010c760c4c423c3291afd18ee45b8547087a0d746bc814d8a7e10c418083290299151e52b85470c761bc61cc833c8c77295c52e88b7108e1bc429c863b0342242a31dc53914b602444b08d9503060cc42b180230c7618e40704a5d94ae22dc2a388470de210f4220891b0122296c0d08993102d295e52b896694b70b5475d8b9e94af0d8c45b88470de20b5421e891b1e262e7a4dcc55d12ef0f4c2df4847908e14a429388b70a8e25dc52b82d5067a0cfc2ee839107320e7c24689b9173e303c4e38ebb0052070403d80f10cb5211e45b82dd0a8e25dc4238a57121606844dc833d138e16540e089010c01295e45b82dd0a8e25dc423896693730b546c78ba50732036c7898cfa908f10f421a84410872246c6c78a95152e0c4c40b81c7067a0cfc6078391091a211a4bbc9b912ed29562d089c7112e153a4dcc9b912cd28ce0c881930382095c0b3821d0c0219cc2ca8a31068126e629f843106060e444dc833c944707e42f749b98a7e10c4180830506060e442a388b7137215d42cd8597031617e42f981f70a9635b24dcc53f08620c0418283030722110429f819103260d040e081c704ae12340b189b913bb05a451548d19b722ad455b83128a8f22dc0a688d103421bc44ee8d931752250c60c81830662151a378c539063a260417f84310de12346468814d0a722774485c33f0322064c24681c104ae059c485865692c3230464948eb8e7a195a468c14d116e10c421e89811b2522de0ce8a230322064c0e081c704ae264c45b835d11a223ac12b8431087a11044f5898691a306740c8899306ba22dc0c9825711a223ae475800f1ce632ca475c1c10a7e059c10e8a3291a306740c8899306ba070475e89ad086210f421a88d115be155470248d18a7e0c040b1830502d228ac00788d0916f06740c8899306ae1b8c0ce819113260d5c4b0819d0322064c12b899306ae22dc293852905da100438a83ea916f06740c981910382095c52a835702c605a421e82d505d20c1451588b711d529560e0853f02ce08744c68431146718041f686731463123432b4a2b8b42153a511c19d029a282e0c881c113ff14e40c1816293e305f40b149ef8026279208cc1010286046429249eb8a7227624f2c00f19651a66112869893bf0cc477649dd829a0d5c1b1896105aa10c421e844113022f547898d3293b30ca418049d39b0627460088c9c939b0c1417149cb8afa15e40cf866e902f0cf419f8195073e123412b8817181d271e2d08599067e065433989c1891a095c32b49bf86320bfa4dec537063a0bfa32cc5990ce6195e32c852d0cad26e667d8815182926ce18e828f85fe0e44147833c9363071c0c849af887a0e6437989a2935b12441ce8340930314dc4c043138b4215544d48199033e0d8418949a9838a1a042cc45558b42064c0c8857b0afa0a240e184c904de0c4e1ac86ff0e42188c2aa83130a95268e1cc82f293270cf42c9857c93230d5c05a4419833a10624c6c31f0601261e6188d19102a1d2c3534981863a0c024bec5eb12f324b4776484986ba0cf2378c3910de11d6677682e908f2134c29246f1867a0d5c49682e68d3308040f945dd83420d8c20cc97d091a0cfa131c6410832098c30d85fb0ce6177429385290ca5177642881ef1091098e72b8e33043f0c2c17b41ef833e17fc2fd821d0d320a4c344816702ca1d543ac81c102d21bc40ca854d04c615cc10f81ef0e0217745a64849832215f44bc81c10a8621240b3497f8bfe17ec34c8293109e1a224bdc35d1c121a761f6833705f1151e044802089ff10f47048011199900fe0a6872905aa13fc01f8967067e0cf4428848d0922123c20c85470a4e14a44be8197033e055c0fc897b0d3a186c31086231cae2d346ff83930dfe) (ReplayFast.packedGroup 6 0x95c05785f10382062c0b18167121605d4218865701aa0a943de49b986ae0d8c4a682ed083e0c1c5f349a9935200fc4dc8190935300fc4d48193137306844d9c30717c526a60c5803f096a025418380d517c610c44c0c363121517860cb815703f20d5c2bb82ed080217824bec01117f125ee25a809501a9255e0cb895692eb05444b9c2c1058e085249cc8d116d20c1e16d830691a30b6c783470d8502076c169403f807e1c322dfc5bf0abd1ca60cb891c8e1b0644380c197015e054c0bb80ae8d4f329c0088dd0807f02bc0e0819f007d13fe24280e0851306240aa4259887a25f20cfc539051100fe0cf81c1007e13fc7208e2110920e441cd825918bd1a7e0cb819289ff0b540cf803f038215bc19a8e4109fe352422380db05ee0e441cd830518be0bac174802d00ee134c1ed8e85071513fe78980f517be317c131c363128500fe01f84ff015e1ca44bd833f091a124424782628d1330ec0088bf689ff00fc27f4659986200445f844d9887a0bda238c35705da100416a83e9087a11045b18f1317fd067e0e080af033e14dc144444987a60bfa144c17902c509660068e8517bd067e49c8b311cc62cb40e080af0a7e058c0b4819f06ba0964710419f8a7e07040b3821d02c605a4320833f067a214426e839105fe0c0c18284310aa2242c3008623033e0a5c76d868884b32ccc5988b2d165e0d5c1b08359129a254417682e91cd2064c2408423060a0c6414485250aa2153c26c86230c42073c37f82591bed0bf619e83e9072210c417e431588620c0a106c20d02a90a1e1ed82ac829b06241948560815f11c40578449029a1a7c3538191032a06640cf825711a2271c19e833f07320e542468a95152e35e432c858f012a173406a83fd0862100430085fb05c60a1c11e84750e021c3418a48d186ba15d473f8d788d4f053423884490382071c353833d13260e441cc81a1181e3a145cf46a7829a1a7c23880af08920d7404a8a6d1af11a7e0a68471015e112434f819103421a9c3f9c33d0aea166a353c399073e1a9a34fc14d08e202bc22481c70d3e0cf44c9839903421a9e6078b9f012a20f234fc0af012a0d8c0a681c708e202bc224869f107a29b45cf469f94da303a238c7f30d4e14fc0578449029a06440ca8199033e095c46889c7067a0cfc1c8839d072a123417f83030cb20c14218869f0b1e18042fd821d050e08f40b281831afe2a9c1718701097611c428348d18322068416d835d0aea02542cd839f14151fce29f81c102ce08740a687f3029a14fc0e0816302d21a9c224835d15262a3c33f81831afd19fe1ae82ef0b4228ac2a6830508ea0bfc18983910cfe165a353c53f12ea053435381910a7e15d44b9859a8d4f053429f81c102ce087435387f3867a1bce1c88595060610c430046a78be202bc29f814d0382058c0b389a902d2071c16e82ef0b9a11242b783630d4e15042d08a2b0a9a0c1423a861b05fe0e441a08597091a19fc1fe841f11a11a9e2e686a7063a26044de8a6907de14fc2e683fd01aa106c20f82fb150a1a9c0be89b88d4f305441e8ba4815f11240a680af0d4e36341cc88490de635f2353c449015e14fc0a686a71afa0d74424839105fe151c1828a551b511a9e0a68449015e14fc1778a9f15460b7435389b31b5216844e3859b07220e7417f8313060a18842a546a785ba053422480af0a7e0bbc54f8aa30382058c0b38169043a1fcc21885ff0c02165433f833d13661a9c6d447f393020c046d4874b860a28aa228c53705fd11262288095029a1144224874b0b9a0b6c0ce819113260d741b181c70326095c3f98527156a0e6438a8340956b30c473d8bbc8fe706745198431096a03523a5c095033a1d2a224c4510b9a05340ce819113260d5c0c9825708922ad400080930fe6149c17683f70cb51fce0ce819113260d8c0e381c10be2058c0b38713048e08d400782a317e21fcc5bd4ab78732036a55ac19d0322264c1b181c70e26003c5f8883d16f529b61cc8341091a03544e8c4311ce526a618f8a6d07e60c023a5c53f146610c43a5830288a305340ce819113260d74057845113522744701839901b629fe0488d1c93a305340ce819113260d7405789a9038214fc5198163086205a41808305065228ac70e49a9829a02bc224871311af003c6634451829a06740c8899306ba0d8c0e3819304ae02bc2288c351782009c45b8e030732036c1a08d1d091a205245bc2d7000d11460a6819d0322264c1b181c7015e1124228871387321bca228cc45107a2f3a224c14d033a06444c88992829b29fc04a814d0892364c53f85cd0e26360c22885270bba26a45d4883d18311c4e16d8849073630640068007004e2ea2228c14d0892364c53f89a9183220f45d481a106c6242c45b833e8893053453f89d11b06025429f8ab3155e17c42248db708a2100420f8c9d1b8e186c2ef82031ae111462e683fd0e26123418c88d68893260418e844905fe2ad420e841f08a20f4c2b0855d030218f255ac713079e0b9a505cb9d1cf6303240bc1c103291c4e2e683fd07f6112434e414d829a067450544518d3a149422880d4829b29fc55b8013029a10660078cbc829b1734389852708320d5c17682e9060a003c20f814d19d91c4e0ce81910382058c0078169012a2ad40ce85cd0be20fec218890b06ae205c17385eb0e25)) (q (ReplayFast.packedGroup 6 0x132c1cc88df147600b403b80190c66001c78886a5058a0af43a0841304d22b1c2a282611159021645a803b0d4a0b3c16280850ace16142c3838102bb02f40da408582ba148428787170762056c18488b50076058c0e381c3038a14842878717076220bc16e856f0d42006400d826f0d7601fc3be828d079a00cc1c0808501ce1ad4264870f06d10a3635186a10d2e145c162807f13761df43d8813f079a02141218671056609e408d87de84df071c35082cf058a26ac52585911d0a05dc51381b5157e066c441415d8a42143c38b83b102b60c2435286a30d421a5c46588c51192231c18b815d0b4e16a400c801b0ee61e8409f824308ee18cc0e888a704de0a341598671134e021c00480dc81fb232435088cb0c8a190c45388c30e8203f400343178a42143c38b83b1062d056e38b85210a1e0ec418289810732056c35e83178db618cc5a1415b93020e6445a82dd0a42143c38b83b1007620bc0ad8163062e01fc4d48986862f15bc35186a10792164439289bb0e6a11d43858316930f2d0c16282bd130d056e290850f0e2e0ec4417898107320c1445a815b0f6a16444d486bb13571a9416782c5038e292c7428177144e06d455f819b10fd26a635186a5136a0b5401d851d0a1e159c2c2858710ae14cc1c085cd0b923b3c23088fb135617542f98b5493030c1445a82d50a42143c38b83b100761a943518b0513021af43da8591136a26a42b388570a662c442e4861b162926a616282bd162e261e134878493031a9426588df0a8601fc4708633162e253632281948c671a942b3863291bf132c35286a30d42237c2c788e6916b148428787170762147419988a1061222d445c49298ace3be245ccb1b16020c2c57348b59142147429083330a1e1c5c1d883090d4a22d41ab858d032e24a41cc88b915de0d7c3a38e851302064245cc51d0a420ccc2878717076222840ad86bd11722602494c51d0a420ccc2878717076222841848b0515c224a435e835f073e1d1c7428a3a916b147429083330a1e1c5c1d888a106121a9445a890b0ace253474286331303147429083330a1e1c5c1d888a10612145c0e3892906260c2c520494d8a421c5c35289338a2e0e1c2c2490b962e2bf41858b42916b14842878717076222843528517116a242c49486db073e28ec742838701ce22ee2c788ba9253147429083330a1e1c5c1d888a1160a056c0e38a3b117305dc45c490b8a3a1484199850f0e2e0ec4450830907320c2c36d867f038e05dc52088b99d0a00da45ac6f115c1228657b885d802229aa3f9c6a506ae0d7c2c681b1144100de35285210a2e0b3c162803688231c74208885c8e8f0b3c16582c5057a287450b830b14291c7626586a50d4221fc2c8888282b7056c26581268e370b14167873086131a943508309099622d42c788b88e2f0b1435285690b0e0b3c2c28379036a1bce0bb867f8076058a2cac56906a1164e125863e89330a140dd44358b4215f2189ca35146e149211cc5cd096a02541fe42218c3615320b6c0af039e00fc38d80af02921904110835d0fe621241ce839106ba0cfc1df81c10386164c4c985950af2068425f84990e3a1c5c494874713960c4c30d85fd0a9a08e40b6431398ba3a145ee4221807e10d438d80af1c3a2bac57485a10cfe166c4e3839107320e741898e030c4214fc110854a8cff0efc61a8ae915d6070433f8e030732036c0bb8d1d02c614ac07a467f838214fc0b38163043a05a4379867f06791fce4e3801119bd1ea60e089008e5300445bb471b886a02bc38d8933007e0efc0c881930e5207044c982570a4e14a4295835d0f520e6419b89870f7b11041f647a98682123432e86730b2e16847028c3701b62282394c03f077e06440c98a330382264c12b843d08820d744c3471b886a02bc499853f05ae00fc1df8191146607044c984310882058c1ae830102d20c1451588a1186d1c5634f81528e0304c40e5807a88e310f47394435886a02bc0e7c729039e064221ac0af126610d4380803f0c82064c0c881c50386264c1ab82e9060a0bb420083611d7a02442388df5159616844a6854b0af6188c137871488e30fa41f58441066e11c468744358e0200fc1df82d5000e10d40d08029005a2d7a21ac2d5000e00a421a4701815e24cc38080ae8e2b19bc78b8ef08e0306440e0817702c205542dfc21d12c111c62d0854b0be6165a21ac03f0322264c1b18ebd077e0b74016847116ce2da450282ef0a7e10d2238c363005a11c45b34555832e25440ab89c703f2062c0fa4435807e26b42aa843514650efe1cf8205838e07be3f98190807f07bc29c803e839f07040cf41798342064a01fc0af03de150401f83e30c8205e419e833f0e5213740c8857f0afa12fc0e783bf093208143d4871a82f315bc1ab836306ba1ef417682e9083e0cac0bc815302aa0a0410a82c704a216fa0f7c0af03de1776499819283df095c0f7803f0e02149c2e685dd12161c5419f490b86ba26e43dec307178d1c0629385cd0bba26ca0f7c1ef0e0206540e086d3002232b2369c6d302cd1c061ae803f0f7a02ba0f7c1ef0e02064a0f7c1ef13511ef649987bd032107be01f81ef096a025418380d5178e10c40d0898083df00fc4dc8851067a0cfc24684dd0f7a06440d085cd0c82025418383fd01aa107c2188be70c3607ba3dec33f091a) (ReplayFast.packedGroup 6 0x16a427040c7858a0af406380911e19138628e850f060e1192137c26f0321132635286e0892b132c2c88784851f1cfc2c8828f115509be0cb826e87e30b5c29082cf1d76023a147c5910d65057632082c5057a09a400c808502ba17f456d8b2504c20fc4264415d858a00f4042803b059617c433a828f02ba1bcc01b821302ce0b5c01d85210a1e0b2c15e8235092a3c240498e7b076d125600b8641058a0af413486a30a42147428b850f084a12e427084cb0a0a20541db428f810a00ec16582bd0db6059a0aec6750c820b1415e82690d422c8c7948494807b00ec147861d051a08740b1856f0cea057401e85a715b100f600c80850d4a1a8c2f4803d117e053c1c0858c8adf0af4165828f0be20a3411a861d0ade021416b8019007614cc2b382c504d21a8c35085170a1e2c8456b82610c4e25944b1864312b212e478483910389189e1308b210d42145c287861b169e3c7425c8b33092e0fb42f9895a8c3b00ec0b3828f010a0b5c00c803b0a66159c5a985f105960af410e82350c3a05745ab8f1d0c4d057614785f102b9189e59382c5057a09a401d85210a2e143c25c8b39102a0edc18184310c3d187659382c5057a09a401d85170a1e0e441cf8f09149612e440a428f810a0b5c00c803b0a66159c30e828f164d187e4b3833c8c3b00ec480861c899313240e2461d8c3a169c56d461d803202142fec83b043a16a42d38ac88b530064042883b00761a84351860d0862087404b825f159e169e13081f68adf021416b8019007614cc2b382c5057a09a408786a30d422c6c5a1856f1682025c3068b290862097a2b7c085021e2b445a1826116362cf43508675092b22c41f8c4cb03890e7646f86a50d461a84391425f892e0fb20e1c00f14e1057604282d7003200ec2998567021e057412f8b2503862c9a12fc08505ae006401d85330ace1a9412f8b590c36237c19e85fd06ae16340cb81910b2221042a5425f8d4a070c50081c50996237c1ce81950c4e189412f83f10c8a10462c788e087e31a5c03f80170b52169c33086630dfd0716352833d06820d5c323869f0b19070e30d86750bf9057601d869713f22c6c5a08b430cea01fc00b86610cc617f4300861f0c3a10c4471833d06821c0c1e28495038a070c37f401980761a9416782c50a5a16142c3816300320e04398415b8c160c2200cc15b02ba132c20886a50a5a16141ab8019067a2b9a00cc03b010a058c0ae841102b6148428e85170a1e00640e3831282bb1a9429685870b0a021401d86a30d42058c0ae810f07020fc403f801711ce00f435e8b3f0ade1b2a1f8c52d02ba021401d815b07e2215c2e1831f1e3a104c01d83011dda10c449643f182ba021401d851d0a2e15bc1808eed07e210a22b7c15d063e0212270c56f09c223322b7c5d30d690576042803b02ce058c208815b0d4a14b42c385850d46147428b856f0e162be40ae8afb0cea1c3c57e88e50b9a109441988cd0d6b176444e415d95f200ec28e8517012e17243058aed084a2bf456283030d6a0d0c0ae864311aa0f94467470f8e162be401d86a50d46186c76e8aee8e1717142e18afd0cea2bea2b7c03b010a058c0b384110d4a14b42c386a30d420b2c15e801711ce15bc35e8af90db700f411b82348d7b17442ea8833113d15be35186a111ce005c2e188330ade2be235acaed0a2e143c57384b9092e0572359c64511b519c6594840b167d15be2ea889e89931a9435084c91161104620886a50a5a16141bc867f0e36161a00cc03b005e0eac03b801905fd13862ea889a88272cdc33a8b388823021416e86a50a5a16142908517070e161c02681b106ae00ec287841108260edc181860b02cd13262c788ac88273a3c1c8833d153a003c5304411810a0b74352852d0b0a148428b83870b0e011c16b8007012200ec16582bd046a059a1b4c2cb058a08441034317968619d45a0415b8d4a14b42c2815b1d3a2c820aec6a30d42237446c88db0c8a3a920adc3350d4a14b42c280850076148428b850f02b60edc0ae430985960af411a415d85fe057418f838682bb1a94296858703620574559415b866a056c1c886a50a5a13820aec085063e1aca0adc08500760bfc352852d0b0a0c7c29085171d0a0e1a07ec39905e902162f1808481831a943508410810b00ec35282cf058a03f4042815d0b0d021604287171642148428783b1058a0af42b3815b0b02030438e818b04d21c12060c717010a159c5938b211636148428783b10d4a030418486bd11be150c03f894d11c1030638b85210a1e0ec445a8085164219fc2b382d500320304016807682b703f401d8163058a0b3c35287310b19030659380c1160103f638b88b5010a2c8458082d50a42143c1d886a5070216142b38b271d0a030651e87af038e03f2042c085116a0b5401d80c100023aec0ad426f86ae16320adc16302ee1ce2060c085116a0b5438b80c1148a001c3a685210a1e0ec416282bd02b62d4c3a082690a09030604288b50a42143c38b83b11d0a14842878717076201ec16a803b0d461a8428e82cb057a001c56b815b16a60984137852d051a030411a860d11a2118a146c03b02cd09be56b82cf0d4a0b142c388450369056e16a803b0d4a1a842b385870a66065c2e685c916661d941f689c10325021645a82d50e2e148428783b102b60c24042839f132e))) (q (q (ReplayFast.packedGroup 6 0x64185846885630064290850f05621abc1d886bb0f690ac632082c5057a030c35d8341091a09a438741d38a86168432f857103a619143218b4f0c820b1415e82690c82006435185210a2e143c49d8717070a3c7425c41d38c82006429085170a1e0b1415e80e7070a2d3c78e826909721c3a063c6750bf5030e01d88a8817300dc2a18641060a006435185210a2e143c05c80c30b4215d44d283851dda031c25c89e7092e2cca063c4010a42145c00c86a3134a0e1478e85db169d030e35185430ec600dc182801900761a8406382b101862d2404b85cb160e14cc306830b15e23bb41f982e91cfa0d5c4a18a4281870c142a18037056200cc06380b903a61a8c35089f30792006429085170cee19d42d88735018626941c28eed1e3a10042ed8b4681871c4400c89fb0d2e030c2ed8b471e3a2bc4188835b0e4d0ac600c86a30a42145c1c58a1f05622692234c2e915e102e635187630d4227cc00c80b9018e09bc1e0cb4906d319d45a242b185d20d7c578426f8c82006401d80cf8b961852063c64100321a8c28b850f165612e424b89e6817316842bf835706ba0ba457b403780322c742d08b20803316a401b86a500322c9c2b380ce803316a401b801903822b24037c261032900de063803b006e0c1400c8301056209bc29085a90a1e0edc035806f05ae001c05c801e8563031c00c8037060a09bc29085a90a1e0edc035851d0596038400f426f806e0c140c6c03b05fd031e00c81c1018e198c3198b16818f178c01b83050b5206344cb82f107320c2c57b82d505d20e0451080c70b020a443df40c7859e00dc182803b0d4a147428782c50b0e14cc0da81770de6008c368860b017e11a201bc0c7006e1a9401d86a302a30cc42ae40c78b52031c58d815105620e44063826e856300dc0e2c03b0a0100de06385a90076178c58d8aef038a0b5c1e0839106062cf41cf8037056216a400c81c10d4a148428b83871e061632158c03b060610c40198939165219c41f44037806e001c2b7852d0db60ac41b4456f8d46147428b85e707e6109a01bc019059e0af40e685a9004e019401b81770de605c400e43c1818e178c137c5a9031a2c6a0e2c0c70bc616a458d8151831a16a44cb41278d461a9401d8edc818f031c1e040cf8ade161a063c0cf018e16a400c803b0d461a8428b850f059e0b1415e852d0ace183c0e6821d02b209a4093829511a212e2093c01903820b3c16582c5057a2b745ab819103e6065c0fc820102a22af2063c5410b52006401d86a30d42148428e850f058a0af42e188270c1a179c20080c70ace05641348115052a2c9c48c8b39012e3c7419983b11e22049a08ac5170a1e0fbc25c40c78b86209c2d480190a2e143c0638159038a045425c41c58d46170c2f3840100761a8416282bd0ca609a414a89191671033e08a80ce831b00640e086a504de0cf2067c18d038a2d6428b85a907c6143c25c801903820b3c15e80cf16ae186c0e681950aa2095c0b486f3102a087454584410741033e0e2818d019e006416782bd039a16a428b83e30a1e12e40e0803b0d4a14740ca819104ae065c2c6869f102a0d5c57e8465067a1c6c1808f10831b071408a8b39031a2d5c35acf1d0d672bf40088a70831b071408a8b59019e00640e086a50c3606442a8854b032e05a42c68357067a2d4c379858f14e504562b383c0818f0b6c06340cf8b52033c0e28b270b522b9c2b386db05621b82067c5a9038a2c9c3508567031a19542e68115091a2c6416a83ed07d61ad420080ce831b159c3528587032e00640e08257031907160e286b30d72095c40b80188d7316a43928663164a186c36586b88e4b16a400c81c10cc62c8c781871a8e47186c591471b8d4a163417288388d7316a435186a112ca09843318ac88d67071432085a900321c8c3a081d1052a056435c86b30b521c9438d87168e4b16a435186470c86258c38dc5f50cc62c92359c5a90c820714391874103a21c3c33186b30c362c9214ac71b05291c8e28e85210a820ccc00c82d7059e0af4003802d03990a5614a86470e891c6e35286a30e36191c321895f12c61514416471b8e7e1c5c2a2884d0c8a20aa38bc6a313ce19144ac470f8d461a844f4864712c91c2e0b486f380760592370c01315390ac635282b08db716a43528521126507162d486db0b5207143318b22838b071478e86b2838b00ec0e2801905ae0c0428e850f059e0af423280f503991af632386a1126e190c49a41c5838a1af42d486db8d461a843318b250c36262c365c67516411af62d486410a3a145c287866316463c7425c84610e6e1ad63f28b00838b0714359c5a9003207043318ae716463c0c34fc6a50b1a20e41ab840105c5198e00c81c10d4a06440ca81970c8e3a342c641c58b52198c5928e9b0389198e00c81c10d461a8430d8989129a262a330cb3d06162c3a313c61b0bf509c62e682708c3b0fb459445fd86160bd22d4c56907830f042b7c197098e006638b8018810b102c1f4403d88160f9a00cc03d0ace006404282d7018f00ec299403d818e00f457e86f300262afa0aec19509960d02063c03d02ba2bdc74480c707220574590803d15ee1fcc19e44e184c22b5a063c03d0076058c0638177006d031e320815d1642021401d83030a2e143c06384b9012e3c2427040c7805200ec0b38641018e) (ReplayFast.packedGroup 6 0xe2c01c813f9e3e06740d08a10807301fc26f86a50d2e22443b787c910ee12fc09f83cb04f200e4737420b858a0b3c00c86a105960af432b8b4b103e2af20ccc305019e00ec0b8830082bb00ec094817702e20592067c30500761a8c350851d0a1e05740cc85c90c1e1834067823308c61afc0b88128819f0664350815d0b9200ec351860d0c1e147428780cf0466118a067c6a300761a840ae81990b92183c30680cf0622082c11c431183321a840ae85c900761a8c306843116462c447398b4e8417057401d86a10d4606642e4860d07e602e42468653060a082c5808b0f06220c4c19e82e90fdd0c4e19b84cb138d0c4658085210032145c1ab838b067a00cc3a68e828417148428781990d4202e4246815d0b92194c1d885490a860c142a080190d4a145c16782bd0616082c590823f071639f451e81cd0f5e0b7e0e388c48417006435282cf058a0b7c1058337136e20fc2ea857711f6247c43f420b8d4a263c174820a85bf0064290851706ae0e2c1c289430de209de41e8a44833305742a08037060a006401d86a30d42148428b8b2712162c5c16a8eed08020ba41ab838b0332172c299860d07e6250c73e8a4a83332c5c59c833d05e20fa20aec54300fe00dc182854102ba242c5ac8eed0c3617cc2008b571e3a0fa459c415d817212342a1807f0d42195c12b81990b8a057430d85f503e307dc56c419981721234350865704ae150c03f86a302ba186c2fa8199162217a40fc81f1158d06660ae830d0616150c03f85f30c46148428783b101721234350865704ae11d418285410a3a145c0cc8311047e1cac0c9819505d206840e083131d0a1d1a11fc30505d222e20ccc07f09be006434b85210a2e0d5c1c58199163a27dc590857910a215f434084bf04ee1bfa0ccc72b067a06541cc81c11d0a29120aec5210a1e0ec42a1807f0172137c23a80370d4a1a5c5008b25162a2d4474d830d136e12fc2cd8727052e1d5c343412982ee008a067c019163a0c142908517160e0c441ab838b1286290c0448171003d02e600c80b9163a0c1406780c30681033e00c8b071d1a0c4205cc54300fe11d401b83050d4a1a5c290851d0a2e143c16782cb058a0af406785790af60d5c1e182e9025203ec0cc81a101720d741b08a1506820e442738507034a06345708eb5010e0c4c044878281731504182835705d21a944f1803b11722b9c16f89c5060210c41f780b91631033e01b83050a8200ec290850f019e0d5c2bb82e901f6057411f82b115ce0d9450c830105fe10c405c8b190b9a025c29988050c360edc591856f1cf90ac61ae81910682132c57b423f91720d74570834104170e6457b415d8d4214bc298820a81f72c9c1ae8afc819f0cfc01b8b270a860c1400c85210a2e033c1c28eed080203ec5918f1d07d62c6207dc40100761a8c35085d10c36175459285c90c1a10c407d83e7163103ee35282cb058a0fbc10a8902819f00dc5938543060a150401d86a50d46266c17488b915ce0c0421880b91632173404b83ef0bce1c8c59240b98d460f9c01e84011d662c8a01bc30500321a9435185210a2e143c320803700fe02e40ae86430cbe033c07d823f070a266c25c82b1067e1b9459142b18d4a148428b8019070a143c4cd84b900fe00ec35186a107ea045430689990be60cfc592423f9dda0ac411f840105ba3c741ad843107ce0cfc58c435b80fe00ec35286a30d42273c2f9810d07d61b1a158c6410a2e143c25c8f1d047f0cfc59140fb80321a9435185210a2e27844cf8741071621f41c240cf82ba00dc03f86450c821a9435180cf03a22572072c675169d033e182803706ae0574174807f019e139c072807f0d762b9a072c0b90a820c1401b835702ba0ba403f80cf0cee201432f86a30a3a145c1ae88b91646025c2e180fa819f02e4182835702ba0ba409484750786199434b871f019e3afc072412993ea0d744fb40e58a2e19042878305006e02e403f815d0c86199433380e50972197c2a0803b0d4604a41ae88b91646171c2f38115060104a628b850f097201fc01d86a50d461a845738af906c6171c2f38113022a18343f185f3100903961ab86a50fce0ba4089836506c62b9a067c0b902ba199423a869707861bf44b787270a9215dc1ab865f006e01fc3218641060a1a9428e85170a1e033c11f84b90e7e0ba40728805101a19e42f98129139e028c232423f85b6025411f80ed000d08fe1ab80b902ba197c01b807f0c86191432083050d4a1a8c39f82e9100a17cc4a783f9022a179c4a482df15f1033e3a18641003200ec28b850f0be218bc11f82b109720b6c06742b18d4a0b2c16286e711163a4c481415d806e190435285170a1e0b1415e815d0972278c323826f84d2257a0e9cebf0225057635186a5006e27b43af8305017200ec0ae81d30a66171c2bc835705d2201430d8b2306ba2be20e9c52d0d4a00dc3af803b0a66190400c856c82bb1a943af826e817300dc320801900761a9458e80b90ebe05744f184971656074c0678b4883a701fc00c836882bb1a8c3528037017227b403f86410032145c28784b902ba2d2430d85f3168e275c2e381150bcd057628b850f09720c1400c803b0d461a8404b85cb160e183418581151dda2bc205cc019163a00dc03f86430c8a00640ae8b44806f00dc18285430172074c1584311860a)) (q (ReplayFast.packedGroup 6 0x6407d8b4a8a9315244cf45b18ae621822d4c8670aea24222c0c2cf05960b1415e858106c628541ae858180322bc41af8a1e8adf148428782cf057a0edc0e680c08aab163c19e45498d4626942b988788a8b004c5784543803219b459d40eb81d6001a2a0cb49033a2aea208c0170d4a1044464450180fe15c400b44e783f210042f744bf80fe005c2d0878887eb00643518675002e17ec1f683e90ba6191c2008b47144607d21d9c01900761a8c350821d044a3c2a1cbc03109660d4a1c9c7ff0ff202a43c9435b8056001a171c19d03250b7e015837306a109de0db8050847f006416782c5037616cc3a481a1038e288202fc2cf058a00640dd839f09b61db402f885482bb0e6c17a410d8a2e0bb417488d1020900e608682e30072006429085170a1e0ec40ae838b047e0fd41b18a16847f0b3c1628019037609dc1cc823f076509de16782c5003206ec35186971442110c4fe833d0342039c1c9839710f60b7c43c415d8a42143c1d8815d00720b8c01b827685bf197c334861b0c4a213c341427780321a9416782bd06b60d5c13b8649161e12fc51d81cd073e0b7a25fc027011201d402983f981c620f213bc357047e0bd41cd8a45004e022403a805301c609da11fc6a5047d0fd600c86a50c922c3c4d0898f0cbe132c4e38f1086b70fd4587835b032e06741488a9887eb1bc419e839b148a3a140e0819106cf065c0ce82911565043601c810d06ce148401c810d16220b8c352850f07622d3c11fc5a1073226dc2bb823f1ddd0d9e5888e790679057601c82e3021a00dc2a080190d4a148428e8517070a0ccc0ae8af906ba0d9c4b4415d8a42145c00c83850a3a1504199815d07ea1a84158848d0326095c323865701f50fd635284be82bb006435286a3059e0b144b4896d12d60fe42ea854510de057447942e3803204345a3803715a60b8c533843100321a8c350820303e607d410e825704c218445a586f9096a195a171c01905ee2c1a086c03900320b8c58383f51e3a139c280801900761a8c3508431021a1be2280c0191e3a2cac351893f05ca0fb42f384970b8a2d2a273c2e307ea3c74776840100322cac01d89190df20fa21fac01905c62bc40088a6685c700dc2a080190d4a148428e851705c60fd478e838506660fe425fc5750aee26121fcc6a512d215cc4b643f58d4600dc01c83f90bce100401d86a107ea1834218803b12320bdc58143f5806e00e417183f90d460fd42f34459887a0fa21fac4010a821a94290851d0a1e0ec41fa84750b4211644db89710aee0ccc172898e88eb2ccc3b283e888b3067428e851707322b1c54c8555084d0fd600c85170a1e0b1415e84b904d211643bd839907e911a62ba873e88b3143c28e84610d4a0b1415e8269067a15d42bb834113ae257c323875a87f30b1415e85c30b8a171c13485170a1e12e42a080190a420ec43bd83f50b420e644d187850eb50fd6287851d08c20fd2171c5210a3a145c28782c5057a0b8c2e185c50b8e118425c826907620d6c1fac7650d8a2d4a171c2e31e3a148428783b106b62282171c6a30bce100401c80370a42143c1d8835b1666064c12b83f515ee0d7417143f58d46179c200801900761a8416a85330ada28c41f5435b832208fe00c803b059e0b140e0871d017a06da0aec91f106100e65808039164a2c8400c8b1d006e168403f854b0be60bda01ccb0100322c7401b85170a1e0b1415e80390b92172c593826909722c844ee8294807300ec35186a114ae183201bc15d059e0af401c85210a1e0ec41fa839d039a006401b83050a821a94351851706b62c7445c8b010b423bb44da8401047e0bc41c583e913aa20f41f98b1886b70e740e080190d4a1a8c1ad86af0b4227b44e3857703210d6e1ad839c87eb14840ae850f076200dc18285410032145c5878661168a2c8457b82e906ae0e2c1fa803f16a10fd601d86a30d4217243078943148a3a140448159004100de0ae8037060a2c9c1fa8f1106790576182803702ba0fd4593875303190fd600c8b4b06ae0ba407d43cb95ba00ec0f983cb15160c04218845f0bfe2d621e5c1f90d460f0c5ab85ef0bd210042e183c987d211045ac43c38dbe2b720aec3c307962ccc1e4815d060a00ec17f8391060210c4424861f15ed0f2e0ae8039060a0f2a1f7c19d111d0f2618280391642030c0ae85a100760f221e1c15d00720c141e183cb007e2c821e5c03b0b42030c1e4ceef112e15321e1c09702ba0f0c2d08b508787057401d809700720c142a6816916a2030c1b4c6a91ddd0576182801900762c7417f839102ba0d6e0e083378d4206544e08340862708942ff43118d42082c0ca415d80320c1401d830108621a840b3821d15a6057459581f70417095c475415d85960af404b84590469033e07a83b681730d5c05a80fa80cf006416782cb058a0af45a5819d157900e601c83050a86033c16b803b0602057417f80b908ea00dc290850f0416059c00f806701120eda033c2c5059e00640db807f09be1a9434b85210a2e0e2c09f808f112221643ce887700ce12fc14b813d0786001c39380c506121d5c2f88686841700e418280cf00760bfc290850f003e01ac1db41998b92119201cc305019e00ec180815d033205940b3801503820b141678019036e033c16b80b9091a150c23a80370a42145c1058eff1dca) (ReplayFast.packedGroup 6 0x1a8c2908517059e0b14024838b01d2174c337874f0dee0444089809b013e0d8c3d587a30ae61e6c0df814f023e157c3cc810b082903a602480e9027a006416782c50376055a09ec0a30a1e0af409b802d00ee0b2c162811f11a2042c59c8215038a0f22093c44107d10486003810b8d4203cc078865681d3012400c85210a2e0e2c26680cf00ee0b3c16582c5037e03a4337874f0dee044c1088039021602d4103410b8c66033c1b18ab903463c8c42f40e98d4a0b2c16285d10baa086c07488630aee23d2074c5710ae6217a024c4cd021601dc01981130d9e1bdc355874f0cde17442e985d50146143c15e8137005a033c01c801900761a94290851705960b140248057070a014403482ff05ca08542d888fc8093028c28782bd026e0124074411f916e00e2074c0a30a1e0af409b802d010f022402940498066016c352851d0a2e0b2c162804d010e025402482150852130447e40878a42145c00c883d0709012628e851705960b1404a821508521dd2022c0a30a1e0af400b8e97008a04dc024827901d1012600c85210a2e033c073838b00b60e1416e803300fe005c2b9807700720b5c31986a10d2e047c0278791010e0cdc09e847701e603c404a83cd009213043f586570612069459c84910a0d047e35083f90f9503a600c85210a2e033c073838b00b600cc00b807f00ee00e401d810b099a044c36786f70d561d3c260866f0ba2174c074804d00d20c540ad40e98d42147428b877f060e10a2043cf410f95011600c85210a2e033c073838b006601fc00b857300ee1a8434b8045010e1e5c3c8879f027209e42668113009a1b3c37b8ebf0ece1aac3a781d9079a1304337811f02420acc314871e810f011400c85210a2e033c073838b00660e1403f80170ae601dc3508697027a090c23b80e9024e047c0908087066e09e426681130dee3afc15985af0e3d0cde3e5804d0ed1021e0908477027a148428b8019019e039c1c282dd071600cc00b807f0d421a5c0ec83cd00920c2439086ab010d0c2626684c50fb20b943f0412785ba00cc3fb87c5009a09e4266876b0226012437b88030e9e0b9433785d3100d03a602280190a42145c06780e7071600cc03f80170ae61a8407487f70f8a013413c84cd0ed6048e08984c10d561b3a074c477048604f429085170032033c073838b006601fc00b80a30d2e029405380e902b6013409381d9079a130435b86ab1dbe048c300862e824719ac33486fb02461c82093c4770486148428b8019019e039c1c58033002e00e4350876904f2133408983090d9a17c404b8edf0c5e049c2e983e882b7148428b8019019e039c1c5803300fe005c2b9807700720b5c350851d0f96222413c84cd02261b3c37b86ab0e9e130433787710ba2174c0218885000e0fcc21440458a42145c00c80cf01ce0e1416e838b006601fc00b8573014600e435186a1008a013c02587f70f3e1dc405280a7009203a4444887102b60bec17285e7110601d4442805d0ba6291a188c24308ee03da093c0390a42145c00c80cf01ce0e14087807f022a2ca2067c01900ee2d2c0678b2b096a006456980771696033c59585cd00720b5c01d85330d42195c414825715020ecc0fb40cf8c66006403b8b4b019e2aac5a281270622132c30f8544824f18cc03b8019169600e401d843106060e4435083370682070424681670cae087412b81f715a5033e00c807716961a8c2348b470b8a179c20083e90032049c5a4803905ae00ec290850f0862110418180cf150111a600c8127169201dc5a580390c6600ec234843106060c041c8830512622cec30d83370382058c26dc1690aa111a600c8127169200ec4988b3b006e186c2a889550bfd049e03b8019169600e4319803b0d461a8404b85c916562d143068431038a2d1c1f483110816132c30f8af081cf140407340778072049c03b44458b421dda19cca6500322cec16582c515a2071459f82150cbe080c48242b185620ce20e2c03b0d461cba08ac5a1166501de03b8115006e190401c81c503a20c7c35e41c5822a18cc00c86a50a42145c16782c5070a07142c081bb01ce190c43d89a1067a163c26d41c58a42145c00c8385022a12343238633092e19040e88503060e0064595835d15d9045631986410a2e143c0e284b9088a19840e28641007200ec319844506820e441818115108d0716319833f0a8618cc00c866d038a2cac319803900760d04158c3911d520c0a0e2c1c50562095c234466d8c66150c330c3070b01150e01c8991088b0cfc31941c5832615dc326407780ee0e4422281c5007101de00c8b3b0c660cf41a08363092e28741838b288073148428783b1007218cc2f185430ce219dc3368001167a19842638019058a01dc060808903a9198659e801916760b3c15e8a41039a071c3304677803200e459d863310922bba336c6710a86006401c8b3b0c661a9416782c50cda06dc440887f0ae20cf2338c039132d19b600c803b059e0b1415e8291017a06ec41e81cc8a8700e40cb82910a85198e352803b0d4620742ae46618d4a232419e85711189150600c85408c9300645a481a1144918ce31980390bc62c6a319c0190076148428b850f0c662b9c18f80b506020bfc1c583b7011220f4358801e8c67004c54e8615807617ee05e829103823c0a2f7c02d103516ce1c882f481f7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x645a58b530b4201fc5ac805f013617cc2fa80a7014a2ce2053c03705b200ec3f840a58d460fa427381f28137017c00c8b4b006e2d4c2d082d900760b3c15e85330b8e152c59c8305031a0f2c1d5821d039a059a02fc019169600dc5a982d9007614cc2e782d10722017a03bc54b060a0634061805f87563bbc0e38a4a80bb3b745a1404586aa0c0c2468ea8807310d45a94037808a01dc01c85210a2e006402e838b006e08dc545405d808a026a024c6a50d461522022c03905ae0114003802d008a012416782bd039a033c01c863300320b1411b83f10376017c1b1885b0886071c5034049808a047c01b80cf007218cc00c85210a2e143c16782c5057a00a4016838b141a06ec09b83f1145a0d8c02e4045806e18cc06780190a42147428b80450716024404a8a7d014a0bb421481c50091029601b8a4d002229da022c0910089020e20783ea809305b45444045806e18cc067830714fa29340b68a89014a071421888c1150d00de06780770c66006401d86a50d461a5c28e85170a1e0b3c16582c501460114024850106b20d84041803713b627b42ba88950376029c4098139060e119407085f101d603b423980d71392298c48c8428814f02e43518045006e0b3c1628019019e012435289ed0aea22540dd80290216047a01bc0b9010618cc067804906ba0d5c02280a300720b5c00c803b0d4a1a8c16782c50ae215dc4ea888f015206ec0db8533029a02d45778af7006e029c4c18027011239f417d805301c601d2076c4eb05323bea05cc0b9009103ae35286a30f6e15c43dd4083819e012428080830bf217c402280a30d460b2c15e80eb0ae208d449740eb819e012428080830bf217c402280a30d4a1a8c16582bd046a24aa041c43100920d5c06780770072020c21b80eb012e02d440240eb9672029459b408380ee10c4075803900760c0c06780490a02138c319836106c60d6402286a30d2e148428787270e421d5c3558687055e0a6414b83b700b6020c076857111ca01ac3c340ed8d4a1a8c40780690f0103ae5018a01014b00ec35186a11dc501260248633014a0cf2054c51d0a1e17340cc40a7808a148428782cf057a0edc0e6839c814b148428b8019070a00e418f80c2809300e405a80450d4a1a8c4cf80cf01ce18cc024855515ed012606780450d4a1a8c4cf80e70c6621742c78848808b012407580f1020a03ec051804901d603c407b81050c66033c01c803b0d461a840b680450b92183421880a5014e0bfc182881101da05a451583bf00720ca452040a78a3a0b2c07080390a42143c17d80e9076d02965998a6b038a23045a740458a3a0b2c05180e1008a012407580f101ee041401980770a1e0af423280ef046a280453780a7052608f4054811302221ecc052880a82271f0c052878e8223033c03b86a50d2e09e426681130d921bdc3a882b30d0e1a1427585a5101102a614984e3015602a434387950f161d5413c84cd03a5029e07b803301d601240228077022211b4271812502421ff405387a6824b1f04053878c8243033c03b86a50d2e09e426681130d923afc3a8871f0d0e1a0c14c85a30ff5044649187d10f4a23041884105820a047a04dc077013629c207bc0eb01e2047c02480f7020b1d040e8810281ef0b3c1628019037603ac07885210a2e0e2c0248077059603ec08280f7022204fc2e28124820b006429085170716033c31983630b02286c17682e902da04140e28a24822300e407580f10032148428b838b009203ec16782c5037601dc351851d059603dc09f8157042a179c05a842681ef147416580a301c2145c28782c50f8e21ec3fa879b048611dc053887508ca17c407b85d10ba61754214821510c103ee04a84b5020103c601c8001008a00a401683f101e2017e16782c5003206ec06785210a1e0af41db81cd00be281c52281a10add017e00c85210a2e0e2c067863300be08fa078c2cf058a00640dd85210a2e0e2c06786330a1e0af41b18a07076e073411f80fb088503be31980cf02da2cda076c2cf057a073433f40eb81e203ac07780ec81f7132c42d80fa81db1a84076865681f71a9426588ba81d703c401c82d70d4203ac77e865681d700e416b80ea81e3147416580a301c201dc5388f1b00720064290851701360e14025825c8173033c03b80b90071026e03b8039002202d457e405d83421fd43b6805d06790126051803905ae143c15e8137005a012407180068093012401c80a30a1e0af409b851d0596038418f80190a42145c73a809a81d3022400f409f8b422d4a04dc039016a012604f80490146143c15e8137005a01dc00c85210a3a145c1658385023e025408580e114e2109c07d87ad0136265204fc0490146143c15e8137005a01dc01c82d70032148428b809f070a1f6c09080fa813f012435287ed0146143c15e8137005a0114067807700720b2c162810f023e03cc078809502161fa43ea80e914062d0c59c84df0be207142d6869b042a1f3a024c04904f20442024c0a30a1e0af409b802d00ee012404f41118146143c15e8137005a01dc04fc11f05960b14071809502162ce407481c5042a027a074cadd1672028c28e850f05960af411a846516b2089422087d0813f147428b842916ae174c2ea87cc8093028c28e82cb01c21334051850f057a04dc01680cf00ee18cc00c803b0d4a) (ReplayFast.packedGroup 6 0x26c00c805b007200f40338ad304c2027c2e18b47058a0af413486a30596190c7528ea1042a23b202dc09f007a019c2e1803900b6197c56c86430c8a1a8c350873307d9016e02e843100b600e432383ed013d017601b803d00b600c4052852d00ba3cb42d085790af60d5c1a8839103163bba038c03705b203d202ec6a30d4a00ec2af80670d42184401e85c300b63ca401c8647014a0b1415e8269013e006401b82cf059624c40ac81b7042601741478343117a029c2c88ea313d9016e01c80a50cfa19ec16282bd007a019c134809f07c600dc01d86a50d460b3c4af85910b1e16844578945039a016c1d58071100202ac30581590466254c2af80d881571a8c4b185f10d42147428786111226118c11e80a3045204b436b86ea814b0b1415e803d00ce09a42e1809f007200643518b45169e2b5c32f82610137258c35186a103ee087430881f50862175c1f4406780ce2d4404d85f5015600e40fb80a4813702ac35182c5057a09a404d8962815700e403384e08137019c04f80390c860272033c03900760294130809b006e027c1f1850f0072019c32182c5057a19d413480191692029413080cf0e7e00c416c86a50a3a0b2c0c886491e26001c2328235151203840fb80f3129e02ac1c940cf8ae616440c74067807219d40528261058a0af4134801916921a944af859100cd027e01e80390032033c04f85c70b96039406b83c081cb03945aa40d7819e00f404f85cb0072029413082c5057a09a435286a30cbe258c4af80d701d62d4430d8b3c81d7168418b40a5814a2b5a06bc931058a0af401e809f04d2033c2e5803900320b3c0db886b033a150433a8ab2813f033c01c8019007a00dc35282cf058a0af45958b33013e170c59a8269159e197c130873b12be12342c8858f017214144578b29039a0eac3318b02819f00f401c8019002e033c2e185cb166a197c59540cf802e01fc01c80190d420b3c16282bd019e035c595857304d22b3c13080e390da24c40db40d7802e00f401c80190d461a8416582c5057a171c13480d715a62d1c130893112ca084c2ea88f081af0b1415e803d04d2171c352803b0d46157c00b807f0072006435082cf0ae6197c794886d031206da067c03d007200640678b3b167a2ca42e384be819f0b1415e826900fe00f401c80190d461a8405c85c7019e2b4c5a38b4904c2186c4b240cf802e01fc2d080c18cbe2d3a05cc019022a2caa054cea703e5029e35285a911ed029633a8ada813f104c599409d96a21b0c56b40978032080c533403d803200f401c803b15a6098404b809b83821b4a04bc06f0071017e35086470c8a223201ec03d0072017c32f8b4f15ae1a8c2f481f900ee00e202fc03d00722b5c13082c5057a09a41b38019059e21ac0db864d0072098443586a312c61a944af801713fa1a5c24684df00be24f425e83c5012e0a542d6814f0bd223bc0c78b4f03f607f414b86250dfd025e4988b3c80bf0d5c2bf403d806e0b6401d8533007200f43238037058a0af402f864300fe039c2b9834504d21c140c7405f80be00e401e86470d4a025c03381d112bd025e01c803d0c8e00ec35286a30d420b1415e860f043a09a4457895f02b216842af81f715a1019e01c80170cea168418b89310a82063a02fc039002e00f432386a5058a0af42c8826e80bb20bc208403d8072017432f80170cea0b1415e826900761a8c350873b04c22b6c306860f086200f42d0858f15a21a9401d86a30aba0c142af8039058a09842188019059e0bcc563893102b20bec0db85b5018100f601c803705b200ec39f84b30a662b3c1a4803d07ce0274562405d858a0af4134803900761a8c350805d0c1a017c2f481f900ce2b6c03bc26103e9019e222867500fe005c0738573006e0b6400c803b0d420b3c16285330692256c4468261036e24c4568405d8d46017402f85e70bd210040fc8039012e01dc130806680ef14742878adb158a111478e807715a1025e01c803b0d4a1a8c033826115b6111433a8ad10a0227342ae4077821e1182033c0390e0e07d456d405f80722d54794870680bb00ec35186a10c1e087402e8f2903e1017635185e7080217a401d86a10c1e10c416282bd04d200e401b82d9059608cc299805d012e017c1a5834901ce125410889310c3a1684264815902a6065c0c7803904c20fa4567405f8d4617a416582c50e7e1684108893106722ca202ec5210a3a143c2318f1d0d7e05c42f18333025100e601d86a50d461acc01c8151168500e6359801916960b3c16582c5057a00e4174830503862af402e809f0a9e255c2be405d859e0b2c16282bd03862af400c8b4b00ba2d5c35980390bc204345258191038e2d4a01cc6b300322d2c01b835706e6289c0d0803880bb1ad416282cf003201dc0db806700ba2b7459c86a30d421474287805f038a02942308b59110e17d4444407780ba00ec56e86b31e3a2ce402f80a5043a05dc0b2405f967207143ad405d80761a94351805d00ee00645a5805f16a6168403f852d0d462b7404d8b590c3617d45ab89610bd101de00c8b4b006e2d4c2d0807681372b7402f852d00761a8c35080970c1e2ce410e81c516ae0f0c0f9405f95ba017c04b8b39038a2d5c36f8add012e2ce401b803b0d461a8416782bd03e6087430880310862059c1f681cd091a0eac1aa405f95ba)) (q (ReplayFast.packedGroup 6 0x3bb418289a284ef0b341618143028e09da13cc4d1114509c6488890e84df14ac782426989da118a121c1c70b3509062108423007508fe1b8835284530c041e8830284470a0410842218b92159c32e421b86a60f3c1aa42198ace228a10bc2d9012a0b4425982138a5a0ffa105c373069d081e2b5865281730f3c2e680970b9a035405c83fc83fb027c277835283f7051c0a083ab00e907c60ff81f483b3197c2bf41d38c6a158a0e8c24902c904961ea8124838b09341228164837b007401183df055906e60dc82c10379070e1228154837f008c00e847b07be00ea0d6c3a30bf9069e16b82d907a60ec20d2c46b0a16119a0d1c3730c55067e0d781a9007106660d381ad007101ce29f8027039601cc1518166831b00bc1d5835082430b5c17d812105d2134c175418b821611242e0418783c2035c08580ce82df042c2e083e10041056e16f852702c9056629c856082a314f4766414d845e059a09fc43f07d104f61bc81b100a904e60bb8539033e055414881650542091400b4137826e093c0aa4137803a075c094412d825a0e7c1d18de2825b37cc1cd8dea824b077c035808e824713c432886908243012427982eb08f200ea08fc2ed06a60ba424084ef099e0f4401d411985fe0c0c073c4ed01cd045624b83408227125c1f5411189ae046a087c4d5023504360c3815282170f742e0410582ee03ee0a9828102a9033622f80cc81ef0e3428a838881e313e434940ef84a60322076c53f02cd03ae25880d481cf11ec02d40e5873e0d02071c36f063600ea06cc147028a05dc00e40d787a607842e040cf8a7e0bfa061c5270b16161c060c3d90b8102ee1ee85ba817311e4279803a815712c41a940a9805e15ac1a940a78c122a12052c0bb01c1027e1b88594813b11ec24480cc81370e04174409789a2134c1fe4017802e1c3203fc017128101c600b875880cf005c08c405f802e1a7202ec01711a5016e00b82408093005c0b74045802e3b9a01ec0170c6100ee00b85248073005c169403784320afc10b4019887a0bca00bc6a30d4a00ec00b80390b8a019c00c86151572067401b8b3f0aba004c1988af8806f005c01c85c500322d3c03380370ad610d41ab803d00620d4a01ec037096e005a00cc067002e00e42e280370ad609c400c86a50d46147428b82cf05960b1401e81b7042601c4022861b00b62acc2d0888f120e27b409f85770bb201244e183730849016e02d8071008a186c165801700721714162803d04260b3c00c81b700ce1a8c0ce820110c9016e03880450c360b141678019007a06dc03386a50d462b5c54685a107dd011601e803b0d4a1a8c0228a8d15a2157400983311589011601b80170d4201fc02f806700ba1a8c352803b0abe05a402d855d060a01c401e821d008a136454c407f807a019c554807f00b6087438540718596005c01c85c5058a00f410982cf003206dc01b870900ce00ec35286a316a22b6c2a08abb0d8208040b488630abe16845a0403d806e005c38486a1007a0874498807f00e2017c56d407f806e005c3508ad100bf017c0fb4071807a087403380710b4202a456b4071807a00dc00b870905960af411a803b059e08840b4816300e2073201ec067007a01fc04b809b0b421c2c110409b80fe019c04b861b00ba00dc00b856b04e21c24320851d0a1e27f4022846108ea1b7420284090986189c1f685ab09be25fa04bc067006e005c3848b511dde0e4402e8037002e15ac3848b5100ce00ec0228b1507462924017835502ca12340b483ed05e228aa03fc1c1051900f602e8037002e15ac13887090d421474287893115a20114230875d041600f2022c05d006e005c2b5803b059e0af40b381cd005e0eac02240678032019c5698017007217145a3809703e9019e00b80370d42017e12b84b70cad017601b80170ad609c402f8b030a1e147438484610072171459a801916562cdc02e8b290c3600ec35286a3166602e42a6854b13aa05a4178836880bf00dc00b856b04e200e42e28b3500322cac3848b3700ba2ca430d8b330172152c182818d01860eac77781c7147d017635186a50076157c0b48019006e005c2b58271165600e42e28b35159e016c4988aa480b70674360403d8d4607d41f485d70db100e601b80170ad61a843b04017807a00e400c86a30d421a5c16782c5057a027c02d807f002e01742e1826900be2d144fe8b5115ae039c2b986670cca09844b2886d036e06ec02689310ef22cf40ec83cd03ee027431086230446124c37f405f80b6005c03f8039006e006435082cf058a029403380e70b4215cc04d80a7036e220c1a1805e814f24c4796409b8072006402d801700fe019c04d86650cce15cc07382c5057a09a435082cf10da06ec026804f038e00cc3bc81230fad019e01e805d0b86006403340a58996026e01e805d0b86006404d806780ce2d2204dc05b002e01fc2b9819080cf0b1415e826900b6027c01c80190d461a84569826107ea07dc2fb896480bb0b1415e82690072016c00b8067003201745a385e3097d017601c805b002e019c02e80190cbe09845694067803203045a2405d80b6005c03f803900321a8416782c500ba2d1c2b980e3097d017635186a100b6259400b809f07c6147428b85d30852252a02dc09f0072006401e86a3058a0af403385c304d2016c5698b4704c2) (ReplayFast.packedGroup 6 0xb8621e82f705c20fa230ac01100260d5413085bf192617cc2fc4611812233d2306c15502ae05d40cc460b8462072c0b3460183620a422ffc305082117e62fb8ca714b633422fbc09118f917d60088cd28be714f42fd45d98b8618d42f342cb8b860b2a2dfc43f07d20b8420845898a16109a2c0c43f1ce50d5605980110a7e0d522a0c5290432195406183e585720a2a1aac0130bf6323a059c0110a7e004c0598354858b0aac34a413d86f21622059c0110a7e1504139813d002602cc64d8ca1044a110464e83e50b020b146514581800a24a21f2c2dd07c915060088273002603721d2c09119190dd62ec8218827b004409e853b00260d562fd8540827b14ec00985f3001a16041aa844d00b6051c504813d14a10d5629d8013000a160429985c906aa16fc1ba8391022a17d21bac8f906050d5629d8013000a160429985c305ba17ec138405b8a7600041ba82ff06060d541a8845b00b50dd61d283a900760dd425183528b03004c29d85f305a216fc2b4853b0b0217d62fd8c948b0314ec24b85808be702cc2fd8c9a8b7f17ec651458191d2097a168c00505a102ce00980b28a8f02546744491812a338a247c09519cd03c6078860c855f18d4157856303d625da201c00d17d102ce29f80b284d7024464540ed8c3209aa059c0110b7e17ec05982dd000a037464780ed04c2328c2b585f10a6632842e283e584e2049a076c5fb01da323a1cac56b06a902ce2fd8011193a02cc00880dc8563024468240b3802232541ae80b3052e2fb2059c5bf06ba0ac42c0848f09220f942018001149e294c4248391072a141c798800d0166151c5ba45f18ad63b32062c0c502c90da61b4803b09460d3a2f1c1c5002d16fe04a85e10a7e05dc2df45e1802215022ecc6530ba70a7c34a45bf82aa054c0b281630b7e071415085d28bab083c0ab45d3959a005a2e7c1690c3215321f8c56b07e116fe0aa85bf02c916f611285a6817b15ac3dc407f852202f40ed807e8b77024404a8d2c8b6b080c6ca45b1812234022d7c22b079103b60ca81f7038203b22d6c27b042916ae0068ba28b5306845d640ed843a03b21c1c37d070516964598a2a8b47116c1d783028b2b12dc15e4339867200822c8c4b706a5163e0068b5a87e70f8c0b643f187e212ac25083f28b030fa4218863a87e30d541f88352889b11340fdc3270601063630d8441062504660c683ab03f604621b3c1fb06cd15fe1aa857f06a103c630982a501e115fe1a180cf01ce0d2a2bbc225058915d61928573889a0c0208cc11906a90d9e0c683ab019e0d9c1a5455d802215722b8c01318f5139e00884e6817716f405d81ed03d600822b7c0911a15157e0078c7a8a070254281455d9956024c63c4555812233ca2a7c09514fd15260488c7a8a8f04744084545812a33522a1cc770126325a2a0c095192d14b604a8ce08a0302542804525812231fa290c013001a2e82266c0130999147600687288a2f0034287c01116fd14160078b7e8a070244686450181223202275c0091949138e00584e289cf2e74270c00b09c1138e0078b788827004c20944e18012324226fc4df001a002465d44df978a00445c144d989b200340048cc289b32f2c0088b8a899b00340088b74899702445b944c983fe2e1a262c40f027d03a6240848501d1130e0098d6a898311dc6b244bf80261bba25eca751af9125625b83548927003c65d4489802611de0078ca488eb0704179447389560ee2236c089003908ee0488c7881bb024463b40b3815a02cc11d80dc88d7024467d446981223212233c0911905117e0488c86889302446894445812233fa221c1ff03e50b9e19782e6886f235c6c6442f801e3312216c013196910ae04480e9066f0cdc01044258a1214541d84405880a007220ac48d0105104e0088c76882310fc17b4317862e1026606800f17dd1016070848900410e0e1c1803a87f310c41a543f5860a10c41a243f380560da401d83a506a10fc61d4836880a3050c0a3805087df11e421743e7851619521b6c29b00710da61b6836887ab186c18943d3844a07ca1e6c35d0de103be11580ef02c90f2e28a851b085d0f260bf81648493092407043c586ae0156029828500a906ce0d981ab0071086e10d83c389f20ee21e0c4cf09a60d4a1d9c09317d50be617c839d87221cf41aa43938616136205cc4b1015602e41aa438d88be0c021c5c42d0a2610aa1c4c43f043d0dde2ef8431043a1864309436986ee00ea1b3c0e706a90c5e0098316840f12c41034361801e2fc2033c02900cd0a4e0158292826f05dc09b40e38632038a08fc11f06a10c461e783108387091c0e141fd86e207f2157c535055d08fe2b4823e841700ac105413d805604f2052c249014902ae2b580aa86b306840c841fb805e07ea1a5c53f0605069e27c81a6869314dc2a343458a7e0c02053c47d014d048e14f8122867f123421883fe8673001c00f8091066f094c070431780222fb218ac2d71d850c461e882e88613111c17b42f38a7a08cc0b342f18362054a175c52706d60ba41e8835085a715642e042d18b923b12167c02b06a50b2e29e8532858b19d430042bd8ad200ac1bc8352856709840c94299828e050c14c42af8c6a1572151c497067d0a660158050852f0e7c19e42958c0e1a52149c37305be0d4c0c6804505d10a3e21e88c0851b))) (q (q (ReplayFast.packedGroup 6 0x116a1a8c3d107be01d213fc3a706a1046e13f811a818b14fc06283448c1b14a429145e38a7a16440ee8038829b072c0a64205873608122e5c3a31ddd171e0cc864d0071156e11a82b50429154661c8c3f18660fcc61a44fb9a9a34dc0b68d4688f3002465940438306010a195c03900ba246a01ac03500c1030e0cf80c2849300ac12442c384f60b0a17dc4ef079e00ea157c4f300e102d64f589df016a0d2423c84d309e60cac01d40f18c6a170c29a80f105f60aba27bc02b01710b961b980b4816f15ac12082e509560d4a021c53902c60b5419889df0dc602dc01083db000e0194021855a86d707240b0421789660dcc1b5836f0062106c01d855109ee13ec10b45518212040413f81108593186c2a8415f82be0b22227c53f02c904860678345079e048218ac56b0b8a0c520fdc44f03f50ff625883fc848f07ac123803885a707ac16943f18ad60fc2160c2b5058207320edcef703b60ad40e6455b83be023a085c1eb0ab6042a2abc5570c5916661308e0e850b18e401d4027804e206414280528b17162c6c881a1173d162e0ce819b17a5114e2e5845307fd160e13d829d007115fe29f852382c605940aa815305930a84164451f813e08fc02286768a3301141a94511858e170222dc45b0605133e1c082ec8907326c0d08b7488af09c46be8daf082e325a1f8c4a106a50e0e0098dd886db16842cc436982f605fc01c432b879e0cac174433b8b8e107c023431986520082166c56b0231011e02383fa81cf09ec01c4047808e039a164c0470bc5078602381e08587011c1b642bb808e19aa14cc0470c190a4e023838284ef011c1b4405b808e016a03fc04700fd0976023857e8493011c1f840b9808e02e20d9c0470365090602382408453011c1494199808e06620cfc047033d06fe02381be8243011c09040e3808e038a08fc047023d005e023801680e3011c038405f808e017a02ec04700b901260238048808b011c02241fd808e3c0201ec047007900ee023803a8073011c01c414786320dac17441458b0a162c0a1c1e7021502de2df8aad016e09220a0c15302aa0ba477685830ac2159429a84830bca094431e40d9805e07f204cc0470a76133c21384570452189c18140678ace0542028c3710ad21612023c047028e050c0a28051013219bc1ab80d90282097413b8001004e19ec033848d0a3e0cea13bc051008e19bc1c08276828303640238143028e014404c867880a30364028800b0cfd014616482c3059a0aec0288a0e808f011c0a086850a22148c28c868105320e3a340c04702820de434040478a32148c0a083870d0a00a4023468594b2003c06c8a9084ef036413b4141828219bc34241418cde0502342c68514251a06340800d0d0b002452c46838ad2162a340c141142519fe0078a0880a300245284047828e050c028804700a519f60cd81928cf728a40078a2e8cf3297c0078a9a8cef0dc417446718a723b020ecc3630342076228fc67115fe147c585467187360e8c58f466f828e050c01480528a3f0e641cf8a388a23011c0a0c011001a2822023c0d9008e0b0c16681b706f219ba023c2dd06ae148c28c8335070a0e1c0d880470cee004c3388511028e050429183b100e9019e28f85110282148c033467785ae001c135809500262a82338caaf052e28ba337c013153504ee376813a8cdb134c214466b83ba059c15380388ccb19940704125824a00920eec16503ba059a334c5671561199e0bd81c902c5199623f848507f5092624282488a5f0b64757449b8e3e1c6424d44d785b214bc16a85870b16135c1ec83868cc70a140da466183ca06d2319c2350a7a058a1f0c3e10c6519360c281528933078c24c44d589aa10a2141c28302351926141810e86db09141b6464784660592322c24f0191190e0d2846508f60bfa31dc3e10b8118ce0f6808e8c63171c1fe41e18542078401c462f8b8a17b42f3848704a218fa315cecf0ac1039e0738eec8497091412585e88c5309ec10840e785da039c1fe462789de00ea312c37305d1182e29b853b1b750abe29a82ae86d300a41b4405b8ad2016a05ec2d9017902e62b580b8840f17341034137858e04da2c8c53d0c15113629d844c8aeb14dc2ba44e1801a13820fec56903f912560188590871b00c424a411d8a760e32031c063091a095c08e81088be30b642f846218b8a159c18a45638652158a30fc53906922764194818309e6158c23e84648c3b0b6429c85f58ad63be22dfc5390c3d119e206840b19b504660178118874b0b644ce436787560c0a1aac02f06cd09ae00883a506aa18742df852504d610f4739845e874b0e941aa861d0b7e0044292845f08ce0e642fe43a5800a0e942fa85bf0c3a0d541d285670022149422f83cd08d10d562df8355002217da30ec0110b7e00141d2856b02a209ac1aa82e10bed17e60048bb28b7f00441aa861d0b7e17e40088013001a0e941aa8cc5192618846688c9316f60fcc3008cca8c431884311c5270bf517e62df80110bf116462b58590892b15ac24a45f9874a15ac1aa862119a2110411283a506aa021466785c519a2212c2fc4621800a054230fc18302c904e65898d970272392a30ac5391c9517d629a8ecc874b18542fa8011074917d62df83550bea18561aa80110c2a08ec30ec5bf194d185600980110c2a037417bc2611089) (ReplayFast.packedGroup 6 0x105e20b8c9287ef323c1c5c00917350c960008ead0c4a0b7c190c3c109020c6e1d6803a850b08a417f82850a7236a217fc5391afd0a162938001050a3ab41b983f706a50a1629c847c84e314e46c742298a722262071c0111941016e071805b012a17846be40e3816a016c04a8da880b7016c05a8c9901c6149c11480f180122e92071c05b016a32646b6846b01c611044608db91b6e120c2bb8dbc81c7016c05a860b1b760a14071831f0601038e18d800105fe116c071803b106e0d3a02dc26b1afe360c2aa85371922359402d845106420c942438d8708b6002413b8b9c80b709ac6b28c910a6e360c1f184871b0e17c42ba80f11b12016c6c28271006e0e2c6c082030cbe23fa243c26b088223046c284870aee3622078c537090e0014356856901e1121e00285f4890715ac42b447d974a002464c441780122e7a1bbc37711810ff60078ca68477003c11d431b863615ca1f2c00f19d10f660078cac83a3094c0e840c78c36031a1c3c2b904690df60f9821d06eb059c0b281c102d216947774343812a339217dc19d056509f613e8102858b06744d842af83421a1a155c00f19810aa665c800917850a960078cb8853b003c661429b893a00ea14ac1c9045a178a149c23301a10a2e29f898d063e0a1415782fe850b0c444df41ab8ba206aa05bc02b016d09ee122855a848f159c1234279812a14ba13ac5cd07f909a6002853284ab13f416242518a76168a123c5c506e908c630984f50c1d088e1c081b1044506e60dc81e314b9061e0c3867e8447054c174810b0b190846079820a84031a4c0cd819d16d507f600784e6835719bc20784171ba9022e0d58ded0116359a0f0c19d174506d6241819b033a2e0a0d9c0131c0506ae0d581ff0402333a0d5c5b51925013e196837b05d1012e0078cb0807b017c06a40038b8a159c31e804b0bce094402781e7007a000c16585c10a3618fa0d3c2a9053a19520bec4f50ba5013e2e28567009e000c76441238cb613c432a40f9879e0bec0fe8634802f0a7400b404f8ace161431e804b050217142f3825101f218fc12a862f0a3605f409181a7009e0de40d58ecf004906ae0f2808f007200bc155807a834f03e4317863d0b8a179c128863f0ace16140d3865b0686013e31e804b050217142f382511dda013c07341a782fa17142f3863d04a203e431f850b0ba505f62e285e70c7a094407c863f0c5e159c2c286350ace171432a863d0096179c12884b700ba3bb40d580e681f3159c00182ca81cf144c28d83868197079c2e0404f8362084201ec63d009617142f38251039e088a001c63d00960a042e285e704a2159c065858501ce03e40018281007a053c02741238552005a001c5c50bce18f4128804b0502159c065858501ce03e411180050006067c1788111053e0aac07f404f800a000c15c829f055606d402780fe81f30b5416c85670b8a195431a826709a206cc1c340e78ace17142f3863d04a2012c14080cb01ce195413380f881cf159c2c283d706fa146c295825101ce03e60cf822281cf0944346862b0c7d032e2b385c503ce017401c865b0caa1a3c34684a50196146c2db863e81970a142e0404b8b8a179c2b38ed30b0e0f6402580cb09fa0aac118865b04f200ec31b828a8197159c2e2865501f218d2025c5c50bce3b4c2b3858707b2048c16b82db01ce0014295863d04a2032c025817d0cb6195427882a5052905f613d829b03c2091c31940cb87b20344065848b02fa18d426881a5895e00ea0bec251054a181c2ab817d0d29039e23e80e70c6a181413a40e789a213b401d404b8c7a17142f382511da6159c2c3812300960694073404b85ae0b641ec85670b8a09a40258655034e13bc1d841a7800601ec03a81df0b05012e1ec82d905aa13441c380050006069c3288075009603fa134c0030c6a08640d3827b053e01ec03a81df0071069616d82d7034a11f413486050c69039e76985670b0e0f642e285e701ce0a4c2ec863906ea134401d4293890e17142f38ed30ace161c1ec812305ae0b541f28292890f3b4c2b3858707b219e21f2c48706650a4e010802307c2122c14940e7824614ac76985670b0e0f642e285e70c7a0944073850b07ca185c31f40e78ace161c2e285e70c7a09442ac85b902a6039c27886290ca9039e31a82190d1e039a091c5670b8a048c29943e58a1614421d9c3e50b81048e2b385870b8a179c2a982310cb619543018122846318f42e285e704f60944118821085a72ff400883b284633b4c2e285e70ace161c1ec82d302a5048e2b381230a8105f6257850b0c6a086434582c30b2616e40be8560845b08c411680388d2f15ac258834c8d272d740d08c168d230dc433b848105d91326264820304022dd2180c2af06011a1e1b184348af316842bc4685849e13fa340c1c70b9519fe29f81628cf712b4105414183120cc40a0463b81c60bb20a1c2e91da6050c2c2440b88163224692840d1a95102e2058c81082e3472205c40f081631ea288c68b0a2218fa0f6c1ed0c7519e60f585c084ab122c12a863e8cdf32ac657840b194913265d584c91775193e24b864e8cd7143428d8462816f15ac16f86251d5a0f4405b463d8b8a17b231ac5c50ace194a318c41f0c61027e06c802f04820e9c04f462d805e02e2313c1b106fa3b4a10bc239012a085c24a445b8a76)) (q (ReplayFast.packedGroup 6 0xb6c73d81fc86d70dc402783ff05d90426084834984aa195a072c87d16fd018e072839f038e018c21d4339851609cc1a48457067209ac26043498672104c6ea827309860ce6139806a819b103c066406b851601aa17ec00b001e2df2035c06b05fa35ec059852085fb01ac18c42d78b3632d2152c4ed0671066e18f82e91dda10040cd4287863e108419b83db09fd066e1ab82fc80d70a2c035414b873e26c41fa833c8133066c4d8406b80d602cc16b8ebb04e61332039c40d022501ae1b5806b04e601cc29f80990aa6362204cc273192212f46bf844d0a7e0b5c2e480671b0636041ba837d03ee07e410182571b0a0a1c2f686070132195a039c4bd054a01cc1fc829c80e70b5c03380730832138c014853f001e32ec5f7881f033a0dd4333808913260f14116407388320efc249406b86d609cc209806b00e6361c6bf811d0a7e104c1a485531b0218846c4407384e6138c20982d71e2601cc6c38d7f19e60474220825f1b120fcc3108d8080e70b5c789853f02960224039830307220ebc34a8553001e07dc1a089c11985052e0078cc117de32f463d89b1044a052c0f9411d823a36122f7c49701c912f64f585bf0c1214621b5c413097a09cc16b80b31d760daa25ec2730979115e16b8ebb03f90d266c3855302da362208ec4571922033610189468037047429b823300360332181c02d082617bc18180750266190a092cc95011b00245d0406b811a27ac194834900d616fa046c41313d60ca41a4861f0b7e060c4ff80bf011a049225ec4130979130e20984c282e338cc69186991c6901ae0c189ff02e201aa076c22503e603b418941198ad2046231fc1690e9518f6112854183e607e443441f78a8207da035c06b004918e60068b968c6f18dc3818e291dde38ba31bce2b1dde38c2319c649093105f64bd84b502f918be07881fc8c57004c70d4521876e1482314c00f1919183e0098c408c17004c14e460584c210ea290c521177e002c6bd408183a20202301cc8d001e341227fc08f058e07a427f86d488270a2c183827303f90d6e1ad8bc88557104c30140e38556004c07146038abe33ca270cc0b002630820fec1fd099a13845bc458f8b1e17d65b0800917dd163e008858e8a3b06144ba44eb8a3a13ac5d842ab8556361a24cc1550932055a1d0ccbf0742330214ac53f02ce058c10e8169052917a629f85528bcf19d42cb43ff88360ffa138c09104e1084e25982128bc70dc434145d986de0bb22e9c2db0fe116e62b385868a6f14f432341438ace050a28cc5370a3116de21d8d828143110405083e88b6b04cc22a428d851a100409f45ad801e2e1227cc43f09f210421c0c567070116ae04484048b4b00b4439459b8802103c0018e188857331c0598cb681d303a421543f58b360d5c0cb83f48b4700245e6459f802632f22c9c2d501e9163621e843f1a4d160e5c2883d197914d612b812289e70b5448a442d8ace000c41a858482fb08640be8634834f159c2e281a6876f00a445b4319801e10b20e9c53503a502361a489eb063213cc04683b68a8700442a14045808a18922bbc00b176515d65d385738012326a2b2cba90012327217cc43d05f1016e02d83a488d70b7c188846a8ac7002c0078b5a864b004c271427f86e609fc19243b980160192190c45505d1068e19081a306e60b7c02282ce864300ac0d18ead05be0bac1904097812e0ee2282c00b0a0915861ab843487030e040a1455b83fe01da2acc48f156e14022abc00f091d017e049805e8aa709842d385418f52065229dc261047914ce0e489f087f304541fc825e847b08f40c945198306158a289ce8d05d914461cc81148a1f170c771868b0482179a27eceed084210aa0f7c39903dd13e6182897885470a8c48b811289eb0b547624229887a097a090c12105d101c6335822900e1113e1c0893e87f30e441fc426d82d219fc22781c1043a09b200bc1770522005c0b044f1887a0e82250c4ab09423bb422ac32f08a905ee41e817b06d2001c01c8161049e008a276c4850902007a19bc337003d139e0098cc089a72e5c5ea844717d1038628d80e089a30cbc18d44af8c6a13e412344a7886a1ba451543dd88423ab2109c09504260e5a1d3c3dd0ced0c6e1d3831a88d70c9441e43ff883a0a6c01d835308d600041ff42e788360b9a24ec97305030a040dd449b82ae04342d641e783ce1592245ce5b1c9e197c72b44878b422f420f0c1a103c1078e0f1885280930124312447d8ca605f432d43b987721a5a235c4ed09e60d3213fc02f04fd118e25d849a88ab0cb401d405f8b9a00ec02f845507fd11461d182f487eb167c76843c189a6109a1b5c0130b550a6e253829a86b7002466042ff85fe00240068cb685ff143c5e042c982e605d401c420f82e605d414c820f0071009e0448026813f00bc1b88691047e0bb441b809f08510a5616483f507410a1e2e285e8850b3bb433682e8847b052c0fa41df82a6065c15941d78782120401d4065801e2dea011c023003a01940ef81d682f705ec1b5413b87360eea05cc031012a02e2064c23d0275005600a80c8809b0134143427180520bcc14a812f123508a623d846281e30b641ad405b84520bfc293800105d6016c312837305be0c9428c405b84e203c4198805a84e314e464c405b850a3bb4200805b04e214e429e84591b75) (ReplayFast.packedGroup 6 0x15ac1d2809f04fe36442c582b081cb14fc0c381eb0315037608e8d86818f12dc0188495047e0dcc2c5406f80b601bc063841301b9031e037809500b6104c2d2890c811f02cc317408d89de12e2037c05b00de0cd419c8c931b32363424b8113080210342898d7880df016c0638031011e0b6400380dd011a0c5c37a81c7016601bc6c440dd9ace36643028c0e818f0ce46c5408f811e24340fe83ab0a7e02241a580cf0606116c23d832304ed023e1d2828b1ace366420b827f0a4e154a046c03105b2051c279831f05ca3bb417482a5050e023c14281e9090a1b52042c32f016d020e298800680b7021404a808500b6037404280c700b6021404680051afa020c0728d7b0b021552072c56b02a1020e02d8d87010635f4042808d000203947398d7a81cb15ac17c408d810a025404640dd9b0609ac6d6408d810a0234063c26b0bc1023602d8d89010a02340728d64811b02341358db31b6235ac1308a5b0a8502366b28d891b0e098452d8554810b023404280c701ba27444bd40dd8216016c0928011097e037465141259aca362460682610b6d037613080dc8217021402d837c81ab159c2e6847d01a9039629e855281bb10ec5f640d785b603d2042c085011b016c4e9408580b62a0c06b805b010a1604155408581ae016c046852f19ee10fc1c480851b3a368c0c180dd0bfe074a06ec5bf13fe0a8467b8d691b4a08d42de8da70b8a092a06bc0d700b62a0a06bc0d705e614dc0bf853d0466031c06e82c10576274414940dd8466274439640d780b6031c23880e2818f031c008852f1929031e02d808d8a5e35ea041cd7d087a361a02dc0c70106016c6d088d10119031e041805b1b4236b406380d719fe000421f893f0aca0d5c1bf833d12860e4460c808912f216d403a40d78106031c0518444818f020c02d8da10b4a023653d8c188107020c02d87131ad1020e389808300b623441838c11006a2e82041c083018e016c6cd808d05aa019c6d88ab719f229ec2c98c12811b02346d8853d0aa636ca046cdb304c2366c1cc843b01b6304c2c98cf88107031c16a8083011a019c08582591a0603d453d8c1c811b020c1cc810b022a0b546828a7b01ea307a041c0c700b60b540418da3011a019c06e408d9b4e098406b4083818e016c04185c50ace325433883810119020e063805b05aa369c0418da501ca33dc21f844f024903966d38261102e0bca063c05b018e1c4c6cd40c7818e016c072805b1b3e056c6e181e102f2172429e82f3046607740e6868d13a2185a0f0cd9f05aa03d40bcc58119f9056e2388d9e821710fc14640e58e26010c16a8d9d0b42090c60880f509f233da06ec2591b49031e02d856d0086031c06e8d9b1b5e36ac6d98da904c20abc2a98e910a7a156407240dd818e010c16a80dd1b4e37146de82af0b022ebc7898d04818f010c16a82cb018e366c6d58db31b5236c41cc85a10bcd031e16a80c71b4e26bc6e740dd8a2209846d180d79d223252063c0830a223692041c26114b611c421d8cf701ea304202dc05b1ae2020c6df856906e20e5c02d8d71010636fc16a8dad018e3724033805b1ae2020c6df8dad018e372429e85531b95020e04180d7042e372a06bc2610106037406b8dc681bb107c7568564810736b40418dc701ba372c1c683db07221f4c67f40dd84c2035e7488c9c810736b416a80830ad617140a88dc9087a116420080ed07b633fa041cdad1b9609840bc8ba90c4a03c418284110889016e02d808301930dc42b48043009e0dac17382e9053614a4028834d0216035c0b140c7887a0f12041c05b015214ba02dc08300b6031c20f8ead0ae9031e16a8dab0ae62e9c312830508223c4c67e40b7805e0c6c1ca40ab8842108c120831b09560e5202dc043010602ac1fa805b016e0f7475686250802108c18280c707d612342d9820a818f36a46d980dd1456169c18d8169043a056a02dc2d5018e15ac24185c5059607840648201034205e412b805b005e15ac21a835707e2048c1904201805e2eb421e845907da1004246838a818f031c10083db075d0806130817909f20f6c5c640c797460fdc6d94083815610540418dab018e010c6da40c79b820b540638dc50ad605446e1828f193500d61d181c7006a26c2063c5530a7a370c21e80c68107010c04140dd9b66181460940c9819230545d281a1136103262d0824304020ac2041c41501560b5417780dd0ad6020c1b982df059e0c44235847281071064226825b03c2020c64c81b50561020e2b5820312422304207828f098a10cc2ef8151019216a404141e183c20ac46d444199b722eac0d082b1886a0d5c24a40dd882a02ac20c80dd194636cc20d84c505620e9206ec2610c0a3a445f68c97074a13e406e4419883236bc1d284f90b61113674881b50325106e6de8681183d10666e686051835105604a82d51d5d0fde0d082b287170bb4776839506de1342055c043191e35bc6b680ab07ee0dcc3128ead080e0c142008d6b1456104422c816919e214dc6ba40ab9ae60e2c0158373083235dc2b580ab059e10546b5441986e635b42d083ff032e090c40c8c0a87ff197c2bd43f5812a12cc31843ad875a19ea1edc03109e50eee1d183ba84870e8c12140a98002027c28f4083810610d44d8848d06ae02a460e403d883600f21e2c5eb0ced0ebe27c8d0486fb)))) (q (q (q (ReplayFast.packedGroup 6 0x12e02580558aae003c28086990685012e00a8a790ad61714134800105d6003c0558501091e3bb41828308806f00dc02583fd00e5012e01b8073004e09ac02a8477002a0014033804a80ab00dc039802704d6005402a80691bb6020c6e94069804e00dc03984f9047501561358005000200542b5815100aa0be46ef4055802a00142b58151009709640254037804e0054037808500aa00dc029c26b13c900de002803700ce01a40078cd1044a296c3de8257091a07cc10c808a806f000421780530a7a020401b808b008602ec0078ccb199a33240ce800b03e6168421a8b7b043a218c1ab808903720592040c091001e332c666881f033a010c4c98cc906c602045bd408f8ace1714001812304810156042802700de09ac00a8641011e015421f87d307d210441f6846f077a1374076800f019503b65728ae308c5023e042802700de13e400785250e26117a042c02701de001400a856b02a201bc13580851c1a01a404781270882171420080ec810b009c0778005002a15ac0a8806f010a01a4047c08f044a1a642218cce81df005403780050ad60544077826b0002003c079c2f9198103be2b5827f0002003c074800b09950216000848305d602ac77682ed06de12840424019803212341c88394804f009c0638a79004e031c41e8504819f19a40b04027804e01cc2d28488810716040418383079a07bc23a8d068107020c2388dfc81070fcc1e68dde80e7016c6b34053801e014a013c027020227bc41e83b880a7332c0578cd0804f009c00a80830a7a172427a805300b601cc0078571019716042cf40738a7a199c067802d025e01cc00380cb01fd033e29e826500ba08b41e4408380a6009c02d801501de1694041852b1cf6044c24680cf04ae19f426481f4810700b40fb808304ae03ca089c4e51d02100c71a40f38ace19a4091865502ce072c34a40ef802a000c20085a507d6123412385090b1103762e285670a720374077816702ca072c0c0805d07ce0862077c5c5049601743344053804e005407785c90a7a13d402d83a501e6004c1f4843f00a6346a077c02700b60e9400a85a501de03ce200800308ce0b5a077c4590c55014e29e8233025e0a4c0ee84310e7a014a039ce7b0a56199c016812f0b5e05341954053825e014c40a4027874a0054077853d0b2200b42d2866701e6022403982bf04ca045c0138271020e12941c2851b07ae0cda079c5a503f903be1d2805b002a169400784e7001e0c640b680131975033e1a48f0e8197198c26b40b7895602da04fc5e301960142029c0ef00b90056029801514f20192029c28b00a501960278dac80a7014c00a8821002a014c29d83e480a7031c00ac0530672005403280530a7e0eac1b380cf08f6027c12880f304ee07f2079c00106a20f5c079834e813f005402980650756033c29f836708f6000408c8091060611941ef8509095a0d3c044838e810f013c6c140658516014a02ac0910abd014e029801504d6015403280871ba209ac2cc81f11965021e00a826b0632003c65e85810a91019602a801504d6016c6bc405580ca0154029806f002a021c1518de2810f0984217849700d21ef40fa81f903fe022c66885c3022610042f64069801e17da032c05500a601bc00a806500d220942c083d880d315bc288844880cb13e40298015012209840328069001e044c1718401099e11a2034c1f503fe19f4265406584c207c463f405580de015400a84f90122180a02bc00b0b59014e032806f002a0474029826b08ee001400082fb00ae0af41bc8925010d015e135849280a7019400a86251d5a12041b9809f00020eb409284d50852015c02985150946079413b81b700d209f2092c3ad0c4a3ab424080010846090418d821106a104760378015023a09ac14e411d80de015400a80650c4a0c140378091082218a208dc00b001e2e2a085c00f19dd01960fe801500de002c03284f9001e132a071c2610cf9031e02d8d8c811b1094046407386d2031a037c05b0201005600a83a50671005600a806f020214f40078cd30aa6329a037c015086e0e9400a806f00e633346688ca7198a19d4130864e80e701bc1d280150202156c6f180730b4a3742037c015020201560078cd2802b016c016801510e629e200ac3a500b600b4071801510e60c64009800b001e0aac2c08582802b1644016812f046614dc1498369002a117403a83b1084a0f3c25c805500dd038e1d2805b005a21cc18c80130016003c07184710b0504060278d9281d310fc1ce87d281bb14e4299408f801e3342037c12f005a205408d8100809f016c0278413121a013c209805b011e303c037805b0826085c0748d8a811f2344027c04f00de042c19c86f5014e023c2b58355181a35fc0e3819504ae0e3425b83911dde16746c086730c42088406e40a78a3227ac30e80a70b7d042e145804f80b6013c48640c7803a074401c404f80b6031c6c5806f009e303c074c1c700b60efc0a58d90809f016c6b38d8d018e362c0748d8f05aa324c03785a501ea18440278d91015e0abc6cb8b9f0b9214f40408d950116103c1bb8920809f0b542b3804f00ce365c0c68d950b8a000c120853514b5020629e85a109fa0c141968a2b0a9605a430c846d0102143a074c2d513be0cc407a80e9082d031e02d806f0216303c06389b08217016c03780431b1e) (ReplayFast.packedGroup 6 0x1962015c2170056025c27b85f5017a00ac04b84f701d610c410f800d16d1025e10b809305a500ae04b84b10056050c00083950722036a0a1c56b0962173423e80ea812f085c2b585cd0a7a174c1348096805700ac1c881428057085c61f84b1066a0e54000802b001a02aa0a1c217187e02f42fe8c66812f173420984b104ea03ac22983cb012e0fba02fc15502ae06bc164403d8126017c225803c811f050c1bd808e82d7093c129815482cf091432240bd8a7202f20adc1cf00290566493820f01690536006801117020e4c5c4404d809a10120a5c17702c1038620281bd01c20ab20a3c08b042905160e1822f033d0506209813d8a7e04de2fd8014802f0b0c00b403d8b9a00f41fd413389b60552097c635053e0862053c927014d049618585fd01fa0e6c5fb41238ace0bc40d886270b0e06142e0411d97fa024c03540a7833e1754053405380a6314208dc33103122474371804d004104660068bb2822f0b6c0498e7a822b25f461e4113801232b2057c363015d04460b484a6821f0c441d8410b8c363972083c15703c60552059c10f02220bb2053c039033e193201bcc03088e31ba017c4830ad600bc175811f014e0dbc059803682030254468833b189903e607c80ff96f600445de40f9801a11e201bc03705d903ce0a08189123a0a2419889df093a0a042f281e681df075420240ed8b463312073c3bf17a903960628ed281bb23445b440ab96de0e945ed406580ca00c425980ab093a0a0c24d810681b3024429740cb8cba095408140c7972e03d45b640c581ce0f0205fc009176902de0a980fb03aa007205ac19902a502ce28580b68157055c0aa849903c6041a053c02f0155028629f8374813f159c2c2409b844a0282022c27f0089026601687008037024400d408b826e002a03ac0750015019620e85d880c705240054015802a002a028c2d502f5013e027802700c9013e02d810100a2013c6d089d3009e0b942b24051833600ea009c3710872004a01dc04f13a5009667c841319e9007e29f853d1c8900661df8d30802701441d3809e8017007c02d800b062e007c009800b001e1c4c5fb40138016003c00f856317e60dcc1748305065e0cb417a8391041620dc33d803a8017003c0098019194a007c53d8019001e002c00f8b7719520dcc174830505ea0e8c656401980320c1c03181fc8033006400f802500c629e418c839b022a182a031c019003e29ec031800f0132026c182845119b1018e53d82fc804b00640538025064a022c18c8013001e14f4168802900c632f2045c01f00320094009808b14f2007c009800f02763302045c08b1c21029e00f8019004a0c6400980a71c3e081471040a7803e006401283250632004c0078029197a08142c0846900c5009616a8019003e029c033800f0049029e0078a7b0133335c1628cd8804b29ec012401984f2003c00980190132006400f80a701e20dcc17482ed060a1004007853b0a8e04fc228845e814f006429d811a813308f41308cc280330b642b581510ad6003c009801f006200640798a78803300c424a800f00160dcc5c4801916fd00960128cd48117385c1dd8e1a804b009466e408985b6031a043c39b0e560cfc1a0406b9ce60cfc740406185b212dc1c68067095d01561d18cd88097149c0d140258776336200fc01f0202007c02a801f004a0ce407882e50166021a012c04b003f00941fe8025003e0d82029c2971cb5007e012801f001e33343028cd280930dcc259821302d6012410540438112390a012c05300c20ce4012805300d60ce4072801305ca376c4d88197008615a409e406b80a6004c1458bb10132376a029c5e900a6007c035860f05ca002c5b8405380d6007c029853f0aa6042a029c025002617a4072800f1362330c17280510369009620984bd13d6060c2df83290c3e031405f802502b203c41f0401f803e0154029801f07f901f619a833880a7007c029806185161382029c0530672007c053806101ca004c6ed809913622ec40cb83791da101862b380b506e205141744053803e0a2c00980439bb60b146ec401f8086007c0804043803e0d84030801f00fa0364029804300a6032c1c0808a81b3025446b40cb801e332c1628ccc818f019c0be407d803e27bc43e807c815f0d7c703408b80162f345ea81c71362052c2c54061803e0404030852f003e01f416c856b02a201140458001036612c4103821b0729022e1358e0b1c1a09ac34c80911a3101f600f83b880c3007c2b585c5096e0e3424a8653079e0f0a00fc0af00d602cc0458409011602cc04383150a7e17c42b5800104ba0e4404580b3018e09240fd8327068a11fc00f807d02e2071c03040c7811602cc27140af8a5e01aa022c00105be0dcc0228352811714fc000856b028e09741d4830103ae18ea044c26b1c1502160048cc48107104c080408186e20364176841d064101d6468801480e719d4130865f0c9501a604a83fa804f104c0374015804e005429f82cd067101560278d708097013c2b240379dda0dbc22a4019887a0fa42008eed07da0c1400c4027806e208c01b8027018e235c02580150a7a17c40028067001e15142968491073221243898a7480970154025801500d2037453c800300020e040a1842108460dec01d80f9011e04cc13280750cc207b42dc40698aae003c2a280af0a59)) (q (ReplayFast.packedGroup 6 0x99c2e280cb0a4e14f404f8ab102c1027e29e81f9005e07040e583d31cca39ac73385cb18c5026604880cb0132060c0bb80b4813300bc15b8175053207e40e282450a7a05840e081f3044a39ac73381ef1cc1024601780a301960202046c0a9009600bc051808181f203ba038c23100e2184a022c2731ba100be0488045011a027c040802f00060bdc694402f813e01142a7808d008a027c6908081005e346c17b8d2907e617cc693408d808a0aaa040c0451a0e09ac2ae4045812a011401780db010213ec04680db008a00bc04c8d3b1a8200540e78d390a4a033469f89271a7a04242d08d2b04860304600409981b6011401780991ab2355c23883391a61026604080db02da005404c8c07077e357204cc1cf1aa6357415780891731023604080db008a00bc6858d111a1a0fcc68a4081805e02040468d4f05ee0052046c0db005e005404682f71a8502360228015039e02641518d63191a03346b089270166023409d8c090183022407740b3805e0ce204ccd4505463552046cd2d054634d2040cd0b1a1a0a8c68b4045818a011202fc09500290116040808d010200bc02f8339008902360418014810301d40178081011a342c68984710a05023617b80c0802f0ae415b82b501660264087808d0206005c43440c18102032c11181cf005e350c6af8d55073205dc082871504ae025464680b31a9e033409d8d61022a0d0405381311125020604a80cb005e020417b8d0b1a26144468640818be6358a022c02f1a5634d415185ba805f02540608081005e012c5ca800908d100be022802f0182039408f810d051634ca08fc015039e03041458d2e821b005406081091a6a012c1fb8b8e8213048431f857e81cb030402580150102039407cc2c7057e06ec08640e58182012c03780e5173209645c940ef820a03ba025c015009617ea072c0330182005404080e501df0a440bb80ee81cb041400a404580de00bc06080811a2e344c6888d150cea343400a81cf1a1e0964684812104da1d2a017c0c10102085c00a856b008a21a4148849d000215ac08f802f009901be06280db082617cc03740db8a7a04da062c09502920052040c0010152020428f40c1813e153c1f180150be6027c2a783e3002a09cc04f8d270a9e0f8c00a8d190c46027c2a7800105f1027e13580110a010226434817702e216aa03cc869002901860bb801480bb0f4403c4003800600160e780748007032c2b3805d000a0254048807502a20304030809f0006022427580c50b1a036c20583e881b70d6c154858d044a026c1d040c59a3a389471181811c39022613582fe80c30174002856702a2024403080da80bb022405c801500c2031416c8067092a0e341a384b701b6017408440db817212541c68391068e16540658567013e039406d8d1d0816116469340db81d2036c71240e5829a0bfa044c0cb00ea030407c80890007000c07240f980ea03040be81af10d208542fd826f0115017602e8267045605d40b0816504de0732062c1a90a3903060d88ed305e205cc0d8891d0181027e0a080f8800701d42b385c5039e000c04481a90362032c062809f124e067c02e812f0caa129434683b30a36109a07cc17d00ea06c406580f881cb039400140c1818216e20bec29100e9032e03a805f80be14a42fd408f82fa032a02fc5670ce2017c133808f056e060e15a80c3842a21a202fc4f50ace19c411182d500ce029c02f897301860afc0ba8245021a02cc0cb818304ae05840e0818e8307159c1f380ca8303111c1ea41018826024c6f685cd039e17ec148817710d2379c29e8197020237ba049c33b080e024c468804d80160a440bb8927009905fe0a1800682fb20dc0d2413388023bb418281f90bae04ca0bdc1431e2505e673d814385b6050a0b8c24f049a11b20a1c52b026d04d6045800b02ee21a414885fb03b60a0429e838702c1048e61d8c3308e230fa08ac115001e002c0bb8291041a0bc40cb80e1028a04762638160822b002c0bb8869020a0bc404588a4820704d4081410797f6004461f40cf801617140e78123014e05dc434808b0572069c00b80ce80272fbc5fa812517e5003e0758c610026003c13985fb189a14f4636847118e503ae617800f00560bdc63a401398b2003c0098c6101d6024c29740eb802631842098c4d180a03ac18485f318e503ae08a83050c4a05dc05ec08b00c9004e00980d91809004e009800f809e003c5fc40138026313427c8114802704542bf812100260c740b4830518da31ac5158c6480cb03841484049896600c404a833b047e0124032403d860e024c2e68047083a00f4286833b12f612d405e815709360a0c1a48102817b11f42b38ed5093a1a540838656805702f40058413005617340bb81cf0bf60a444348c470a7a065c62780eb020307e42e889470802064402381c1012609ec0b040eb8826040205ec4130cb200ae04b80eb18de002c05e802b023a2db4111803f18d10476075800917ed03ae05e8713005502f600581cf0d1200ac2e68399017a17f40088bf4817b30fc55b811c805700ac62d800b0286315405e802b184a2fcc0b880eb0056315c005801102a630cc0cb8561080d050e0158bf3001605c4178814282e305dc005414380122d92075c02b17e6002c62c8203047210044a380bd839e314a04bc5f3001500ae209802b042e) (ReplayFast.packedGroup 6 0x240248cd88063014416d805b1772006405180c7011200c453d8bd880b701fc02d8c2d14f601146f9405b85b6018a02bc05100b600cc02b40518022376c0118e2d05b6006402880d718750146003807100622f1c1318e16802704cc2ed4011860e00440068be300ea05dc0a984e901b90046006805100260b7416d8011170a1a042c783cd00be00045b2401380860114008801280a3003401182db00a237e45f080639e260062028c00d00460b6c0288bb71bf601840d68c2a80a3006416e80230022137c08b80450027004c2fe403380fe002a012cdd1060e0462011c025006601d4011817705e2011e0ef84d88073234404b403380ea05dc012807505e213aa012c0750446024c0128046804701d42e682db006600940bb82f110d20414033808d042a008c24f84a9049e06fc034402582ee0bc416d800710d204140a38177004900ce16d800702ee0bc403380cf006600960a980fb02aa05140b0803700da026200cc07500a200640408074803301d42f98075039e0064012863d00e900960128075004e05dc02381df000638da013c00d17ca2fa4148830b032e26c407e8090804b019401380250072104c0318bbd008f024c16d81770bf6183429e8023008d01ae209806b05ee3952035c41305ee0efc72d4063804a01460bb860d05b6001c1488041003a05ac0374039860e009c2098bd5179a0b7401282db039e00041da8b63073e18145eb8003014e02ec04f4025804e0094209800b173e01fc4864027801a009a01bc1c9039600e2019c5cd02ee073c148892701c201bc202807b025202dc0f6842c804f104c0128027006600642f9863d1c1900ce01b85cd00660b6c04980470be6008e0bb800710d209ec342802302c100de01b802505ee020a01bc025082636642fd8019082614f403a80370c7a397a01bc2f700e900d60068e00804b23440314019804a006401a8d3d00be00da01ac019004a348c69e80450c71009600c8413006a34ac012805f02ee011405e40258032104c01a8d2b07c60094005804500f62e3c0718d34806b019400c82db00020c1c6008035172100de02280c90269006603a80510bf614f40068019082601ac185821f01fa05742698043006d01ae03a81770c1a073c00c806b1aa10146028801900ea17ec29482f7010e34a404a802a80a302a4049807502ee21a4082827b042a25cc0b082b700a20732054c5f300e90066209807505b60bdc69a8001000634cc00c8bfe80ab37846ee83ff1bb1004e16e812500aa004a053cbd3090e2f5204fc0f7131e02bc5e9835d177900060008f04813b00040bf40998002059a04ac00104dd024600080aa80d7000403540878002021a046c00101a90226000887280ff000441e40518002014203dc0010c5901c60008eba808f0004023406f80021992032c0010a5d01860008e7a80bf00041d2404d80020272025c00101a1001e0008006808b00040784043800205e2017c92700fd007e0158550802f0edc000c01f07c600541398045005e0004025801f07c6024400a814900de04e404d8cc88003007c1f18015002e011400f802f00020634025805f0086000c7284043802e00bc00080430146032c493806508020bb4030804c80cb00bc093801e80bf005c022801f005e00040c682250882010c025831307d207cc30c840103f202241048e56802f0004021808d0096007c02283e3005e396c00a80171caa02cc04440178096023401780a30086007c1f18015008a00040c68e5d124e02a411180a7002e05dc03240018002012c046801f07c600542f98e5e8003012c00f83e30002036c72c400180be00042f9804b0006394a000c045008602240fc81f504ae01c42fd85270a5219542d0804b000219cc12a836d0b2e07041c8807b038e313a038c045008602240fc81f3043a16842e4801f00860f8c29e85230b9e01c2021c04b003e09ac1f18015008617cc70640438096007c135808d1c1e01141f1802f088206341e98313024e010c0fc861908020822046c01f07c6005417b80448113055c0aa81970221012e046801f07c60054022826b005e00042fd88690a4e14f40fc808901d238d42c08e1a808b011400f83e30122005402582731bcd012e017801f09f2012a048c01f07c6056a025c045003e09ac1f1815b1bad0116025801f04d603146b28045005e007c21f82ef04d6012c5608ac3018a359400087d307d210441f68305061a0c3c25d84dd025217ec28380d30a4e14f41e380b1015a03a40968ddf044e04aa046c02f09f2007a025c01f011a007c1f1801504e6007c1f180911bc6012c2fc8ca68123007c1f18015012217cc6f7801f07c60a8c6f880cb02da37a2048c01f07c604f2046c4f9005d02261e9802e80c300bc05180c0803f02540448061027a379400a802f02a605540fc809107a6007a038c02f014601c2044c02f0132005405185fb10d20a4429e81f9032e027c0468df71362309c04480be813f00bc65583d319cd026600a81cf01b6026404f8e64816707e41e9409f802a073c6fa863d005d026606d809f013200bc10f84470022123a04fc13d01323794008842a8133375400a802f0bf621a429e81f907a63892046c5f3011902460a7816502be058a046c08d012200bc434829103f2065c1e982b31cd902460bb8091013205640e78155013e05941508162813f))) (q (q (ReplayFast.packedGroup 5 0xa5411b81c106b22efa016c001048600966198019828603d2007c00b000a17cc0078e111c26386c70c818d1a35003e0228080801b00ec001c601000605dc02384ea8003002c00a802300022ecc00682f717ad0006005800f003200046f280131bd6308c00185ef1be100660328084801f006400081cf02ee17ec14885dd0a4e06a4130816f001a396c04a8115052e0d5c2c2400d80060006005800d1c7e008c5e980651c7200041ab80af05d20bb415184810c6639540bb85fb0bba0cb430685270a7a095c0474001801a003c70382d5000200947278065052e38e2007c00d004600fa006c00f0d4e003c01180ff005a003c00685dd00621662016c00f0046019401a8bcc801f019401180ed001e00b4018c00b0bf605b429e8615055e3962016c2d5004600040738b62801f002c0118065001e00b4032803107ee38f2018c1a1005a0b541b180010566014a016c023005a03cc6f3402d80462ecc0328de3055e37aa015c405005301041484025822a3122011c029013900660058065002a050c0038291032e38ec4d8802d1885004e0a18000802331ec00d8cc0801f2f345e782a317ad002e0028023001e104c0098de90016006416d80750092000471c8c49002201aa009c0230826003c0058093004a37ac7238e57007200c403a8e591cb6122c30d801300ed0096209800f0016024c0128de71c92006401c8e4b00e600cc72640258b42009400c802b0067035c008402b8126104c01c80750056065c0a9815702d207e42a680770216397a015c41305b626c40c9826100023142012c5a10126104c6f68025020237c432f83ff12a215e2012c4131ace00cc2bb400b801e104c012800f0046104c16d800b00c200ac01f8e068057003c20982db0016018401e802b00622f541fb8e5a807b104c702800d17a100ae20982db00c203fc2d0841303420abc1fb857d06ca383c03d8e008017003c00580310056008c20982db007a381c038803f801a2f4a01ec1c708260b6c1df8359017201c45e64031801e008c2098e4f0072396401f80b91c75002e00784130062396c13085dd001500c6007803104c2008c20980770c0a07e462482fb0326210c02740318046104c72a8c5113620efc0d08e3d008a2f5a008c00b007200f2007c03111a2003c01587dd086225ea007c8d1001617cc46880310022008c16d800f0126015c6108c3918820fdc0388b60801f2344018801100a2008c02b8c21001e041c61c80731881015e0e383a30c6d0146468800b060e024c0118291093a21a2018c031022600c4028809305b6006402b806501ea008c62b802b01d631a40ec8c7080af015c028803114f6) (ReplayFast.packedGroup 4 0x75406f816100b20ccc052805c800f17cc00480070116041406140078286001c0bb8017001a00a4010400d8286001c0148177003a073c082816b001a171a004c143000e05dc0e78927005e09cc148853d001202d40208021001b1014005822f02c2013419982a70a1a1184025400984e60004017853d039e002c28b82e1004d0016002800b00460bfa002c03b001a00140048cbb001e31ec03e80010b0232f2007c00b0146003c000801107f205b4661400f8016003c660816d0452330a007c2f3038207bc65e4009807600340078005003600240bb85368013002400c8005066a048a004c005027600240bd8bc8801f00ec2f9803b001a0014007858d003701f4000400f807600340028335001e0ce40008005066a050c04080610e56007a007c00f1bc238dc04d8d28801f00ec006825f000b019470b801b001e00140328e15004a00b470d4025801638447098541043a08940508d1b00020eec012401b800a375c6ec801b1bb500b629e802e8037168413980010486004c610400f801e00146e98dd91bba006c6838dd7005a14fc6ed80450b422ec40d089b100aa0b34610402d8016375400081ab027d006e0058dd71baa01145d8835903820bcc6ef8295000213c410e814a801f003c06c800f000a384c70c8e151c2e1684016801b1c36)) (q (ReplayFast.packedGroup 2 0x8bc0a28199001e0f6c006400f801e30ac6148c2d0d0e2d7a007c9b112862ee41b18dfa801b30944d88df28013002c00a8869048a002c00a829102ee03840058015011205dc0154007843a2584002c00b00f1000e01d80050006001c02180f9000e010c02f8339000605dc0e78081020a0a4405b80370376) (ReplayFast.packedGroup 1 0x750292000c00580150522002c00a8005029e065c08e801300160054139800b002a0004003811b10d20a4412281970012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29743 : (runProg 6 (evenMask 217) (s29743,get4 s29743 0) p29743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h53 h57 h68 h74 h77 h83 h85 h89 h114 h119 h126
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u67 := (R u83 (R u68 (R u65 Z117 65) 68) 83)
  have u4 := (R u68 Z141 68)
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s29743 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z5266 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1316,Z5946,Z1316,Z1316⟩,⟨Z2136,Z7060,Z2136,Z2136⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7733,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z357,(R Z5486 u126 126),Z357,Z357⟩,⟨(R u96 Z1556 96),Z6276,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),(R Z7181 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3229⟩,⟨⟨(R u77 Z666 77),Z5642,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R Z1815 u67 67),Z6572,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u48 Z2460 48),Z7317,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3620⟩,⟨⟨(R u83 Z1024 83),Z5779,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1969,(R Z6911 u74 74),Z1969,Z1969⟩,⟨Z2770,Z7526,Z2770,Z2770⟩,Z4898⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5337,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1370,(R Z6088 u119 119),Z1370,Z1370⟩,⟨Z2176,(R Z7118 u89 89),Z2176,Z2176⟩,⟨Z3060,(R Z7750 u119 119),Z3060,Z3060⟩⟩,⟨⟨(R u2 Z479 2),Z5526,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1603 96),Z6374,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2329,(R Z7213 u74 74),Z2329,Z2329⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z742,Z5694,Z742,Z742⟩,⟨Z1850,(R Z6616 u119 119),Z1850,Z1850⟩,⟨(R u112 Z2484 112),Z7357,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3759⟩,⟨⟨(R u21 Z1105 21),(R Z5812 u126 126),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1995,Z6951,Z1995,Z1995⟩,⟨Z2841,(R Z7542 u119 119),Z2841,Z2841⟩,Z4971⟩⟩,⟨⟨⟨Z276,Z5394,Z276,Z276⟩,⟨(R u32 Z1431 32),Z6148,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,Z7136,Z2205,Z2205⟩,⟨Z3105,(R Z7778 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z550,Z5560,Z550,Z550⟩,⟨(R u96 Z1649 96),(R Z6493 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),(R Z7255 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5727,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6668,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2628,Z7375,Z2628,Z2628⟩,Z3862⟩,⟨⟨Z1148,Z5842,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z6994,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2891 u119 119),Z7558,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z5061⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5436,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u21 Z1484 21),(R Z6204 u74 74),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2236,Z7155,Z2236,Z2236⟩,⟨Z3164,Z7801,Z3164,Z3164⟩⟩,⟨⟨(R Z614 u74 74),(R Z5582 u126 126),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u2 Z1727 2),Z6536,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2405 48),(R Z7273 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3515⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5749,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1932,Z6891,Z1932,Z1932⟩,⟨(R Z2677 u114 114),Z7396,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z4720⟩,⟨⟨(R u96 Z1236 96),Z5863,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),Z7022,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7696 u89 89),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5299,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1330,(R Z6034 u74 74),Z1330,Z1330⟩,⟨Z2142,Z7067,Z2142,Z2142⟩,⟨Z3035,(R Z7737 u119 119),Z3035,Z3035⟩⟩,⟨⟨(R u68 Z380 68),Z5498,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1574 32),Z6288,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2286 112),(R Z7185 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3235⟩,⟨⟨(R u77 Z670 77),(R Z5648 u126 126),(R u77 Z670 77),(R u77 Z670 77)⟩,⟨Z1820,(R Z6585 u119 119),Z1820,Z1820⟩,⟨(R u112 Z2472 112),(R Z7344 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3656⟩,⟨⟨(R u68 Z1031 68),(R Z5786 u126 126),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1973,(R Z6915 u74 74),Z1973,Z1973⟩,⟨(R Z2783 u114 114),Z7530,(R Z2783 u114 114),(R Z2783 u114 114)⟩,(R Z4903 u126 126)⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5367,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R Z1385 u19 19),(R Z6102 u74 74),(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R Z2185 u74 74),(R Z7122 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3068,Z7757,Z3068,Z3068⟩⟩,⟨⟨Z522,Z5536,Z522,Z522⟩,⟨(R u96 Z1607 96),Z6380,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2333,(R (R Z7240 u74 74) u89 89),Z2333,Z2333⟩,Z3333⟩,⟨⟨(R Z747 u13 13),Z5701,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u68 Z1854 68),Z6632,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2512 113),Z7361,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3763⟩,⟨⟨Z1134,(R Z5816 u126 126),Z1134,Z1134⟩,⟨Z2014,(R Z6955 u119 119),Z2014,Z2014⟩,⟨Z2847,Z7546,Z2847,Z2847⟩,Z5001⟩⟩,⟨⟨⟨Z287,Z5408,Z287,Z287⟩,⟨(R u96 Z1445 96),Z6164,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,Z7140,Z2217,Z2217⟩,⟨Z3121,Z7784,Z3121,Z3121⟩⟩,⟨⟨(R Z559 u67 67),(R Z5564 u126 126),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1653 96),(R Z6504 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2362 48),(R Z7259 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3451⟩,⟨⟨Z883,Z5734,Z883,Z883⟩,⟨Z1905,Z6684,Z1905,Z1905⟩,⟨Z2648,(R Z7379 u119 119),Z2648,Z2648⟩,Z3874⟩,⟨⟨(R u83 Z1180 83),(R Z5850 u126 126),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u48 Z2047 48),Z6999,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2930 113),(R Z7562 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5098⟩⟩,⟨⟨⟨Z335,Z5453,Z335,Z335⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6217 u74 74) u119 119),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2240,(R Z7163 u119 119),Z2240,Z2240⟩,⟨Z3175,(R Z7827 u119 119),Z3175,Z3175⟩⟩,⟨⟨(R u77 Z650 77),(R Z5586 u126 126),(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6541,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2410 48),(R Z7277 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3566⟩,⟨⟨Z989,Z5757,Z989,Z989⟩,⟨Z1950,Z6895,Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z7514 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4767⟩,⟨⟨(R u96 Z1244 96),Z5867,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7032 u119 119),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R Z2994 u114 114) u126 126),(R Z7700 u89 89),(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩,(R Z5185 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5309,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6048,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2153,Z7087,Z2153,Z2153⟩,⟨Z3048,Z7741,Z3048,Z3048⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),(R Z5504 u126 126),(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u32 Z1578 32),Z6362,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2306,(R Z7205 u74 74),Z2306,Z2306⟩,Z3260⟩,⟨⟨(R Z694 u13 13),Z5658,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1832,Z6592,Z1832,Z1832⟩,⟨(R u112 Z2476 112),(R Z7348 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3677⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z5794 u126 126),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1977,Z6924,Z1977,Z1977⟩,⟨Z2796,Z7534,Z2796,Z2796⟩,Z4920⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5373,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u83 Z1404 83),Z6116,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2189,Z7128,Z2189,Z2189⟩,⟨Z3077,Z7762,Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5541,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1636 32),(R Z6387 u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2338,(R (R Z7246 u74 74) u89 89),Z2338,Z2338⟩,Z3341⟩,⟨⟨(R u77 Z764 77),Z5706,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u68 Z1860 68),(R Z6639 u119 119),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2518 113),Z7365,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3829⟩,⟨⟨Z1140,(R Z5830 u126 126),Z1140,Z1140⟩,⟨(R Z2024 u119 119),(R Z6982 u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2864,Z7550,Z2864,Z2864⟩,Z5035⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5414,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1452 96),(R Z6178 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,Z7144,Z2226,Z2226⟩,⟨Z3147,Z7788,Z3147,Z3147⟩⟩,⟨⟨(R Z564 u67 67),Z5573,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1657 96),(R Z6512 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2376 112),(R Z7263 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3456⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5740,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1920,(R Z6696 u119 119),Z1920,Z1920⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7384 u119 119),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3880⟩,⟨⟨(R u32 Z1215 32),(R Z5855 u126 126),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),Z7003,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,(R Z7688 u89 89),Z2946,Z2946⟩,Z5132⟩⟩,⟨⟨⟨Z346,Z5472,Z346,Z346⟩,⟨(R u32 Z1531 32),(R Z6232 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2254 48),(R Z7169 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3184⟩,⟨⟨(R u77 Z656 77),Z5607,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1770,Z6552,Z1770,Z1770⟩,⟨(R u112 Z2430 112),(R Z7309 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3591⟩,⟨⟨(R Z1015 u4 4),Z5764,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1956,Z6900,Z1956,Z1956⟩,⟨Z2748,(R (R Z7518 u89 89) u119 119),Z2748,Z2748⟩,Z4812⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z5871 u126 126),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2112,(R Z7044 u74 74),Z2112,Z2112⟩,⟨Z2999,(R Z7704 u89 89),Z2999,Z2999⟩,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5332,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R (R Z1358 u74 74) u89 89),Z6072,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2162,(R Z7091 u119 119),Z2162,Z2162⟩,⟨Z3052,Z7745,Z3052,Z3052⟩⟩,⟨⟨Z471,(R Z5508 u126 126),Z471,Z471⟩,⟨(R u32 Z1582 32),Z6368,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2318 u13 13),(R Z7209 u74 74),(R Z2318 u13 13),(R Z2318 u13 13)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u77 Z706 77),Z5679,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1845,Z6604,Z1845,Z1845⟩,⟨(R u112 Z2480 112),Z7353,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3735⟩,⟨⟨(R u21 Z1099 21),Z5803,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1989,Z6930,Z1989,Z1989⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7538,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4943⟩⟩,⟨⟨⟨Z262,Z5381,Z262,Z262⟩,⟨(R u32 Z1418 32),Z6134,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2201,Z7132,Z2201,Z2201⟩,⟨Z3092,Z7771,Z3092,Z3092⟩⟩,⟨⟨Z542,Z5550,Z542,Z542⟩,⟨(R u96 Z1645 96),Z6392,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2342,(R Z7251 u74 74),Z2342,Z2342⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5720,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6652,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z7371,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3858⟩,⟨⟨(R Z1144 u85 85),Z5834,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2028 u119 119),(R (R Z6988 u89 89) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2879,Z7554,Z2879,Z2879⟩,Z5053⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5427,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u21 Z1471 21),(R Z6194 u74 74),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2230,Z7149,Z2230,Z2230⟩,⟨(R Z3155 u126 126),(R Z7792 u119 119),(R Z3155 u126 126),(R Z3155 u126 126)⟩⟩,⟨⟨Z588,Z5578,Z588,Z588⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6524 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2401,(R (R Z7268 u74 74) u119 119),Z2401,Z2401⟩,Z3467⟩,⟨⟨(R u83 Z967 83),Z5744,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1927,Z6712,Z1927,Z1927⟩,⟨Z2672,Z7390,Z2672,Z2672⟩,Z3886⟩,⟨⟨(R u32 Z1221 32),Z5859,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),(R Z7012 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,(R Z7692 u89 89),Z2965,Z2965⟩,Z5156⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5478,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1535 32),Z6260,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),(R (R Z7177 u74 74) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3224⟩,⟨⟨(R u77 Z660 77),Z5624,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6560,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2435 112),Z7313,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3616⟩,⟨⟨(R u83 Z1019 83),Z5775,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1960,(R Z6907 u74 74),Z1960,Z1960⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7522,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4858⟩,⟨⟨Z1307,Z5930,Z1307,Z1307⟩,⟨Z2121,(R Z7050 u74 74),Z2121,Z2121⟩,⟨Z3018,(R Z7718 u89 89),Z3018,Z3018⟩,Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5276,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1317,Z5950,Z1317,Z1317⟩,⟨Z2138,(R Z7064 u119 119),Z2138,Z2138⟩,⟨Z3030,Z7734,Z3030,Z3030⟩⟩,⟨⟨Z377,Z5487,Z377,Z377⟩,⟨(R u96 Z1557 96),(R Z6278 u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),(R Z7182 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3232⟩,⟨⟨(R u77 Z667 77),Z5643,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R Z1817 u67 67),Z6576,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u48 Z2462 48),Z7318,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3652⟩,⟨⟨(R u83 (R u68 Z1025 68) 83),Z5783,(R u83 (R u68 Z1025 68) 83),(R u83 (R u68 Z1025 68) 83)⟩,⟨Z1970,(R Z6912 u74 74),Z1970,Z1970⟩,⟨Z2776,(R Z7527 u119 119),Z2776,Z2776⟩,(R Z4899 u126 126)⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),(R Z5338 u126 126),(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1373,Z6092,Z1373,Z1373⟩,⟨Z2179,(R Z7119 u89 89),Z2179,Z2179⟩,⟨Z3061,Z7751,Z3061,Z3061⟩⟩,⟨⟨Z512,Z5529,Z512,Z512⟩,⟨(R u96 Z1604 96),Z6375,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2330 77),(R Z7214 u74 74),(R u77 Z2330 77),(R u77 Z2330 77)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z743,(R Z5696 u126 126),Z743,Z743⟩,⟨(R u68 Z1851 68),Z6620,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2485 112),(R Z7358 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3760⟩,⟨⟨Z1114,Z5813,Z1114,Z1114⟩,⟨Z1996,Z6952,Z1996,Z1996⟩,⟨Z2843,Z7543,Z2843,Z2843⟩,Z4982⟩⟩,⟨⟨⟨Z277,Z5404,Z277,Z277⟩,⟨(R u32 Z1432 32),Z6152,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2206,Z7137,Z2206,Z2206⟩,⟨Z3108,Z7779,Z3108,Z3108⟩⟩,⟨⟨Z551,Z5561,Z551,Z551⟩,⟨(R u96 Z1650 96),(R Z6495 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2359 48),(R Z7256 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5728,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1899,Z6672,Z1899,Z1899⟩,⟨Z2645,Z7376,Z2645,Z2645⟩,Z3863⟩,⟨⟨(R u21 Z1152 21),Z5847,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2041 48),Z6995,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2921 113),Z7559,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5067⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5439,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R Z1489 u13 13),(R Z6208 u74 74),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2237,Z7156,Z2237,Z2237⟩,⟨Z3165,(R Z7819 u119 119),Z3165,Z3165⟩⟩,⟨⟨(R u77 Z645 77),Z5583,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6537,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),(R (R Z7274 u74 74) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3528⟩,⟨⟨(R u83 (R (R Z985 u67 67) u81 81) 83),(R Z5750 u126 126),(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨Z1934,Z6892,Z1934,Z1934⟩,⟨(R Z2678 u114 114),Z7397,(R Z2678 u114 114),(R Z2678 u114 114)⟩,(R Z4724 u126 126)⟩,⟨⟨(R u96 Z1238 96),(R Z5864 u126 126),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,(R Z7023 u119 119),Z2083,Z2083⟩,⟨Z2982,(R Z7697 u89 89),Z2982,Z2982⟩,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z5301 u126 126),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1333,(R Z6036 u74 74),Z1333,Z1333⟩,⟨Z2144,(R Z7084 u89 89),Z2144,Z2144⟩,⟨Z3041,Z7738,Z3041,Z3041⟩⟩,⟨⟨(R u68 Z385 68),Z5499,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1575 32),Z6292,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2287 112),(R Z7186 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3249⟩,⟨⟨Z671,Z5649,Z671,Z671⟩,⟨Z1821,(R Z6586 u119 119),Z1821,Z1821⟩,⟨(R u112 Z2473 112),(R Z7345 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3658⟩,⟨⟨(R u21 Z1044 21),Z5787,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1974,(R Z6916 u74 74),Z1974,Z1974⟩,⟨(R (R Z2785 u114 114) u126 126),Z7531,(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩,Z4904⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5368,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u83 Z1394 83),(R Z6104 u74 74),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R Z2186 u74 74),(R Z7123 u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3073,Z7758,Z3073,Z3073⟩⟩,⟨⟨Z531,Z5537,Z531,Z531⟩,⟨(R u96 Z1608 96),Z6384,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2335,(R (R Z7241 u74 74) u89 89),Z2335,Z2335⟩,Z3335⟩,⟨⟨(R Z748 u13 13),Z5702,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1856,Z6636,Z1856,Z1856⟩,⟨(R u113 Z2513 113),Z7362,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3764⟩,⟨⟨Z1137,Z5824,Z1137,Z1137⟩,⟨Z2016,Z6956,Z2016,Z2016⟩,⟨Z2852,Z7547,Z2852,Z2852⟩,Z5025⟩⟩,⟨⟨⟨Z288,Z5409,Z288,Z288⟩,⟨(R u96 Z1446 96),Z6168,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2219,(R Z7141 u119 119),Z2219,Z2219⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7785,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z560 u67 67),Z5565,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1654 96),(R Z6505 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2363 48),(R Z7260 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3452⟩,⟨⟨(R u2 Z900 2),Z5737,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1911,Z6688,Z1911,Z1911⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7380,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3875⟩,⟨⟨(R u83 Z1191 83),Z5851,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u48 Z2048 48),Z7000,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2933 113),(R Z7563 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z5101⟩⟩,⟨⟨⟨Z336,(R Z5462 u126 126),Z336,Z336⟩,⟨(R u32 Z1520 32),(R (R Z6220 u74 74) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2241,Z7164,Z2241,Z2241⟩,⟨Z3176,(R Z7828 u119 119),Z3176,Z3176⟩⟩,⟨⟨(R u77 Z651 77),Z5597,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6543,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2411 48),(R (R Z7279 u74 74) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3578⟩,⟨⟨Z1002,Z5758,Z1002,Z1002⟩,⟨Z1951,Z6896,Z1951,Z1951⟩,⟨(R u113 Z2724 113),(R Z7515 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4783⟩,⟨⟨(R u96 Z1245 96),(R Z5868 u126 126),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7037 u74 74),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2996 u114 114),(R (R Z7701 u89 89) u119 119),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z5310 u126 126),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1355 u89 89),Z6062,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2154,Z7088,Z2154,Z2154⟩,⟨Z3049,Z7742,Z3049,Z3049⟩⟩,⟨⟨(R u65 Z447 65),Z5505,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1579 32),Z6363,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2307,(R Z7206 u74 74),Z2307,Z2307⟩,(R Z3261 u119 119)⟩,⟨⟨(R Z695 u13 13),(R Z5661 u126 126),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R Z1840 u4 4),Z6594,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2477 112),(R (R Z7349 u89 89) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3707⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5795,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1978,Z6925,Z1978,Z1978⟩,⟨Z2797,(R Z7535 u119 119),Z2797,Z2797⟩,Z4926⟩⟩,⟨⟨⟨Z247,Z5374,Z247,Z247⟩,⟨(R u83 Z1406 83),(R Z6128 u89 89),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2191,Z7129,Z2191,Z2191⟩,⟨Z3078,(R Z7763 u119 119),Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5543,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1642 32),(R Z6388 u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u77 Z2339 77),(R Z7248 u74 74),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3392⟩,⟨⟨(R u77 Z765 77),(R Z5707 u126 126),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1865,(R Z6640 u119 119),Z1865,Z1865⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z7366 u119 119),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z3830⟩,⟨⟨Z1141,Z5831,Z1141,Z1141⟩,⟨Z2025,(R Z6983 u89 89),Z2025,Z2025⟩,⟨Z2865,Z7551,Z2865,Z2865⟩,(R Z5045 u126 126)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z5417 u126 126),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1456 96),(R Z6179 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2227,Z7146,Z2227,Z2227⟩,⟨(R Z3152 u126 126),Z7789,(R Z3152 u126 126),(R Z3152 u126 126)⟩⟩,⟨⟨Z565,Z5574,Z565,Z565⟩,⟨(R u96 Z1658 96),(R Z6516 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),(R Z7264 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3460⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z5741 u126 126),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1922,(R Z6700 u119 119),Z1922,Z1922⟩,⟨Z2659,Z7386,Z2659,Z2659⟩,Z3881⟩,⟨⟨(R u32 Z1216 32),Z5856,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),Z7004,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,(R Z7689 u89 89),Z2958,Z2958⟩,Z5137⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5473,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1532 32),Z6240,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),Z7170,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3211⟩,⟨⟨(R u77 Z657 77),Z5608,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6553 u119 119),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2432 112),Z7310,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3593⟩,⟨⟨(R u83 Z1016 83),Z5765,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1957,(R Z6901 u74 74),Z1957,Z1957⟩,⟨Z2749,(R Z7519 u89 89),Z2749,Z2749⟩,Z4818⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z5872 u126 126),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2113,(R Z7045 u74 74),Z2113,Z2113⟩,⟨Z3005,(R (R Z7708 u89 89) u119 119),Z3005,Z3005⟩,(R Z5192 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5334,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1359 u74 74),Z6076,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2164,Z7092,Z2164,Z2164⟩,⟨Z3054,Z7746,Z3054,Z3054⟩⟩,⟨⟨Z472,Z5514,Z472,Z472⟩,⟨(R u96 Z1599 96),Z6370,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2319 u13 13),(R Z7210 u74 74),(R Z2319 u13 13),(R Z2319 u13 13)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z723 u74 74),Z5681,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1846,Z6608,Z1846,Z1846⟩,⟨(R u112 Z2481 112),Z7354,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3738⟩,⟨⟨(R u21 Z1101 21),Z5807,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1990,(R Z6948 u89 89),Z1990,Z1990⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7539,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4957⟩⟩,⟨⟨⟨Z263,Z5389,Z263,Z263⟩,⟨(R u32 Z1419 32),Z6136,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2202,(R Z7133 u119 119),Z2202,Z2202⟩,⟨Z3093,(R Z7772 u119 119),Z3093,Z3093⟩⟩,⟨⟨Z544,Z5555,Z544,Z544⟩,⟨(R u96 Z1646 96),Z6396,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2349 48),(R Z7252 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5722,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6656,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u113 Z2615 113),Z7372,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3859⟩,⟨⟨(R Z1145 u85 85),Z5836,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2029 u119 119),(R Z6989 u89 89),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2887 u119 119),Z7555,(R Z2887 u119 119),(R Z2887 u119 119)⟩,(R Z5054 u126 126)⟩⟩,⟨⟨⟨Z300,(R Z5429 u126 126),Z300,Z300⟩,⟨(R u21 Z1477 21),(R Z6196 u74 74),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2232,Z7150,Z2232,Z2232⟩,⟨(R Z3156 u126 126),(R Z7793 u119 119),(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨(R Z590 u4 4),(R Z5579 u126 126),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6528 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2402 48),(R Z7269 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3510⟩,⟨⟨(R u83 Z969 83),Z5746,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1929,(R Z6884 u74 74),Z1929,Z1929⟩,⟨Z2673,(R Z7392 u119 119),Z2673,Z2673⟩,Z4512⟩,⟨⟨(R u96 Z1229 96),(R Z5860 u126 126),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),Z7014,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7693 u89 89) u119 119),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,(R Z5163 u126 126)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z5479 u126 126),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1546 96),Z6264,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),(R Z7178 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3225⟩,⟨⟨(R u77 Z663 77),Z5628,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨Z1796,Z6564,Z1796,Z1796⟩,⟨(R u112 Z2436 112),Z7314,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3617⟩,⟨⟨(R u83 (R u68 Z1021 68) 83),Z5776,(R u83 (R u68 Z1021 68) 83),(R u83 (R u68 Z1021 68) 83)⟩,⟨Z1962,(R Z6908 u74 74),Z1962,Z1962⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7523,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4875⟩,⟨⟨Z1311,Z5934,Z1311,Z1311⟩,⟨Z2133,(R Z7051 u74 74),Z2133,Z2133⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z7723 u89 89) u119 119),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z5284,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1327,Z6029,Z1327,Z1327⟩,⟨Z2139,Z7065,Z2139,Z2139⟩,⟨Z3031,Z7735,Z3031,Z3031⟩⟩,⟨⟨(R Z378 u4 4),Z5493,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1559 96),(R Z6280 u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),(R Z7183 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3233⟩,⟨⟨(R u77 Z668 77),(R Z5645 u126 126),(R u77 Z668 77),(R u77 Z668 77)⟩,⟨Z1818,Z6580,Z1818,Z1818⟩,⟨(R u48 Z2465 48),Z7319,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3653⟩,⟨⟨(R u68 Z1027 68),(R Z5784 u126 126),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1971,(R (R Z6913 u74 74) u119 119),Z1971,Z1971⟩,⟨(R (R Z2781 u114 114) u126 126),Z7528,(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩,Z4900⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5339,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1376,Z6096,Z1376,Z1376⟩,⟨Z2183,(R Z7120 u89 89),Z2183,Z2183⟩,⟨Z3066,Z7752,Z3066,Z3066⟩⟩,⟨⟨Z518,Z5531,Z518,Z518⟩,⟨(R u96 Z1605 96),Z6376,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2331 77),(R (R Z7238 u74 74) u89 89),(R u77 Z2331 77),(R u77 Z2331 77)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z745 u13 13),Z5697,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1852,Z6624,Z1852,Z1852⟩,⟨(R u112 Z2487 112),Z7359,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3761⟩,⟨⟨Z1121,(R Z5814 u126 126),Z1121,Z1121⟩,⟨Z2004,Z6953,Z2004,Z2004⟩,⟨Z2844,Z7544,Z2844,Z2844⟩,Z4996⟩⟩,⟨⟨⟨Z282,Z5405,Z282,Z282⟩,⟨(R u96 Z1440 96),(R Z6156 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2208,Z7138,Z2208,Z2208⟩,⟨Z3109,Z7780,Z3109,Z3109⟩⟩,⟨⟨Z554,Z5562,Z554,Z554⟩,⟨(R u96 Z1651 96),(R Z6496 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2360 48),(R Z7257 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5730 u126 126),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1900,(R Z6676 u119 119),Z1900,Z1900⟩,⟨Z2646,Z7377,Z2646,Z2646⟩,Z3864⟩,⟨⟨(R u21 Z1163 21),(R Z5848 u126 126),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2044 48),Z6996,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2924 113),Z7560,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5072⟩⟩,⟨⟨⟨Z329,Z5440,Z329,Z329⟩,⟨(R u77 Z1502 77),(R Z6212 u74 74),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2238,Z7160,Z2238,Z2238⟩,⟨Z3166,Z7821,Z3166,Z3166⟩⟩,⟨⟨(R u77 Z647 77),(R Z5584 u126 126),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1749,Z6539,Z1749,Z1749⟩,⟨(R u48 Z2408 48),(R Z7275 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3531⟩,⟨⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z5751,(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨Z1943,Z6893,Z1943,Z1943⟩,⟨(R Z2680 u114 114),(R Z7512 u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩,(R Z4732 u126 126)⟩,⟨⟨(R u96 Z1241 96),Z5865,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,Z7025,Z2084,Z2084⟩,⟨Z2988,(R Z7698 u89 89),Z2988,Z2988⟩,Z5182⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5303,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1348,Z6040,Z1348,Z1348⟩,⟨Z2145,Z7085,Z2145,Z2145⟩,⟨Z3046,Z7739,Z3046,Z3046⟩⟩,⟨⟨(R u68 Z392 68),Z5502,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1576 32),(R Z6360 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,(R Z7187 u74 74),Z2295,Z2295⟩,Z3250⟩,⟨⟨Z689,(R Z5652 u126 126),Z689,Z689⟩,⟨Z1824,(R Z6587 u119 119),Z1824,Z1824⟩,⟨(R u112 Z2474 112),(R Z7346 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3660⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R Z5788 u126 126),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨Z1975,Z6918,Z1975,Z1975⟩,⟨(R (R Z2786 u114 114) u126 126),Z7532,(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩,Z4909⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),(R Z5371 u126 126),(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u83 Z1395 83),Z6108,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R Z2187 u74 74),(R (R Z7124 u89 89) u119 119),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3074,(R Z7759 u119 119),Z3074,Z3074⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5538,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1628 32),(R Z6385 u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u77 Z2336 77),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3337⟩,⟨⟨Z749,Z5704,Z749,Z749⟩,⟨(R u68 Z1857 68),(R Z6637 u119 119),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2515 113),Z7363,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3827⟩,⟨⟨Z1138,Z5825,Z1138,Z1138⟩,⟨Z2018,Z6957,Z2018,Z2018⟩,⟨Z2853,(R Z7548 u119 119),Z2853,Z2853⟩,(R Z5027 u126 126)⟩⟩,⟨⟨⟨Z289,(R Z5410 u126 126),Z289,Z289⟩,⟨(R u96 Z1450 96),(R Z6172 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,Z7142,Z2223,Z2223⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7786,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z562 u67 67),Z5569,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1655 96),(R Z6506 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2364 48),(R (R Z7261 u74 74) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3454⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5738,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1918,(R Z6689 u119 119),Z1918,Z1918⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7381,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3877⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z5852 u126 126),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2050 48),Z7001,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),Z7565,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z5120⟩⟩,⟨⟨⟨Z340,Z5463,Z340,Z340⟩,⟨(R u32 Z1522 32),(R Z6224 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2248 48),(R Z7167 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3180,Z7832,Z3180,Z3180⟩⟩,⟨⟨(R u77 Z652 77),Z5605,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6544,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2428 112),(R (R Z7287 u74 74) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3579⟩,⟨⟨(R (R Z1010 u4 4) u19 19),(R Z5759 u126 126),(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨Z1954,(R Z6897 u119 119),Z1954,Z1954⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7516 u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z4804⟩,⟨⟨(R u96 Z1247 96),(R Z5869 u126 126),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7039 u74 74),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R Z2997 u114 114) u126 126),(R Z7702 u89 89),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩,(R Z5188 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),(R Z5312 u126 126),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6064,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2155,Z7089,Z2155,Z2155⟩,⟨Z3050,Z7743,Z3050,Z3050⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R Z5506 u126 126),(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u32 Z1580 32),Z6365,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2309,(R Z7207 u74 74),Z2309,Z2309⟩,(R Z3262 u119 119)⟩,⟨⟨Z697,Z5662,Z697,Z697⟩,⟨(R Z1843 u4 4),Z6596,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2478 112),(R Z7351 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3708⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z5800 u126 126),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1980,Z6927,Z1980,Z1980⟩,⟨Z2807,Z7536,Z2807,Z2807⟩,(R Z4935 u126 126)⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5376,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R Z1409 u89 89),Z6130,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2192,Z7130,Z2192,Z2192⟩,⟨Z3080,(R Z7764 u119 119),Z3080,Z3080⟩⟩,⟨⟨Z539,Z5547,Z539,Z539⟩,⟨(R u96 Z1643 96),Z6389,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u77 Z2340 77),(R Z7249 u74 74),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3393⟩,⟨⟨(R u77 Z766 77),(R Z5715 u126 126),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1871,Z6644,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z7369,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3831⟩,⟨⟨(R Z1142 u85 85),Z5832,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2026 u119 119),(R Z6985 u89 89),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2866,Z7552,Z2866,Z2866⟩,Z5046⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5422,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1458 96),(R Z6180 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2228,Z7147,Z2228,Z2228⟩,⟨(R Z3153 u126 126),Z7790,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z568,(R Z5575 u126 126),Z568,Z568⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6517 u89 89) u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2387 112),(R Z7265 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3462⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5742,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1923,Z6704,Z1923,Z1923⟩,⟨Z2664,Z7387,Z2664,Z2664⟩,Z3882⟩,⟨⟨(R u32 Z1218 32),Z5857,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),(R Z7005 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,(R Z7690 u89 89),Z2959,Z2959⟩,(R Z5146 u126 126)⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5475,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1533 32),(R Z6252 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),Z7171,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3222⟩,⟨⟨(R u77 Z658 77),Z5621,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6555 u119 119),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2433 112),Z7311,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3614⟩,⟨⟨(R u83 Z1017 83),Z5767,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1958,(R Z6903 u74 74),Z1958,Z1958⟩,⟨Z2750,(R Z7520 u89 89),Z2750,Z2750⟩,Z4831⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5914,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2115,(R Z7047 u74 74),Z2115,Z2115⟩,⟨Z3006,(R Z7712 u89 89),Z3006,Z3006⟩,Z5213⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5335,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1360,Z6080,Z1360,Z1360⟩,⟨Z2167,Z7093,Z2167,Z2167⟩,⟨Z3055,Z7748,Z3055,Z3055⟩⟩,⟨⟨Z475,Z5518,Z475,Z475⟩,⟨(R u96 Z1600 96),Z6372,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,(R (R Z7211 u74 74) u119 119),Z2326,Z2326⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z724,Z5686,Z724,Z724⟩,⟨Z1847,Z6612,Z1847,Z1847⟩,⟨(R u112 Z2482 112),Z7355,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3741⟩,⟨⟨(R u21 Z1102 21),Z5810,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1991,Z6949,Z1991,Z1991⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7540,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4962⟩⟩,⟨⟨⟨Z267,Z5391,Z267,Z267⟩,⟨(R u32 Z1420 32),Z6140,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,Z7134,Z2203,Z2203⟩,⟨Z3101,Z7775,Z3101,Z3101⟩⟩,⟨⟨Z545,(R Z5557 u126 126),Z545,Z545⟩,⟨(R u96 Z1647 96),Z6398,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2350 48),(R (R Z7253 u74 74) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5723 u126 126),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6660 u119 119),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z7373 u119 119),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3860⟩,⟨⟨(R Z1146 u85 85),(R Z5837 u126 126),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2035 48),Z6992,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2888 u119 119),Z7556,(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z5055⟩⟩,⟨⟨⟨Z309,Z5430,Z309,Z309⟩,⟨Z1479,(R Z6200 u74 74),Z1479,Z1479⟩,⟨Z2234,Z7152,Z2234,Z2234⟩,⟨Z3157,Z7795,Z3157,Z3157⟩⟩,⟨⟨(R Z591 u4 4),Z5580,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1712,(R Z6532 u89 89),Z1712,Z1712⟩,⟨(R u48 Z2403 48),(R Z7270 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3512⟩,⟨⟨(R u83 Z971 83),Z5747,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1930,Z6887,Z1930,Z1930⟩,⟨(R Z2675 u114 114),(R Z7393 u119 119),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z4620⟩,⟨⟨(R u96 Z1232 96),Z5861,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),Z7016,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7694 u89 89),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5164⟩⟩,⟨⟨⟨Z353,Z5480,Z353,Z353⟩,⟨(R u96 Z1547 96),Z6268,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),(R Z7179 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3226⟩,⟨⟨(R u77 Z664 77),Z5634,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R Z1813 u67 67),Z6568,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2437 112),Z7315,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3618⟩,⟨⟨(R u83 Z1022 83),(R Z5777 u126 126),(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1966,(R Z6909 u74 74),Z1966,Z1966⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7524,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4882⟩,⟨⟨Z1314,(R Z5938 u119 119),Z1314,Z1314⟩,⟨Z2134,Z7058,Z2134,Z2134⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7725 u89 89),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,(R Z5256 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z5297,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1329,Z6032,Z1329,Z1329⟩,⟨Z2140,Z7066,Z2140,Z2140⟩,⟨Z3032,Z7736,Z3032,Z3032⟩⟩,⟨⟨(R Z379 u4 4),Z5496,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1573 32),Z6284,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),(R (R Z7184 u74 74) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3234⟩,⟨⟨(R u77 Z669 77),Z5647,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨Z1819,Z6584,Z1819,Z1819⟩,⟨(R u48 Z2471 48),(R Z7343 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3654⟩,⟨⟨(R u68 Z1029 68),Z5785,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1972,(R Z6914 u74 74),Z1972,Z1972⟩,⟨(R (R Z2782 u114 114) u126 126),Z7529,(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩,(R Z4901 u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5362,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1379,Z6100,Z1379,Z1379⟩,⟨(R Z2184 u74 74),(R Z7121 u89 89),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3067,(R Z7755 u119 119),Z3067,Z3067⟩⟩,⟨⟨Z519,Z5534,Z519,Z519⟩,⟨(R u96 Z1606 96),Z6377,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2332,(R (R Z7239 u74 74) u89 89),Z2332,Z2332⟩,Z3331⟩,⟨⟨(R Z746 u13 13),(R Z5700 u126 126),(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u68 Z1853 68),Z6628,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2511 113),Z7360,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3762⟩,⟨⟨Z1133,Z5815,Z1133,Z1133⟩,⟨Z2007,Z6954,Z2007,Z2007⟩,⟨Z2846,Z7545,Z2846,Z2846⟩,(R Z5000 u126 126)⟩⟩,⟨⟨⟨Z283,Z5407,Z283,Z283⟩,⟨(R u96 Z1444 96),Z6160,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,Z7139,Z2209,Z2209⟩,⟨Z3115,(R Z7783 u119 119),Z3115,Z3115⟩⟩,⟨⟨Z557,Z5563,Z557,Z557⟩,⟨(R u96 Z1652 96),(R Z6500 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2361 48),(R Z7258 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3439⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5731,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1901,Z6680,Z1901,Z1901⟩,⟨Z2647,Z7378,Z2647,Z2647⟩,Z3873⟩,⟨⟨(R u21 Z1164 21),Z5849,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2045 48),(R Z6997 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),(R Z7561 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z5093⟩⟩,⟨⟨⟨Z330,(R Z5441 u126 126),Z330,Z330⟩,⟨(R u77 Z1508 77),(R Z6216 u74 74),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2239,Z7161,Z2239,Z2239⟩,⟨Z3167,Z7825,Z3167,Z3167⟩⟩,⟨⟨(R u77 Z648 77),Z5585,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R Z1759 u114 114),Z6540,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2409 48),(R Z7276 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3564⟩,⟨⟨(R u83 (R (R Z988 u67 67) u81 81) 83),(R Z5752 u126 126),(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨Z1948,Z6894,Z1948,Z1948⟩,⟨(R u113 Z2712 113),(R Z7513 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4750⟩,⟨⟨(R u96 Z1242 96),(R Z5866 u126 126),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7031 u119 119),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R Z2993 u114 114) u126 126),(R Z7699 u89 89),(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5307,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1351,Z6046,Z1351,Z1351⟩,⟨Z2146,Z7086,Z2146,Z2146⟩,⟨Z3047,Z7740,Z3047,Z3047⟩⟩,⟨⟨Z403,Z5503,Z403,Z403⟩,⟨(R u32 Z1577 32),Z6361,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2300,(R (R Z7204 u74 74) u89 89),Z2300,Z2300⟩,Z3253⟩,⟨⟨Z690,Z5657,Z690,Z690⟩,⟨Z1826,(R Z6588 u119 119),Z1826,Z1826⟩,⟨(R u112 Z2475 112),(R Z7347 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3672⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5792,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1976,Z6923,Z1976,Z1976⟩,⟨Z2795,Z7533,Z2795,Z2795⟩,Z4915⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5372,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u83 Z1403 83),Z6114,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R Z2188 u74 74),(R Z7125 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3075,Z7761,Z3075,Z3075⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),(R Z5540 u126 126),(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨(R u32 Z1629 32),(R Z6386 u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u77 Z2337 77),(R (R Z7245 u74 74) u89 89),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3339⟩,⟨⟨(R u77 Z761 77),(R Z5705 u126 126),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u68 Z1859 68),(R Z6638 u119 119),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2516 113),Z7364,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3828⟩,⟨⟨Z1139,Z5827,Z1139,Z1139⟩,⟨Z2021,Z6958,Z2021,Z2021⟩,⟨Z2856,Z7549,Z2856,Z2856⟩,Z5028⟩⟩,⟨⟨⟨Z293,Z5411,Z293,Z293⟩,⟨(R u96 Z1451 96),(R Z6177 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2224,Z7143,Z2224,Z2224⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7787 u119 119),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z563 u67 67),(R Z5570 u126 126),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1656 96),(R Z6508 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2375 112),(R Z7262 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3455⟩,⟨⟨Z920,Z5739,Z920,Z920⟩,⟨Z1919,(R Z6692 u119 119),Z1919,Z1919⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7382,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3878⟩,⟨⟨(R u32 Z1210 32),Z5853,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2058 112),Z7002,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2942 u89 89),Z7566,(R Z2942 u89 89),(R Z2942 u89 89)⟩,(R Z5125 u126 126)⟩⟩,⟨⟨⟨Z342,Z5464,Z342,Z342⟩,⟨(R u32 Z1523 32),(R Z6228 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),(R Z7168 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3181⟩,⟨⟨(R u77 Z653 77),(R Z5606 u126 126),(R u77 Z653 77),(R u77 Z653 77)⟩,⟨Z1765,Z6548,Z1765,Z1765⟩,⟨(R u112 Z2429 112),(R (R Z7289 u74 74) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3589⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5760,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z1955,Z6899,Z1955,Z1955⟩,⟨Z2734,(R Z7517 u89 89),Z2734,Z2734⟩,Z4809⟩,⟨⟨Z1255,Z5870,Z1255,Z1255⟩,⟨Z2110,(R Z7043 u74 74),Z2110,Z2110⟩,⟨(R (R Z2998 u114 114) u126 126),(R Z7703 u89 89),(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5330,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R (R Z1357 u74 74) u89 89),Z6068,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2156,Z7090,Z2156,Z2156⟩,⟨Z3051,(R Z7744 u119 119),Z3051,Z3051⟩⟩,⟨⟨(R u2 Z470 2),Z5507,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1581 32),Z6367,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2312,(R Z7208 u74 74),Z2312,Z2312⟩,Z3264⟩,⟨⟨(R u77 Z705 77),Z5671,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R Z1844 u4 4),Z6600,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2479 112),(R Z7352 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3733⟩,⟨⟨Z1095,Z5801,Z1095,Z1095⟩,⟨Z1988,(R Z6928 u119 119),Z1988,Z1988⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7537,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4936⟩⟩,⟨⟨⟨Z261,Z5377,Z261,Z261⟩,⟨(R u32 Z1414 32),Z6132,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2193,Z7131,Z2193,Z2193⟩,⟨Z3081,Z7768,Z3081,Z3081⟩⟩,⟨⟨Z541,Z5548,Z541,Z541⟩,⟨(R u96 Z1644 96),Z6391,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u77 Z2341 77),(R Z7250 u74 74),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3394⟩,⟨⟨Z775,Z5716,Z775,Z775⟩,⟨Z1873,Z6648,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z7370,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3832⟩,⟨⟨(R Z1143 u85 85),(R Z5833 u126 126),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2027 u119 119),(R Z6987 u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2878,(R Z7553 u119 119),Z2878,Z2878⟩,Z5051⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5423,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1466,(R (R Z6192 u74 74) u89 89),Z1466,Z1466⟩,⟨Z2229,(R Z7148 u119 119),Z2229,Z2229⟩,⟨(R Z3154 u126 126),(R Z7791 u119 119),(R Z3154 u126 126),(R Z3154 u126 126)⟩⟩,⟨⟨Z569,Z5576,Z569,Z569⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6520 u89 89) u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2389 112),(R Z7267 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3465⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5743,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1924,Z6708,Z1924,Z1924⟩,⟨Z2671,(R Z7388 u119 119),Z2671,Z2671⟩,Z3885⟩,⟨⟨(R u32 Z1219 32),(R Z5858 u126 126),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),Z7008,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,(R Z7691 u89 89),Z2962,Z2962⟩,Z5147⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5477,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1534 32),Z6256,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),(R Z7174 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3223⟩,⟨⟨(R u77 Z659 77),(R Z5623 u126 126),(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6556 u119 119),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2434 112),Z7312,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3615⟩,⟨⟨(R u83 (R u68 Z1018 68) 83),Z5774,(R u83 (R u68 Z1018 68) 83),(R u83 (R u68 Z1018 68) 83)⟩,⟨Z1959,(R (R Z6906 u74 74) u89 89),Z1959,Z1959⟩,⟨Z2754,(R Z7521 u89 89),Z2754,Z2754⟩,Z4848⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5922,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2116,(R (R Z7049 u74 74) u119 119),Z2116,Z2116⟩,⟨Z3009,(R (R Z7714 u89 89) u119 119),Z3009,Z3009⟩,Z5221⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5336,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1364,Z6084,Z1364,Z1364⟩,⟨Z2170,Z7094,Z2170,Z2170⟩,⟨Z3056,Z7749,Z3056,Z3056⟩⟩,⟨⟨Z478,Z5520,Z478,Z478⟩,⟨(R u96 Z1602 96),Z6373,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,(R Z7212 u74 74),Z2327,Z2327⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z741,Z5692,Z741,Z741⟩,⟨(R u68 Z1848 68),(R Z6614 u119 119),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2483 112),Z7356,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3758⟩,⟨⟨(R u21 Z1104 21),Z5811,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1993,Z6950,Z1993,Z1993⟩,⟨Z2840,Z7541,Z2840,Z2840⟩,Z4965⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u134 134),Z5393,(R (R Z271 u5 5) u134 134),(R (R Z271 u5 5) u134 134)⟩,⟨(R u32 Z1426 32),Z6144,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,Z7135,Z2204,Z2204⟩,⟨Z3103,Z7777,Z3103,Z3103⟩⟩,⟨⟨Z548,Z5558,Z548,Z548⟩,⟨(R u96 Z1648 96),Z6400,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2351 48),(R Z7254 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3433⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5724,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6664,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z7374,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3861⟩,⟨⟨Z1147,Z5840,Z1147,Z1147⟩,⟨(R u48 Z2038 48),Z6993,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2890 u119 119),(R Z7557 u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,(R Z5056 u126 126)⟩⟩,⟨⟨⟨Z310,Z5434,Z310,Z310⟩,⟨(R u21 Z1481 21),(R Z6202 u74 74),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2235,(R Z7154 u119 119),Z2235,Z2235⟩,⟨Z3163,Z7796,Z3163,Z3163⟩⟩,⟨⟨(R u68 Z600 68),Z5581,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨Z1723,Z6533,Z1723,Z1723⟩,⟨(R u48 Z2404 48),(R Z7272 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3514⟩,⟨⟨(R u83 Z980 83),(R Z5748 u126 126),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1931,(R Z6890 u89 89),Z1931,Z1931⟩,⟨(R Z2676 u114 114),(R Z7394 u119 119),(R Z2676 u114 114),(R Z2676 u114 114)⟩,(R Z4716 u126 126)⟩,⟨⟨(R u96 Z1235 96),(R Z5862 u126 126),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),(R Z7018 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7695 u89 89),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5171⟩⟩,⟨⟨⟨Z356,Z5484,Z356,Z356⟩,⟨(R u96 Z1548 96),Z6272,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),(R Z7180 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3228⟩,⟨⟨(R u77 Z665 77),(R Z5636 u126 126),(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R Z1814 u67 67),Z6570,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u48 Z2457 48),(R Z7316 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3619⟩,⟨⟨(R u83 (R u68 Z1023 68) 83),Z5778,(R u83 (R u68 Z1023 68) 83),(R u83 (R u68 Z1023 68) 83)⟩,⟨Z1968,(R Z6910 u74 74),Z1968,Z1968⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7525,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4888⟩,⟨⟨Z1315,Z5942,Z1315,Z1315⟩,⟨Z2135,Z7059,Z2135,Z2135⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7727 u89 89) u119 119),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5262⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29743 ok29743)
