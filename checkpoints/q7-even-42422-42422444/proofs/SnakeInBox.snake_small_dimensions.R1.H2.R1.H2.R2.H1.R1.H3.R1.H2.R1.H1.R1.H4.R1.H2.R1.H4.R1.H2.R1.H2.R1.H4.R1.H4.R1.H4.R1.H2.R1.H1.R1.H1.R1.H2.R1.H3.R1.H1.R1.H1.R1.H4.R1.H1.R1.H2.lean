import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s38366 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 1126007669988556836) (lf 90117)) (node (lf 1523886) (lf 6862945487022662680606) (lf 1523886) (lf 1523886)) (node (lf 981897982156300482) (lf 1157532865769537548) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8855486620552901755048) (lf 1125990076191637516) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918828892453707908) (lf 6198817656675055681552) (lf 1126008770439725106) (lf 918828892453707908)) (node (lf 16443154597) (lf 7379481348182792060968) (lf 16443154597) (lf 16443154597)) (node (lf 1089990970954113218) (lf 1157515274522755098) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204444672183) (lf 6125057700878335901710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118759605141657) (lf 6715371531134182948888) (lf 1108013065238921320) (lf 118759605141657)) (node (lf 16845856923) (lf 9371765740242601426990) (lf 16845856923) (lf 16845856923)) (node (lf 16711884953) (lf 1157532868319674418) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 1044919782924828694) (lf 2105593) (lf 2105593))) (node (node (lf 1351717) (lf 8043744270026546003992) (lf 1351717) (lf 1351717)) (node (lf 9445588753034933305504) (lf 9372080996614564446262) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 1157560358258262098) (lf 778329) (lf 778329)) (node (lf 3391789) (lf 7748371185964799000602) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1351813) (lf 3506553) (lf 127554355527716) (lf 1351813)) (node (lf 12819226791) (lf 6715425577628246376478) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989720716) (lf 725164211931660302) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140753663295664) (lf 909834886264160268) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 9961593105864873598986) (lf 8855220860888101011472) (lf 909835989533900868) (lf 9961593105864873598986)) (node (lf 101717107957927) (lf 7600878305864728363048) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416787) (lf 1157559254988521498) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950812216) (lf 9076545759876487626766) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120407194837147) (lf 6641611576436974796824) (lf 16779116648) (lf 120407194837147)) (node (lf 16980091067) (lf 9150666020136072118318) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 891820489163980868) (lf 138003407855819) (lf 138003407855819)) (node (lf 3482023) (lf 11140382742) (lf 3482023) (lf 3482023))) (node (node (lf 810742502202318980) (lf 9297870667660967264284) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125908377215173) (lf 9150512912042392404040) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777873) (lf 137455329353844) (lf 1777873) (lf 1777873)) (node (lf 3506491) (lf 9076599809669085937690) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899282969) (lf 878297595049787416) (lf 1126007670122774566) (lf 4899282969)) (node (lf 11879653521) (lf 7822257243650597011486) (lf 11879653521) (lf 11879653521)) (node (lf 8191291231262545068174) (lf 10805690382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 1107996568403755020) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5435957263) (lf 7896134284241535614992) (lf 9076843027138708570180) (lf 5435957263)) (node (lf 3825639465) (lf 8043681228427855724584) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 1157540563961659428) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663513306) (lf 1126007668512161806) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12684861595) (lf 6863008534118911098904) (lf 12684861595) (lf 12684861595)) (node (lf 8523341871) (lf 9372062981116543303732) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 1157540566243360838) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 137452107366422) (lf 3490065) (lf 3490065))) (node (node (lf 100617059360903) (lf 6862972507520915324956) (lf 100617059360903) (lf 100617059360903)) (node (lf 113812943986823) (lf 9150666037728258162766) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547845) (lf 738667307118805004) (lf 16443547845) (lf 16443547845)) (node (lf 3227975) (lf 115459056353306) (lf 3227975) (lf 3227975)))) (node (node (node (lf 80999653353768227677749252) (lf 1144021519950659638) (lf 135251071254566) (lf 80999653353768227677749252)) (node (lf 133053390684339) (lf 7896134291938117009438) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948557) (lf 108862456250390) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618513076) (lf 891790796242731022) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 116558702772356) (lf 6641539518842936737816) (lf 9003056051943247773766) (lf 116558702772356)) (node (lf 1531963) (lf 9372062974519473537064) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 141300801519654) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609204125884) (lf 9002956941965119864846) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 122608365592731) (lf 7822320290746845429784) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788214909369626001440) (lf 9371873831031705026614) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 134153975636084) (lf 8523604059) (lf 8523604059)) (node (lf 3473693) (lf 1108000964973576214) (lf 3473693) (lf 3473693))) (node (node (lf 101716168335525) (lf 9371783744745506291740) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028807) (lf 9372081032898448162936) (lf 7047028807) (lf 7047028807)) (node (lf 1621361844068098120) (lf 909811796519632908) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359067) (lf 8560036937906308562980) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 9002902910864219226148) (lf 1597575)) (node (lf 11068316686594672459788) (lf 7822176178857304195102) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1679437) (lf 1157540562351046668) (lf 1679437) (lf 1679437)) (node (lf 1040497) (lf 9076545758776975998988) (lf 1040497) (lf 1040497))) (node (node (lf 25839664226315) (lf 7379409277394614468624) (lf 1098989371699134514) (lf 25839664226315)) (node (lf 31339772698647) (lf 9150368779262130241576) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 1157522971104264218) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310323415) (lf 909817294212071438) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 50029859676187) (lf 7600815246673852039192) (lf 2048202) (lf 50029859676187)) (node (lf 4094124077) (lf 7822320302841473335342) (lf 4094124077) (lf 4094124077)) (node (lf 1558297154291458074) (lf 111062620839986) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3195139) (lf 137449288450070) (lf 3195139) (lf 3195139))) (node (node (lf 1315079681447624741) (lf 9372026936926361485336) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1728707) (lf 9150485882748046737466) (lf 1728707) (lf 1728707)) (node (lf 1056857) (lf 17248878696) (lf 1056857) (lf 1056857)) (node (lf 3162419) (lf 1125990077131161626) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 134151425392676) (lf 13355835527)) (node (lf 855780697969049742) (lf 7896017198347805163550) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989319) (lf 801729253887852558) (lf 6375989319) (lf 6375989319)) (node (lf 16846332147) (lf 9002893890470824935436) (lf 16846332147) (lf 16846332147))) (node (node (lf 96217938911367) (lf 7527091316375616405520) (lf 9002902928456405270596) (lf 96217938911367)) (node (lf 135801968418983) (lf 8855256902879259574312) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 141304022646810) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775456473) (lf 909824990793580558) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119857371906203) (lf 7527055291976643887128) (lf 16779231350) (lf 119857371906203)) (node (lf 12684992669) (lf 7379517383576880857140) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 1044942876494856260) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 111062620192790) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682631049348) (lf 6641584557038233780252) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172896167502018) (lf 8855401035659521736776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1712289) (lf 6051171644292049518604) (lf 1712289) (lf 1712289)) (node (lf 3440961) (lf 107762474844186) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006739467) (lf 927848735823216664) (lf 1126008769634418726) (lf 1006739467)) (node (lf 32439284441139) (lf 9150422816960100646942) (lf 32439284441139) (lf 32439284441139)) (node (lf 999912930287337614) (lf 1107974028549603342) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641320629) (lf 9002956940865608237068) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7674638256168252850316) (lf 5829873772398985314328) (lf 1126035159927144516) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 9371846801737359360040) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 17248321572) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052310303523002) (lf 108861181181966) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 8117414157133615939724) (lf 7822239225953552613400) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 8043618185729653817398) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 17248600134) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 13288128534) (lf 3293463) (lf 3293463))) (node (node (lf 1035927981531660455) (lf 7379517370382741323804) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023109831) (lf 9372081009808703979598) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 111060069826572) (lf 16577798375) (lf 16577798375)) (node (lf 3391821) (lf 127553684439066) (lf 3391821) (lf 3391821)))) (node (node (node (lf 95117487743109) (lf 5829855753602429288464) (lf 1126035157913878566) (lf 95117487743109)) (node (lf 64324987412517) (lf 8043744273325080887326) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 141301337702422) (lf 1728595) (lf 1728595)) (node (lf 9298276040562678857908) (lf 1098956382188781582) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30238650343447) (lf 7526983234382605828120) (lf 135253218738246) (lf 30238650343447)) (node (lf 138001394393267) (lf 7822320301741961707564) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901705) (lf 1157552658723962918) (lf 8120901705) (lf 8120901705)) (node (lf 140204578889919) (lf 9076842997451894620174) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 999903581619609754) (lf 9150485864056349065240) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1564833) (lf 8043744286519220420662) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 141303754604662) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 1108013059601661974) (lf 3490079) (lf 3490079))) (node (node (lf 128104984289445) (lf 9371846795140289593372) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 725157614727577612) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 9076491715581447454732) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375457) (lf 1125991177313894436) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 303109) (lf 3252619) (lf 1044946175231066148) (lf 303109)) (node (lf 11611185293) (lf 9297915704756752678942) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 17248124940) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523751471) (lf 909824990659362828) (lf 8523751471) (lf 8523751471))) (node (node (lf 43433863553039) (lf 8043492064049366286352) (lf 115460666966066) (lf 43433863553039)) (node (lf 30239992635415) (lf 7600869298665473605672) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 111061480194074) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372063017957968363734) (lf 9002749776382260445198) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 32437673615371) (lf 8855193843688383250456) (lf 127557442535506) (lf 32437673615371)) (node (lf 4094074909) (lf 9150485876150976970798) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 1044932980890206258) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260675) (lf 111061680554006) (lf 3260675) (lf 3260675))) (node (node (lf 99517413531813) (lf 6715326497336932417564) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857270853) (lf 8855419042361449857082) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827033) (lf 141304023285864) (lf 1827033) (lf 1827033)) (node (lf 3326259) (lf 9076545766473557393434) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2751602693) (lf 3506557) (lf 1126035157779660836) (lf 2751602693)) (node (lf 7583703057) (lf 7600878300367170224158) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300615) (lf 891801246435426318) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 7748524300655548481548) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206245908614) (lf 8043600150440423374864) (lf 1107996572161851460) (lf 783713206245908614)) (node (lf 1107989974287311026) (lf 7600896320263237877800) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1761367) (lf 882795695575695396) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 9002812826777043746830) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 8043564126041450856472) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 8043618184630142189620) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 1098986072023400516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 1098976173398310934) (lf 3244301) (lf 3244301))) (node (node (lf 161631296618535) (lf 7600815248872875294748) (lf 161631296618535) (lf 161631296618535)) (node (lf 8412670172895966150788) (lf 9372062992111659581512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 7305550241306580729868) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 7748524308352129875994) (lf 3547567) (lf 3547567)))) (node (node (node (lf 15944059559947) (lf 900827138327379996) (lf 1107996570148585510) (lf 15944059559947)) (node (lf 168229171806259) (lf 7600959365160463040542) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965257) (lf 88521021014038) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028021) (lf 135249326424076) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295474329) (lf 6862891440528599253016) (lf 1098989373041311814) (lf 14295474329)) (node (lf 12416639129) (lf 8855364989270316662824) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 137449960644644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025498824769596) (lf 945866981952339982) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52228882915351) (lf 9150404799263056248856) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325175) (lf 8855337975369133785142) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 1157560357452955718) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 127556905664534) (lf 3490073) (lf 3490073))) (node (node (lf 1384489) (lf 9371765730346996776988) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 9150666042126304673878) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 1098955282677153804) (lf 16577781927) (lf 16577781927)) (node (lf 3162451) (lf 135250265948186) (lf 3162451) (lf 3162451)))) (node (node (node (lf 112711552868493) (lf 7895891089861657165840) (lf 8560172053591711318066) (lf 112711552868493)) (node (lf 101716973740197) (lf 9150566932148176764958) (lf 101716973740197) (lf 101716973740197)) (node (lf 185823505580115) (lf 2105366) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440148023) (lf 7231817309306648477710) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252030385236410391) (lf 8043492068447412797464) (lf 1126035160061362246) (lf 1252030385236410391)) (node (lf 105015911276699) (lf 9372026947921477763116) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384969) (lf 1157559255793827878) (lf 14564384969) (lf 14564384969)) (node (lf 1153061708849987774) (lf 16778379278) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 270367) (lf 9371864807339775852568) (lf 270367) (lf 270367)) (node (lf 1548449) (lf 9371909859828724056118) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 17249026250) (lf 17114587355) (lf 17114587355)) (node (lf 3309861) (lf 2048022) (lf 3309861) (lf 3309861))) (node (node (lf 1044931881915957412) (lf 9150566931048665137180) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107668906181) (lf 725164211797442572) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 7231862344203410636812) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490145) (lf 97867541135396) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 4630814725) (lf 3375481) (lf 137452510806052) (lf 4630814725)) (node (lf 1433647) (lf 7379481342685233922078) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1157560353560641548) (lf 114912724033677) (lf 114912724033677)) (node (lf 647215) (lf 9002812825677532119052) (lf 647215) (lf 647215))) (node (node (lf 43433863667727) (lf 7895963147455695224848) (lf 135251876560946) (lf 43433863667727)) (node (lf 65425170161687) (lf 8855247895680004816936) (lf 65425170161687) (lf 65425170161687)) (node (lf 134705007206611) (lf 1157552657918656538) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957162926262) (lf 909818393723715598) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10404224882845128286218) (lf 6420241640352802766872) (lf 16778936402) (lf 10404224882845128286218)) (node (lf 8389107741) (lf 9298086850338686091310) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066907) (lf 1157559256599134258) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 1107975676205760534) (lf 3326211) (lf 3326211))) (node (node (lf 125906229469349) (lf 7895918118056491204636) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463857246212) (lf 9372026955618059157562) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1810649) (lf 2048161) (lf 1810649) (lf 1810649)) (node (lf 3506487) (lf 7748434236359582302234) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4899282949) (lf 3506559) (lf 909834888008990758) (lf 4899282949)) (node (lf 16174686383) (lf 9150404802561591132190) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 945844441963970574) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 945866981818122252) (lf 16309182643) (lf 16309182643))) (node (node (lf 927837191354310790) (lf 8043618164838932889616) (lf 9002956971651933814852) (lf 927837191354310790)) (node (lf 1515577) (lf 7527172394363048755240) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 111061681578020) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854496202495295672) (lf 909834886398377998) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10478164998020239958042) (lf 6715425574329711493144) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228309039) (lf 9371864822732938641460) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 141304022990916) (lf 8389369947) (lf 8389369947)) (node (lf 3293455) (lf 111063828299798) (lf 3293455) (lf 3293455))) (node (node (lf 96218610196615) (lf 9297915703657241051164) (lf 96218610196615) (lf 96218610196615)) (node (lf 179226167279687) (lf 9372081008709192351820) (lf 179226167279687) (lf 179226167279687)) (node (lf 133056343867586) (lf 9002650696090946486284) (lf 133056343867586) (lf 133056343867586)) (node (lf 3293509) (lf 9076689881661633511450) (lf 3293509) (lf 3293509)))) (node (node (node (lf 15944059559941) (lf 900827138461597726) (lf 127554489745446) (lf 15944059559941)) (node (lf 133603213631667) (lf 9150485867354883948574) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448521) (lf 141298384551958) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461493) (lf 693632409685639182) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295474309) (lf 8043483061248158040088) (lf 115462009143366) (lf 14295474309)) (node (lf 16711622837) (lf 8855401018067335692328) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101254) (lf 882796797234806822) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067245757) (lf 1107996568537972750) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 52228882882575) (lf 7600896311467144855576) (lf 52228882882575) (lf 52228882882575)) (node (lf 9371806279240076607646) (lf 9371864823832450269238) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832738461) (lf 1654945) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 16778870806) (lf 3293467) (lf 3293467))) (node (node (lf 3825541159) (lf 8043618171436002656284) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 9372026973210245202010) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 6125012663782550487052) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342675) (lf 6567788577942053109796) (lf 3342675) (lf 3342675)))) (node (node (node (lf 774704907479523460) (lf 6715317483540607893520) (lf 909835988325941298) (lf 774704907479523460)) (node (lf 16443154611) (lf 7379472340983537303592) (lf 16443154611) (lf 16443154611)) (node (lf 8929206034056162730178) (lf 141303753916438) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1684412239320891446) (lf 8559982882616152113166) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1253401) (lf 9371657641756916432920) (lf 1108000970611015762) (lf 1253401)) (node (lf 138001528610971) (lf 7600869301964008489006) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 141304022745126) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 738675003700232214) (lf 1056889) (lf 1056889))) (node (node (lf 1319071) (lf 9150512885654113337368) (lf 1319071) (lf 1319071)) (node (lf 2105529) (lf 9298239977124063477814) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 17248698450) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 6125057707475405668378) (lf 3227943) (lf 3227943))) (node (node (lf 12550791341) (lf 6346436652957855711262) (lf 12550791341) (lf 12550791341)) (node (lf 1044953874296258756) (lf 1157515273583230988) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789159081) (lf 8560027917512914272268) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211625) (lf 7748515306650433257508) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 17314168836) (lf 3441009) (lf 909835987386417188) (lf 17314168836)) (node (lf 1417261) (lf 7379454321087469649950) (lf 1417261) (lf 1417261)) (node (lf 113263389532354) (lf 891801246301208588) (lf 113263389532354) (lf 113263389532354)) (node (lf 9150634525732254580904) (lf 7231871351402665394188) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7527046286980976582788) (lf 6641539514444890226704) (lf 945866984368259122) (lf 7527046286980976582788)) (node (lf 9002857885867424759972) (lf 7600842277067709333544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 747686059164614682) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 6567779558648170446862) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269787) (lf 6862945483724127797272) (lf 137454524383336) (lf 1269787)) (node (lf 9224227824150620029082) (lf 8043618181331607306286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 891810593559330866) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 10334978070) (lf 2105585) (lf 2105585))) (node (node (lf 29140078370853) (lf 8855401009271242670104) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 7822320309438543102010) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 137453047652434) (lf 761945) (lf 761945)) (node (lf 3440941) (lf 8560027925209495666714) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1613957) (lf 3539321) (lf 9003056033251550101540) (lf 1613957)) (node (lf 11745419407) (lf 6862999530218191224862) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 738678859104550926) (lf 1695823) (lf 1695823)) (node (lf 1153054011328954544) (lf 7748515293456293724172) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 96216999387271) (lf 6715425569931664982032) (lf 7748524331441874059332) (lf 96216999387271)) (node (lf 135802102669491) (lf 7822239234749645635624) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771141) (lf 1107974029354909722) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445145505848) (lf 1125991175837499406) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073885339) (lf 6715398552731947221016) (lf 1126035162343063656) (lf 120409073885339)) (node (lf 12685058221) (lf 9298239972726016966702) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 111063829061700) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 1107976775717404694) (lf 3514795) (lf 3514795))) (node (node (lf 1026919682631073957) (lf 9371657643955939688476) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117111478853765) (lf 9371873840927309676616) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105561) (lf 141304023384180) (lf 2105561) (lf 2105561)) (node (lf 3350935) (lf 1125997773712670746) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188972293469110276) (lf 878300893584719896) (lf 909835987520634918) (lf 1188972293469110276)) (node (lf 16174686377) (lf 7896044219945569435678) (lf 16174686377) (lf 16174686377)) (node (lf 936862535504150670) (lf 17248141326) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528305913909) (lf 137452510609420) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5436219409) (lf 9372026932528314974224) (lf 134153572876356) (lf 5436219409)) (node (lf 3825639449) (lf 8855337967672552390696) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 1044925284308811812) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663513274) (lf 909835985910022158) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 14832345243) (lf 7379517368183718068248) (lf 14832345243) (lf 14832345243)) (node (lf 8523341855) (lf 9372080995515052818484) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 1044943976006484038) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 111063962533910) (lf 3211543) (lf 3211543))) (node (node (lf 127005875364007) (lf 7379481341585722294300) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 9298239990318203011150) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 801717702841516044) (lf 16443547813) (lf 16443547813)) (node (lf 3260743) (lf 9002956948562189631514) (lf 3260743) (lf 3260743)))) (node (node (node (lf 81000833945388945089052676) (lf 981891933633462330) (lf 16778575910) (lf 81000833945388945089052676)) (node (lf 133053390700723) (lf 8855364983772758523934) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027432081) (lf 141300532297750) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618382004) (lf 111060204044302) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 116560313417880) (lf 6715326495137909162008) (lf 9076843028238220197958) (lf 116560313417880)) (node (lf 11584834534455804051482) (lf 9371765739143089799212) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401625) (lf 945847192018108454) (lf 5973401625) (lf 5973401625)) (node (lf 8523800671) (lf 1126015365093670926) (lf 8523800671) (lf 8523800671))) (node (node (lf 122608365592719) (lf 7896107267041817853976) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564861) (lf 7896161326730020814902) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 135253487173665) (lf 6376087583) (lf 6376087583)) (node (lf 3490077) (lf 137453047005206) (lf 3490077) (lf 3490077))) (node (node (lf 128104447402149) (lf 7527172387765978988572) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047028805) (lf 88520082333708) (lf 7047028805) (lf 7047028805)) (node (lf 1621361844068098088) (lf 7748326142271943819276) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3391835) (lf 91270471270436) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 13020217476) (lf 3277173) (lf 9076689887159191650340) (lf 13020217476)) (node (lf 11879686309) (lf 7895963155152276619294) (lf 11879686309) (lf 11879686309)) (node (lf 1495245659191222284) (lf 1044923633632083980) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 925775) (lf 1125991175703281676) (lf 925775) (lf 925775))) (node (node (lf 43431850270731) (lf 7526983229984559317008) (lf 1107996570953891890) (lf 43431850270731)) (node (lf 65424767508503) (lf 9371729708147047514152) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544200349672429731908) (lf 882794047985975322) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310323383) (lf 7748371179367729233934) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 32437539397643) (lf 7822176175558769311768) (lf 1108019662308687988) (lf 32437539397643)) (node (lf 4094124061) (lf 7896107279136445759534) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 141300801617970) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 801730896981164054) (lf 3219847) (lf 3219847))) (node (node (lf 1315075283132653572) (lf 9372062965723380514840) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1613893) (lf 9298059835337991585850) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 1099005863232700520) (lf 729121) (lf 729121)) (node (lf 3195187) (lf 7231871359099246788634) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 135250937036836) (lf 13356032135)) (node (lf 3288702993) (lf 8043591150937750011934) (lf 3288702993) (lf 3288702993)) (node (lf 5302181903) (lf 1157522970298957838) (lf 5302181903) (lf 5302181903)) (node (lf 16443662547) (lf 9076680866765797359628) (lf 16443662547) (lf 16443662547))) (node (node (lf 113810124955783) (lf 7600878292670588829712) (lf 1044946177378549828) (lf 113810124955783)) (node (lf 135802505322663) (lf 9150404808059149271080) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804037) (lf 747687708901818404) (lf 14832804037) (lf 14832804037)) (node (lf 136905775456441) (lf 7748434229762512535566) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 981886983952629915) (lf 7600842268271616311320) (lf 1126035163148370036) (lf 981886983952629915)) (node (lf 16980091053) (lf 7600878312461798129716) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 1157552660737228868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211529) (lf 945853783786012694) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 6715371533333206204444) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 9150548940839411433544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445732885817342951584) (lf 6124958620587021942796) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473729) (lf 9002893898167406329882) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1812045835) (lf 963877532842246168) (lf 1044946175365283878) (lf 1812045835)) (node (lf 1378133375436881971) (lf 9297996769550045495326) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465169) (lf 1157560353694859278) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576213) (lf 127552744914956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936845490254913678) (lf 6198808653873847435288) (lf 945866985710436422) (lf 936845490254913678)) (node (lf 8120639513) (lf 9371864816135868874792) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 1098968479837356068) (lf 135804653068499) (lf 135804653068499)) (node (lf 2072701) (lf 9002902898769591320590) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 7896026202248525037592) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 7822320307239519846454) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 1098987171535028294) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 1098987168514752534) (lf 3326231) (lf 3326231))) (node (node (lf 1035923583082487942) (lf 7896026204447548293148) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393151111) (lf 9298239993616737894484) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 945832893064855564) (lf 15638257863) (lf 15638257863)) (node (lf 3457357) (lf 9076843004048964386842) (lf 3457357) (lf 3457357)))) (node (node (node (lf 112709673787525) (lf 6198790635077291409424) (lf 7305793456577180106802) (lf 112709673787525)) (node (lf 11363464596172608782372) (lf 8855401012569777553438) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 50033618231379) (lf 127554154201110) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 137448483110926) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 7600770210677578252312) (lf 16778838086) (lf 47830836387863)) (node (lf 12685107355) (lf 7896107278036934131756) (lf 12685107355) (lf 12685107355)) (node (lf 5973286937) (lf 11141390374) (lf 5973286937) (lf 5973286937)) (node (lf 1153061709118619870) (lf 1126027459721756686) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 8191210140627843104910) (lf 9298059816646293913624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105535) (lf 8855401025763917086774) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 16778870817) (lf 8523603999) (lf 8523603999)) (node (lf 3178789) (lf 137454523580438) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160357) (lf 8043699236229295472668) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 639588121557712908) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 1125984578633416716) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408225) (lf 7231925407792333471780) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 565253) (lf 3277175) (lf 13557334052) (lf 565253)) (node (lf 12684992653) (lf 7379472335485979164702) (lf 12684992653) (lf 12684992653)) (node (lf 121509793849541) (lf 1098966829160628236) (lf 121509793849541) (lf 121509793849541)) (node (lf 7583948847) (lf 7748434228663000907788) (lf 7583948847) (lf 7583948847))) (node (node (lf 25840603750411) (lf 6641584550441164013584) (lf 127555295051826) (lf 25840603750411)) (node (lf 65424633258023) (lf 7822230227550390878248) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771155) (lf 945844442769276954) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372063017957968363702) (lf 9076536752677232869390) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50029859659787) (lf 9150341748868272947224) (lf 9076843034835289964626) (lf 50029859659787)) (node (lf 8389107765) (lf 7896134300734210031662) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 11946696754) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 1044925280483049494) (lf 3285391) (lf 3285391))) (node (node (lf 95119098552453) (lf 6862900449926877265948) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953868503918762827780) (lf 9150566947541339553850) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1827025) (lf 17248977012) (lf 1827025) (lf 1827025)) (node (lf 3375413) (lf 1125991176642805786) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4899086341) (lf 3539325) (lf 909824992404193318) (lf 4899086341)) (node (lf 11879702701) (lf 7896026205547059920926) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 1157533965415399438) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 108861046964236) (lf 16577880243) (lf 16577880243))) (node (node (lf 927828394321764486) (lf 9150404794865009737744) (lf 137452511068228) (lf 927828394321764486)) (node (lf 1107986675685277862) (lf 7822257249148155150376) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 48934106587207) (lf 1157532867380150308) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641107641) (lf 9076599803072016171022) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237069837) (lf 9150368770466037219352) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341807) (lf 7822320306140008218676) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956382669815962) (lf 1107993271278157892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 1107983372787269654) (lf 3293453) (lf 3293453))) (node (node (lf 161631833489447) (lf 7895963154052764991516) (lf 161631833489447) (lf 161631833489447)) (node (lf 1630279) (lf 9371900864724097204300) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 909805199449767948) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 8560181047596826542106) (lf 3178821) (lf 3178821)))) (node (node (node (lf 24740152582155) (lf 981891931620196380) (lf 137452510822438) (lf 24740152582155)) (node (lf 102816619602099) (lf 7822320294045380313118) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436416017) (lf 141297579147286) (lf 5436416017) (lf 5436416017)) (node (lf 136905641205941) (lf 16778362892) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14295441541) (lf 7379400274593406222360) (lf 1107996572296069190) (lf 14295441541)) (node (lf 16711622839) (lf 9150512894450206359592) (lf 16711622839) (lf 16711622839)) (node (lf 999917878962176198) (lf 141304022728740) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1711438235534327868) (lf 1044946173754671118) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 34636696870927) (lf 9297978751853001097240) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 9150485880549023481910) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 137452242346054) (lf 16980353237) (lf 16980353237)) (node (lf 3195163) (lf 1654806) (lf 3195163) (lf 3195163))) (node (node (lf 26940786663461) (lf 7379535384781250838556) (lf 26940786663461) (lf 26940786663461)) (node (lf 7896134315035445444742) (lf 9372026971011221946454) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 1107962482066112524) (lf 15503777959) (lf 15503777959)) (node (lf 3195219) (lf 16778477594) (lf 3195219) (lf 3195219)))) (node (node (node (lf 112710479093893) (lf 9371630615761105649680) (lf 107764085456946) (lf 112710479093893)) (node (lf 12416622771) (lf 9298140884738121613342) (lf 12416622771) (lf 12416622771)) (node (lf 185823505596499) (lf 134151224066070) (lf 185823505596499) (lf 185823505596499)) (node (lf 69826975031351) (lf 7305604285601620901902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047977422454807) (lf 8855148807692109463576) (lf 1044950575827714130) (lf 1252047977422454807)) (node (lf 138001528610995) (lf 9372062976718496792620) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885015) (lf 1107976778603741222) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 9076897040647423164430) (lf 2105473) (lf 2105473))) (node (node (lf 270365) (lf 7822347312344609701912) (lf 270365) (lf 270365)) (node (lf 2105533) (lf 9150566945342316298294) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 1044950573076250706) (lf 14967070879) (lf 14967070879)) (node (lf 3326245) (lf 1108019656671526934) (lf 3326245) (lf 3326245))) (node (node (lf 1044936279962468516) (lf 9298140883638609985564) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262142083443769540) (lf 693631317086257164) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 7305649320498383061004) (lf 128108474212521) (lf 128108474212521)) (node (lf 3514795) (lf 1125997774383759396) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1155205) (lf 3408249) (lf 115459727441956) (lf 1155205)) (node (lf 3154436111) (lf 7600842271570151194654) (lf 3154436111) (lf 3154436111)) (node (lf 990906280989769924) (lf 137449759145996) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523472943) (lf 9076599801972504543244) (lf 8523472943) (lf 8523472943))) (node (node (lf 9961448981879765196810) (lf 7379472327789397770256) (lf 16778674226) (lf 9961448981879765196810)) (node (lf 65424633159703) (lf 9150395800859894513704) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804051) (lf 10805788698) (lf 14832804051) (lf 14832804051)) (node (lf 9372058511608756486326) (lf 8560036925811680657422) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10404368998033204142090) (lf 7379472332187444281368) (lf 1126034061355024466) (lf 10404368998033204142090)) (node (lf 12685107381) (lf 8855401021365870575662) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 1107983375673507890) (lf 138003676356811) (lf 138003676356811)) (node (lf 3350935) (lf 137449959620630) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 8043492070646436053020) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 9371864833728054919240) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 2105594) (lf 1810641) (lf 1810641)) (node (lf 3522871) (lf 8560090975604278968346) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2751668241) (lf 3539327) (lf 8560172046994641551398) (lf 2751668241)) (node (lf 11879686313) (lf 9371765731446508404766) (lf 11879686313) (lf 11879686313)) (node (lf 122609439694991) (lf 1157540562485264398) (lf 122609439694991) (lf 122609439694991)) (node (lf 9224480056519836713138) (lf 1044946173620453388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 7527172381168909221904) (lf 9076743947946906239044) (lf 1187857)) (node (lf 3825655861) (lf 7600959370658021179432) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 111061681315876) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067032763) (lf 7748515294555805351950) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736280076) (lf 7379508360984463310872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 9150666023434607001652) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 111063963279430) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 13153894422) (lf 3408145) (lf 3408145))) (node (node (lf 127005338443943) (lf 9371702679952213475356) (lf 127005338443943) (lf 127005338443943)) (node (lf 179226167328839) (lf 8855401038958056620110) (lf 179226167328839) (lf 179226167328839)) (node (lf 16443580645) (lf 9076437672385918910476) (lf 16443580645) (lf 16443580645)) (node (lf 3342661) (lf 1126008768829112346) (lf 3342661) (lf 3342661)))) (node (node (node (lf 24740957921293) (lf 981891931754414110) (lf 9076843010646034153510) (lf 24740957921293)) (node (lf 102266796671155) (lf 9298059819944828796958) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 97867339808790) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 738668406630432782) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670941) (lf 6198817661073102192664) (lf 9002956972751445442630) (lf 14295670941)) (node (lf 12416524441) (lf 9150548923247225389096) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568553951430) (lf 891803996489564198) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606975676) (lf 137452510625806) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 52231030431767) (lf 7896044216647034552344) (lf 52231030431767) (lf 52231030431767)) (node (lf 516153) (lf 7896134305132256542774) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 2105546) (lf 16980353181) (lf 16980353181)) (node (lf 3375389) (lf 1044950569250865174) (lf 3375389) (lf 3375389))) (node (node (lf 7046766631) (lf 8855274910680699322396) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 9298276037806919712880) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 6567734521552385032204) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391829) (lf 7231871364596804927524) (lf 3391829) (lf 3391829)))) (node (node (node (lf 918820095555379332) (lf 6862891436130552741904) (lf 8560181060790966075442) (lf 918820095555379332)) (node (lf 12416622757) (lf 7600833269868454576168) (lf 12416622757) (lf 12416622757)) (node (lf 981902380739748034) (lf 16778534934) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1684415537855774774) (lf 84671925010446) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 3825410071) (lf 6346436649659320827928) (lf 137453047988306) (lf 3825410071)) (node (lf 12550824091) (lf 7600878309163263246382) (lf 12550824091) (lf 12550824091)) (node (lf 14564368537) (lf 882803388063301665) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 882790193923571734) (lf 1056881) (lf 1056881))) (node (node (lf 1319069) (lf 9298086838244058185752) (lf 1319069) (lf 1319069)) (node (lf 1450145) (lf 9372026953419035902006) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 1098993768604794962) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 6567779565245240213530) (lf 3260711) (lf 3260711))) (node (node (lf 12483674284) (lf 6420223629252828135454) (lf 12483674284) (lf 12483674284)) (node (lf 1044953874766045382) (lf 747686058225090572) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835670185) (lf 90169349013516) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309929) (lf 8560172045895129923620) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 8560181053094384680996) (lf 1106053)) (node (lf 11068316686594672459788) (lf 7527028273677414498334) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119860459299010) (lf 111061480079372) (lf 119860459299010) (lf 119860459299010)) (node (lf 9150666052579047833768) (lf 909818393589497868) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1171471) (lf 6715326490739862650896) (lf 1044946176170590258) (lf 1171471)) (node (lf 1499191) (lf 7895990182247599030312) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 1157516374034399258) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204310421719) (lf 7231862345302922264590) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 17044376608779) (lf 7379454317788934766616) (lf 16376217716) (lf 17044376608779)) (node (lf 1548349) (lf 7527172397661583638574) (lf 1548349) (lf 1548349)) (node (lf 52232909905947) (lf 111062620192801) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 1098962979258581014) (lf 3162371) (lf 3162371))) (node (node (lf 29139809902597) (lf 9150548914451132366872) (lf 29139809902597) (lf 29139809902597)) (node (lf 1630403) (lf 7896107285733515526202) (lf 1630403) (lf 1630403)) (node (lf 761937) (lf 141304023105618) (lf 761937) (lf 761937)) (node (lf 3457325) (lf 90170288537626) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 9076843009546522525732) (lf 13221798021)) (node (lf 12819226767) (lf 7379508364282998194206) (lf 12819226767) (lf 12819226767)) (node (lf 5436465223) (lf 1157515273717448718) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011328954544) (lf 8560172032700990390284) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 113809185431687) (lf 7379508356586416799760) (lf 8560181070686570725444) (lf 113809185431687)) (node (lf 135802102669479) (lf 7896026211044618059816) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368581) (lf 1157560354500165658) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955257345633878072) (lf 7231925395697705566222) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120409073901723) (lf 6862972505321892069400) (lf 135256305746036) (lf 120409073901723)) (node (lf 12685058205) (lf 9372062977818008420398) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 945863684692525124) (lf 138003407855771) (lf 138003407855771)) (node (lf 3547567) (lf 137450093854742) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284316102788) (lf 6346436651858344083484) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125908377247941) (lf 7896161336625625464904) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777825) (lf 137455463571574) (lf 1777825) (lf 1777825)) (node (lf 3375425) (lf 7305793443383040573466) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188989886728896516) (lf 878301993096364056) (lf 108862791794726) (lf 1188989886728896516)) (node (lf 16174686353) (lf 8043618172535514284062) (lf 16174686353) (lf 16174686353)) (node (lf 999913480378728590) (lf 1098966829294845966) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727329169461) (lf 8560235083095773691916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 9372062961325334003728) (lf 16778821700) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 9150485872852442087464) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 1157552658589745188) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144052860663316666) (lf 7748524301755060109326) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12684861581) (lf 7527091320773662916632) (lf 12684861581) (lf 12684861581)) (node (lf 12819325111) (lf 7379535399074901999670) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 1157552660871446598) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 945864778902454294) (lf 3227927) (lf 3227927))) (node (node (lf 127005338427527) (lf 8043591149838238384156) (lf 127005338427527) (lf 127005338427527)) (node (lf 118210990497927) (lf 9372026966613175435342) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 882782497342144524) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 9076743924857162055706) (lf 3293511) (lf 3293511)))) (node (node (node (lf 81000834017446539126980612) (lf 1144026468625399884) (lf 9076897053841562697766) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 9371873817837565493278) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 13557309462) (lf 16174948553) (lf 16174948553)) (node (lf 9150688575524852891828) (lf 945833992576483342) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 116560313385092) (lf 6862900447727854010392) (lf 1126027463479853126) (lf 116560313385092)) (node (lf 1414164371881811994) (lf 7379535393577343860780) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8120901717) (lf 1157540564095877158) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002893308837950) (lf 127552879132686) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 855771900802187406) (lf 8043681219631762702360) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564857) (lf 9150539923744552026166) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 135253487526006) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 15570108438) (lf 3359007) (lf 3359007))) (node (node (lf 128104984289447) (lf 7896107269240841109532) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 141300532297761) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551554600) (lf 8559982881516640485388) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490139) (lf 9002758795676143108132) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1089541) (lf 3342709) (lf 1126008769500200996) (lf 1089541)) (node (lf 11879686285) (lf 8043537107742221467678) (lf 11879686285) (lf 11879686285)) (node (lf 12249052440094493409292) (lf 10805673996) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 925743) (lf 7231925394598193938444) (lf 925743) (lf 925743))) (node (node (lf 25840603766799) (lf 7600770206279531741200) (lf 137452510920754) (lf 25840603766799)) (node (lf 34638307680279) (lf 6715425583125804515368) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544308438262711230546) (lf 1157532866709061658) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204310192311) (lf 8560027918612425900046) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50029725442059) (lf 7895963151853741735960) (lf 137455329689716) (lf 50029725442059)) (node (lf 8389107771) (lf 8043681231726390607918) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 945853789087875122) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 882795691481792534) (lf 3227907) (lf 3227907))) (node (node (lf 1315079681179164676) (lf 6198817663272125448220) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 42336097181701) (lf 8043699252721969889338) (lf 42336097181701) (lf 42336097181701)) (node (lf 106390194915959185433296928) (lf 1108013062487457896) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277107) (lf 91269800181786) (lf 3277107) (lf 3277107)))) (node (node (node (lf 108862792384647) (lf 3416479) (lf 16778559524) (lf 108862792384647)) (node (lf 7583703085) (lf 6863008537417445982238) (lf 7583703085) (lf 7583703085)) (node (lf 6375989263) (lf 882794047180668942) (lf 6375989263) (lf 6375989263)) (node (lf 16443662515) (lf 1126007668377944076) (lf 16443662515) (lf 16443662515))) (node (node (lf 113811198697607) (lf 7822239221555506102288) (lf 13557596228) (lf 113811198697607)) (node (lf 855785096552530086) (lf 9371765736944066543656) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16443416773) (lf 801730904430362660) (lf 16443416773) (lf 16443416773)) (node (lf 136905775325369) (lf 8560090969007209201678) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 119859250954395) (lf 7822203197156533583896) (lf 119859250954395) (lf 119859250954395)) (node (lf 16980091037) (lf 7896026217641687826484) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 13154656324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 1044932977064558614) (lf 3293449) (lf 3293449))) (node (node (lf 1324087980348211239) (lf 6862945485923151052828) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8412634141899923931268) (lf 9371909869724328706120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 6567680478356856487948) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 9076680874462378754074) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1812062219) (lf 878288799225069596) (lf 13557350438) (lf 1812062219)) (node (lf 168228903354419) (lf 9371783745845017919518) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965261) (lf 137449759162382) (lf 7583965261) (lf 7583965261)) (node (lf 134706483601589) (lf 9076842996352382992396) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 936845490254913676) (lf 6420169582758764707864) (lf 1044946177512767558) (lf 936845490254913676)) (node (lf 12416639157) (lf 7822347321140702724136) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 1107975679092113444) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 9076689875064563744782) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 17044242358287) (lf 8043600154838469885976) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 7896107283534492270646) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 1157559257941311558) (lf 16980353243) (lf 16980353243)) (node (lf 3408153) (lf 137452241600534) (lf 3408153) (lf 3408153))) (node (node (lf 1035927981128999046) (lf 8043600157037493141532) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127007486173319) (lf 9372026969911710318676) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257831) (lf 1044912086343401484) (lf 15638257831) (lf 15638257831)) (node (lf 3490125) (lf 1126027460527063066) (lf 3490125) (lf 3490125)))) (node (node (node (lf 95118293082253) (lf 6715299469142098378768) (lf 909834888814297138) (lf 95118293082253)) (node (lf 11363716799950966136882) (lf 9371909846634584522782) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1522266157846528083) (lf 141302814277654) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511255) (lf 6051225688587089690638) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447000599) (lf 7822131139562495524888) (lf 9076897071433748742214) (lf 47832447000599)) (node (lf 16845873339) (lf 9150485875051465343020) (lf 16845873339) (lf 16845873339)) (node (lf 8120901657) (lf 17248337958) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099733975230) (lf 134149948997646) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581619609742) (lf 9371846792941266337816) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548473) (lf 9150548930943806783542) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 16778870945) (lf 14967070935) (lf 14967070935)) (node (lf 3195173) (lf 16375513110) (lf 3195173) (lf 3195173))) (node (node (lf 828759099802173604) (lf 9371864809538799108124) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 128107668906183) (lf 1157503178955145228) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915945) (lf 6125057699778824273932) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440993) (lf 909824992269975588) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 2483134469) (lf 3309943) (lf 1098989370759610404) (lf 2483134469)) (node (lf 103915460010125) (lf 6641611579735509680158) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1157559254048997388) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040463) (lf 8560090967907697573900) (lf 1040463) (lf 1040463))) (node (node (lf 43432789794827) (lf 6715371526736136437776) (lf 9076843017243103920178) (lf 43432789794827)) (node (lf 65424633258007) (lf 7896017203845363302440) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368595) (lf 1157540563290570778) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957968232630) (lf 1125990076325855246) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 50031738740763) (lf 9297915701458217795608) (lf 134154512400466) (lf 50031738740763)) (node (lf 4094009373) (lf 8855364992568851546158) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 17248436274) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 11006148630) (lf 3293443) (lf 3293443))) (node (node (lf 125905692598437) (lf 7379409283991684235292) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459208065542299652) (lf 9298140900131284402234) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105567) (lf 16510099574) (lf 2105567) (lf 2105567)) (node (lf 3391797) (lf 7231925402294775332890) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2751668229) (lf 3359103) (lf 97867675353126) (lf 2751668229)) (node (lf 11879702697) (lf 8043600158137004769310) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 111061480095758) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315731) (lf 9002902897670079692812) (lf 16846315731) (lf 16846315731))) (node (node (lf 927837190414786694) (lf 9371765723749927010320) (lf 8560235113882099269700) (lf 927837190414786694)) (node (lf 1107989974287311014) (lf 7896044225443127574568) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106587159) (lf 891802896977936420) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 1125997772907364366) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478020867438799962124) (lf 9297942723055982067736) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228341791) (lf 7896107282434980642868) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 1157560357318737988) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 137450899259414) (lf 3211535) (lf 3211535))) (node (node (lf 161631833538599) (lf 8043537106642709839900) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 9372026965513663807564) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892547) (lf 7748272099076415275020) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 108861986488346) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42332338626571) (lf 878294296917508126) (lf 115459861659686) (lf 42332338626571)) (node (lf 133602945179827) (lf 7896107270340352737310) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965201) (lf 90170758299670) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 1126034056657403916) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295670937) (lf 7600761203478323494936) (lf 137452511084614) (lf 14295670937)) (node (lf 12416622761) (lf 7896161319033439420456) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101266) (lf 801732003941990438) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 14020102025498824769596) (lf 13557153806) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52231030431771) (lf 9371765728147973521432) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325167) (lf 9371846809433940754486) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 141304023007302) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 134153975529494) (lf 3244315) (lf 3244315))) (node (node (lf 2751782949) (lf 7822257242551085383708) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 9298276023513268551766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108013067185733798) (lf 137448348893196) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3277139) (lf 9076897047244492931098) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112711552835717) (lf 5829873768000938803216) (lf 9002893911361545863218) (lf 112711552835717)) (node (lf 12148170917) (lf 9371927861033094037534) (lf 12148170917) (lf 12148170917)) (node (lf 120410953392339) (lf 141303619682326) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923154006) (lf 909811796653850638) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252047979033067543) (lf 9150296712871999160344) (lf 14094516306) (lf 1252047979033067543)) (node (lf 12819325083) (lf 9372080991117006307372) (lf 12819325083) (lf 12819325083)) (node (lf 14564384921) (lf 1157560355305472038) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 1126034056791621646) (lf 1056895) (lf 1056895))) (node (node (lf 270361) (lf 7896134288639582126104) (lf 270361) (lf 270361)) (node (lf 1515697) (lf 9371927874227233570870) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 1157552661676752978) (lf 14967038159) (lf 14967038159)) (node (lf 3162407) (lf 137455328985110) (lf 3162407) (lf 3162407))) (node (node (lf 1044936280432255142) (lf 9371927859933582409756) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 972891882211819716) (lf 1157509776025010188) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136905372803273) (lf 909817294077853708) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539297) (lf 7305793448880598712356) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 11074117765) (lf 3424633) (lf 9076743930354720194596) (lf 11074117765)) (node (lf 11879702695) (lf 8043564129339985739806) (lf 11879702695) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 88520215674894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577380161131920359472) (lf 1125997772773146636) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 9961593097067841052682) (lf 6715398548333900709904) (lf 9076897060438632464434) (lf 9961593097067841052682)) (node (lf 93696104730989123407855654) (lf 9371756729744811786280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 17248239642) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 91268994875406) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426501148682) (lf 7600833261072361553944) (lf 1126035160866668626) (lf 10404369013426501148682)) (node (lf 12685107373) (lf 9150548926545760272430) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1157560356110778418) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 111061814788118) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 8855148809891132719132) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 7896134315027861192776) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105565) (lf 1108019659557224564) (lf 2105565) (lf 2105565)) (node (lf 3359035) (lf 97866870046746) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899151889) (lf 878288798956634136) (lf 107763280150566) (lf 4899151889)) (node (lf 11879686289) (lf 7379535385880762466334) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 1044923633766301710) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007157) (lf 13557137420) (lf 2007157) (lf 2007157))) (node (node (lf 1140973581) (lf 7896107262643771342864) (lf 1126015368717549636) (lf 1140973581)) (node (lf 3825655833) (lf 7822320299542938452008) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 141300801503268) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578660539) (lf 107761669537806) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10478164998020239958028) (lf 7600869289869380583448) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341879) (lf 9298239976024551850036) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 141300801781830) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 1098986069003108374) (lf 3440913) (lf 3440913))) (node (node (lf 100616656707719) (lf 7379472334386467536924) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211393167559) (lf 9150548944137946316878) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 1125977981563551756) (lf 15638241477) (lf 15638241477)) (node (lf 3162439) (lf 13557252122) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42333143965709) (lf 878297596123529256) (lf 1126027461332369446) (lf 42333143965709)) (node (lf 1089973376620331187) (lf 8043699237328807100446) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448465) (lf 141299189956630) (lf 14027448465) (lf 14027448465)) (node (lf 134705544077493) (lf 801718802353143822) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14295670917) (lf 6346391613663047041048) (lf 1126015368851767366) (lf 14295670917)) (node (lf 16711622825) (lf 9371909852132142661672) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 1157533967026012198) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 8560235084195285319694) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798350) (lf 8043618169236979400728) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499769) (lf 8855364996966898057270) (lf 499769) (lf 499769)) (node (lf 1826911) (lf 134153975529505) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 14093533206) (lf 3391773) (lf 3391773))) (node (node (lf 7046766629) (lf 9150422815860589019164) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 9372063014101892137072) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 7231817308207136849932) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424597) (lf 909818395200110628) (lf 3424597) (lf 3424597)))) (node (node (node (lf 918828891648401540) (lf 7379400270195359711248) (lf 108863597101106) (lf 918828891648401540)) (node (lf 16443187381) (lf 6641611585233067819048) (lf 16443187381) (lf 16443187381)) (node (lf 1089988771796639938) (lf 17249026070) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204444672243) (lf 9002704740385986658318) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10330573028833030774806) (lf 6420223625954293252120) (lf 15570911336) (lf 10330573028833030774806)) (node (lf 16845856947) (lf 7896026214343152943150) (lf 16845856947) (lf 16845856947)) (node (lf 16711885001) (lf 882803394304573490) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 891797393312530454) (lf 2105599) (lf 2105599))) (node (node (lf 1319065) (lf 9371873814539030609944) (lf 1319065) (lf 1319065)) (node (lf 2105521) (lf 9298276005921082507318) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 1157559258746617938) (lf 14966972575) (lf 14966972575)) (node (lf 3309863) (lf 7231862351899992031258) (lf 3309863) (lf 3309863))) (node (node (lf 1425580) (lf 6641584558137745408030) (lf 1425580) (lf 1425580)) (node (lf 1044953874766045380) (lf 801729253753634828) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 9150666052579048063176) (lf 9002749775282748817420) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342697) (lf 107763145932836) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 1597573) (lf 3482023) (lf 108862657576996) (lf 1597573)) (node (lf 1351112876781576204) (lf 7600815249972386922526) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 119860593516738) (lf 945844441829752844) (lf 119860593516738) (lf 119860593516738)) (node (lf 9150666052578913616040) (lf 91268860657676) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 17043571204107) (lf 6862900443329807499280) (lf 13557448754) (lf 17043571204107)) (node (lf 31339772796951) (lf 8855220874082240544808) (lf 31339772796951) (lf 31339772796951)) (node (lf 51132995625029) (lf 801729254693158938) (lf 51132995625029) (lf 51132995625029)) (node (lf 135805995245751) (lf 7305649321597894688782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 32437673631771) (lf 7527028270378879615000) (lf 16510435446) (lf 32437673631771)) (node (lf 4094124085) (lf 7600959373956556062766) (lf 4094124085) (lf 4094124085)) (node (lf 12765570287955625000986) (lf 111062621102130) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3187075) (lf 1107970178647539734) (lf 3187075) (lf 3187075))) (node (node (lf 10773132750418941878276) (lf 9371909843336049639448) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1663171) (lf 8043681238323460374586) (lf 1663171) (lf 1663171)) (node (lf 1056861) (lf 15570575464) (lf 1056861) (lf 1056861)) (node (lf 3506477) (lf 9076536759274302636058) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 1126027461198151716) (lf 11208351879)) (node (lf 105015105872015) (lf 7600869293167915466782) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465167) (lf 747686058359308302) (lf 5436465167) (lf 5436465167)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691))) (node (node (lf 113811198713999) (lf 7379517363785671557136) (lf 108864805060676) (lf 113811198713999)) (node (lf 105015642841255) (lf 8043600163634562908200) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443449557) (lf 137449759260698) (lf 16443449557) (lf 16443449557)) (node (lf 136905775554793) (lf 7305712371992677990414) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 102265185861787) (lf 7379481339386699038744) (lf 16779214964) (lf 102265185861787)) (node (lf 16980091061) (lf 9372080992216517935150) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 1157540566109143108) (lf 138003407790235) (lf 138003407790235)) (node (lf 3383707) (lf 882803388063301654) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682362613892) (lf 6420223628153316507676) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747289221) (lf 9150539933640156676168) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105553) (lf 141304023400566) (lf 2105553) (lf 2105553)) (node (lf 3408193) (lf 8560172040397571784730) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188989886728962052) (lf 900827138058944536) (lf 9002902911963730853926) (lf 1188989886728962052)) (node (lf 1466419) (lf 8855274911780210950174) (lf 1466419) (lf 1466419)) (node (lf 999913480378695822) (lf 1157559254183215118) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1675405039931916340) (lf 115458116829196) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 792721505079378060) (lf 9372080975723843518480) (lf 1126034060415500356) (lf 792721505079378060)) (node (lf 3825541145) (lf 9298059825442386935848) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 11007172644) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135045111048782010) (lf 8560181040999756775438) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14832345229) (lf 7600878297068635340824) (lf 14832345229) (lf 14832345229)) (node (lf 12819325103) (lf 7896044233139708969014) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 13288874054) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 1044943972181000214) (lf 3277079) (lf 3277079))) (node (node (lf 819750800968704134) (lf 6863008536317934354460) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127007083520135) (lf 9372062995410194464846) (lf 127007083520135) (lf 127007083520135)) (node (lf 1099005867796758692) (lf 891789696731103244) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3342663) (lf 1126015365898977306) (lf 3342663) (lf 3342663)))) (node (node (node (lf 81000834017453136196747268) (lf 1144046259834699888) (lf 1126034058402234406) (lf 81000834017453136196747268)) (node (lf 33538661834789) (lf 8043735266125826129950) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948497) (lf 115459526115350) (lf 16174948497) (lf 16174948497)) (node (lf 9298262528114529304756) (lf 9529638926) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 116560313417860) (lf 7379409281792660979736) (lf 134153707094086) (lf 116560313417860)) (node (lf 12685107379) (lf 8043618180232095678508) (lf 12685107379) (lf 12685107379)) (node (lf 5973385241) (lf 1044926383820439590) (lf 5973385241) (lf 5973385241)) (node (lf 140204578889951) (lf 9003056021156922195982) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 999887088878043278) (lf 8855337958876459368472) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1564849) (lf 9371900852629469298742) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 135253487263862) (lf 8523604047) (lf 8523604047)) (node (lf 3408159) (lf 1099005860212703254) (lf 3408159) (lf 3408159))) (node (node (lf 128105521160359) (lf 9150485866255372320796) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125765) (lf 2105377) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361843598065704) (lf 84671790792716) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3318163) (lf 9076545771971115532324) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 106501) (lf 3211639) (lf 945866983428735012) (lf 106501)) (node (lf 12684992677) (lf 9150341752166807830558) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082885) (lf 9396297740) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523751503) (lf 7305712370893166362636) (lf 8523751503) (lf 8523751503))) (node (node (lf 43432789811215) (lf 7895918111459421437968) (lf 8560235103986494619698) (lf 43432789811215)) (node (lf 65425170161715) (lf 7379508369780556333096) (lf 65425170161715) (lf 65425170161715)) (node (lf 12544308438262711230532) (lf 891801247240732698) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 135805189939383) (lf 90169483231246) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 50031738724379) (lf 8043537104443686584344) (lf 137455463907446) (lf 50031738724379)) (node (lf 4094074925) (lf 8855337970971087274030) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439131) (lf 1157540564901183538) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 891802890870751254) (lf 3252619) (lf 3252619))) (node (node (lf 1315079681447600132) (lf 6641539521041959993372) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 46734143692805) (lf 8043735281518988918842) (lf 46734143692805) (lf 46734143692805)) (node (lf 1827037) (lf 1157560359734657128) (lf 1827037) (lf 1827037)) (node (lf 3309875) (lf 9002758790178584969242) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1677860869) (lf 3473789) (lf 9076897052742051069988) (lf 1677860869)) (node (lf 3288670225) (lf 7379517371482252951582) (lf 3288670225) (lf 3288670225)) (node (lf 12322848423588720590862) (lf 1157532865903755278) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16846348531) (lf 909835985775804428) (lf 16846348531) (lf 16846348531))) (node (node (lf 113811198828687) (lf 7896026197850478526480) (lf 1098989372907094084) (lf 113811198828687)) (node (lf 9076653869361651925158) (lf 7379535391378320605224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 882795697723179044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641238745) (lf 97866064740366) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119859250970779) (lf 7895990173451506008088) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564735) (lf 9371765743541136310324) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 17248583748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 11945787414) (lf 3326217) (lf 3326217))) (node (node (lf 1324087980348211239) (lf 7379454319987958022172) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8412670170696942895236) (lf 9372026963314640552008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 7231763265011608305676) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 1126007669317468186) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155085) (lf 878304192388087836) (lf 1098989370893828134) (lf 1155085)) (node (lf 168229171789875) (lf 7527172388865490616350) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436448785) (lf 141304022548494) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028053) (lf 134149814779916) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12147990681) (lf 6715317487938654404632) (lf 13557612614) (lf 12147990681)) (node (lf 12416639145) (lf 7896134297435675148328) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 1157560355171254308) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711438235534524476) (lf 1126008768023805966) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 34636696870935) (lf 8855256894083166552088) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 8043681236124437119030) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 1107994370789785670) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 115462277578774) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981531652230) (lf 9150404801462079504412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023044231) (lf 9372081013107238862932) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 9395421196) (lf 16577781959) (lf 16577781959)) (node (lf 3359055) (lf 134150754304026) (lf 3359055) (lf 3359055)))) (node (node (node (lf 112710479126669) (lf 7379382255796850196496) (lf 7748515314347014651954) (lf 112710479126669)) (node (lf 11363716799950966136868) (lf 8855419026968287068190) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 185823237144659) (lf 1318934) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511223) (lf 6567734522651896659982) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447049751) (lf 7895918115857467949080) (lf 1126034060549718086) (lf 47832447049751)) (node (lf 12819325107) (lf 9371864818334892130348) (lf 12819325107) (lf 12819325107)) (node (lf 14564384981) (lf 1098969579348983846) (lf 14564384981) (lf 14564384981)) (node (lf 1153061709118423230) (lf 135249460641806) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1318945) (lf 7600977376260437671960) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 9298122883533751631926) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 16778870913) (lf 14967070927) (lf 14967070927)) (node (lf 3260709) (lf 16509747222) (lf 3260709) (lf 3260709))) (node (node (lf 8560118009301034123428) (lf 8855419025868775440412) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035269) (lf 88520081457164) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 6567779557548658819084) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473761) (lf 7748434241857140441124) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 4630618117) (lf 3342711) (lf 1107996570014367780) (lf 4630618117)) (node (lf 846773498580074636) (lf 6715398556030482104350) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 1107974028415385612) (lf 121509793849485) (lf 121509793849485)) (node (lf 1040431) (lf 97865930522636) (lf 1040431) (lf 1040431))) (node (node (lf 43433863536651) (lf 7379454313390888255504) (lf 134152364916786) (lf 43433863536651)) (node (lf 34638307581975) (lf 8043591156435308150824) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330785989) (lf 1044923634571608090) (lf 121510330785989) (lf 121510330785989)) (node (lf 9150697582724241866934) (lf 6567788565847425204238) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50031738707979) (lf 9371702677753190219800) (lf 135254024044626) (lf 50031738707979)) (node (lf 8389107757) (lf 9150512897748741242926) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 1098976176418750514) (lf 138003676356819) (lf 138003676356819)) (node (lf 3318163) (lf 1098968476816801814) (lf 3318163) (lf 3318163))) (node (node (lf 99517145063557) (lf 7822131141761518780444) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463588810756) (lf 9371927876426256826426) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1826977) (lf 17248993398) (lf 1826977) (lf 1826977)) (node (lf 3424565) (lf 7305712378589747757082) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4899151877) (lf 3383707) (lf 1125997774517977126) (lf 4899151877)) (node (lf 11879702673) (lf 8855256897381701435422) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 141300801323022) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846315699) (lf 9076689873965052117004) (lf 16846315699) (lf 16846315699))) (node (node (lf 927837191354318991) (lf 7379535378184181071888) (lf 115461874925636) (lf 927837191354318991)) (node (lf 1107989974220161190) (lf 8043618178033072422952) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232641470487) (lf 111061680554017) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302006923448) (lf 7305793436785970806798) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10478164982626875817996) (lf 9371729699350954491928) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8523341883) (lf 8043681235024925491252) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 137452108128324) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 891820483057057814) (lf 3244303) (lf 3244303))) (node (node (lf 100617059377319) (lf 9150341751067296202780) (lf 100617059377319) (lf 100617059377319)) (node (lf 179225630408775) (lf 9372062994310682837068) (lf 179225630408775) (lf 179225630408775)) (node (lf 1990851) (lf 78074720927756) (lf 1990851) (lf 1990851)) (node (lf 3260741) (lf 9002902905366661087258) (lf 3260741) (lf 3260741)))) (node (node (node (lf 42333143932939) (lf 878304192522305566) (lf 9076743931454231822374) (lf 42333143932939)) (node (lf 133603213615283) (lf 8043681222930297585694) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448525) (lf 91270269943830) (lf 14027448525) (lf 14027448525)) (node (lf 139104664461525) (lf 1126035156169048076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12147990661) (lf 7895909108658213191704) (lf 8560235114981610897478) (lf 12147990661)) (node (lf 12416622745) (lf 8043744278822639026216) (lf 12416622745) (lf 12416622745)) (node (lf 1108004270019068102) (lf 1157522971909570598) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139105067245789) (lf 1098989369283215374) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 34636696838159) (lf 7379535382582227583000) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 7896125297933001785398) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 127556906131560) (lf 16980353229) (lf 16980353229)) (node (lf 3277083) (lf 135253487173654) (lf 3277083) (lf 3277083))) (node (node (lf 57727112241189) (lf 7896044218846057807900) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 9372062999808240975958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 6051225687487578062860) (lf 1908841) (lf 1908841)) (node (lf 3293523) (lf 1126035157108572186) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112711552966797) (lf 6198808649475800924176) (lf 1126007670928080946) (lf 112711552966797)) (node (lf 134702322573477) (lf 9372026940224896368670) (lf 134702322573477) (lf 134702322573477)) (node (lf 133605361361107) (lf 135250735710230) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684415537923153974) (lf 7748326143371455447054) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1252047979033116695) (lf 9297870665461944008728) (lf 1098993771356258386) (lf 1252047979033116695)) (node (lf 16845889723) (lf 7379508373079091216430) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 137450094862374) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 1126035156303265806) (lf 1056893) (lf 1056893))) (node (node (lf 270353) (lf 8043708241229526974488) (lf 270353) (lf 270353)) (node (lf 1515681) (lf 9150666024534118629430) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 14094180434) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 137455463219222) (lf 3211559) (lf 3211559))) (node (node (lf 1044936280432255140) (lf 9372026939125384740892) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1044949476249747652) (lf 738678858970333196) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803241) (lf 7748371178268217606156) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178857) (lf 909834887874773028) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 13221601413) (lf 3449251) (lf 1126015366570065956) (lf 13221601413)) (node (lf 11879702671) (lf 8855220868584682405918) (lf 11879702671) (lf 11879702671)) (node (lf 990906280989769868) (lf 141296773808142) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140753663492272) (lf 7305793435686459179020) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 9961593105863934074890) (lf 7895990169053459496976) (lf 1126035158719184946) (lf 9961593105863934074890)) (node (lf 93696104730989123407757334) (lf 7379517376979811090472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916741) (lf 1098966830100152346) (lf 14295916741) (lf 14295916741)) (node (lf 66528440393833) (lf 9002758783581515202574) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 102815008792731) (lf 7895981166252251250712) (lf 134155988795496) (lf 102815008792731)) (node (lf 12685107357) (lf 9371909855430677545006) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356763) (lf 141304022843442) (lf 138003676356763) (lf 138003676356763)) (node (lf 3449251) (lf 945847186716147734) (lf 3449251) (lf 3449251))) (node (node (lf 125905692565637) (lf 9150296715071022415900) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 8855365006862502707272) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810593) (lf 1157560360539963508) (lf 1810593) (lf 1810593)) (node (lf 3391803) (lf 9002812833374113513498) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899282961) (lf 878294296514854936) (lf 9002893904764476096550) (lf 4899282961)) (node (lf 16174686381) (lf 7527109338470707314718) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378728646) (lf 1157552657113350158) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 68727597867093) (lf 1098989369148997644) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3288473615) (lf 9371864802941729341456) (lf 127556503011396) (lf 3288473615)) (node (lf 8120639543) (lf 7896107275837910876200) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907479) (lf 945846092506480676) (lf 65427317907479) (lf 65427317907479)) (node (lf 138005018534075) (lf 9076680867865308987406) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10537361549) (lf 7896017195049270280216) (lf 10537361549) (lf 10537361549)) (node (lf 4228243487) (lf 9372026952319524274228) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 945864784204152902) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 1107993268392067094) (lf 3457297) (lf 3457297))) (node (node (lf 127004935774343) (lf 8043555121041219354652) (lf 127004935774343) (lf 127004935774343)) (node (lf 127007486189767) (lf 9371909873022863589454) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241445) (lf 693631310174011404) (lf 15638241445) (lf 15638241445)) (node (lf 3211591) (lf 8560235090792355086362) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42334217707533) (lf 900827139535339566) (lf 134151559610406) (lf 42334217707533)) (node (lf 133053122248883) (lf 9371864810638310735902) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027432137) (lf 107762944606230) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618513108) (lf 882783596853772302) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 98966516727940) (lf 6420178589958019465240) (lf 127556637229126) (lf 98966516727940)) (node (lf 16711622809) (lf 9372026945722454507560) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 111061815795750) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609606779068) (lf 115458251046926) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86441664369572614550765582) (lf 7600959361861928157208) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056829) (lf 9150512902146787754038) (lf 1056829) (lf 1056829)) (node (lf 6376087639) (lf 134153975898228) (lf 6376087639) (lf 6376087639)) (node (lf 3440925) (lf 1098993765584617494) (lf 3440925) (lf 3440925))) (node (node (lf 97318121824421) (lf 9297996768450533867548) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528773) (lf 9372081028500401651824) (lf 4899528773) (lf 4899528773)) (node (lf 66527500509225) (lf 7305604284502109274124) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539285) (lf 7748380198661611896868) (lf 3539285) (lf 3539285)))) (node (node (node (lf 918828892453732493) (lf 8043483056850111528976) (lf 9002902918560800620594) (lf 918828892453732493)) (node (lf 12685058213) (lf 6715398561528040243240) (lf 12685058213) (lf 12685058213)) (node (lf 1089990970819895490) (lf 738678859909857306) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204444672215) (lf 1125984578767634446) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14564139161) (lf 6641584554839210524696) (lf 1099005865984163944) (lf 14564139161)) (node (lf 138001260109979) (lf 9150404811357684154414) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564270233) (lf 882803392157089842) (lf 14564270233) (lf 14564270233)) (node (lf 2105597) (lf 945840589646282774) (lf 2105597) (lf 2105597))) (node (node (lf 1319057) (lf 7896161310237346398232) (lf 1319057) (lf 1319057)) (node (lf 2105505) (lf 9372062982216054931510) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 1108000967859552338) (lf 17114587295) (lf 17114587295)) (node (lf 3326247) (lf 7305649328194964455450) (lf 3326247) (lf 3326247))) (node (node (lf 1523884) (lf 6715371534432717832222) (lf 1523884) (lf 1523884)) (node (lf 120410416455883) (lf 882794047046451212) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579048063144) (lf 9076536751577721241612) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3285391) (lf 9076680879959936892964) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p38366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459406f81a709f645ae16d8100a27b00048b5828504c60b8489e51a3863246428d0c0a10ef31de48cfc8110e6d46662818ffd029a00c4017800f0022000410d81b122d61de4142870f0e6e0284211919d1c8637d431b9198a33b0e1c203519b881201ea25ac4b7096a16328ccc27504bd465e41b879c8e8f0a6c3a3519585fa08027fec1310176004c008800d1ff9464e2e783d89ffb01e403d82111ffa105480943d1870a0f4289ed13d0239464637b854706c204f43d3918f905a1d728c6c2910e8d462e24f847e8e8f03c43a387130ef606ca8c4c38307d20f4289ed13d0ea5461e1088078a30b170c2dc51838c6616e28c0c25b04c618cc31b8275206145fe14081a88b0f1e543cb871d0e3e1e9c3af83610b0e04f28b5c1ad01e2458e3bd915d8ffe1d1a8a6c37d06e6009400f8216a26b169c1bf837d00e203226cfc63122d52f3e5e783b68f8b1f9c3e2470d8e1a000a38dc77f08e61c6c3ec4d7da29e1dd26a6d1450ea92f0e381870117851c5e00187158e2e1c526a0c71b0efd349e3bf83bb19831c6c3e34c698e161efc1dd4c5d829a047405087530e6b209c39a4be1a2ce06d25edc29322ba454a5e7c7c50fce1df25bbc7030e0217742ef8b76978717742ef8bd096fb12e45bcc3bb139f11cc3ebc7bf104e1f4a053c6ff0dfa029c36286c10b6e18a431786350c6e273c3eb8d1496eb0e645b9c7b30e0e1c1638280028faf16742d184af06d606ac1bc82af05c235e46c987d71b2d2bce10881a88faf1c0437e915305261e3c38b87d715e634ba4e7cd7905c2273c3eb87170f1e365c8a98d14939f273c8b98d1d053631724e7c2e106d606ac1bc82af1b2e273c2378d931a2a1c0c37f82510f161c2c407867b0cf218fc3048b78939f0dcc0d5859d06fe356c2028407082a05245b989cf19392dce38086fd16e619b45ba49cf8e061c041be836b16fa19b45bb89cf0c22042457f8a39015e08a25bec6fd0b2a0dfc1b589d102122d960b48a3a95e712242378b650cda2d9a3b9c71b0ee5029e2ce859522d214ac5be8387014e2bcc2dc86371a292df605386ff0dfa16bc36182fd1a292d7631b8b4185fa1b0a579c6ff0dfa16cc36182fd15e52cf61c3801f082a0ec2591d1390fa12bce0538d14918b000c89a818e814f16742ca91690a56140c37f86fd16fa16cc36182e1014e23146be8c690b5a16cc37f87010cc2099432f824703561c0c2d1859506f20dac12587890f161c1c38587b30eee1efc4078b23055e36045798d41096213446ba867b0cf20f241e18b3b035e176c2ef8b509677186c3088b5c964716b42d986ff0e0219842e48d750366075c1408cc095e745dc61d8483070e06ac1bc836b055e35042ea80290872100c1e9840907b60e6c1c88d26918b16cc2d6824703561c0437f86fd06f20dac462847308e212c4241865f15e609443c5870b0eee45dc623916303561c0c37e837906d60abc6cf84b91a9a10e48bf866d16f6182c5b04af38e021bf414282930d2a367a462c5b30b5a1c0437f87d70e2e1e3c128824f052209943308c748c1b1f9c3eb40a78b3a16542958387048e0dcc1b58d790c7a16b428181ab0e061c0437f86fd06fa0de4591878f0e2e1f5c238848916762cf45ee8be10c1618343228bc7164a2d041ff81f90452029c1418bb7229a2bcc4628b4380be304259ecb3b090618f41c387030dfe1bf41bc83730c8618fc5a18bdf0506182c0108bc907fe2f6a59dc4830c7a0e1c38186ff06f20dcc30486151676190c31f8b3d17860a0c1ff8bce97b70ec46974b3b890618f41c387030e021bfc1bc837317b62f0432283ff16760a0c5e7cd2f004a0ec2591c2e1049e452c5914bcb8ffe1f52591c2650e021bf45918bcb0c1a2f3c8c08b24979f099431e86ff0dfa168c2ce86430c822f3c8c28b2697971c0c38086ff0dfa2f743208bde9647099431e87030dfe168c2ce86090c2e460c321864117962c8c8c2c4af03f2008c0d48cc8a30709943818701164246060fc8cc922eb00840d44c69852231a26a0c5ad0e061c0437e85cb1a8206cc0da81d10c0e0f6c1db86130c362dea5bed16922ea18a431786bf16fa35e28bfc7030e021bf45bf8b770c1e2d7a8bec3e90bf92df66c991730356091c1b58379055e140c5be87130ef6080410c81b496fb1c0437f878d0faa09345be8470a2eb1bfc37e86c305c245d28bdc47304a245e63eb87e70f1d45de10d81b4a2eb091c0d587010dfa0de41b582ad0d2645cc128878b0e161ddc38186fd036a185c3068b7aa2e70a4c63c5171904e1e2a8b7c1d7036545b600f800aa2d71c0437e837906d60ab434951698a42356a5bec6430c8a2df28b3c7770e161e2c12851658042039a8abc29122ad458e1568694a2c316b438187010b4e168c2e583f50c0d457e010800aa2bb06d48add1310f15455e8ab824aa2b309348abc78b22ab1c2c3bb81b298f30a4463c5153852609428a8c789229f20943b5514d86fa0dac00e821100fa07f411480a30015452e134824ea293008c24f80e6a28f1ffc3c6514590221c328a1c673164945063388bc6a27f1c0437f82770cc144f63858777036144ee014800aa27320943d95137800644d63b588250e092c6641387be95f31c0437f8af9162e190458c513389a61a42898c8270eed44be38086ff0dfa1a5434882530b5a1982896c5d10d25) (ReplayFast.packedGroup 6 0x1e1c3f987cc900f05dc05f802f029a0ce4008800f0026030401880330206284c0b288e123f223240bd88e711b600341c0823b048608d446e88f323320c3c37d809111d648048fe81490a6a15542ad88ed11ee191410486d50f0a201c41751fd82f6051c8fe52018af6184447c51ff8f4a20dc41a51fd88b216ac8fdc4f701c947e600880010de61bf437f870111f223dc47a83130c820b1413787950e3a1e9c1b08337067a0464078875323ef209c3a151f58de61bf437f870111f223dc47a834123e30c4c16291bf8c82479a0b2c011001e004c0bb80c1017e00c401780330206053419c8a13010a05e40b2816706920d3c1a98357237e0cbc1b1858f0b22164c2be88cd029247a48f586f523ca23548f991f111fa024448451f3924e02444af51f181b60d9c00691ed03da07dc2f785f3039e002401583f5076201dc0fd51ef8cde19cc4c251ed832207ea8f2c307057609241b091e504d547ae49b809112f947a64918091128d386e1c1800b149e296e0fa802b07f5293e0f1838307d2386a46ac921012224f2466c8cd01222352509c08502fa44f426e85910b32168c27d84ff0a0213d40b38a0314aa294c52c89950df2033c5128643058a478c25f853d0a7e293c52d832d07020524197807714260c3c8f3c26f06c247963ca882d0f4d12fe37c848f0fb61c743f5881b0b1a12fc35051e38476284c187826f0f2e1c7c3c18204a3c307e446e51d583f227e28e6c4fd0d6d46be1a283471c4b00ac8d7475590221d52659ccb3195e0e026f7c39b00f528462cc83fc8e8f16f41d74587832201e219cc747029a040c0178031017e05dc0428013001e004400683391c4a0d948e08131239a0de41b6813105ae0b6c16882df0b0e280450789ff13fa039c6f781a11be212ac2568dfd0c821b845084defa3aa38046f682fd03f237bc0e482950ba237fa8eac1a70b5a171470181f90391471e11082008f971c843e5840ca38717e43124e25801a0044007801302ee030405f8031005e00cc3a383392386471c1b58363026205348ea88db11ce478406f91e30262037c0708e251be238a625682829c4b13dc46e883d0502381c0f186b911ea477471483f907fa389401585d30b36116434f84af07b2133471551dd862a0e6c474854523b9478e13a8e0105e637b28f0c02f23860534018800d0022003c0098177018200cc19c80bf0e8e471c8ea88db026247840c88df11c0237b407082f3095a473a8f0c02f238605340068011001e004c0bb80c1006200cc19c80bf0e8e471c8ea813101bd0bce17982a70c6e098a8eac131227a137427d84ff0a0213d40738a0314aa294c52c85410df24784509831523a947861b3836323bf064410b51c7829a471a8eec13d23b71d843908785040947662fd86b8a38f04c48e388db23b2237418a88e70262038427b82050f0a1c843b0813d0a8a23a422f839b1be20ff40f18e02a3b3037c8ebc23b064606445fccbf917ee0e028e3c131227a471c26e84fb09fe140427a8a1314aa294c52c83150a821be48eac13d0eba1d7c38e871f0fd61f7425a848aa3a30d1410051b78be616e2669c39b095d33466688cd3070132f60be913d0b460e0242cc13d04de1d7c40f8796867332f4098814d020600cc0178031017e02ec0428013001e0044006807900f60ce41b291c110b247328d1c62f0b712166098817705ae0b6c2c38a0110aa280c0fc800b09fe117c4fd809101ce281c1cd83c107e90ce609880bb00f20844109820d00f6040c0bb808523860ce4197836906d6216441e88db11ce002c0f681f70be617ec0de81bf11ea238c15f91a323aa23da42cc13100f20844106913d23a213ec27f80e710b2280c8e7800b03da07dc2dd81bf0b710ce609891b703da07dc2e691c7107a239c00585f30bf606f40dc88f511c6466415f8339234623dc37f91d58aae2b1c36f91d38c5216e28e1c103010a05e40b28103237e043c8e151d18b6e16bc098913d0b2213ec27f816701ce280c1d780790322473c3149000a39f06441918282a39b236c8e5c2d501bd161e18582b905ae0b6c16889fd13fe0924198858704d547262e685b8a38f05f489e85a309f613fc0738a03238b0c8c11d8380a3870da4042816706a616442b9857d227a24c40488976a38305e40b251bf86d202140b3834906a616442be913d237b25640488924a377280416d88e4a3731d8c1b087230f592b1e2ab86e0922b24540808ac6a36f46d40b2838111b6168c89e51b582f205f446d51b38056002a8d8c27b03c2069a8d6c0df234e45928ccca190202237a65ec747026202ec006807900f608341098211002232f431b902c997b004c008800d235a466465e518b8706462a8ccc387082a002c8008fdb0382465265ecfdd197a32e48cc51ad84c6097c17782fd19a2334c8d651af8ba6073a8d6c273070146ae1ce85b8a35309d413051a789f644f28d2c27501bd466615082a70701463631b85b8820305f427f8100a27b05f40804ffd82f20d240b24e1d8b6a17442e78e1b805a002a3a3d13d1ffa00c4017800f0e8e46623e0d19f0f811d1e0a68747231a386c3178e1ca3333ff489e8031005e05343a381ab010a004c0078011001a463470d8def1c1a17141c1800b0b72173c016513d806200bc0a68ffd2332086c0068011001e04c43a3913d0b5e18cc60b8dff04ea)) (q (ReplayFast.packedGroup 6 0x26a44d589b709c20d64320863d13720c0436e49a580221d743af871d0e3e1e9c3cb8361134a09ac14680f104a245c43a149a5953a0cf45464807900e26a418781f91349214638f881c900f0c4454b8a9b152a14ec2708785826e1d862c6875d105a1faa19cc17706721d8418881350eba1d7c38e871f0f4e1e5c1b0826b051a2ab41a08a7e8ec326c404889a6867329f40488a9085e705e489e84dd0b2216642d184fb09fe140427a816702da0cbc1a4834f06a60d5c1798121019e1d843c083390dea1be45d843398f0a14dc19c8b3523ca2d323c2cb3723ca2d3a3c0cba716662d2c37c91e48ec32e2437c8b83170a2e1c3a9c53706710bce19782f3155e2b1454f89af06161be415f835da37204d2179c0e706ce0cbc1798851139227a44f289e713a619c437a82bf06ba06444de8309040b0d8410287a7091720b43c0435d83da07dc2e687470d323ffa179c367065e0bcc09a875d0ebe1d8438e871f0e421e9c3f587dd0f0a0d740c887530a82122c1028aeb15da1be425a4753840a2ba21aec1ed03ee17340e78699001200ac3a38ff51ffe32c4260836117560afc5a642f386ce0d8c1ae830b06320c545c18b8517122e2c5728541097e064431e81ed05060bcc36e435f8a6a153c2aa88f111da0ce62af921482cb05dc06080bf006200bc0a6833902ca0214081836523820d7c46d82dd11ea000400882d511c20b3c47186f9105e04643a9870b0e8603cc27088c906f20db415c880706b218f4321864111da23dc2aa86e0905f0cc48f2480782ee030405f8031005e00cc0a6833902ca0214081836523820d7c46d82dd11ea0b5447088e711920db415c8013001a0004187830711ba46ec08c87cb0ea623a4385874301e613843c388ed0c8614f425f4787907a021427b800b03f2237c04888eb08b20f0490281e707f50d7e1b682b90206004c008800105ae0b6c16882df131a27fc4fe8a0f01a2282432184e506b20c3c18389f902321f2c3a98a050e1614f43a184bf01e50d6637c826f0f2a1c743d3881b06c20a64350416586be201c1b38363029a00bc008800f002605dc06080bf006200cc081833914260594464817b11b6003406d88ed105e23741ac88e90f0e0c5c8e188f70ab605228e1c0bb06b20034008800f002600bc0198177018202fc0188103029a0ce450981651192236c403836306ce0d7c417807c86b305340178011001e004c0bb80c1017e00c401981030672284c0b2800d1192236c403835f01b623b4473883d010a117c005920111d60f0490281bd0372470c1708359240715ec22351c380260004472811906961d4c47c870b0dea1d0c07985652386117c223520186ce239c048919906aa06e447c81f50bf247f630788f2a38715bc4788537242920be06d814d11ce20f4081819103da07dc2f785f30f960ec4005802b03723fd48cc809111d611641fa84f111de12ec26085b91ff218c47ff47cb82f6156403b814886bf0044007801302ee030405f8031005e00cc081814d0672284c0b288e7100e23849049199012223ac22c836b06ce0d8c464817b11b600341af88dd061e470c479920123fa05242aa855911da1e1c474435f900e0d8c0a6802f0022003c0098177018202fc018803302060ce45098165119205ec90188ed241a052429a85590ab623a447b835f0dee191436887cb105d48360a6802f02ca0044007801302ee030405f80310066040c19c8a13240623b447388072412466404888eb08b20dac464817b0002051c03b88e90a7a0d7c90682e1241e23e41ac86f5050a03c43a1870b0ea6046c2b0921511de13c42ba85aaa42b137c235858d0916484e3f59211905a1f6a907c45906d60cbc1a8857b11c616ac8f284fd0df223d2906c32f0002239408c834506961d4c47188f90e160aec37a874306c203cc3d684df0aca1fc639187f10b1948261a3920911c90d7e29e8807065e0594008800f002605dc06080bf006200bc0198103029a0ce4509800106be0c1c4728119068a0d2c3a988e311f21c2c3a180f309be159433987e98b1a1fa4905c727106a1b92901c80706d605340178011001e004c0bb80c1017e00c401981030672284c0b288c902f6239c46d883d010a00342aa84f70016480c1709209233202444758459240a16ac0de857b06b14826197834d06aa238c47c92078dea4792901c011001e004c0bb80c1017e00c401780330206053419c8a1302ca239c27b880711b6021400088e502320d141a583470ea6238c47c91990e1602443a188eb01e611641e09205096219cc1fd83f5037e17ec0f1849f0d32402c25d901c900f05340178011001e004c0bb80c1017e00c401981030672284c0b288c9100e239c46d883d001a036c47691f911ba082490147878a7a1e1a902c3c10059480e01780330062236c464832502f60e0411a800d0022003c009883d11ce036c8fc81fc84131bfc38088f711ea14fc18b863f09ca123c10487dd103e1e0a8fcc3250476475c0c88077196607dc6fec5f30761201e0a6802f0022003c0098177018202fc018803302060ce4509816511c2239c46d88c9001a201c182836f06520cb40a288dd11ee1f34474845f23f2480c1cd839d11da06a432281f71bfa17ec33452039be20ff42f981a8a3f3137427884fd09ee23bc47a88ed058a190c29f84be8f9b150c3c3c209081a) (q (ReplayFast.packedGroup 6 0x3df254ed1871ef92a4e1798506896b03bc4a341df85e60594019802f017e05dc0078011001a077c46980df136e246c0c88c810969077e179816102ca00bc009800f002200340ef80de92cf116454985aa83bf02ec070896717e22fd46eb827f04ea0e046ed823503be376415682911247238c046892292cf259c54e8c8092cf12d44b380829567023c4954a9d991a06441cd808292cf13dc22f839b1efa0ff4645827f03d20e0225ac19118fe4712179c16102ca00cc05d80850026003c008800d227a16442d084fb09fe140427a8967096a0d9c17980e7153a04a409382f1068a2ad40058ab315d21d1c1d785c503ed2ba634a8e0d1c560a545a98b4d0cda2d52559c07900f606441ff81ed0056110254eca51068e049a19cc47b08fa18d429742f386ce0ce405d82f2896b44f427f84fb0b4616842cc859102fa05840b28033006202ec0428013001e004400684b501ce471403c8a9d046a2944094812705c22acc55ac385070e1102559c013001e00440068ab31be20eac1ff841e95670994009800f001a077c0cc8275075e38348ab8e02953b44f427d80e7153a32f225ad13d09fe13ec2d1817d017612d24b3c0bb12ce0d9c1a58127227a13fc27d8339227a13fc27d82f3a35a161c1794967a27a168c2c889670252049c35e86ee953b0c6c0934a5194a202440478a1894a329440468b0686733df41c1833892cf44f427f84fb0b4605f425ac0e7238a01e4179433983ee1d1c7be42f39bae37740cc828787060eba0b0c165006600bc01880bf018205dc0428013001e0044006817905e6058415c8365238205b42ae85730af215f42bf8287023e0ce448b890f121a240c37a8337096a0b4c166891311fe19b446ac3070dca47fc1b044b5922e1bd448687531216240441780db11fd0ce61ba836502ee021416a82cf05ba269c4d5833911aa12d400548d58b2616441c1838507e912d60dc8228867305dc46a91e9105e46f2143c08502f20d940b6857f0af215cc2ae8177239612d20b0c2f3006600bc0188085001a0ce41a98161120a23f404889090afa1e720b0c28706720d5c1a9834f06920dac19782f302f200cc01780bf018205dc0428013002200340b0857d02ce04843ce896d12ae249c4a189a712ca1bd42b0814312ce16ac26e8a9d12d219bc15f91810dca20d439387a510320d8435083090c7a473c48d4a9d89f213cc4b0875312c5259e22d861112cd2a5e0c881f68f3b116453e844682c30ce41ab8353069e0d241b5836705e60594019802f017e05dc0428013002200348f491f323d646f437a882f11aa1e742c885930af205844e991ef0d2a26a67d68e1b1f0d1e7601782f306720d4c0088177017e0d248de834f23d20d5c8f586f5105e235401991f306ce0a1c1b58179010a004c007800d02ce04843ce84f109fa47bc34a813f23da37fa3ced1eb23d202143ce89a9152e2a7422f866f13c92a7634a8e1d0d2616dc318800b078a134a4f2c0db027e38ac6ff838313c926a60a185aa8f3b17ec8ec81f50d6e195432485d1039e1a6c00483c508fe134a143c33906ae0d3c1a4832f05e605940178031017e05dc007879d1196245c481828712011e7619c8357069e0d241b5832f05e605e40b28033005e02fc0bb8085001e26a4171879d0afa2acc0b3479d86ae0d4c1a7834906d60d9c1978a9c85c7234c4b6895712860a1e37a830b026a1d6c3ae87270e3a1e743d38361050e0b8a559cab515652b9625e829512952ad627b800d01c12ace22c85ab001a04b42a480e0953b05dc8f491f323d646f446686f5061604d43ae871d0f4e0d8415f8a970bf607dc27e828123b12a5e4bc80911265269e4d3896c95270f9c2204a7d870a0f040054507801a037a19cc2f302f200cc0178031017e03040bb80850026004400691c102da16442c985950ae615e42be857f0a0e047c19c8a7d122e243c48686f50ea6036c4854a7d864a0e048e2823503f528161c283fa93f3387434846958d2a16cc34c433982ee0ce441f88ff122e2424481800b0dea024441788fd1202070415689b9856a201e319826086730ce437a89ab100e25b219cc177137247cc19c89f9134926e60bb8807137208d446a91bd105e47a44fc82b1055a17440de86910b6e002a4fcc2610b6e18cc00581bd056926e60a08380900f17ec8ec83fb0d6e189c1c285cf0d36201c01582610559141e042817902da15fc2bc85730aba0bcc0b2802f006203040bb800f137212d64658917121e243437a853b026e1d6c3ae87270e3a1f843f584b50a0d26e6008800f017e00bc0b282f3135226e404291c102f205b44f3c573025927960cc83b093a717ec8ec83fb0d6e19244dec5cf0d3526e6042817902da15f42ca817706360e0411d8235119a26cc4dbc31523b604d24d9c919012224724d5c6f50df2262a3fac7250fe926a600682f301bd269e37a8338934b06dc15648078bf60fec8c986b68673250c49d882f12ad0bce0bc814b02ca00cc01880bf018205dc0428013001e004400682f305720d941b6837905ae0b6c16882df238205b42ae858f0ae615e42be857f100e0ce408f80d1134a269c4178aa7154a1d4c55149a7956a2adc3a98ab2934b2a5c549875315290ce60188807067204b2403c6f50df22b8219cc2e102ca00bc01880bf018205dc00780110672201c4d281351366) (ReplayFast.packedGroup 6 0x25e437c882f12b20c7c1c086ff11be25ea48dc355068e25f490389589087210c49e8903123324fc077893911d30d34474490388b215d41de84d309b20fec31885c9236d235622c82350e0217ec8ec878110be1adc1fd862706aa0d344de455d811a05ec0bb8085153a248422c855d09ba16442cc85a309e213f427b892f126624b437c82c50c861d4c25f89310a7a24a441ac3ff12ce106a2aec459011a05640ab8177010a157449986f9058a1c3c49780ef1246235441a86ff126a237e18991be906b05ec41a85aa91ab153c2aa89310ea624b241ac2c50df215ec49b866d0e8a249446f823b12320c3c1024745858a1be446a470f88b215d41de84468abb1164046884102b2055c0bd8177010a1c042fd91d910be1adc1fe863d125e19ac2e080ef15d2248c4988681126e1bd43a9892d0c9e157449a4339801a00440078013018202fc018802f0066058409a813702ca05dc04288e10672086411a920911d2238c38788f509fa1e02387c13502f6058401780bf02ee004400086f9058a20bc41a88e501420c7c39b83810e1e1bfc3a288f701e60c4c32084e106b123a611a81b7045120d637c817b105e239418f83810f0b1bf438191fd11f11e060bd87010bf647641c081f70b860ca40d4433982ee021454e833923311576189853906bf1b943688835106e20a219cd1fb06710d063e588e8867305ec47091f5067223d437c8459107a217c477878106820d7c2d54341858a1be42ae857b11f219b41a0878511be235447248df82f60c7c1a2838090bf11640bd8575077a16ac1fd83f50aaa15646fe478191c205ec8fa833911ea1be4162845911de13843c088ed0c8612fc3a98535152623c23c0c8f511c623bc338845902f615542d5857b11f21a543c08785848618444794781935204fc6ff8e1b1c550ce622c84fd0bf647641fe82f3895a039209bc177227a040406780d109ba16442cc85a10a0213d409b808d02ae0bcc11a885f0f0a0ce43c082bb058a2d4a3c2c34d036e26e44d2478186721e143c086f9175603bc5a9485f863e0d1c65e4781a3ca1e041838b530c86479a3c2cb4501de2e1219ccb2901de2cd2179c17714a22c24585885f15ee2c4432182c50df212fc3a9853d161a2c141ff82f3027e107a179c3390a5504de89e84f50a0203440678101026229545298a13144a29643218141058a1be48f18753197a295c1978123147a0c1c8f3413582c20594019802f006202fc0bb800f026e0ae409a82f3120a280c4d782d705be055c547878515890bce15c82d505b60b7449d88e711a6237c4b44135826e0ae40b08165005e00c405f81770026003c008800d05e604d446d88cb011a055c04788fd1212188c1ae830b062a240c0fc88fa8c4711641bc83750df21bec489891104d717d4311413586f20ddc15c81770176021427f82d705a20b7c09a8157011e09ac22c891b14fa04a41fd83f50b7a2ba248dc91b1bae37744d8c5c5034d246e03d845912363df41fe898d8b7e069a48dc39b01cd09ae5488ad30f0a26c209ac98d13fa283c4ff83110df204d43ae875f0e3a1c7c3d3879706c20a3413548df82ae1e1618886f906b9141e048808f11bd0bce09b82db05aa141a0efc4f708be0e6c7be81eb07f904de0b08165006600bc01880c102ee003c0ef8137120a280c4d7913d02b2137427d8501157a2b142a086f90f0904de0ef816102ca00bc018817701760214009800f0022003408088db011a055c0ac808f11fa04dc48442e3868e0e0209bc10111960b8c09b80e109ee116441f88db001629f4094920503820fd42b78901093e03bc269890c826f2fc45fa8dd71bba2fcc2e281a7034a2ba413f82750466243c1c08ddb0a760d541a68137122e24043ad829524150b8e08080e109ee116453e807b04af0e6c1fa41df82c20594019802f017e05dc05d800f0022003417981df04ae239c0468157124e234c06f8ae505c626dc8eb891a95cb01e40fc8126952715bc2d5425785e600340ef816115ca00bc0198a9301c20d9c042812702520d1c12b8a9d953a1d0a574c38308b215bc4d389670b560ffc27b83b095cb2a4c0ef82f302c200cc01780bb010a004c008800d01c22b945748aed024d2cce2b685aa95db08d40078013001a0c6c57689b3870608d44d9800b037207b2574ca9d0e86049c070808515d12bb65ff8c0107012bae2ca859707012ba622c84f7025215242b7825706f60df42d542578ade0c6c22c84f714fa11041fd83f5070e17bc2f984ad1c3616e412b828295cb01e403d823b03220c8c1cd8cb2956b15bc22c8ab387fe1112312c7030c492a76048808f2331269e2a4854b076124ae22f8a7d0ade23361ff84408eef0d541a3834d134d1d0e475808d1255161e3d3836083bf0bcc0b08165006600bc05f8177001e077c197858711ce023449382e386aa0d1c1a682e28b0f2a4c13281df06d60da41798165005e00c405d8013001e004400680e109ee161c22c88cd1bae377414082750956127c8ec8ddb0b56378c2bd85750e861a545728de88e870a14126878b0e161d0c3bb80f501e212f40468de9035a0aac6ec48cd81c237bc54e458785e600340708a9303be0d9c0b08165005e02fc0428013001e00442c38dd71bba064446689b38706293c00581b903e923360bb88cd136647740468ab28b0f038405d8def0b0e)))) (q (q (ReplayFast.packedGroup 6 0x82447684e50c860d6418788dd04d613c44778753097e23c429e8123068109ae22c883d10be1574477875311e10826283874308b220f4167892305ba0de40bd80850aaa13dc2d5885f0af623bc47c86950ce6082409f8e2b1bfe29f452783fa84130b547d68f8707421e1c0d4420586f20ae40bb82d705b60b4416f820504120564047826b151e2a7c56286f9105e2abc0688abd09ca190c1ac830f03f229e2135c2df05a20b6c16b8379057213fc068826b08b215743bb87810aea0ef449083048f032a5456d8ad515ae1be427286430a6e1e023bbc0ef154e2a345518aab0a6e139432184be84d70ae45698a9115422b3437c84e50c8620bc1ac8ab1061e07e453d420985be0b4416d82d7057227f44ff8a0f0df220bc06891bb141213943218359061e4752102c205140602345404205840a05dc27f80d10412023453f885d01de0c14542420988b2157442a8a0f1412283418286f90ea6282a102c205011a023c541420593f602445034137826a05840b28033005e00c405f80c102ee0214009800f0022003409b820911b62414046815702b2023c47e8909040a09ac37986ff0e02245448980db0f0a242a135c83f04d6036c19c84f10acf2434077890100160704902420591fe081437986ff0e0224548f88912840b23fc482845902f609ac102890b067213742c8859909e213f448689130ea60b14321890f097e14f441a89068673242c22c883f0aba0c1448787531219081648284f7040909ae37c826b12250c1622c817b0aea0ef42d583fb07ea1564171c5bd076109ae22c86fb122208e4135420591fe241422c817b0aaa16ac2bd8575122e243437a80ef12020d3417183810466068447d830f060a244c1628204860b0c1409f8df1095a127c35c8df707d212ec6f943059efa127c2568f810d7212ec1f48f7e85c724141828329065a068447d89150f9a241c1cd81411ef908260bb8085227a040406780d109ba16442d0850109ea280c5478abd158a2afc04786430df20b143a98abb097e2b0429e8ab3157104de09a817b02c200cc0178031017e03040bb80850026003c008800d026e082442388e7011a055c0ac808f124e257c11a82e3064a0ce41c0834d128612d6077896300160f2c1afc1b900590ce637986ff0e0225ac4b480db0f0a2582171c23502f624ec3bb82e307021bcc37f870112d647c44b442e3863e0ca40ff4209801a00440078013018202fc018802f0066058409a813702f605940bb808505c60c94104815702b2023c19c84dd0b4613c427e84f706be08d425a838106aa0d3434a86490f3a252c4c391ef1236260455a85668f3b0d541a68695135603bc26f895512a22ad4336856793ca159a1afc08d010a2a74420892f01de237c4914339811e05640ab8177010a0ce41af86f30dfe1c0406d879d120625e44bd89730f0b13943c2479d846a23a438086fd0d2a1e744a5898723de24a23cec7010dfa169c077895512a219b449289a88c932524077897e86bf08d4192817b07020d541a3834d06be26ac324890312fa251c4bc866f01b625cc272891b12ee153c2b685ab08be25bc29e858d0fd61c743e4840c8c930c940bd823507020d541a3834d06be26ac25a84590aba036c26f894b130a261c4bf898109ca47bc48d44df81de25243a9894c86bf17ec8ec86550c921adc31e8651120619ac4bd897d12b225cc37b835e867305640468177010a2a74387892f01b624b426f83390de61bfc380893512661e1631f853f0f031634909848e867311642ae89310ea61bdc37c8935126619448ec4209864a05ec0bb8085041208d447488e30672168c27884fd070223bc47a83550ce21a542b389b3027e38aa2b3c9b31f590ce641e88e911c6159c475890311de0ce447a867110861e0447745678f0a23a44718235064a05ec1c0832f06aa0d1c47c88e50ace235448c88f50cde036c47684e50f3a246c478854f1665246e37a85370fd1246637a85fb23b2195435b863d0ca223b433588f706bf0c3429f835e91ab0c940bd823507020d5447c86f511d2238c47786730c921a5406d88ed0ea623c42a7879d0b5626a428e89e5136604fc20e479d88ca47f2324c2350bf6476432486b703ea06ec34d420982ee021454e82090b221e72104c459107a1c3c47788d511ea1be406d88ed0ea623c42ae836b041247e446e48df94fa002c0de802c91ab116438091d90caa157432888ed11e223dc37b875290871bf434a89288f0323d437c84590aba23c43a980db11d915760bd891a867311640bd87010bf647644e986550ca60ff42bd83b10ab216aa171c00d0022003c00980c1017e00c4017803302c204d409b816502ee021419c815702b2023c2ae878109ba168c27884fd09ee246425a88e9046a05ec421894b130a25fc15d86f90c8620bc1ac895b060a0b8a421c0ef12a2252437c82c50c861d4c25f894d0a7a2ad44a244b592ea23a425a4781846a210c3c088d5120623a446f49038aea0ef448189218712134a46fc17b11be252c4c286f9105e256c18f834707021bf434a89870cde24a246fc0ef12a2237c49086fd12aa1a543368929994a249609f8c18924305ec1c08355068e25544a0866d0e89246e2a78a9291bf0b1437c8305065a0d844a987a70c821c743ca826e91ab11642fd8a0511a91e0611a817b11d2251c15d891b0f02) (ReplayFast.packedGroup 6 0x17fc2e4837906d609d4157813b0ed734548b98cec8ec31bfc37e82931b4e1c2e3618301014d1c1e37e835f05022ce2334c6fd06be2ce42d3837f06fa06440cb8aef019a020c45f46638b7e1c0c38085cd03c617fa1afcd890b7e1c0437e8bb70dfe2ee4381837906d609943208d9306be198468a85b30c4e17fc6cb81e319da0abc149813a8c0f036c4f6456789da1c3a041c1310406016c0418c1088a3181c2d68604889b19a42d78662845b0df40d6c37903e904ee09d804f0dfa1c2c4aa81ad16aa169c1bf837d007a033445a413b8dfa1c0c5bd81ad16aa11443808b7f0bb21bfc5c0856715c61bcc116861d100a1c843f787ab10061c7c3a788010e3a1d742268d930c822cbc3858955059605d438384e901b603f409d89d08acf1bf438589550e0e1c0c5bd870116fe06b45aa85d90dfe2e0443085a706fe0df41bc83730ec2190459785671b121dac10b80dd01b6002c03d804101962ab401382048ed71c0c380819d0322181a3b0c44d1b25159e37e870b12aa06b45aa803d0ace22d2385c44d0e0e1bf43808b7f0dfe2e046c986410e15113638386fd0e062dec3808b7f035a2d542ec84510dfe2e04379863d089a16ec2fe85b30cc21d84571822d062e1874400871d10561b542a380db13a11d8622685bb0e021bfc38181ad0bfa16cc33085cd0c0e0de4102470b81aa2cba383c6ff0dfa2e043808b7f16ce18fc0d6844d07b2364a226c6fd0e062dec0d68b550e022dfc2ec8d8887b31c0c38086ff0b76197c2d985fc835b1bf43808b7f0e061bfc5c088610b4e168c0d683d916ce18fc6c9840d07fa0fd469785cb0b7617fc00986690cbe0744132862d1a2a09343c482810e0e33243b5818c881b1704205c02307610f6637e870316f606b45ac844d0dfe2e042a1870116fe1bcc2d385a308160e2c38583fb0bae0f643b088b504621874400871d0f92103402e89d101b612b459786411b251d8637e870316f6169c1bf837d0196028c0528b010c262d821ecc40b07460f62385c40b07461c2a205c6fd035a2d642d385a306fe0df41fa840b0ec2033460888b500ba0f6406c89d08ec3006c2d185a707ea1c2e1ec840b8dfa16541bf837d06f20dcc1b58029078a05b465e8c7116e228ec0758954835b1bf443085a70b4616741bf837d06f20dcc1b581ad155a102c1cd81650842006c0058029019632f445a803b12a9102e37f86fd17021c045bf8b670c7e1c0c5bd81ad155a176c2048d891b2616ec38541ad8e021bfc2d385a306fa0de42058d93035a175c1fe81f707360e741408668835b102c6c984090b4e16746c485f30e160e6c0d684208e170f6c37e87010dfe168c2ca86690cbe0994313862b0c5a365c6bc8d15049a1e2438387b30e1634bc1f48d4909a212e45b8470b80260e520d6c1d108120f6c2d1848307360594697801307261ecc3da87070e161dd439581ad0dfa21843a9c01b001506b61ed86fd005200ac1e08045188633b45b080910359102e37e870116fe1bfc5c088610b4e168c2ce837f06fa0de431f864116ce2cbc1cd816501b6108400d800b005200ac065820500f1056e38e87c9081504ee37f86fd17021bcc2ca837f06d6151c18c858d02760d840ad810316c91d161cb8743a2721ef2394c3130da91c3e18c85470d4a1b5436ec81b0c9320b441545678b4e0dfc1be85668c4745842ff456780e203322aec63f09ca14fc3528535891a484440d45078ee2137e3f387b889bb0a0433044bf8a8e04f225ad15f042d0f6637e886100150e861b9836b014e0c0a182c63506090bfe31b82ff04c50d7e2e1862d227d0d66239834180061f543ff87108673209439443058dfe1bf43608525014d09ae3bf825799820ee2104c29117c1081611d819103d9077e1c283d882cb117c12b41618ec204f209bc595088d04d61b5859502d50306019802f006202fc0608177010a004c0078011001a05940b08135026e0ae41bc820503be236c482808d011e23f448486230412242c19c84dd09e213f4486891301de1d4c480890f059a23fc32184bf0a7a24ac483420988b220fc1bc817b0aaa13dc2d585750acd077e102817701760214167820904d6055c0ac808f03be211c4a184b512bd077e16e82cf05aa0de415c81df060a0d041af8649129624fc4c284e50c860d64187891f060e07e44ad435f89e2240a1a0c2dd059e0b5415c893d128e25e44b986f909ca190c417835912b20c3c0fc891c860b05ec25880ef0c92251c49c895109ca190c25f84590df214d429e84df128a15bc41a41df85ba0b3c16a837902f6155427b8341060a116448185ab1096252c49f89850af61be434a8987105e19bc0ef895a860b21244ba830500150d0627b855505ba0b3c16a837902f612c40778947108a24e44a884590b5615ec34a89550cda1d144a081df83be04fc6ff8a7d00160784016426b85ba0b3c16a82b902ee239c47088e311ea1be441791bb04d623b4272864306b20c3c8f0426b85ba23d441e808504d6138400588ef060b0f141af426b8aaa0b7447a82cf11c60b54470837906da0ae40bb80bb03be1e1c46e830f06020d6431e86410dba23da0efc55506da05ec0a481df03f201f2104c2cf040a021428389230e86082404680ef124e1c3c4974209840a141c3a182cf12460b7416a837906da0ae40bb88e711c223d437c882f2376)) (q (ReplayFast.packedGroup 6 0x168c26984750a462f3431f8ca1188e053463a479b90ce002a392c6ff0dfa1c0c5ef870117ba18fc3208bcd01aa2cfa14fc823053e1c943cd47b38b4e16743ae873b009e10823cec8210f2f1fcc3a84795804e002a39dc31902791ca632087288cbb3464678837906d631d4156873a897f1c0c37e84bf0bb2197225fc7030dfa12fc5d747878b4e0dfc1be80a501911cfe3a7881f0fd91c86390873e8ecb20dc3b242e380460b8a164c3d905911e163c58827101d1c3e17086c31b3513763888002881b31c468a837906d60ac46cb829502750f661c1840c85930f6426e8d2f0e1e168c2d383f509ba1c0437f837d06f20b240fb82810b86113433084a10c4e1e12387c3e30e1d1e162ca85a309a21bf45d686079a9235e425c8d9689bb168c2d383f50e061c0437f85bb08a217f436685b309b90f661ec83850b76028c38086ff0c0e1e06330865f0eff037400541878032061c283839687b3028c1be837906e60dac65e83d88593169c2d183fd0e061c0437e82c91b122f745d7865d8bbe2b7a311c5c3034d0f662d385a307fa0e1438086ff0b2a0df41bc83d903ee07d414085c30ba6113433083d70942189c26a43d98b4e168c1fe87770593169c2d183fd0e021bf46c48d2f07c612fc5d840a38dfa169c2d1837d06f2002420682c907fa028c01581f51b1234bc67681db07c62b22051c0a3019e0b24004840d06fa0de41ec8623050207da1ecc009081a0b2405180cf07b21c0437f85a30b2a0dfc1be837906d61134250862303ea06f4013813b09a605b432e46238b4e168c1fe86fd0eee188c3bf8d89097f176c56443d98b4e168c1fe83d9097d033e38086ff01a2033c22644bf8b4e168c1fe87030e021bf44c4898b0efe25b21ecc6fd0b4e168c1bf837d06f200a401580cb03ea44f44398917007e25b2164c009081a028c38086fd0b4e168c2ca837f06f20dac2dd83d905920fd41e286270c5a00a401582b502da44f409d84bf0cba262c33889868cbb1bf432e8a6d01d231c232ec0ed18e10b2638086ff0cc2036c32f40a3859200141bc80a3050246b2051c00500b6028c03d865c81471bfc37e870317be169c1bf837d0196028c0528b270c262f2232ec6ff0dfa169c1bf837d06e6033410b88c716862bd2164c00506fa0de41b9836b059232f407042c9800a0b242b380de8c9b0ad412f456786fa0de41b9836b19790b262508009081a001431e87010dfa168c2ca837d06f20dac140865d04f2035432682c90056009c26989f9056204ec2b386cd03ed159e2d185a707ea1c0c38086fd0de611443bb8623057e1dfc56489e90ace25b23bfc5d91a561c3e1ef8d448c471c042d185a707ea1bf438742c98e061c042d385a306fa0de40f682c90c460ff2164c37906fa07b438086fd05921c3e5d8898b00822b82164c37906fa07b43bb87030e02114437e86f30e1e2b244f4896d0592159e2ed85668e1f0de41be81ed0dfa1bcc27485d9198a33a40ea89bb122e0b2c38747778e061bf44c48adf00822eba25fcd1d18f233d21ecc5bb0e061c0437f83d90bfa036c25f46cd8e061c042d385a306fa0de40f683f50b9a17f2206c4ad081909b6320831304da1a943ca882d1035187604183948c0f18a46cd435f86f20dcc71441598732020e283818c80b7020c02d86fd0c0d020e041802702b1020e0418cc90dfa0df41bc877682b30d7c2eb87030dfa2ed42d3837d06fe032c45f82310de6115430e88050e421fbc3d588030e3e20746218be70e022edc37f8bb90b2a0de41b9836b18e232f40b6897114be13b4165815902ae1a942c686cd06c119a602d80830dfa0df433488bf10ca002c6088cc906f202f462180270eef07b467681d515951cee148813a823f088c0e5405b80360de41be80830dfa1cec56581ed000a169c2ce837f06e6085c0668aef117e304402d80bd13da310c0a4822303f6047c058473b81061bf42d3837f06fa0dcc00d8217019a2bbc45f8cc91822060c02d8b3901ae27b2303c86500150d7e04186fd0e022edc3818bb506fa0de46c485db03ee2b2a041c6fd0e022edc3818bb5010600741af8acb0bb6181c0d285bf1b11181e1088082897f16cc330435f8106007437e8701176e1bfc5dc835f0c8218fc59c8bb30322036c040435f8106007402781810e021bf45db86ff17720d7c45f84bf13da02042a3831903222ce4162817310b112fe041801d00da364c2e1917e86bf0d7c1408d9286bf1c0c37e8bb508aa08c40bb8083009e06043808bb70dfe2ee43798b3906260b141af897104de1e543cb871d0e3e1cec3d3875f018a0d8430384bf13d9181e04287010dfe1bf41bf813f01a204d42268a5f02a632821afc7010dfa2edc27682c50dfe2ee41898703176a115411881770106013c0c086f30b2a0dfc1b5826f0f2a1c7439d874d0f4e031407e8361010a055c0b68a5e81071c0437e8bb70e062ed41af85db1596020c3038193032a1c0437e8bb70e062ed42ec8b9b10ca175c2d385a307fa0ec42568d928e0f169c2d1837d06f2296a303c0831b26065e2e1828122e9020e37e8701176e1c0c5da835f0bb62b2c33488bf0dfe2ee4320863f16722ecc0c8819715de020c30346698b4e0dfc1be80cc86bf1c0437e8bb70dfe2ee41af8b390e0e1ddc33489ed1b26036c31f8bb28eef362433186fd06be2ce42df87010e06) (q (ReplayFast.packedGroup 6 0x1c0c5ee837d06d60dcc1bc8cbd13120b2c27685a706fe01b406688c30dfe2f7c18c854702e61bcc2d1863f0cd204e438e875f10361c7c35287dd007a175c2478baf07160ff206ec6fd0e060df41b5837306f231c465e89890b4e0dfc03680cd1186030c0698bd90a46219c2d1859501ba002c136803b15be1c1c03785ef09a6054c5e980eb14ed09b637e870306fa0dac1b98379197a26242d3837f00da03343e640dd8dfa1c0c1be836b06e60de465e89890b4e0dfc03680cd1186030c0698bd90a4609b438086ff0b4e168c2ce83a307fa12bc06e85bb0cc1034e28180d282a716541b5837f02da1c0c38086fd0b46159c01480271312134c348815284af008c00540d3818604c403687030dfa219c2ca837f06fa0dcc1b5919d025205b405780ab096a07f2064c37906d60ab42e882b081871c0c37e80c317b21bf4381836b0b2a0dfc0b48a770ac6042437f8bdf0632151c0b981390eb61c9c3f0850881871bfc37e870317be0c642a38173018603244c48725027232843b1872310621ca2064c0c30dfa1c0c1b5859518e20dfc0b48a770dfe2f7c3808bdd0b46167407580e917a604ec06480d3179a11d429684d50d0e1b0a069c2cb09da0c642a381730e021bfc379837906d6120c31f8ca10272113413c875d01a60ac2064cc710dfa1c0c1b5859506fe05a453b80e901d61c045ee84ed0186140c37f8bdf0632151c0b982e104ae2f3431f8ca10272113413c875f19121c7c8bd87dd0919030e37e870310ce030c064800a84af1bf4381836b0b2a31c41bf816914ee1bfc5ef88670e022f7437985a30b3a13b416580eb01d22f4c09d847509aa19ac34786870b72095c31e8641095e2cfc2e2825306bd095e18c85470da21b7435040d38e3a19ac40d86a081871bf4381836b0b2a31c41bf816914ee05440a780d3179a1bf4380870317ba139437f8bdf0632151c0b9806d0de6169c1bf837d06f20dcc1b580cd197a19a446189890e3a0b2c3d387eb06c2030c2c640d38dfa1c0c1b5859506fe05a453b806d0b4e168c2ce80d3004626240758bd308ea12bc21082c881931bf4381836b0b2a31c41bf816914ee0534036886706fa0de41b980c904ae016c2018787118601745f68027197a07b421742578e061bf41ff82571789032663885a306f2112c89e87030dfa31c408285a706fa0dfc03680c9118605345f6805900061c44389878d000a041c098898901be03a41328275049630aa225c7030dfa219c1be837906e60dac0148027197a26243a680eb01d2054c2df8bd30276172434385b884af1bf4381836b0b2a31c41bf816914ee041c5cc810502a2053403685a706fa0de41b986d5105220ac393871d0f9e1fac12b8027019a32f40f688c3085f1cec4c442578dfe1bf43818bdf0a8e05cc036870117ba1bcc2d3837f06fa03245f68c251186005422580030b1a10bc38c84e109d2095a36ac6fd0e060dac2ca837f02d21b5453b47298632151c379863d0da11b5663886ff0dfa1c0c5ef83190a8e1c045ee86f306f20dcc39486d5167e18f414182530e4a04ec07489888e9f17141d7473b80762b7a334c6fd0e06169c1be837f00da033446187db0eba1bfc5ef854702e61c045ee859d0c7e139439d848f00ba0e2c21086688e7b12b421045858e021bf42e882a90c661a4a2a1c01b0422069229fc6ff0dfa1c0c5ef85470a7e27dc06d8bcc862f207c3a741578f520d82036c01b00da1bf4381879a814716f42fe406f800a1c0c37e87010b2a0dfc1be837906d600a4015816d03ea07b453b85cb0b7e1f542fe8bd314fa03ac5e2808f183d01b637e87030ace262437f8bdf10ce0de41b9806f06320c4c18b89f7167e2bc409f80db0f9601b4461803d00762ebc56f8707040a064417185f300561b32037c6fd0e021c0c5ee856713120b2c276804f0dfe2f7c379837f014616142a3853f0a8627dc5e6805b027e036c03b806f167e2bc446186410456157409a8a7702ae1a942eb803d00762ebc3838ade82af05d440e88210e3e1c8c39e87a90ea203141b0815701f9157637e87031312168c014816504db00f45d740a38dfa1c043818bdd0ace262416584ed0de6028c01480270e9a175c13686a30d4a19ac31e81530f9109b637e87010e062f742b38989059613b40ba804f0dfe2f7c37985a30b2a0dfc1bc836b1036208438e87230eba1d4439d80fd13ee04fc0b48a7701d603a45e9813b09a60ab423482470aba09b43bbcbcd01b62cfa3a6c5a70b460df41bc81f507f61dda0a9c7030dfa168c2ca837906d6136415a813797a603b409d40a39ab61bf4381859506d60dfc0b68a770e022f742b38989059613b40ba86ff17be1bcc0518415026e2f4c0758c1f01fa1d343a7871d0e3e1ecc3d489f7027e01dc0378c5315e2230c0a9822b06c104de37e87030b2a1c045ee856713120b2c27686f30b461f5426984d908d219ac09b863d09421a8429a8bcc826f1bf4381856713121f542d387b9026e46723eac7030dfa169c1bf837d078a032c3e6cbaf007a230a051c6fd0e0616541b5837f02da29dc2b3898910ce028c3e480eb17a6100c37e870310ce0f2c3dc84048f931bf4380870317ba159c4c482cb09da05d402786ff17be31d407e863f0c821d345e68b3f0e3a036c3ae873b13ed1ee637e87030b2a0dac1bf816d14ee1bfc5ef870117ba) (ReplayFast.packedGroup 6 0x2efa337c7010dfa2efc5de8b5b0cde365a3adc0910132223a064c81b0eb603223a8c7010ea11c9638187010e49206e3ed881b0fc220aa40dc7db010a0dac1be822904021d6c180881b074220a2415c08506d60df411485950b4e111c2d184d11aaa10ac33847278e061c0439347e19aaa1f846d347dd8fba33d23b0c7611a3d206e3ad85b30dfe1bf436083010a060e8466e881b19e920a62158cdc900b1c0c37e8b130ebb2c6c3078b1e8eb716542d184d30fb620142ca85a7010a111c2ce880106d60df4114820105f614b48ce880f0b661c0437e8695225e1d6c129875d15f2368a3aec75d043633723aec21b0eb9207e2ed8d908eb716542d38085088e203c33847518ea21d6c54485d91501201640288011b4d207617d82628fbb337425c8ce48e231c0438887dc90372df467248058b46165426887db10022012407c42b1a792016042836b06fa08a41bc82b519f2086c1fc48018b661bfc37e8b408fc312e46c2472399f20a6c63e47118e021c8c5e187108fb716cc37f86fd0fc21b0440087db0a4230da3edc7e10dfa16cc37f86c305fa200461587db0ba2312c2e98c330d82140c1708c3b097245ec14a8c1e900320041bc87db0ba20dac3f086fd0b661bfc36182fd0561200640087da90071e2c41387bf076d1f863f0836b0fb617441bc82b10fb6313c400c22303fa16d4013800b0b9a0df41bc81c70fdf064c0fb47e1989e1f6c2da837f0b2a0df41b9836b0446009c0fe820100160bec0b480b100421f223eec7231756176c55f47db8b661bfc37e8d9b0d860c040538cec8f3b0dac1bc82af0f391f562d986ff0dfa366c36186c105fa0c0405387d519c2148406447d58dfa16cc37f86c305fa0c040538cd719ba1b0428182e119ea33842908ce509721dac8bd47cf804a06923e6c6110c1e1c4a3e4c069042d1ee609d860f16d51ece89887b48f53108c8ce40c98e021bf42d1859501911d4638187010ea11e7667c8d910f3a1ca23d3c1b50e2b000c38a877c8f3b347c1488c7c8f1b1c0c3c6479b8c222f02338c7030dfa19c4589478d97c22cec09d478784322f82064c0c909a61a523bbc7010dfa016c5eb85d917591d8e5ad866f17791d7e381870117a219bc5b547238e062b645e18ba8897f1c0437e805b097e1c8c2ee8bb08ebb316425d8ce48eb7176c2ee8b108ea32c8454385df161d1d3638086fd00b62f5c2ed8adc8e83369c6aa87030b46165426c8c7d09820a545b5473f87761cf600187bf104e1c22394c7030e021ca45bb8b510bb62d4a39dcda71a3e361414984b90e3606d239bcda717b6347a394c7030e022aa455585d9153d1c9e5b58aa50bb62db2392cad115a6176455d47238e021bf425f8ae08e3f35542d1859509b231f4260829516b50fe638086fd07f11c763818701162e2c542ec8b068ce32efc3088bba87f30fe4338866f0cda2bf2338c6fd0e020fe409d8671163d1c4e69381b48e23176456d4707856a098a379c5b50b5a007c1d646dd8c1e22840478a1e8dab186c309805a8da71c0c37e8a6514c6184450d4687829a028400191450e6d192e32586570b71119e2b886f087f32bfc8a18b1c848b119c12280ca87ef0fdc2d083f88cd30cb436f465d88ae2332320c45f0a9616aa31fc6ff05b2194435a456786321b4a2aec58f0b26107a2a2c4f10aea11642d5453f8042263209ec17700ba151409e41198006353408c44e18c560e24250847e896b0b2c276858d0e7e03f2246c62f0d85112e13581b2885f088c10040a387d2028a1d7cc47187e1a7c625435f882a01ea164c7f30e8103161188455018909b631385bb0b9216e20a9c5ef0b7104e60ba82cb09da03f43ce86a4826f1fcc3b141218c4e16e206ec5cb07f9035e2e085b880df01bc4fa89e1022a268a037c06f149a04245cb40d38ba608a2067c3850872101a061c39b084101be087810714e901b6291812e80b7034c036805b01ba305202dc05b00da167437f87010b4e01bc39e844c80df1bf438180c313ee035c06788670242002c37e87031312169c1be837f00da0334461806f0e75048638186fd00da167406189f701b62f3429f80d70e022f740678989059613b402d80d310ce1bcc2d385a308420e2c2e0848f075e1f6c1fd871d0bae206c35240d78e021bfc06b80d90899037602d86fd0e06169c1be837f00da033446180d30b3a0dcc06189f70292219c2d180bd188e159c4c4803d175e03740028023083a0fd421c8407024202ca06ec6fd0e06169c1be837f00da033446180d30ace262401d8adf00b6219c1bc800b004e157432e81ed04ea039202dc6fd0e06169c1be837f00da033446185a306f2016c56f803b227a2622069c6fd0e06030c4fb86ff17be1c045ee863f0c821dda02dc6fd0e06169c1be837f00da0334461805b0dfe2f7c3808bdd01a62cfc32082c91b25016e02d806d0e061bf45a18af0818701b437e87030b4e0dfc1be80cd1186030c02d805d1821034e1be837323bd030e2d3806d0186167420f40c384da1c0c37e80c30206054c5e680dd0e022f741be836b06e60de46388cbd13120b2c27685a706fe01b406688c301a62f6429185270dfe2f7c18c854702e6219c37985a30b2a00ec09c8adf0eba1c7440d835f0bae1a94351863d0c8219ac59f863b09aa095409b435f8b4e168c1fe87070746002a0a9c6fd0e02))))) (q (q (q (ReplayFast.packedGroup 6 0x169c2ce859505f60964296919d088e1c2e1118027039d1b761c385b8845b1bfc37e822d0b5e1b743858d548dbb1cec36e8d9a8e7708b42d781ab06f20dac39b82af0e760c1468f87610e8304ec6d38c7d0e8213043e640a78e9a029a39dc7370b46165426881ab06d60de415787030ed6181c41f873a8ecf0c0410047378e4a366a369c22903f908b60d580c9045a1b4c6cf86988dbb029c180848d8dfe1bf424646d3845a032438086fd0b461654319869109a60e861c485b8845b0e841c481ab01920c142dc8639045a20bc3ce43a18dfe1bf41d085b70e6e1b743c687670da635523c6c7370f1a08023b3c2190e751b7605386dc8e6f1c9436ec3871ae10e862d1859509a206ac37f837d06f20dac1d086dd055e1cdc0818201043208a4042876b0c0e04ec0da8b4716de1df419b830d0fce0b943a4879f105a1d9c39d8d5117ca318c371815d01ed1cee0d5876b06d60de415785a30b2a134430387030f711cde0d5836b06f20abc2d1859509a216741b980a70a5a3554100821903fe347c6b88ca91b4e1cdc3f0873b080a0a4c08787cb13951b7639285a30b2a13440d5837906d608b415a86dc8743168c2ca84d103561c0c1bc836b106a0abc1d083011aaa1e3410c876b0c0e1ee63dc87ee8f1b06ac1d083010b4616542688d5506d60de415782e11082210c36a83f91a3a1dac3c648439aaa168c2ca84d11082181c338484183560dac1bc82af0b461654268870308461dac30387ef107f04ec3088b6a907b1c946b84835819216e412c85950e4a168c26881ab045a1b766d38d910fc21b72415cb190f151c9e06487010dfa168c2ca87268d33032438086fd0b4616541bc836b055a1a62414c3010d89191667a8cdd0dfe1bf42d1859509a233943ee83bb0f7e209c3c587d308e611bc2818645049e0b843628cf88c8b120c38086ff04ca1134678869f0c8a2f52409c2e117c120168d081b48e9b1bfc37e83010e9a1b123f7c76b0c0e1c4a383c37906d616bc38347db81b604b234cc4d30d311ce63f387388fab032438187010b4e168c1be837903da18161fa86048ea313041dd47278c6644ca392c6ff0dfa2d72388c7230e251b763918726837f169c2d1839d07e503260df83790ba603241be85cb03e906fe3ea80c9037606fc2e685b506fa0de40fe86738fde002a337ca33011e22ba2efc4d90901071638086fd026a450409d41358cda19cc5af40c98fb616cc37f86fd019217342e985df100a04d410c81c50cde3644369c3010d8519be2da800b001a1f6c64c804d0d0e31b209ac0c90b9a177c10081350602364209ac5cd0ba616542d387db010a111c402837f026a1b4a2efc0c90ba616542d387db010a111c2ef81ad101e204c2158d548bbf03242e985cd105d03263ed808506fa0dac11480c88bbb28e404788b2897f1a7c33c41ad8e061c940d685df0bb62e7a0d6c7030e022f042ee8ba0819303243ed80850b6a1c0c38086fd06fe07f425f87110b96173c67a8d8f04361d441df866f1ad2100c41b9135026a1b740d64711897e1f6c04285a70b2a1c444158cf50b92111c414866f19d120ae38884bf040203243ed80850b6a169c2ca830510560e842238837101e19bc41a80c9060a3642415c0c9060a1c4425f820105f620ac41ac5c91b4d20ae2ca85a70fb60214223837f026a20bc3a888050da7326441586d2905f169c2d183fa90570534636471184021f6c04285a70b2a20ac22388290e2208043ed808506fe0bec41744bf819212fc41a85cb107e0fe441e83c3060a1d44674483f8cd60de41b582b4907b172c1fc83c30ea2364241bc523080d20d625f866b06f20dac15a866b0b46165426c83f8897f080425f882b0e231c441808cf88e230dcc1b583031026338225fc4bf0b9616542d387db010a111c100837f05f604d441588290e21207e2d3859d0e53084421044bf8cd608043ed808506fe207c41586d5097e1ca4180882f826a1c4664286d3029a316225fc3bf097e1c42415c21b0fb5207e33585d4902703242d988018dfe1bf43aec5210d811d6e3ff88128cdf1c0c3808a83162e176c58a41ad80b62c942ed8a8a81931f6c04280c90ba60dac1be8229040219bc0d683010eb506b606485cf06d6174c1bc866f055e1f6c042837d0452080417081ad09621ca41fc8cf51a3a1dac5f04729843633e2337c66f0fb6021406485d306d60df411482010b3a165440082fb0a5a46746b8466f8fb6021406485d306d60df411481fd0b9616d41bc83bf079a19bc0f78193001519be3ed80850192174c1b5837d045206b425885cf0b960de425f821b0ea219bc6c744bf86f20dac6748cf5097e19cc3948cf9232a0aba3a6c527014d06b606485cf0b46165426a81ad0fb6021406485d306d60df411487030dfa1b543ae41ad81921d341be85d30b9606b23adc3a119d91d363ed80850192174c1b5837d0452173c2d185950e22135433847118fb602142e9836b06fa08a42e785cb06f20efc1e4871119d2363c10d866f87f20abc4008d908193168c2ca80c90ba213443ed80850b661bfc37e837f0b3a366c36186c1060214ac09a86070b6a16542d387db010a111c20185d10b9a1d6c0e181bb0cde20143a6842b0c1e1d7c6a84805885635123adc7db010a07f440291350eb6298404688c090371c0c3808bbb177a207c56747638ec6) (ReplayFast.packedGroup 6 0x108410081ff03821d320e2c38906fa0dcc111802703fa1d4c10b41bd835a032409d80690c620e241164187809a1a1a034c13b00d20c1437e86ff0c6a1b042908ce10e4a03242d38595087e168c1bc836b09b20ac438587ef105d01a66aa818706f20dac15885950b4e01a42238711030f04ec31c85950b4e01a422382af071206b406487030e02168c2ce85b90b7a0dfc2018421030e006c00581bd0c09061e0d680c9027618e41c485b90b7a16742d3837f0b2a01a4223840308420abc33187030e02168c12f82650036002c1fa84d908a211f40e881b9090607f40e28203199e34d41ef818686ff04ec31c806907120dfc2d1859d0b2a0dac2ef826109b205b423e80db0902049c2974069855e04ec1c48068855f35541d7836b06f20abc3b58d1f0e8233e21f9c21904010ebe09d8389035a032431c822d8b7216fc2de87d4838b071436a83f88277032438086fd0b46165411686731a920ebc1f9822d070e16542d386cd088e101c28181ad02761c942d184d10e3e1c8c6bc8607050a032438187010dfe1bf48bd867105c206dc36185af0bfd1c8e68e8b7d1a1d1c7e366859507e60e1c2d38447080e140c2d184d1038a210a366c3f3070e08b439281ad0276168c2ca84d10192167411180270e1610bc0e581fd050a0b8436685030d7e16e42de85bb0be6365c2578d79097245ec68c8d0109120f7c5d246cd870e198c37f86fd06fa0dcc36084050b5e1b3420a82168e0f0edc2dbcb190ed90fce09d822d0e4a1d843f785a70b2a10fc41a413b845a1c941b58379055e168c2ca84d10e06181c3b5813b0c122daa116c22d1aa901a61bf85a706fa01a2116c5a70b2a08b41f985b7088e1c1c1c38403035a198c39380c90e061c0437e85a30b2a0df41bc837306d6134c34886950b5e17fc36689a5082a1c7610b81fc8e0f16542d3822d07e616dc2238727035a032438187010dfa168c1bc836b09a61a4434a85af0bfe26946c28c7d0fde12ec33845b7835a198c06487010dfa168c2ca837d06e6088c01381cb03fa134c34885af0b6e1b348b6821687e70fcc116c5a70b2a0de41b5822d088e1c1c15887119a3e369c627842b0e3d1c1e0d687070cc616542d3822d088e0dfc2ce837d06e60dac6b883870806101c29682fb03fe085c03b816d024d08b61bf85a706fa35c41c3870700d3088c013842f0ec207f4116800b016201a406647078b461654268870306f20dac38382af19f2347c6d387e1052604ec3e68b6a8e0f35c41c38595035a032438187010b3a0de41b58711080e14b417d81ff0e0e0ad42ff820504b51c462d1859509a2108c3f08cf91b4e1c0c1bc836b056a1c8c41f8710845b0dfc2ca836b045912361708477840607fa1d7c6150c16016a0d6c1ad1a9108b617d8168835b11dc1d787010dfa0324318869109621a4c14286ff06fe169c2ca836b035a1c9424686c11b3e0b84180852102d210fc0df87ef07761efc413878b04a2342a0dfc223004e02e20d6cd910b2a169c23b83af0c6208b40648d9f0e3a111c1c485b90e021bf4349837306d635c441b8403060606fc10081b7107a06b238ec0c90712203a116c3af045a161467c469985f6080223bc3af01921c0437e85a30b2a11dc339c62f226511de2d1859509a60ebc33986fd0e02032434885b70b2a169c23b84470d32101c2818d8518fa313c25d878c8d331bf438086950b2a169c22387ef1b0a31f425d87630ce119ce1168cf888ef0ebc06487010dfa168c2ca837d06f211dc1118027039607f426986910b6e19ca23bc3af07e71c9c34c43af8dfe1bf43cd83af07e618d43ae43f3875e1cec3cd8387045a169c2d1859506fa0de41b9836b1b4e364467c87b919520c0c10081ff0446111c6278407080610ac026847707e634e440f871d19a212c400c873e875f1e6c1c3879f080e140c3ee83af1b1e35d461f864588562df21d7c79b070e1e7c20187dd0c8a206c2d1859509a203243818701108210ac61d8c4b09721e743078bd1075e1ddc8e948418f361cec1c3879f080e140c2ca85a309a22104421cd810c0e2de241ec42b189d1916116864519f11f7639d822d107a1d84322c79b070e1e7c20185a30b2a134411680c90e061c0437e8ce919ea1f7432287770b7218a4678869f17a218245eb4777837e18543bb483d8ec233e23cfc73b0b2a169c22384230ec2191639d822d19d2191466b473b8f360e1c11680c90b4e168c2ca87251b4e364467c873b0c7216e43cf8447189e100c21581bf09b21c7239dc22d0e4a33e43cd85a70b2a1cec223881b989e10ac40d473b8e4a0e1c064822304021cec407c79f0b711e6e11685a70b46165421f8ce1107a1d843f78d6909b2210238ec1c50e061c040d6880f036e19c438e866d0f3521061bc836b0562071241ac5950b4613441bc836b056220be0e28d689037168c2ca84d10e061c046d38d910fc207145de86711776176c0db8ace8ec706dc40d41c5838a1c0437e876288ef0e2406485a70b460df41b98415229a085c2e285b907f611dc3a7480f8e021bf402d8bc70bb22e8a3cfc0c90446009c3cf81ca8fdf203c61b47b98712169c2ca88370ec2111a3cfc37d06f2088c0fe819503ed177e31c83890b4616742ca82fb0a5e177a3cec6fd177e10ac621478d88562de23b0c0c906f20dac158870a8e9b01d4005473b8192)) (q (ReplayFast.packedGroup 6 0x2b3c047889893770a44126482585c220924dcc2510f1644c48bb49b7972a041c4f949b38c5a16e24d5c01b00f926a639a809e80b7016c6ad49a78b62002a4d2c0190729268e2448396931b00ac0e64725a28e0932283c3970a0e2502387c21903f91c0600d813f01cd016e02d8c70881b0bec097405b8b5e26346bc89a301921c0437f86fd00b61a4c142840d1b361b04392850322f63452206c5af0dfe1bf4387405b9af2168c2ca84d50b5e268c02d87371a29016e6cb837906d6091c20682b10c12016a4d1c0c90e021bf425884bd0d22365a4c6c8011b35262e0268c5c9313148c2024985884204fc0944981842e07fa4bfc415080525f6250847c92f712c41da497980560f5a4bbc0c912e718d42dc49718c5e13524b7c385236525b600d91b292d7080c3b4496980320e624b3c1d703610ade00c82b692c335f40d8495f9a821ff2474c1d111d1256e3f2919c92b31a7c33a48018c6a20021bec37d06d600a4015822892a71e3c128494f843606c20cdc19b04c1253632486cc9293253c0758a3680cb012403249418032062a3aec0490eb924f68aa876c92771c540d9493787ba0e5449ac743076d24ce0a4832501c90c7e18f814892631524297492b8402100c057892a925f18dc8d4492d804a0eb211cc2390c0924ae1a9816a925313dc27783d0924b30b461785aa924718d4292847e92431cf41db45e38d3e178a48fc0210349247611b80cc92371a7433c476384321d8a48cc4bd08e5245e25c83ba922b31b463583808c37186c33d49138da219242c34911850a0732487c5fb0cc9242e14981b2921318d48c547a1890611f2396c72d0f41241e292883e92070a140da48ff852a094247ec389001523ee0b480b891f30c8c119838090e71b24361854d10e523de6048c07070123d664a8c93070123b6149824c847f08fc30248e984ca069a417c2930366074441781a691bb173446e480b897a202a46fc4b9077123760f181ca91ab120c466c50308e1231e23783db09620f5a461c4b1117f127c23e48b5a28e1372459c63508fe11f4261851688cf1b1c361835108cd228636486c10642169a439c3270b4d219e169844290cb18d423e42b7872a141c0c542b3856e0d94159486185c2454a42fc1db036521762de83e90759216624d847e90ab0a6c1498e5c9097127c310484985ba110a423c4f109b1145e28685170b55211636385a706c61612421d14f0ed1210624e847c907f18d4240483d84fa199241acb73072920be132824c905b004c386482788b61812412d14704a1207e2218450903718a42dd85b890230a543f0480f80561faa405c29b01ed20261f283d48fff172c1f483d48ed307543b447f988ae0eb23f5c5cb0fd51fde00887168feb0a6c0da47f3a3ee03da3a0c74110291fbe31b87e28e571cac3d047ed80460eb23f5c3e907ad1f9e27984428fcb140c23947e3870616f42dc47e184d209323eec3db09060a1a3eac3dd07711f361f083b88f970a5412647bf87721ee63eb846e8f6303d48ae84dc8f5f004c38b47ad8e2e1e3c12647ab859e0ac23d2c5c50e751e8e23180ca8f3f1404072479d84fe06a23cdd13907211b6e12686470db61e223c8c34f02d9019605e80648f1b0f7c1dc477780263c323b5c1dd0ed300440c54763850a073a3b0c4b10846077a3afc6290dae1b1a3aec0bd001e1c3437580648eb309a43abc24d0e9f45440c7474d8706035e31480d68e9717141d84749827e02023a3c5c5004a0ec23a0c60d08dd1cee01281a88e6711bc591839882e718a48c2416182e605821aec17306b912d60ba84b48e6305cc8c8405b8ebe016a09cc6f90271159e37b85668e5f1c048ec46a58df21a92351c6f90d451b9637a86e48d431be435046cf8dee1b3a07ec17501f91b4637b86d08e5b1fcc3f2472b8fe61da2001c7a300051c9e3d187908e471e8c3a5471f8f461cba38cc7e70eb11c463f387488e131f9c39947038fce1cb2378c82d0fc51bbe3ff880a8ddb1ffc3ab46eb90221cc2370c8270ff11b7e413872a8db7209440446d5904a1fda2c6c7ed0b191b363f5858c86c31eb41b046b98f560d82001c71900051ade38480028d6b0e0c8b6415d82e205720afc17102bd19762b7865c88cf1bf423346878e024732334c6ff0cd10d7e00f835e8ce700943a740c582ee0312205c38308150b8e1c182e28ce30e0c4d3416589ee0592102c2d50409198e00e91868c430e0c3a3461f8dfe2b1a303c021236103360bf80cc818f05fc06340cb82fe032a1d6c383075905260bd814888070e1c201416d82f205b20b4c17902d1181638186208bbf1c0c30f43ab87060eaa1d8c383076111f61c4847c88f70e2423d4479871211e21d4c38307510f5e1c283d687a70e141e943d5870a0f5223fc38908fd12061c4848088030e1c2004405870e10122d3c6ff0dc1167638086b88b0b1bf437844498e021ada221c7010d69059e0bc816682d705e40b544078dfa1bba1fcc6fd0dd90ebe37e86ea86ff1bfc36f43738dfe1b6a122c17f04890c1619487ca855f0d842c687f50f5d08b609f812c838b1e941b041bd86c21ec43d741ad8052077a09dc4490b26110a034c13b035a1bf403486310dfe45a436041ad8e0201a406486fd027618c434981ad0712169c2ce859506e60dac6ad85b90b7e16f40de8585038a111c41b84030606) (q (ReplayFast.packedGroup 6 0x38c2418507072e08ac3dd8003171a2fa4045818717e20d7409382fb051a2ff25c6c00515052e2e0bd817d0eda1ed45c24b898906038a5c1c17902fa280c07489049387008c5ff800d06ee05fc0bc837106f60da40be8bfb138600845fc81d5112e280c482808d17122e0c0d74b8982f605f43be877509be453c5c2c397031a2a7e241826501c50236002817f02f202324b2c17d02f2239c0bd812912ca04245f849c982fe05f454f89430076229a046c219011a02c45f449c386ee0dec5c2487d86ee05fc0bd837b02fa21f4469803b135e270c4e481b7170b00840f649c982fa05ec4698179132a27245c1c0e917dd270e0bd8179132a05fc43e80050162270c0468be880ab05fc0bd805500ae21f25c0c2d103992dfe16a82cd03992dee1ef89d28f3b083c3ce4b77911e03a443844db88560f741db44d789b6164426b4b6f811a0cfc0af4b67859e08d40db81f496cb0b2c3504b618afe05b2379c4150de52d7627b84ef07ad2d662a7852c96ab11bc591cb23072d2d4621c8402969f0e141de8b07125a15443394b4b8ba2468a5a3c4bb08dd2d1624180e0968704fc093423988c208e25a0c1cd069a0b3402d4b3f842207fa59dc3730b4e163c2a685850d912ce63038068966f0ff41eb4b35885641e2599c48301c92cbe2a6837e96530d442034a1188be28442104b27803a09ec0d04b0186fe199a0d1c21d03f2068a56ec1ff0402083c105822100d1068e0f185bf03fa07fc56e81a304420b345804aed84222bb2592c5bf164317248d14b1f9626101a090c5c302412bb60fe81ff0b562bb256bc55715ad2c761ee839496371aac2284b17891229da58ac58f08412c4e1aa834b04012c461a691d0961f0d545684b0d8d8a2c2e36486290b4d2bc601285c515e12b5e4008ad706fd1d2e3a58402961315b405384f109de19ca583c16b0aea19cc27780a68e9700942e2874b080a24b427b856f0a9211640534b05880646741ea81df156b15b455a4af58b5608a2576c01d0422150c5768af503512c0618d8068929b25343684af7800a2bc60ff81fd034a06a4578831b15ed1406280913c95eb0c6c57a4aff860204b257cc1ff03fa2bde1a38af5846a01a2578c1a905aa0692577c3e307292bb6108801d0a860b540d44ae9907e11fc27784d894b300ac52c4ae58dbe0112571c0bd00891c7e38f804495c341ec1ef907095bf15440534add83c617340d2800503992b6e01581de95b3083c0ff4ad7864207fa56ac20f03f91c7e38f87ba95a70f7c1ca4ad18af61612567c4f522792b3634f8a5b0bcd2b2e2b7857509012b262e6881a958f148441f4ac584020c740fe4ac18af6101a55ec2eb0282049a55ac4f106d52ace180812e95630bb40ff4aaf88260f9c0534aa78ba600ac5534aab83fa0d141678a92954f072c1678201068a2a5654a8200954715e40b64a9d869205b254ac1fd152708ec18e8068951f0b3c0344a8ba3a2071a544c20b03f929fe0138a7e950f05e40bd8a8585f6049a541c17f02f229fa540c02102f605f48d24a7794ee0e6253fc223016129ee0cb84ae94f3006c03c4a77964611c253ac4bb16f129960ea81b1137b210c3ba48c182f205f458c9131077606cc07680ef11b5227e0bf88c102f2223c04c889f12ea03a433780950b4a0ddc0bd85a906d205f415a81b70382070c4de81df006a010426e88bd17960fd4237848314c7008c0704a5f82f605f4070497582fe05e40be897510e2023c4774a5d8c7211f252dc7c50ff529662e983d494a7003c35b4a518af2059a527c0f707761c8c3e34a4d89de262e2ba80a6927718dc1304125869215cc09281688f9308f43e445078032141a30cc7b5163244c41db86190361244e148893a91f3033411b81fc916713cc224482989de11d426a458b8b0616242c5833712251cbe16e872e90030cac1bf476183b6179c4af81b28e6f140427a869482a717cc0a945e98c4a0dfc2f4881b0b4d1bfe00d80de8dfb14042ce41a38b7e068a320c521080916ae0fe834703fd168e2a5855108fd1656040807b047a032a2a2c49b01ce038416b913c8a2f1cd48fb80a10ec203da1c0c1e7054a073202dc05b11f10df602d88b286f3016c28b436b80b619020b5c05b0a89032602d8ae8814f016c2d540698702016e6ad8d9b100235e46cd80c900b6356c1c385b90c5e365c39b8d151b3601a41708d5b1052029c2ca836b19da10bc0b58c43105232746cd80c900b6356c1c385b90c5e1cdc1bc836b0b460ac463884bd0df901a66ad8d9b0192016c1c385b906fa1afc034919d08720dac414859502d618bc39b83790b460ac44c58c430dfe32724c5c4bd18e11bfe63886fd829a0a54519437d9b3601a46ad820106fa03241c386fd0b46077a37ecd5b0dfe366c37e86c500d210e42118503040208644148c43193a262c63848299b36356c37f86fd0a4e20a250fc5030f51286e20484230805284e1708200941f04244ef4a0980921c5a503c0750841281600c808381060e5a4bbc1d1034d25c620f801f08351fa62b583430fd1168e02d80c90b4616544bb89710b7127ee244873291af266407488d693f3264407588ce92ef016c4bb49eb93d629740838b8c93ef149409449f5860207fa4f6c1d10bcd27a60ed81b093cb086410449e18c1a11c24e9c4c10536112a4e8c9ff154a03ac48049bd9416) (ReplayFast.packedGroup 6 0x16942cb850309aa227c2e588b707a2226c50183e9182622b45ff489f8a06070c0418965080605fc0bc89c30b9a226c44f80270165227e2d28597038611a426a8503049626545bc8a0317de2fa4045889e9407070c234804b009230842938a870c75278e53f88b7016e08644e1c9e3132a11a42d2859709a2270c23987d3163205fc0be83b9007e010443849e386d20ddc15a84690b4a165c268817f02f6300c6a78c6119b612f414d88a4938711a42d2859709a2270c6a78c6119b612f438dc71b0361270e1b48377056a05fc4ca84730fa62c648fb913103622fec62b88d3077222bc01e80f4932b12e425d8c7692cb020c2d283770886100c204817f02f60d7c331896502fe05ec331835f0b4a0ddc0bc85a906f622dc53f83f503da18142284083880610241c381c308d216940bd859f02fa09b42e480830fc616e444d84af0b7e259403f807501c125960e184690b4a167c257837702f60dc40be8995188a01344b28c9e932b167c1b881c308d21694257859706ee05ec2d4817d0a0622b4492804d1916259654389568107140c0e186330b3e165c234862f0a5a020c23485a50b3e05fc0bd835f095e0dc41bb817d0cc6255e14180e2915b000458b409798be0adc62a40838c66100c20480970b9205e40bd8001116e24144568c1317de020c09382e122f60944258878f07a2137c1ed83e9072a2ffa041c37706e20dec1b4828505222fec0158a590ffe07341ed8bff03a2078c244808317f122b62d285970b52167c0008049188a307445682850522309c0158a590ffe07341ed892503a2078c2448c23010709a404148ad8092307462284690b4a165c1bb817f02f205ec2d4859f06d205f44ab84b103be0f4401583e9055a249425789f909120144456495782f205ec446917a812f18cc23485a50b2e05e40bd8097037e241412584d312ca012460e84bb08e61f64393895711a705fc0bc817b02fa234a4b2c24b17d22fbc23485a50b2e05fc0bc817d0976134c23989750fb21c9c4b28b7701d2022c530496582f205ec4abc88d04a1092e60180491861025e319817f02f205ec04b8c0319b6340c0248c31016e08640938c6104130b8410440978c6611a42d2859702fe05e40bd817d012e2fec66a812709a6315c17084bb11a645ea04bc62f0c6605e40bd824b012e22361708126812f18cc482895701123074049c4bb052245ea044c17f02f2024c04b80891119255e319890517c20a445f78049183924165fe80491851092e23485a50b2e05fc0bc817b02fa02dc0598219000a049c269824b18f612ec23987d3226206d4469c8d700a22dda44dc5a90b3e1f8c21041c3838635641bb837106f60da44698d591136356464985271b0522ee48280eb140501560bf817b00aa22ec02889e2924f0f846b948f780962fec6018c0b0b4a0ddc0bc817b0b520dec0fa83fb03b60f844d781051405234e02588f70a42306a45bc17f02f2229e0148439016522964578051139519be3378b5a838735dc0e18d5911360134620489b8a46326a0e1cd5902fe05ec331835f02f2070c03f82190446080c3a2840907fe02cc01488891136336c5328cb49137080c67583df0f62331a444ccaf14ca336243ecd7d031521be1ef87b183aa0ada3a7c3df191d01fe0bf817902f601e403f800507fe02ca38fc0010e3d1d160bf817b0a0d1c7e3a7824e8a0f006c03d431783aa3152125c2e102fe05ec10c81f900f22fbc5fd820917f9070e0bf817902f602c405b800507fe01ea046c01b0119055e07e831702ad060e18c86d0826b18b412f408d82fe05e40c1888902f626544e18135145e023401d8a03036e286400280b117d202240118bff001a0ddc1b8837b06d200845fc817b02fa070a0c1c08d00462ffc43e89c312ae060c01d824a86bb22d4128424b86d20dec1bb837100422fe4006817b02fa141c0e1c7f700061dc43dd8b84830721f409a89c3004200340bf88a7116e060c45281c304a62ff20e1c17f114a229c1b4837b06ee0dc45fc824704960a0c3c586df008a07440ee8c0b0b9a16ec30186a70561060e4e1802317fe0084002800d02f605f413280e30906060c38f839683070da41bd837706e22fe40bf81d103ba302c2e681cb030607e444d408d80462ffc002800d02fe05e40bd817d10de234c47389c3026a02344a1892703860d745f787b109620f5c60184bb180e18c423e84830e8a0edc002817f02f2108c04780b317d11ec600685070f610d760be817b11a604d44a1835d06ee0da4158495782f205ec1708107024e2fc21aec9c3026a05f44a1817f10de05e4473808d124e070c4b280050b2e2fbc1548c1712ae20a41ae495782fa258c1eb84c118050d760be8135128605e4473817b01c6094c4ab810702f205ec5428bf0826b270c00285a50b2e05fc0bc817d050a2fbc09a821906ba07440e685d10ba6305c26c8c0309822ddc01d8962826b00140bc85a50b2e0ddc0bf85a906d238940e780b1180617342e88be9088e305c26c8585089210ac5ce813517450d76010835c8a0f021c5c68be886bb008c5ff836906f60ddc1b88bf902f22fbc5c189c3000e00342d2859702f607dc5c586df008e011407482bd01da29541ae818d144a1dc43fb8b8d17d2022c0c38bf1180a04a409382fb0a460a0c13684d486bb00340be817917de2f8c0bd82650622)))) (q (q (ReplayFast.packedGroup 6 0x16942cb837706d219f41fc84430c521b1a33ec6cb02f205ec4cd87210cfa1a044e680e90d8e31ea4eec17f02f2221c1188a4691e305e40bd8a4902122772472c17902f6283a468c17902f605f4468810911c92366083854714e51c860bc817b02fa23c408388d88bef16a41bd85f70c491ae639086b8941f283c5254b1782fe05ec1b8837b042e007c03d4ad3882a007c4bf840516a203241d64abf859a0ad2547cb5d014d287e3da87b716322f2c1db8a1f08e12a161aa82290ba2161253cc233042d29b64fc8b3694d71d5408d4a4d8a9e0522512c57902d1286616c86550b39284e11e80cc9407013400144a9894612a405349f987ae11640ef49e3880a115c8ce49c38a96107a4c3c5c5093e102a4a2c01315a5241617d802104ea096c13085af0d3207fc0d38233069a083c54748f785f607fa41bc387106d22f6112821f00d122b613082cd04c503762c8859303be03741e948a9831e1234127488b85c207fa444c3e7050d1cae22b86350b4618d441f8a4d08fd19ce2488620862f0e0c33941c38b921f8a0aec36305ee2c4c5864097866a0b94395815c80ff172c1f485bd0c01015602a859f0b2e070c234852b0a5205ec0bc80578602049a02ac0570386140c03f842300aa120c04b84bb18dd0ade63487d2812b1f4c3ec913101131c9c4c1405580aa008c03f83ff00aa015c1d985a50b520eac1d885bd07f5015628181c300fe0ffc02b808900aa0252044c42302fe05ec5bc84bb011201ec5f74089876616942d48c5f07ea0f7c044409787761f5c2364055876616942d483f507be015204ac07f00ae108c0e1850314ea317a02bc38700ae025c104824b0056457c0e18057012e08240498a87120a092c2e9802b070e11a42d2837702f205ec2cf837b02fa140c093800b05c2008c15b80e3090612bc23887d90e4e094414281cd03ee09b404a8c1711fe2fba15bc09302f605e409382e1150e24142d2837706e216a41328283049e1e3c306847309620f5c1fe826d012a305c25e8bee841305fc0bc8a7e812f01fc1ff874481070aa4233405780fe0ffc0bf817b04122d44041807f07fe2d441bd83690452070c1bb817f02f205ec0be85030e8a024c5438201120a0b84156809717d23074148917b056e27e4075805700a2222a15bc17b02fa251402b88ce841301fc1ff874519b601fc1ff81c306ee05fc0bc817b06d205f42818c030096323c5438d03024e0b841568c61052245ec4fc805700a222a204bc049043622b45f04093812601240268bf081272fa40258c208107309c024850717f501fe15b817f02f202cc01380b70432100c20481c302f60004049820901060d7c331807f040622241f183950f6a2c641dc84bb18ae0c5c04b40838412024c2d281c308d20adc45b859702fe05e405984d306f6020c1bb802703ea16a41fd88f7130e22f46284987856e020c0bf81790166009c45b8209012616940e184690b2e134c1bd837703ea16a41fd852718f622f625d83e110dd082604982b702fe05e40598027016e086445b84030812020c0bd8cdb18c222f447b8c8f150e049c1048d02917b22dc0bf817b06be198c03f8d21196a080c1f187b090df05fc0be88bd12c600ec55f427784ee188a049c2b702fe05e4059837701060dc41b4837b122a009c67388b71a86100c20481c302f6140c0498c9711ee0d7c331807f1a52330c101886e812705e40bd8a87024e34441708092856f020c6c382b71881260e0da8251124b086450942b7856e05fc0bd835f00923032456c29117dd229600d80e0856f100c20481c302f205ec0be80010a060adc4568049009a2ffc5f88a87120a0f8c4528394915b100c20485a50b2e16a42cf800117d224940258c21150e2414577817902f605f4452c7bb0f6e1c9c5e584710906038c09382650cdf0b8412742b7880610242d2859702fe05ec2d4859f0cc619bc4928c23113622940ee82b6914b167c2d485970b4a0f8c492408d8b3e16a42cb85a5124a013c1fe83e30119226e0bf817b040629e2337c04d1936149c6cc40958092226a044c0550119020e1c381c308d216942cb817f02f60da42818083011219bc1af809509aa229445685cd0b96161463784bd08e61f4c58c88eb13061d445ad829b19b5260e2d4837b0c0a12f4307896582f205f45b58a6b01d2260a475c17902fa2dc453680e9130d22b61c380830112165c0e184690a0605fc0bd866f06be02542dd859f103616e4296862d18de05e40bd84bd08e61f64393812705c223fc68948ab897a45ea452c5bb06ee0da415882b50c5a4722268c2292329025623484d1189201346518a870b4a165c1bb817f02f20da40be84d5056231dc04a88a5113e022c5bb80ed10d122960bf817902fa021c0778b76913f05e40be88eb01da298204ac17f02f202544558087146102560bf81790116025444244d19a6611a42d2859706ee05fc0bc85a906d205f445b80b309a20fd46a78027132a0f7c15a8c77169a295407489628cdf070c0bf81790a06278c0e184690b4a165c1bb817f02f20da444f8049009a305c5f88a8717fa13541588bef097a0a54337489f83862fa444dc04b18422a1c6148c4908d216942cb837702fe05ec1b484d5183a0ac425e8295114902260bf817912ca226c10c8089016e2fa40258c210a4e313244dc1c301062594201840908d2) (q (ReplayFast.packedGroup 6 0x195c5b285351481030e09b8179021203f40bd813d0186042c2af856114860d6c037413782f2042442b817b06e216a42cf837b0df61bd437b8a4700de292c31286cb0b4d030e0bc810902f6264c07e88d10b4a0ddc27384e309d629045218a3d06b601bc09b89dd0186053c224859d14321a0c3278a23145a239418982c3067a1cc20a7c17902fe221c2fd803b1401030e0bc817f110e05ec4c985a90b3e013c02e80c3147d04de2d4837b026d04f60bc817f110e16a41bd845508a6291c51e81378bea1892085c0fd02f205ec08489930a7605bc3f886cd1062463c90880fd02f205ec0848993021a14ec46883710b3e042c099c63d0b4e159c472410b82f205fc443817b13260dc42cf81831496169c32786511482288c188803d02790426084859f06e2273433e810982f603f408485a906f6042c30289da821703f4084817b021627040bf887b0ac623442cb83710b3e0da42c28407026e19ac31788f109da053c29c89df0b4e18f40998b650d121a2c40c89d7138e1d940778b6e8217042c07e8563021223442cb817b06e2167c1bd83690b0a101c335862f026e23c4276814f0a72277c2d3863d02662d943448a850d1620644eb8085138e1d94077815e829f03f446884ed059605fc0bd810910f6115437d856302de0dc42cf87f110421a8431e85a70d8d04de0bd810911a20ccc4e380e918dd04ce0bd884f06e2167c29c853713be275432585a6821705fc0bd80fd021221ec42788d102f20d0c19f833b00de27044e3803b036e26b207ec10b0b520dec0dd817d0216257409b8b9309da0b2c117886302f627640bf88b902f229141bb816f06e2167c1bd814f136e0dfc2d38629026603f4188831516622b9c32c803b156e064410291c903ed04ce431817d12ba05fc45c8179148a05ec1a1833f067601bc5818b490d9600ec5b38ab681fb054422a8231055e0d8409982c90f2e03140a680fc82a308c40a8414f846213b41658319029e05460aa815102ad06f63cb80fc829f0c642a38455046213b416582af029e12d209bc22f021605f44ae817b13b205fc45c8179148a16941bb816f06e2167c0de8137058e0af41618ab716922cc42fb8333172201bc22a856b0616169c221872f136e19ac5c3854709d61fa2185c17d12ba05ec4ec8179148a05bc31e86550ca22e3c4db854109ce2532117c10b0b520dec37d81bb8c0a2e4209bc10b02fa25740bf88b9026e00ec55b4137821608bc0de813702fe22e42fb81bb08aa2e42117c179148a05ec1a1833b00de0ccc5a441bd82f6042c4ec8179148a0dc42cf831106322cc42f789b6837705f44ae817b13b205fc45c8179148a16940b783610b0e1e5c324803d170e1cbc0dd8b8f0a82139c5b882ae837718f432789b70a8e1b4209bc17f117208bc1188ab70bee2e42085c17f02f205bc0bd87210376041c1858891021616042c4858309ce138c27584ed14ce29a452b8a71066e0d6c037813707f206f41178231141a17a453743f98b4a05e416382c3141a28ac32a872e826f16941bb8179107620cc372866b088618f4327813686b7165c1b4867f0b090cde0bc817b06620cdc51a833300dd042e0bc81bb020e05fc4488721021600ec506410b82f206ec083817f11221c840b7817b06e2167c1fc810b06b60af416582c3146a29c451585f714de1154199806f091e19ac3418a690aca1b9441c87f111b217be32885a6891f05e40bd8107066601bc0bf889108aa0c2c2d2816f0c7e219c46c8a730d8a18f46d286d110621b8c3f843338b2e0da43408584821706ec083817910b605ec085833306620cdc50e8a3500de06de0db83938b2e0da41c941b7836e165c1bb83710b3e0dec1b4837f0b4e1b2c0f785850d1605ca1c9c585170a101a085c1bb020e05fc0bc88910b520dec08582310c0a29ba09bc6d114e5042e0dd810702f20e4c515872102fe22440b783f906160d8401e8137037a1f7c419810b06e2167c2f785a70c7a196c5338541027b04f4247802f106917be0dd810702f223642b38a728bd316a41bd85f90c490fe60bc86fb0df229bc2fb8a70872705e40dd810702fe224442d872106e216a42cf837b007a295c1c986fb0dee29bc2f48a72872706ec0bc81070e4205fc448810b005e000c3dd803d14ae099442d830b0b4a05bc0bd85a90b3e0d8409b813d13d60c245338393073634dc1fe85f30bde16e440d8635095d0c260bd817d171106ee0bd83710b3e05f41fc89f30b4e06ec328864f01c506ee2cf837102f60fe44f9837f0b4e18a40bc899b066a05fc43f88530e4216a41bd89f10d9e18944f78a4910460c2418389bf138a19642dc81bb007626d20ddc37706f606440f781bb0401208e0bd817f10fe08c427682cb0df218f42cb816f06d206f44118b36949305ec1fc89f30b3e0dc44e6cb0b06fd1b3e0bd859f06e20dfc2d3862910a61b24365c59706d209b42c243f982f205ec4cd833502fe21fc39085a9061a0fe44f88d990d9e175c4e686cb0d8a13b416586f70b2e05bc1b481bd10462922367c6cb059613b46cc86c50dee05ec0bf887f0b2e05bc2d4837b06d218944f78231037a208c3678a4994921a8a367c8330d961b3c34f8d95170b18bc3634b7182a203f259bcb65149319ac2c24a0f8b520dec30249cd845608c44df823f13dd0fe636583f90cfb1b146cc43f98d96) (ReplayFast.packedGroup 6 0x1a744b480cb233505661918e8f1d3a09940ac85b10ea60f2c37ecac71de1056600c8403081207540ac43239daa1bf474780190716171c132832306ca0dd416a82d90fbe1eec3b9818f04061b4a191c38b00360c8c2d7828311e2215c77848f18b3e23c2122c76f0dde191c77640cb848a032c1f5845091e316942578a5e8fbf00644b4839708120f6c3ef840291cb16bc177826311c30d3410048d9a33a100c2b6854b0a591e8e21b8410810301e43d18080864b0a0c19280e091a30b642ce48c985ae2b3a45cc3e303ba2812448c17b02fe01e2426c31b05910c8e1928323109a0dbc1928323019601e2443c7030ee121fe0f2806883930aa40e4487b86460c6c0ff4875968e004c431c3df164514e676a86f70dfa14e242dd17908dd215e13982fd232a07fc1318765869a016a184c3df1409097612e83090ec920c60a3808090071f1c1dc449b9006093a184c309090616c42d787010dfa11f423f868512da126c27a856d01f212c41c585c70b5e16b4418852f09b244f42af86ab054a1a4c35e81ff04063a2400c8ea91dae09a40c7876d0ee21dbc8fb91471cea1c5c8a5811101e6398a418c4f5014e20c426c414580360514109807890a70f7c41a484f9d961224762484d8102118c03c456b868a01a2208c4110ad5210621b84c901b91d9612e85b112da1d9241dc36306de0db415881f7039920ce2d785ad09862d7423e47658eca20cc76a85af0902148477848338036200424d8833092a11d476a8839a33a278c4c548338716171c00d8801093616bc342847f09ea15b426c80a71daa20c627a841108060cec0b5845b163644f2414cb2d144203ac49c48238ae6059a40cc819145203a449f481981de03b4470416d86a605b224dc01b0936051c073480182fa05ec06f47e9846e032a3efc82708a11e5e0e8828503911c960c687250edd1d9612e87310a711d263b987270e1d1cc601585b10ea514e676f8e8f1daa3b2400c85391ccd1cbe29d84708e571dc43c7870f8e1e0632390c5af0b5a1a5c34984f50aee134a387c1d1122209322afc2a904bd097612e855f1da91a0674884891d15157e18484830dfa157c2d885af003611f4073800b0992130c0a383cb0d02029a37ecedf09123bb212eced504ba1bde620864f1de1157e77885af0abe14848ce89e324051b96594869684bb3b5412e8e668da31444202425d9d3a3a3c76f8eed003216bc778858104ba11c428184050812187c0ea81590d8e09a417e8eae84bb1f4c3ec91310e4e17fc757919505fa0864481825c8d9f12bc27d80de8d9715242a884048cb7140c202446d8cb611b2342c01b01c91a0620884028cff140c5bc467d8f8a1834339c3bb0cdf108c4ad466985fa0b0a32dc7d1227225a232bc1d50ed206c4328c2030e1d193e29086410e564672324c549014d18fe8fb80f48bff09a44dd45f985f609822fbc3010d9117d614889828be724940da45ef8cde07fa2f4c4b1050a1a7434b458b83fe16262d583028b07287c1cb458184262ac22b5c417014d159e296806e8acb08dc03c4561956a46722afc5210c82105c4504547a27a040427a83d08a83037c8d380e68a77140c20484048a7312ec23787d30fa22c6489c839914360eea29ac02915d1023600f808c8a6717145a7453187062c22282c383160d13ae1f28aae896b18ac4204065801e0192247c04914a511561108a8a88a7284c47c43f9954e38921c9c21d151103f62e480fc823f009c08f43818b82008c256828683e718e424041f183e60dd40f8436187e219ca1a7c01b0e910d0e2b68828867f17241c0433d8c7246a219dc17d22d504f61a5813c866f0d3c512431989f2286218ac5d315b50c4e1ab8b608623174c4bc430d85be1bf2185c55710010b2631c8262858f171449642c38c72098215ec55b0cd108c62048402845f004c1f183968377168421041b78656154c1bf4191870a174c2dc418387ba26920b7c42b04361c4a0afc36706ea0ab20abc5330b1e14c20aac4c1077105462d6840f075a053e22c8402827b1af42b88406826f17442dc41338d8e1b143178ad0821f086405b410b8c62133424041098c660aa413140fd8b761a9c2ff406f82f205ec095806f1935030e8cb82e480df05e40bd80fd01860454087817d1192165c1b4806f02121614344868b133226440768c6e82130dc42cf8b0d1b3101be1b8859f00de169c33e859f06e2169c1c9406f821205ec07e80c3022a05fc0bc810f10ea283c4ce845504621bec0be88c902de18f408589a10a720c3436888310fe2139c27184ed132e26644cf865506b6263c03782c30b15042e0bd80fd018604540bc810f109a0dc42cf837f0c52042c32c85b8821703f40618115021e05ec0bc884d02fa192c071410981fa030c08a817b02f2043c426817d0b2e0dc42cf83690abe15844cc806f0b0a101c34286890b721b1c2d386570cb2038a061c17f02f216a41bd8109110e030c22a8605148d030e07e88d102f204240bf8887018600f451e803b0bd22802061c17902f60424061806f0c12291a061c0fd11a2030c47884ed059604dc0bc817b0212264c29d859702de0dc42cf836902161fc441088310b0a19ac09986a0821703f406188f102f205ec08489930a7623442af8505148613b40bc88570b2e0dc42cf83690b0a101c33586890d0a1b1c2dc85a70c7a))) (q (ReplayFast.packedGroup 6 0x45da59cc79d167130ae2cb85a509aa29b2612c14d0a2d2fce25e846f05222fca60fc14d02392ede1488bb6983301346dc4c159b3240b45768e52982701347784c118912449a604c4891709159e1b4859f06e20c0c2b3493d927a062a603c94d232a3006101821910f927360eb89cc97f315dc2034bed85220a5482b4b7196e2202a396c04d029a2fb426e45098a121cb4172453b8a7620d2357c3ed0d5e17f25c8c04d029a2e4426e435186a21a425dbc04d176d2fd66798aed1c112fce3e987d922621c9c0d988e911d928a600b8a2897db457407b4be7984e2bb46d5474189121d025f2c4bd10b623fa5f1c62717bf1a9c3324bdd8422065a5ecc6a70d212f5e35381a90cca06de0db8660968312c407a48dd91ba078c0d38b41034925de4bb81b297ab2dfc02d4bd399be2bb47024bd1869616125e6caed042222425e5ca8304460fe25e4c6670cbe0b6445944798d9611e248dc91b0cc91e9e14887a696df2dbc2e185bf21c12f1e10189f4978b075c21e495782fa167c1b8817b06ee1694257895697873a3c2e18eec97830b841284bbf9fca16ec7f04bbd880e1a6a5ddc04b17731c5c5224bb78e2e260a5dac2910f592ece1088787167d0d76148835c97630f8c41a4baf809a29c25d6c78f0bfd126677285bb1dd90de60538379093211e25d5c40913492ea686f85bb21cd10f638a894e886b10f421a80a6899f133c21e81de970f2e1c5b24ba7819636e238cc71904a12e960b480b093cb27948264ba38a4e10125d0c0cb1b652e7e134899296eb0994098846b01c603e40794b0f82fa0dc40bd837712ad17de58785270bed1bc636686f10a1127be5ba89ee973b012c6d94b9b8efa06ca5ccc925030d2e5e3d1851b0a2205625cac04d13a92e4e0268ea697231bb408e478783fa0b843c34741897a0a543a084be8f4746743d18404971f0a444c18b8d89be1834397c72f0731158645b8560971710e445b8b0497132c145c3ca1907f1231e3ec87bb118e0e5a5c2c04d11992dd626f860d0e5e25a25b9c29122ed2d968ce8b6508052dc6089847296df40142dd900893e327c40714ac1891a09421a8c69706a22b025b2c3ff14b22ad418a4b6187da131c1eb456196a210e452c8561062929265249096969f0b4c2ce4b49869205a258dc5af16352cde17b8200966316bc4504b2d829a3a12594d0ad0b8a404a4dfc9bf0b8216f488f4b23a2ce26b258dc8231ffa0c4c3644b0b88e62c2607b811504a12c1e80985c322092c0e7aa85c31e212bae57585bf0b863d9a575cf130b763c5a553caa70b7e170c87f4ae787ba1f7a56dcae715b52ba682c85bb20bd2b9e2df85c3223d2b6e81485bb20412b4687e85bf202529a65349110959f3d942dd8f6c8e7b1cf43ef4ab7a1fa16ec8824aaf8032005c6fa4aab89760a4404489830fb21c4438b8473022603da553d0150b764042545cdfb0b8a389a544ce4f00963f3a044cd41011127ce0a689f2950b01346f14a77a12616ec84b4a738afa05a2538c71713dd29be7e485bb1f9d29a62dd911491531c5c4544a679b8217146e24a579fe217148394a538096267243ec1d710fa259a527c32b0d8d292e2448b468faf1f7c3eb8b4694930f743dcc4bb09121ee43ef461f8b8616bc29389f506021014107861e948f3cec337c66f148b0a444c1c77d0f1e260a118c2311241290e02580029483012c4664a3f8b8637ea29dc53b06b123365ba800308121f644668404947b16f47134a358b82389a516c4bb133928ae2dd8e4a9453012c38b4a258bfe456c4d64a238e6a027238cc11d0e321e3a50fc521233928762608295149d286610c8423030d283e0fa81a0940b10ac500c21b030d27ce26080f693e303e407849ef84d222a24f5c5272339277e14889dd83aa276e49e818c926b0f7c49a48a98ee21e3c45449d987ba1f1c3dd8183876e286c0c149d7892611e23e0c04d127e05343e049d58e2e273e0eb87710efa27360c5865112cd271e69485bb1a61271628d84468cfb19f43be49ad83ae26b24e0c1cf059e072a337c4bb0f8a1834337893e937f42fc2dd90c293770a444dd47f38fe61e2a04cc93f01ee02640da49bb81ee45748fb87c30fa619ca3f2c3dd0fbe1f0c5e587bd227212ec1ca84090fca10124dbc21113e926d621582b68f831f0404e49ad852206ca42bc8571349268615281ce933f01344cec00313371f1c3ec8672933312ec4e787de932f2a0c2d682230e16047c555842e93271dcc39388a8928b12244814935926a25124c7c1cb039e0b3c0fb498b8fa645ec4bcd1f712db044407b495d87be1224452495b87be0eda4a6c2fd03fd187e30f86c6927f12ec1dd4939882a171a15bc4bb056e2d1a496cb73045d24461a98168920746742018503081229da47cc4bb0cff25fc20a84230cfe1012478c341168d08c62118231106922961cb88578e861f7e25d83b88e63163c2cc84d28a7308340ff432380d22bac2d284d2819714e439880ca84bb15bc498424589620c52065c53904ba0c8c0658483048a3b522b2c13f01c109162d7847d0986132423f850b119205640bd88a482b3104405384310805032e13281591d1e006474c81d5031a1db489881b301960a6c73340cb864616bc0ac8e8f1db2133423e838b0b8e006c06d80cb041a15940fe40cb803209940408203040a063c3b8824509be) (q (ReplayFast.packedGroup 6 0x19460ea878b0f1244c48a781af0ca21da2399c72d1ded1bb6376885b20891bb60af90e8871b004c1c686ed0912057c39984bd052a30ec5f2846f0e5a1f4c3ec91f7101623b47ee85bf18e22f4a476c5cb17163a72399c4890e66441c406c5cb170a2e2c7498c490b7e2bb462347338b9612244f7905104d212242ff8bb50e4e013446380291db10e363768489048e057c15987330032005c006846909ae040c1c5880d097a0a545f2846f16c60b843e991f701ee04540838b691396152425784f7169a07fc1c6830516ad20368058e370b7e2f32399c6ed0912057c39990d3097a2f9423787d323ee410c405ca4f10151cce406815f0dda23b423484d70912091c159810312d612f414a8be50e660b8420484050a3624ac5198a4f822230ca4b5c15f1a9e402c2df8a4118d123b62448c3b13de434a376c15f11da004c4b585d70dda442c619804b202a38fc6af8aa715d91bb62e58b8b0dda12f414a872d1d2231142df8aed196230ca376d065205e3bcc148804d029a2e1439684dd176a120c23586ed04ca046c098916492d700642e5896b22160a54527904e92d700645c5896b097a0a54396885b1d3d24963fa892511fd25ae00c90651de6013438b835d0ee20b844b581fe91db057c2eb90ed208e2ac45b780131866012c4764ab1852a0064527cb710efa07540d9480d802620340af8ab1149e172c244838508d2091c31d8b61203216fc2dc4b618b961b745c58b850b7e3a52527d10d101a172c234815f048e18ec52785bf0db92ac60af8ab1091230ec4f7910e956306048868a4f901a172c608480d82be43bc24490d50e5e40342df904921e200845f9472f891227ba2f4c1e3023d0fb689e85990291057e60a815f07da17a42eb8ad10e5d1d260158019091209a43a488c68bd318bc2e485d70e5e16ec00c8181156e12245cf87d9101a231c2f480290f1e1c5c514804d17411cbe1c28b208bd31224134864708de17a412644c7823e088c1138a9487db3054867815f993a057c63a433f8fb21eec397415f8b7616fc1c385c9048e11a41c58b8b067e057c0158b61001600341f6868112ae2e1a0afc62f0b92091c0af833f0b922e2c2dd85bf0c5e175c2638a4f09122efc0098cc4949f004c1f644c797160e1c12384690716002c00683ed0912255c60c8bbe87db2e146118b9719290cfe2e485bb0b7e18bc123846907163294015833f16c2255c5b283f9086e10c410e8221014e01a42888ab105da293a0afc5a1098e0fb4354869702be2c441568605059e1142652ccc1003217245c585bb0bae32942448ae9198b0a4424180051dda01340a6872d0e1a13742358755228e046c126813104ca039a660c0190b922e2c2dd85bf0c5e175c123846907162d84652848912ae2ba460ccb8b172e2c1421b8431014e144420285570d8e0b841ae8c631831329600c8b8513de3bb264ec5d718ea16fc64e8489175132765d4900713df00644f74c75870e2c823cdc469233a100c46c850308120f4423883db0f361f42631c01700960d7260acc15221216ec2df85b10b92040c2348c1118ea06b401585c90016003463184891dea36845c44c638b92175c6314c758b92175c877900d0912006463141ad887223640d64c11993a1f643dd8c111949305660a8489198231d486a910d070a04da63ac5c918ea00ac1c386dd1716189c0058ef51b4200345c44c758b9231d2660ccc121aa44341c2826c9983172463a85c90dba2e2c31390671dea32f60268b730f5e1df263acc7521dd32ce1c387949963012c6dc41ad887206b2650cea30872412260ac5c9182a328486a83850056004c4638c7119531d4c7214ca18b92175c36e86270026318e123810318b20e1c5c28ecf0056457c4638ca118c5305688483870b9209b460a8c9d0fb21eec652c4710a0610142048969205932766a08727193a2e2c6508fe916e63a52650c0191326280c1348ef4971700a45c54c158302290460a4c9da09240342ff90ee993300ac8af4c95948236a2529c01714a5323625c8b54905f1f0c3e391471a8220ba155c4b905551efe24487be9913045c2394c858972267a640ca83044610bc08f81fd05ee079c54946199eca060e00c83dd03ae273c30c87c503052d5600c8b54931712e414980898112266a3afc30113ea1d7c394438f89760a543f9838f18f226643ef878f0f8623fc8ae8979822a03da3f9c4bb052a30cc4bc811702261fcc47f49798976262c239497792f21f4a3c2c6670cbe099434e824d0f0a19e2476d0091a962bb471a485b96e22912155c2ab08de1f4c3ec91310e4e23b4132824912ed0aae25c885b22a5089e1558227039d05c60b8817501e1090e230824298fb180c121c2430c0931ee25c846e98c7409c6318e9498f31f1430687df071e2d1a63ac6270db931c600b8a4291bb173446e4c6d8c4e1a9c32f4c6995da38da631c5cd18b104de313813698b3088c5628c5898bb1c2c08f8b110f5522ae14a88aa98b310bc38583450605314e14a84bd0e5927366a089cc989f01246df4c4b8a5a1012623c8cd148201346dd45f78bee1d9a520c01714812dc65b887169887080c3c3c78703fd30fe13281d122b117ce2f9915296e312f45b8435786ae16125b8c7110c1a2dc261dc4bd0912216c4084c37809630ce25e829509ba0d648ae914701ee045447f4c2f8e2a) (ReplayFast.packedGroup 6 0x177c05084c70f2e0e1c5c2848921ce04dc2e190068f2f06b41c384691d0e233442785c3026d131e05081ad098e177e0268ec8898f02840d685d1119a1c3438286b709ba120c3aa914f23ee451c24682191d9205340c38423233a140c5c8811b05c204c40ff8203118a099412489f0891b08040fe82e1040609443cb8940835b174401382231506268426340a1814206b43cd80c7091a215c2ef804d00963a6c7408ea117ce1d042e18e9e8bbf30cc830448d90ae177c6198857018e416c7508b850e0a453c3b5848d0231215e1c380290872467428188570096218c25e8295115625dc23948638ea6382242bcb510812031c5d88c3320b51e6e82281ad8142216c0d6885b0522215c2d68b8b0f362ee4431878690af216c3cd885711da0b840ff8bb910c701340258e93042236ea42bc291070e00a45a8800b17721e1c02580751ca11e6e42d8291018e1e6c5dc8787009a080c0f38ee88f370a445dd838700522d44005878700ea080c72681e783ae24f20d6c29117721e1c0258e3709e2084480540a1835a173c3cd8b8b03ce02847f185c31d3a2e14244905e8f37079c0d685cf070e040c36e91a30c4e419c244879b170a32820f3c1ad01420a442e78b8b17721e1c026804b1d1e08446db41ada08a0a440508bb90f0e012c80382111c6502860f381ad10ae218c08185ad17162c6c05085df809a3a72050c0c70b5a2e2c74e814d170a1c348cf811905c207fc1008203043208cc46280a10bbe08a4124860b162228da08cc04d09ba451c8ae8483029a0462431c2910b5a031c5c58bb9009a3b94113c9ad03ae1dec49e9147158106b60f390eb20c611a408185ad035a304c5dc41e783ce18bc113885789e24112406c2650d0913c614884f104a20b840ff82030fa3075449e44f1852219420f3c1e70c4e43ac113c5cf0db9079e0f385cf0e5e2e2c83387d11771079e39790ee834700745e640fda02e216c7ee40c7802603f406387f303461734081824703ce0f7c39e804d1db222c462c41e781fa031c3f981a30b9a12ec081824703ce17a462c84f1009a3bda0f3c0fd018e1fcc0d188dd03ce0134458895d1de5079e25d84f081fb031c40685bb0c4e0f7c452848317be0a040d1880d0b76031c42b83df114a120c636862717be0c9c0f380fd12f23a2207ec80d0b76031c1ef88a50906189c5ef826509760ecc1c588a901fa218a0f3c5cd023e009c541822703ce21fa406c857018e068c406895d12da3b5c1ef8978901b031c4ae8857018e068c2e683df221a468c004880d1dae25e6026873c90af0e1c0d185cd018e12ec136897903c62c9408f885692f30e1c0d1826d018e12ec46e8b4b12da25e44ae8e91132f0f7c026853a92f312ec39783df0a7601340258ba692db009c4cb48dd8346173406384bb0206091c62c885792ba13c43e8c04d1de913c61ef853a8347004c0d180c703f61fcc82884bb09e23f9c2df8a5317e913c60d180c703f61fcc82884bb13361c8c393800318e2264c1c68e0904920f7c00d87d1114a11cc232c48311b907ee0098aaa8347004c0d140fd8d4e189c2dd85c90e461dcc393818d071a074414280fd0c061a5c23284f107e9068e0638aab0346189c2dd85c909761b7466f8857009a012c74c8e0507be2f747ee8b55090631b45ef832704ca09f445e81fb10c71f1c3ef41fb8ee61c9c0c7824f04060b840fd48578346189c2dd85c90dba031c555871711e21e3c2418bdf04ca0a041278fdd08ef0b8423b88c48347031c42b895d034612ec71f886307be120c1dc89990e7a1f1c00d896b822e2376089896a90af031c4ae80c711ba0e1c2e484bb0bae0f7c3e8847320ce140c8d18b25080a2efc204885692d71c8c393824f01e61f4e13280f901c91f463e987d1163244e41da892b94360e5246ec4bb0522266c3918727071a000a431c863168d0e364b68250834712ec02584dd11e20d648ae8489209e0a444bc8c6282bf16fc46e40c78026057c25e82950e5a031c1c683850b9a202c0d185bb23a63bc20d1c0c7071a202c0af85cd097a0a54396802b070a002c619804b034612245f288c702221c8c07b41a3803636e208ccb9102322dd4127415f82be031c2e6838d070a202c0d185bb23a6443c0158ef71b4a2e220d1c15f018e0e34405802b0b9a068c76c8a03118e1224885480b80562f2a0d1c38d018e00ac2e6815f03462e142448d9d1711068e2e68b8b1de63124244874907f2311c74981a3167d17a61c38ac8871b031c0818247071a12f414a872d101617a486a8ec31163009c406c5cd190117a62e68387103617a2405c4bd052a1cb42e6880b21a23b0c61d811f03c6400a405c4bd052a1cb41c38c3300961bb42448be512ee11ba376cecb1c6a009c3a945e998b23b3a1c6c0c70b9a057c1c690ed0b76434c1c391d321e10e360af90d30912031c2e6815f13de2e1480585e91d99031e009838d02be1bb42e583850b76474c06384bd052a1cb442d8ea31716414a063c5bb070a172c8e990690b760e142e591d3018e443a399c38506ba318c0268e41202e3b6400e913a818f0a442dd83850b96474c12382b302062e2c399880b101a120c23588ed05c207fc6d28ef72062083c105828115da45940638e57149a02f445848ed86ba318c0268c491d262bb46dd480b8ca2094417081ff1dee080c02691370ed1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x468c81740878cde021a29dc9e3011315642104081827e0202043c089010e0cd611382910f0e3ed45dc8211066a0e1c875846522bd0cd671980491d9106be19a848708dd02261488983010e2e342448089004203ea044c2910f0e08445dc8387035e01247278e530112392a0d7cef11dca3bb4044c5cb02e5021e148808709760222043c1af010e401a284c5cf2049021e1138087171610e42e5919d1f06149c81340878356021a19ac0f708e60cd42b1850886f318d41bc45358c6a14d228bc3872345133e2e586ae811b175c04644c780421e72246c38912e50fce318855e83b34674201850308120fca07dc3872275021e5dc804385221e1c747821b16e62f843be82e10e060804119822906ca2c441a98b8d03da122406181d901f627fc043804284df04bc1a9822881870a443c3805f04362dcc5f0877b05c2451c100824d046608a4183826f065e030c3c9415982b214743d144658a4e27ac18080ab025d0fce1ac883509620f6c1e841af85220754328825105c208040ff8219040626f40d7438f8296049a1c6c2d7050507ee281812e82b31e8c2898158823303d43e9824c822703e459940c7870e002a02fc05f044e046406383dd15ce1f5c3e187c7071e45748a38c710225031e00980c68237009c00581178b6a046a063c119044e017c06387f32202045c0d68ed2822f017c08b82270976031c026814d0d6e23c48fb8483091203cc87f80f900420a040724119822e089c02f84bb0232005c0fd83dd15ce1ee44cc8c790f861e3c8ae8b09052238145ee904e8233045c113805f018e2aac82583dd0f721cf4827804b0b862f4a08bc22700be04641ee8ae70fae1f0c3e3838f22ba451c638838d0227004c25d899916120a143eb84830e7a280c089811701e6093c07c826507e61a146d943f3804e1c2c0d685b50ea639021c6c05f097604641ee899915ce1f0c8ae914716120a443e38c710fae120c1138fdd1c0a006400d896b0e79046611380c702320064808411983f6089c02f84bb018e40441c68ed3009a1cb4478811904930924454438d8fe606b4880422780be0e3400983f308ca009c02f87f3044e0e1c063848d009a3ba42e8895d02423b9a246ca2d00bd1196113838722bd089e009846507e6009c002805f0976265c02f84bb018e089c7464465870e0fcc005805f0fe612ec0638465133e0e1c7748e8d0e5e3b9c24c813688cb06b44cd8c71003639321f9c05f071a07ee02f81fb018e41621c6c3dd15ce26643de85032272101420480131639089e4cd87230e4e264c001838d04920f7c3eb84651331067e1c2913a832706a461f81a482371c2c08f842f035a0d143d5405f8026017a07ec2910f0d017e02f811b01fa00ac2e983850326089c1f9804d140630cc46384892216067c8e943f381fa202c76a42278206091c1138edb009a30cc88742278ba631620c9c0fd0056174c1c291091696064c50188c70912067e02687170f1e1c148a786b7029a00ac2e98b070e1e046412482e107e6145a0c9c0fd22120e145a5896d1da903f60c980fd009a30cc5db905081fb41340c98385018e216c8808ed90052002c0cf82e1040207fc10c82030f4e21f402580fd003a39020cfc29116461cca0c9c193176e41320c9c5cf070a031c884862f0b72064c1708227033e3a6410081ff0432080c3d3887d00963a2459f8db2833f0e14014800b040207fc0cf8219040641341c287a710fa012c3a98df4844f0e148258ed3052200a400581ff033e080c3e89010832744240c982271d3211ae14882510f1644c442f4227870a18bc2e785b9020600a4267800b044e05cc4f28201158a07f417b87c91749089e1c28029018e0e2c8af85c683270e14063904b1da6318c01487531c75046e02f90ce81430a44113405f8142017c0c9811b018e00ac2e98469071630ac29d411b8ba62e2c1c3846b023630ca235c5d317163bba0c9c05f0326013461990e88327131c246846b0b6616b402f80a103263b346188e8715da30cc0258db083270e2c0138cb3044610bc56281fd05c2064c2ef84bd052a2f9445584830a061e1420289e30dae281a2efc0212015131e76480c7014211ac24690df0b6616b41c58cb3044610bc0fe82e1098e12f414a8be51156120c2818785080a278c2ab8a06898f028411181fd0406009c02f83870ea638dc02591370ed5123602f80a1018e131c2ef8cb3004e0e1c063842f05c21234340874100424022340d0ed2016122400e8a411c6d064e0818247201a0c0c0c98454891b438c2468be48bbf028402f83870e5e1bb461b90ec898f3b3476387411d9511ae02f80a1048e3174764405f8142131c02f846b0056174450188c70912031c02686b7005617441c3800b0a760dec34081370b86177c10c898e8d030084665453b80562e22246c48922be408a235c3870056017c2b0846b0c7a2f0c09b446b870e002c235848d009600843a98da8891b0e1c005846900421a04496446b870e031c8af8e8c82c30f8c0ee8ae280bf15841c3805f0237012c026802b0ea636da02fc0c70ac20e1c01585d103021c3438286b709ba23343aa8339229e451c2438485091a086410e85df1dca1d4c1f181dd17621dac29d8045008e063418784b708d6113c02f80eb02362fac0b045df805605340c3851708460a145b281cd06ee07da263c0a1035a) (ReplayFast.packedGroup 6 0x2e1e2cb817f02f216a421f80b29197165c2cf8387071214aa0ecc19d04ee169c0ec418983ae062243bc17f02f605f443b803d11952e165408cb496eb01145b7c3390e092d8e17e806e96c305fc0bd800f0022305c3318ccc92f7108c4bd426b84d606d238ac71503612a9e5b08aa719cd2bb65768cda96c307540ed8cc2913b05fc0bc889c96af00640c64b4587360382591c8011c52038258dc5a506ee16a41bd83fb03ea2722560c37706e216e440d85bf1581298e0bd817d093e298a583c49d11410e9e1d3847e95f717343f14aed87c2339a3bcc09f0ef206c256fd13703190c26244830895930ddc1b8880112c617141414abfa296004445a4ab5a346159a558c3590e2e140c3c78bc100dd20865a28470859713b40dec2cb0d4206f44104a838b7e16f44ab4a5599b2195c6574a2f87d21882122c24506b1258e2d2859f095e05ec0be80e10042255a2b3c5970acd200e00188029287165c0bc817b0b3e01bc093852a91cf05e40be8a2f1286239c0778962945f29545a680eb145d295607680e914a9298625d84c11afd28062cb85a9088205e44a0897516b603a453046a394021a8c6904a3181821cfa4aac951129619b44aa403585220a6c68d402f82fe05f40188895005e2402018c17f02fa00d4018886c94031a8c1f08d28928310ac69d48a58b2e167c1b488a500dd24e61488d1a914b2294295489f82f205ec094489d95f622740478a168db735ec6b98d7f18ce343434f86da90d3053441ac179113e28c23b4c59702f205ec2cf8129024e0c04294416f853613040b74075871616a42cf872906e20dec03a82168ca7309c3ae8bfa83b3165c1b482fd231a18dc3618a8304c501d649c865307fe01541c3838b0b52167c3948203081201d40058a01005600a441a8387001600ac1d9801310d244dc009876b0ed2320c67388370b9607646714869995631fc62a8837150e32fc0218cac906b0dec1bb81ed00aa140c0098869184631545c8814d05c220d43868201233e086404d803d007e46d2434c01302fe05e40be88350e0a453c3b48941184e315c01f8041029a21a2547c4bb06b1280602a8013156a20d249cc38b0f6316a42cf841a8ca70e2c2d4859f0e52080c5588075081205e40bd8129070e002c55f919d084601bc2d4837b159200ac302865319ee326c637801314023102329c37b06ee0e1c005802b03da0f2c1e683c1084610241b482fd158e0ab43d88a8f0c5e1a5c56f89390ca6200256fc387071609b44ab47b186ee0da415680130b4a2b643d8881b103d1ec600987b107c630f46358a01192d2b666138c57190633546718c5319e52b262cb85a9088d2b061418800957f4674211817f02f222dc53f8abf15811ec63d889c918aa0a6c6664ac1926a336a55fcabf126a32d255fc7b1156b0f7c6a34ab1871616a42cf872906e20dec10b4aa783ba076c6554a8f870e0dc41b48a8f0a2e460c1814a8f8b2e16a41e6844695071a2c2c24a7380420a044004a5b8b4a05ec2cf817d1002038414084ae8d470f8c1ef8d428957129425580a6853f0a7c35140ff804203fc0724a538c66097a527c2dd13a708ec0fa427183c209c44e989ef93de069a520c1e104e22372503c57509a927c61f085e714b60ee24f7c5af04bd279601288dd152606a2426c2a9109a0fca0e4c5d103910dce1b985a70a1a154c46248b3889222cc27c847c89f7073411a81ce89eb13d427d847c91a318cc89688ab09e623424e9c005039a16cc12f455f8c66157a120c24101990ba6174893a900f17140d2455b8ab6169a3e9c7d3085e06b417d82b08fa70ab415a82fb0d321f4c40349bd880e1a424d9c2f5040126c65048b9a8fb7094c3ed88c4906322440538411106126860ed83e113a515ae166856a8ecb0b344a6876523290a8e151827304bd044e38184df008e044c1cb499781be03942aa8148932718b413049798b9616e2414c8191051258600881d512c2063236dc2910db525de0268c1e925f0bf4497496b951e111a476c2ef238d237601289b0918b18e423f47858d961e1242bc54b07fe14ba0abc85702ad22ae31982a90ba21a6a452c2c9157e0b0a43fc6710a59218e394840290af14b42a58402909f08a411981fe8fe702c453980b48fa7016c0ff41c5860e07123e8c63904bd1eae01381c68f470b9c56c479f8ab60522160c5590291071616081c48f3b18ac23e80050b821a023cdc62b08fd1e5e126878b16320552333c6290cce197c27e82d90891165603d845d014a16523c9c5b3080a11fc24085510f0b13bc41c475f87c224823a0c54909de15b405346818d020a1a399c79f0cc91bb62a484a10a591abe55a841302d64672340c3b1156a11fa311c48916a917de14383ad09de2b7a2efc415075916d60248c2e84df08cc13740c38b7626ca043c013010e1f940618bb8866b122419f41af8bee27aa061c043066a060404385d70522089c1c581ab0f0e260c1058211171a122401080fb035e030c02482b91c9e07d42b1c2810c4506be7788eed1cf62e8c29389eb08ae1d7a021cbb9008612245c74043810e0a4402187870406079c80340438522021c3c3820303ce06ac0d785ad1716010a235c43913d506be14880871306183438887870406089c1c3846b05c2080410c887d036a1dec8a3824d060e06bc25e902d0ac6173c8154563a3a6)) (q (ReplayFast.packedGroup 6 0x2fa461481db001e244a0cdc1790eba2fbc6058bf117fa076c0a6829113fd043e1638d8719d6043c1bb836903b6066c1f18b8313922a04156419b83b630b40cd8bfe84ef0e148af419b82fe05e40be800f017a220443580e91361043e0bf837706e20dec1b48c57122a2fbc60e810f03b602f444b410f86ee0dc41bd8369122a0f8c62f410d86ee0dec0fa41058522204c4a1403b98ae3364671805f0ed2320a018c3010a4e01ba017c17f02f229fc0178029116e02c410c803118ca337c082803a820f123426a410585220e142e5881b02f605f46af8be1036a0b843be877b00de451c02a85ff049a1ebc65c82651a462c9407183430fd500ee1c285cb1a0e00ce2d4859f0fde463420d85bf02fe05ec1b8837b129a141c10b403182fe05e401788b714fe337c0bf817914fe00bc01488b7016202cc0188aa706ee0dec0fa8219006600ec02e8d07116e00a40bf817914fe16942cb859f150e0bf4452806f0b9e14ac26686b514d901761bb817f02f20da40be824705220ab448089ff112a03ac01e8aa5077a272201dc37706e20dec1b4891518aa004444d887c806731946ab8c050432003c65c887d180e080c07e8d06806316a41bd837703ea05fc0bd859f0cc6107c66f803107b60b1c6c383e31a5900c610c83851aae076c0d8877d0e0605fc0bd86630b4a16a42cf803107fa10744d78ab9181a003c02e8044806305fc0bd86630b52167c46e841f0efe1d1a017cc6f020a00c4317802f02fe05e453f837706f6066c1ef803b0386041c66c8b2503da32bc0ea8032820b0e1c0048b8680670f7c0bf817914fe18bc0e18cd906ee0dc41bd8369021e1e2c01983231a4a12ec19940338b9218bc0e183df07c20e242468535164a271c01985ff195d00ee017819b07c200c4317817f02f229fc2d2859706ee05ec1bd81f515da1a8c13b88770076330c008835b09a627dc64b810f0d6e0154082810d1419043e0bf8179226223040d88423021d0d6e19984bb117e249a199c17f02fa0d6a01dc6a3070618bc01d817f02fa0c5c2e291a30666127c49384bb06b7226401e890c866718bc2d285970b3e0cca13bc6a3070618bc01d85a50b2e05fc0bd85a90b3e00fc0208aa70cc60c5c16385c52346107c13b833389a611d43448b0684ef05fc0be887109762b1c493419b806218bc01d802f02fe05e453f837706e2167c1bd8369066607d41ad88e7055a0bf44a6806f119621bc2288aa7033609dc2d386c30d16460c0ce893a88a305e40be88ba83b30bf403788cb129a0dc42cf81d886b718bc01d85a50b2e0ddc0bc817b06e2167c1b484b109a60e244fb835b055a1a3c34682fd0cd2463436186590b4d0d6e1bb837b03ea05fc0bd8b1b0a6a2e0c553866306b60a440ed8d1086b7320c5fd800f0096200a199c0310c5e00ec08388e706ee00c42cb85a509a60e24592826d06f605fc0bc8a7f03da1724246862f0962070c01d802f0b52167c30283b908a21ef43e3835b229e35045988a5500aa004c0014107806218bc01d817f02f229fc1bb83710b52167c1bd8369055a0bf403788cb164a09b40f685a70c0a1b0c1998450807716942d483fb03860fd2019c3e107be34440e18cfc806300bc0bf817914fe16942cb84d900621df43c78815006600ec083803519aa0c1e14a8cf2820f05fc0bc8a7f06ee0da415a8050807700cc0bf817914fe0ddc1b482b500a205fc0bc8a7f06ee0da415a808502f600ec1708201043206d466a8cf3098219ec1268a3313961b8c1838107012d00ee1bb8369056a00ec1288d1a807705fc0be84c111fe22bc4a58cd5007606ca019c17f02f229fc63b8c57006606d410c91950402218462d403382fe05e453f837706d20ad4467403182fe05e453f837706d20ad43e2803110da0ee401988cf90f2014631b82fd04c500ce1bb817f02f205ec1bd817d16ee235c019803d007e23bc48681ed0e2e198c02a8051020a227c5f8486d86ee0da415a886d0a6a21e4260893919e521e663b8c570526316a29ac2fd059100c63e2817f02f229fc1bb8369056a00c40bf817d115e252c01e83b880631f140bf817914fe0ddc1b482b50b2e05ec43689f70ca200c41db8423016614d402a871700262d842608a6318bd21b64ca8a6118cd194662884c1194500c60bf817902f605f4018886d119e238c01981050e2d00c60bf817902f600dc01e871710f20414442402f82fe05e453f859706ee0da466d8c61170a0ab46818291124a01bc1708301191e00bc6a788ff17c21e2c3c78219226202c40d9853500622dc469f402f98c2336c148862f0ca200bc4a9465198c2336c148817f02f6012c69d8c03070e0d7c32886a3163500be1bb837b0f5e00bc690492598c205fc0bc8a7f19b62e14681829106ee0da4156837b00aa24943be87af1a422e246a7862f005f070c0fa802f0e2d2e26492877b228e1df43068c6102fe05e453f8cdb170a340c148837702f609341328b89170e00142a04b898a06318429089191a7d2496465805518c205fc0bc8a7f19b62e14681829106ee0da4156885f1a8619446a7892503661e3c01887168ca331841488b251712194465a48cb870e0e243b488ca97133184592826d196a17fc6a54b8598c205fc0bc8a7f19b62a1c17e919500de086402a88cb170a1df40d887f503b607546a78d43164a32d25c2c7f71709) (q (ReplayFast.packedGroup 6 0x341c0ca8cdf06ba003400b80911809065663780550b2e05ec1b4817d0f5e1e3c47f8251049e359414282650ba218c407184751779043e0868d37113e232c02a85031aee043c3b4874512c62ff400b8c6f0b4a05ec0be8359119a12c425d84bd0906340c68d80e10b9e09b40028a6c821f1d144b18a73021e005c00c8bf6821f05ec0be80030e2e1f643c78471153e093a086cd3706d20dc418185970b3e01bc29782010432100c211805518de0434643810f002e061c61488b71a060f7c490410f8e8a2ff2086c36906e20c0c2cb859f00de14bc100821900aa31bc201842302fe05e465387451836005c0c38c4d14fe1e9c67b4109803602460bf817b0121041613c866881a7140c44f409180f601d4448408382f205ec09340598a46227a02bc3db062d00ee1bb803300620f6c1b8837b06d2015c01d808300b224546398c7710f21a7c3b0408380ba00c41c285a50b52020c8d1405980ae017401883850b4a16a402c8107010717141fe4059806600ec01a837706d20ab42d2859d02f205f402c8d111a2e346c34f808f14710166019803b006a015c1bb8369055a16942ce859702f2020c5198a3900b219b42c28a3a80b305ec0bc899102fe22143318c17009201645dc40838076015c02e8033006216941bb817b0b520dec0be814d0122077c00281f507fa171446e848d04ca038424180830db6100c5f987691945024602b8031070a0f048af408f92a203ac5b6403b80ae0ddc0198369055a16942ce803102fe05e40be8c5719ce33bc66a803b19e60a5434f85dd12a228e45af80eb077a2db201dc03319aa315c1bb8369055a01741c291a3011a133408485c519c6320c66c82270075015e1bb803306d20ab4018802f02fe05e41b8837b02fa0a0c02b8c5719de32ac66a826910520ef40848c83029a289c44180910452285202bc37706f607bc019837105060da415685a50b3a0174018817f02f2015c48a8c5b18e631540eb826913fa224c546808f10f22a441de808c80af0ddc1bd81ef00660dc41418369055a00c40bf817900ae0ef408480d3006a04145108b2b011e228a069c03306d2015c1c2805d020e00c41bd802f099a08a40fe80d312ad0426017837b06d208a43b3405786ee0dec0f7803306e20a0c1b482ad0b4a167402e817902f605f4414808d00ae041601a85a506ee16740bc8109021a09a46888105190d04360bc8ccd18fe330c34f814d147104260bc8d8b1996327c082c1d7029a27fa069c39d162d030e0bf817b06e20dec1af8216811b18bc34b405d80620e142d985cb07860f1c02e800b0b4a16a423e83a307f9017602e837b06d2174c017822904020b843b381fd0b2e173c2c28031078e0efc2d9838506e2167c04685a70d8102362cb859f0a0614ac2018075001600341cf808c810716942cf8cd280bb173c2d285cb06ee112401883c70b6616b41c2878106f60da42e9802f045208043b3837700660ab401883c707860efc2e783850d764674005883f001a2b6402e808318a2321c10d8104810731940bf8179006a21a40a6889d0122221202ecc1d18523084624885b187100ce017837b06d246540699195005e0dec1b4822905fa18dc1b8859f0066098c15485a708cd00ce01980310b4a16a43a683fc8067465417e863700620e1401783710b3e172c0a980c30b4e00cc0158083039900ce1bd8369045100c6017837b06d200cc18884d10062172c1c2881b0b4a0ddc02e8443021200c42e5803307ae0014188802f06ee05ec1bd83690b7a180c2a082050da5042601885cb00660f5c0028385021218d4560410980620e142e5881b12c5017601885cb070a206c017862f164a09dc3f1895680670e1401885cb0066206c083802f00ba09dc541405d80620e142e580331036041c2df805d06862c3a046cc8b185a2e4462f405d8b2e00c41c285cb1036041c2cf83690b0a2cc2019c81b0b3e0dc408385af0b4e16942cb82fd006601bc361852109aa1a341314031805e16942cb85a900ba0c4452c803105fa01bc222852102121352018c05d14b200bc2cb85a9088a0174188810d070a00ac005803106d20ddc15884cd050a12c4017800d021e023460e8c5118ce0134558408d801a00c42668285096200bc0ca8c3d011a30e40498ab0832b1334018800d050a12c4017837706e20dec1b4872d11ea2ac400d8092821f316c614872d190d04361c2805d0622174c0838a59005600bc2cb83770b520dec0e68445021a07dc2e9802b0b8a043a083c5a50b2e468c083410f86ee0dec0fb85a502f616a42cf817d021e06542108641033229ec071410f870a468c2468c2a821b0ddc0bf817b06f6198c0fb405d86ee0da40cd810f021a0dc41bd81d900ba315c48a8c550022273c38b8055009a01bc1808c5084ef173c2cb85a9099a0f445638444833700bc1bd836909a101760868aa706ee0da4156819b1706344c1bb8369055a2a9c2d283710b520dec02e8ce719560a5467983e30b9e33643a6859d19de0a0c31282691532176454d419b82fe05f40cd405d82fe05e4148805d13fe22540478aa083b32a9c017837702fe0da40be8c27183a30f46118011180e0ab461482910337272444a803d1201043e086802f06ee05fc0bd85a90b3e0da43318277000a043c2048421083e171446e8031034a07640498203055a194c0cd8c1d187a) (ReplayFast.packedGroup 6 0xbc1bb817f02f20da45438a7f055900ee017803100b201d40bd833302fa2a1c02a805d0076008c06f82650f59017619983591a1900ee017803100b200ec02a833318de0d641488ce300560f0202ac02f00aa227a01dc031005e2a1c02c807502f605fc1af8c6f06ee0dc41bd83690646300c01d88d300aa092c10482ad16d100ee19983591a7d00ce266890680630d74017c031005e35b2018c0c3006200bc6d24031806200bc6a98c6f00660ccc260803b0e7e108c03a802f0b2e46745318156807700bc025841c8067329c017c0c300620ccc03a817f02f600cc1af819b005e323c328803b021e287a01dc033018600bc0188c8f0ca201d40bd817f06be066c199899d192500be01780c30b4a165c01884d9006601d40bd817f06be066c01d805d00de31bc1998a030fb2008c5318d3f097a11bc2418a5e80df31bc0a683330982200c0bc817f111e05f401e88ee80bb31bc01d814d00ea05ec0bf803306be030c2d28597006213640bc8d4f182e298c53080bd111d00ee637807502f605fc019835f0336030c01883331862312426080030e7e108c50f899b187100ce0178c350186359419980311922013435b91f714061f1c2cb85a90882030c2d284d91a7631bc0bf817902fa27cc260815516ee00f44ba403180ea008c019807506e20da4048806f060600ec1f4803080770dc40198369012201bc181802f00ea05fc17080c306ee0ac40bd837b039a17143318093007607d471281f90e76099402e824f1a25017619988b4807701d42e2802f06d20ddc15883830b520dec0d281f90c4a389402e874d020e00ec1ad8c29021a023a0e6c3690066030c1bb82b100ea16942cb837b03ee07642e981cc83b301d41bb837b03ee00cc1b480c3056216942cb898d039b2a9c06b8a6309a9024603a85970b3e02441d1410d98de00d418340d7821a0f1a048c09100ba024406b86bf0a42165c2d280c309aa22dc1b4837b040208a418a84231882140c1998c6f0212326a06bc0910a4200cc03a838301ae2b242dc409180ea0e74019ca8100ea030c2d2859706ee0dec1b483bf09aa00cc15a81ed08a20244086c3a518dd00ce2cb85a501860efc26a807502fe0e0c1bb81790b520dec53f85d300560c4418a880f03ee07342228033021a076412c91aa88a3165c2d284d500ea0ddc1bd8369056a07b41e38091954e16f42e583e90fd6024430180050c5a28bc32a825e878f31bc0bc817d13a10e961d280ef01da46d21d2cc6f02f205f448680e91415023e1b485970b0a31bc04788eb0c222bf2047c3690b2e16140bc808f142e184451d408f8b4a0ddc2248c6f02fa03ac04789551202176c6c6435b98de05e40be835b129225921adcc6f02f205f44b280ef01da23ca061c07514c6030a0cdc02f0125030e1ad83a5078e11440cd80750c66070c1c185a506ee17441548b4b0e9a1714061859d0d2604f40ff445186b62d8c1d243c7874a0d6c2cb859f0a562d8a1d2c35b00ea0e0c1d29183077e173c65385970b3e14b41e3804b1ada107603a817f02f60d7c60d43c78666354c35b8b191b0631bc49f8423233a35b21d2c07514c601d46b683c1000a05ec0be81d9074a03821e0c07504af0e0c12b439d94c6159a1adc37700ea0d6c2e283710b820a0c03a802310010d6e03a8a6306b6159c317807502f605fc1af837706d20e7415685a50b2e0dc42d4837b0dba00bc0e185cf088e08a4269919d040207f410b86bd0d2a29cc2ce435b86ee0da41ce82ad066601d41c18c6f0b4a165c1df8567005e468c2e784d306b6309c6108c3118722aac61443bf94c601d21cec075070617445318ab486b725042cb85a9088a31bc0be8835140203bc1ce433386660d6c006807506ee05ec1b8817d16450cce1ad807502f605fc199835f150e0efc03782fd002240621dfc33300ea05ec0bf835f0b2e167c1d1ca630a550e76075894686bb01d4531876886b705ec0bf86630667003c606427794fa100c3b4420589062d1a048c5cb0b4a165c1bb837b08861354301831103d901d610280911a5a01d42d285970b52167c210801b1061089e2818128840b1ec4048c20501221d145ff4091844e196c007820504ee30b404882271746322c63784030846042213bc205044e024463788b7080610143208d210846140c53a8d24844f348c102c205001a005c1138c0502fe05ec03d422781221904102801700321d145fb8205001a296a102c0911ab22e8c63785970b521014201802f0a0601542908423040a30e46108227185200cc223420598de0ddc1b8837b06d2042447a8205151e323a102c36906e20ddc1bd88f518de16942d480310066321c0438c8312c617a41fe411d89761cfa084cb991721024669b80910212306a048cd6d01222a1c1028209023907662cb859f189504761028403084634dc13b88b718e21f1c08e895b19b504762018423023a34dc514877d036634dc63887c7040a024445b895b1502075465a411d9a6e005c0258c6f0e1a1d5410288b703b21014281811d01de1cfc6a94277802e10142018055084622dc647874f124108166538d3703b210142818c6f002e2e4462641ef897a0d620ecc2e101222a043a2837106f626020cac14d14d61c32087c4230e7d0436037859702f205ec2cf81270a5902460bc817b021a223469b810d18de227c02a810f00b2)))) (q (q (ReplayFast.packedGroup 6 0x9d40bc825e900f18ac2e083a4900316b42d986648ff316bc344c3dd0d121f523f7c43308050f561eb8a0707a91f9e2be80af02d91d062de8740873b11841ce47e38c720e923e9c63507490e9e2e0849d0c560ea41d382868af315e454e47cf850e1ec62d7847c80c71bac031479d8c92100a3cbc555095d04d613c8134897f12fc07b8723102d1e4e13c855e8f0b0c343904781870a32623bfc2950f2d1de614d83f884e30a841384745809202f451186b6883b18dc3a2427384e61072254c00506bf173c266848108fa077c4fc856f0a922d74048417582ea12a218dc31b06bd1da62b7845701211d961058b1300d108d611a837506ce05f23b0c02104ea27ba156c3e90b9616f4266863107ae0f440028a2f055a120208cd15d228e04623a7c38512f105e61a281a9034e0b3c0bc474b8b922f621a0c34108dd089e113839b0a3610123a2c2fd04ab098412a82628d6718a435984a71079015e24180568e831fac3ff83e90aea1aba39dc751105623fa383c63108fe11f428584c501211a1e002835b893e462c2d7840506b60a1a2f5c57d106d0d6e1cd835b08f50f16291837106f617ac063868707360f1423d4687881e104c14384910122132421b83d08bd7104c002839f07ae130c1bc44518c5a170433280230702039416f8100859b17ac3434255859a1144100425384a6095423346e38042131c0d381a9047601a2370c5d31319158e01085628db70a4c42f46d385b607d22b5c607098e15aa367c3e10e0e1daa366c88700891afe4fa8c010ecd05060a085408d5f008c1d6828708ae0df20bfca590622115c0bf46a581ca0b3419246a387be0f8c7d94325864a0392347c5af10b20de2346c129153a04b2345c20303cd1a2625887a1072d195649185250602036409642eb83fe07f417a82eb0ca91a061b78375050518761f181dd0c3919b60eb8b568cc71f1426f892b076d19762938afe8c930014324465b83ba0f840c6876d16321b8432cc3b70c1617921bdc5af0a460dec2404655843a01a2047c08f0901194e25089228ca324cc070464f919203821bdc5af0a460dec23f4649827e1652321c52108fd11062b780050cba0eac1d884590b5e1104312c47d0a16029a310c1f306f623122fcc261115a016a17fc63705fe0dac2fc461193560522162c6430589181624b840b0b5e21622fbc3a90b5e11fa2f1c5bd145e45f403f800505ba1f9c3f5400787120e0c00386cf01cd178653c8766863b0c742eec2f700d1176e315897c8a030fc431042c5858a1a9226aca4d029213842c7859909a903be16f850081d7154422f80908063118c01840e98bb603a448680ef120103a607480eb1549176e50588db01da27fa2ecc631099612022d4c31b068e01a21a6c0250056174c0e5898d11ba201c1a683a28b4b00140c6839704ca2cca0bdc20b02f606822cfc4910121165e4f58527060204ca2b5c39300d20bd40e64567821a083c1c988ed148201a2299c0050a63100c04984048a57105406444f5800a124427f84f50b5e0a1a1bbc49d06ed141e22e82408a0b10ac10d877889d713f422c809089c73ccc78c82691ee5134657083e107c641aa255c4c9012112a627186cc874b008c24f83a4891b20742fc82fb0d3209cc228c1ff069a016a06ec56f01b910d62e9831513f215bc04842ad8ade152424882ad0122024c3fc441d85f6080402d88f6882315cc2bc81f287ff0a441fcc1b522c603da12ec47d04ba12021e3c62b093a0e921e0c36d05aa265a1c8c3dd07210e961d2847c877f349c0d843b584c6097c8d7831b00d100be01787d2874b00bc34043a3805e2f521cec02f0bed0df601784aa86f700bc3c24379805e20e21bbc02f0f390dc6017879286d700bc3b24369805e1d021afc02f0ad50d7601789e486b700bc3574359805e25aa0acc02f02b10cce0178b3882bf00bc0af4323805e2d92183c02f06f10ab6017843484ef00bc5cb4259805e193a125c02f0821089e01784a8841300bc56941d9805e24120e6c02f15b9066e01788bc82ff00bc299417d805e2a520bdc02f15f105e60178a9282d700bc2984155805e2bda087c02f0a0904360178af0820f00bc27540d7805e2c12069c02f07f10326017874a80b700bc02d40c3805e0df2058c02f06d5029e017816a812700bc0644091805e029a034c02f00d1023e01785ad03be15bc4fc847d10661922041c01312b901d62e988150ff61a7c03a86090bc617840e883db131a0c4414284b1097d01d634f802b0ba620543fd89590cee12c414283d7131a0f6c4f64055805e016402a803480b3103c20140558e824672018c071142500be017835d006200bc02c817902f635dc113805480bb0e0c2e08136806300c4069802e80ab31bc25d805506660d6201dc0030f8e0ed2018c0550666000c01d80310fb201d40bd817d0046298c4108d3e806b172c8c4403180ba00c41e0802f00ea05ec0bf835f150e12c4637837702f216a41bd8369000a00ac0948127055a02440fa80d7154e17140d2862503f2080c1ad80830b9e0f340478403006a1024329408386ee0da401582ad000a05f403a837b012207d406b8aa70b8a00bc02c817b01062d1413b40918b7a172c1f4808387a20ffc1d6405d80ea05fc258802f06ee05e41bd802901621fac53f805d010607d40fc80d7154e01be2e287ce80bb) (ReplayFast.packedGroup 6 0x12a472342a58c7a126451f87710ed607741f180ed04ca13ec70b86091ca2017c6f3863d093228fc3b8876b04061fec1f181dd0b5e16b42f3869d03fe27d417582a50d251826101878f111623fa27dc8150ff618f424c85af04be0c8427d82851c8e394425e85e50c1219ea190c5af08fe16ec13083210d05187670b855f8522373a18fc3dd097626643e5883c81db18f424c8a3f003203b432d8e3281db18f46e7849908a228fc00c83e31172120c18f8e47111e1dbc8a387710c1a1db436f861d03ba16bc02387cb08e612f40768e51049a20d470b855f1c0d1f2e2048503080a38f218fca3f111e1dbc8a3876d0dbe2c640ee85af08fa12c43e68e331b9e1334728804701f20c7c3e58e1688a328d4727437388fa391a174c373064e0ba213cc27908a11efe1ef87be8fb70b243ed82c28ef305343bc48b38972266a347c527025d191e266808e8663392c2df8dfa857f381c4b68db6853f191c19882bf053d126655b8395872a2b6c4df801911de2ba435b87350d1e29a424c8ba910a610242028503151e2b3a24cc96d09320e542d8802b0646034c21182190ea6027c05e88e28d1f0e5445987bb0f8e2b6c4df801911e62ea401588330d1d23ce2d783df10a60e5c2048483080625ec23e48ef95b60e544df88eb8032239e38286b7229e44c432b48db8ee21df432b439591661eec3e389bf15b616b41ca8a6f009a236a1cac9bf15b622cc3dd87c70b5a0e54471804911b712645c58ba907be269450d895a872b17e453b837b14d222cc3dd8adb137e00642d8875311b610241ca83df175200ac4778ae891b716c4324840291672b6c3b98d411166239c24c8cb311b6006c47148e791ce2ba44df88eb14de0dec2fc8a7714d223be0438ace91d72b6c4df80191405239e56d89bf0032239c5018a6e91cf2b6c4df80190ee6239c101818f04ca0dec001804911c6006c380896f14d2120c56788751751239e0428adb137e00640fe821d000601240268a6f0102238e5158e4e8103006c04048db95b626fc00c80031a821dcc56d8049093225b4459c65715d117e62d788e50bf11a0e31c847d0fa2113416986831165235e25e89fa9043208412f46d788c61b5a195c32b14f1234e16b805a91a30b3c16a87d0919f16bc16882d704bd19263248752919b0f8c57147ed8fda097a465c201233a0b84281897689f716b415483b5805613ec2d783b516fe097a464c42b0ea123061508068917f0a4c4c148bd8d9613dc45dc43b012117ce14985f2812f10a404b4125824a10bc21182e10e7522de388860d0e4e2c2a1ebc3e709860f5a457c291052a3f9a0efcb6f008d059e52881670afa077a456c2db17010ac60e789c1131e0d9c158455b865a156a452c4bd052a03da451c14d07f1227e10c80d2913b1dcc4e640bb8176026a2fec2931121035601285c501aa09ec08082868487180c12185fc824b46740df8125085d226e0ed894e913331f42fe489786ea0db410b858a8bc7178c073468f811e13242d680d70d1e10c444ac50b0121224e134888e8abf173c015855f055220864108262912300444ee44358a922d7421a484b8046212a447c1dd00220632446c54d0b4d065602681948e67129c39946558a4a1952429c01310a51d1600787448ecb083c3b2417b86ea05ea443c2a911a111462568450886b00ac21a40ff84f603fa1aec5c506b90cce01083328fdb0b543f6435b8a460d6a03cc01b00f11d2e313874a8c8718d4321486980320e5a2efc01f0bbd215e2b788568ed316ec5f14321864221a2254c631095115fe2a5876881d713dc07543578afe0d5a442c01312590cce1c9833286d3134c1b443b9963222141dc434986920c0a442d13123ee03d402081b29107030404d4237846e2bd2440c45b088921e62d3886c895f12bc07348779e620a4c7b948719ec20a4c795486f85364272436c355068e1b0a2bbc57717a120c636385710d8520ae28d919c8fdb08ec54b46d78a9615b404846b99e323da479f861d80261872354c56f0a2210c4048416b8b9e13341e8410f8192103c209816b021e4672327c3f30552174441543198fa218e40f98a5d10621a6c2e4831886d714d41b586688bf30bec34c85f903fd178e327847c863f09e44c985db094213840718685103a153c18f45a5809a309223cc5cf0c621334563835109f2142c23c44f9886e10c404884f90e0d08fe230823e8817102c3f6845906f9133e27c850088970bec12d421386da084c1754079827e01e214bc5cb07d216f42fe84cf0d5213e42f142898dae107a115c0130672453c89c804701f21692062c01103b60f8425d87df08961ef414b82890672453c36a80450ed606342f2822b018a0c3c35c486b886e10c4011837d0d5e041c1d846418c821484204919d084624da059c0b3122202d21e3c5c1078d19561c4865506021d9c005812f01521fc61a98aa28f333fec0ed8fda853b1fc4157879904ce0a72434c6bb165d2186058851b0ab9134e2c985a109a520f658e87430fa920e62078090844f25fc2ef8b3d08b2089a41ac1d713b520c6164813d0d2920ae41082c886b7008c1ad479b893a1e6a02cc43100b120a614081970ac6293c332408f8b5e023a349c6970d260d2c5fc482189f6073c5bf85a88dff04fc37f481d88ea048c0714813890211fc24bc4c9092e0242407c0230b8a)) (q (ReplayFast.packedGroup 6 0x1544224836d05b22c022a8c5b310021f2c32f454b8a96154423d47d580520f4a3d2c63904a90dfe23187e886170c2c1bf83270f491f2e193837e8f3313fc32845f7893e11ea27cc5cf0c6213e41a844cf8fd619ec00284ce892f130c264861d08021324261861d08620ef424b85050bed100602c850508011cc600f800b079625fa053c731082a007c4bf80a708091e2600f80c68edf007406346d7819e1b5c453476d91da01a223ac54f08e915362e0862b179215343cd47618aba211a3acc95f096d15de36385770d811aa61f282870752001422b88088d3f22842bb88448d3b016401480cf087215b4293897f01991a0e01582568cf7172c1f485bd11310de602c84f3012215b41bc43698036031a053c0a706d20eaa1d3c3e9074d198600d819e8cb729e410042278b82007c11340cd8166033448e836711f5193e21084028c4b172c40d461d882620e2304c4030d5210122f8c403080a10c428245d98c6a143442c45c7899a15da2dbc6050121053e0a783a88a6f14dc37845a996a2152c067459f8b8a1f4a240c63107490afe2e9847d057e12022afc5d10216133415f847c86e3148c1b845138a26467226ac79909aa077481d447581ce11d40704547890604621fec5910ada0ff41e845058a2a225227dc00f002237c226ac1d50f3112de0ed85e488eb0b5c2a34451809202f4282444f9e9612247a2443f8c521b6433042d585aa0b6c07144359f7a3d4c843805f21e910462fc841d0a590dce2d78411087e0dcc312847e882316bc56543738d9613dc048405b843e089402d85a903fd0cc62088b48864301346d5431f843a0b9c03442bf805610d2124c5150a16167c52e40ed81da385c20e8e52833312c4396415b891212f41a0408f82b6023c7238e33093209240418dce811f056c0cc808f1c66391c1528dcf09760afc1548e50857f0a942d7825f04ca0ade44781758b6e1f32047ce3302b6023c2288e470d3e12e415b408f82b6023c00c83dd02ea0c4c15f8dca8627122464642bf8d3e130415b417587ba392425c8dd1107a26642048503080a38fa0adc15b1ca20c4c00c8199035638cc6e784c10f1a1f1c71e8175057d0c4e0ad84511b9e38cc7138e510b7a1304725869f056f07744f8415b9c6606640ad82a507e6099422881811c4e16f4725888f0eda2c6418942a581da385a0adc0ed1c2e06642d782a907e62134131815b054a176429a8199011e16bc15482630b5a23942038693110e0b642f88069043a0722152c475027a22aa0adc5af03320aa413182e10c9e009c00c847f0a06373c6db8b9102b506667038e3303320a948b7877d0f8a137c15b831f00321fe218fc2b703320a948b7877d0f8a060422883138c7a175c2d785c7057b127c23e84b10f990ade0cc82a522de1df430687c51c8e0adc1dd84730846140c8ce8e3c856f12ec6e741999c0e392c2de8e270332391c72982591c790a9614285af01da385c13180ed1c2e0bf4729426b85220f7413587d504321f0c4128200831b310c0f340ed831a381c152833101da2a2a152c2a5031a381c18f826903aa157c392418d9b9e0634152c0110579063618f82a5031a0dcc13487ac849328f4725418d8b6206346fd832122bd0636152824903190a960d5818d05c20c7c2d785ad057e25b410081ff056e013410181811bce1d6453c8abd050a0a5418987f10d3639420c6c18d063e0af40008abe831b113c3c4914f063e0a945458e2704d216f40c681dd1c950a96227878f0e2e12dc7238e3d06f6379c02682bf01da373c19882a50522310c38f44b78e4e0c7c19a8e3c889f0c7c8a5837386622a2c0768013056e0afa190c331151603b47038027057a0adc6db431f88a2023c72742bd80262a2a15bcdcf06622a2c0768e071bf60adc723831f0f0238ca15bc2b7009a056e0ad8e3c856f2a2c1988dfb01da381c2d780030f8e2214241847d0f0212c43ea8e32854b0cc41348498833338f40cc8e331b9e03b419880190302023c72785ad1716010c19a8db71c2e000c02685f91bcd06666e7808f1c9e1224076833100320adc21189031c7905d6501815b86f6379a076c08f1c9e16bc0ed801307c603b43be87750f8a137c36a822f1346179c2418e470d3e11f43fc8e51099a38ca076c08f0716175c2e3885f050a03b40cc815b0ec2385a0adc55f10bd03b642f82850b5e097c30e408f8b5a18f451f849903ba03b4132808f1c0e056c71e8b8b1b6e253c1f181dd00321df43ba870309be1b54023822f15de179c07c848308121a74071844d065a0af45d1879e82b738cc0478e070c7a12641f18a3f0032273c3318e3c811f373c31e849907c628fc2dd838b0b5a023c241822f0f6a2c6425384a11c8e2b9c719802b14da12c45aa408f8c7a03b4132849907c628fc0ee8019011e38cc0ad87bd0672453c36a80470ed6179c07c82030d3a038c226832d057a27d43cf415b8c7a12642d787cd15ce12c41b9408f8c7a03b4132849907c628fc0ee8019181e16c4015800b054a1c0c26f860d008a011c1178aef089e03e429e808f0952391c3e58473096e056c0ba408f81c61834728808f0642391c25e87cb08e5023e728860d0056170c2dd85ad056220ec53c87cb1232391c04784e109aa20740ff42a58c7a126451f87710ed616c4015800b01da09941f181dd09f6385c3048e51054a) (q (ReplayFast.packedGroup 6 0xf7c33188da846f28147964209866a0e5205ac357016a19841ab80b504ee0f3410483fd1d790826104841d0c223abc02f8e66837708dc0fe40b586ae08240d582a5171600a45a88439019e0f0c2e585030376135421e845f08c60f4c05a821909621c6a21ec3c30b5210845a841bb86ae0a94067850316a210245c585cb0b9e16cc2d683c30b5210e401488b9041200644a281bb0122218423183d3016a12c42368483087a2f244758103151110f619586bb03fd0a9615283571172182430e869d09f6075421e8ebc854b1a741ab841d00221b5c1fe86f30b9e145c473804b05491bce379804b1b5a36ec18cc1d506311bce4ea8ead07923ba236bc37907fa36bc7528bbb1cbd0de62d085990cf60de4267469d8c2223ac0258db68c23006402688e6889f118c059443d809a10f21e6c01f082a0f9c25283aa80ab16f4517886b00a90f0e067851b08722d44014869d020e0f4a1abc0110412040c1e1841d06ae113c2c083cd003e10544bf86b520fa1b443f78595087602b4052843306fa184410090df0756080c17089d509fe203438f43cd879a41f22c2c41512fe2cf42ef87ef1179113e1e186f30dad0d5e1e18357083a08242c2844f117601347638ea7144a39822c2c41d0e9a222c2c28b951d4e017c73048bb93aa1c5c7a38bad20f5161683d805f1e8d113e7658b9521c10f0e1ab820907861074227858507e2429c397907c87e3007c20a85bd07e116161c3881b21cd113e20e844f075a161475b906b009a09a45da8f368b0b1cbc5c988aa889f10741c3881b08d241fc765804d1406161431781c32152113c19f43ad803e10544bf84050b7a024c1d648ab80060cd2227c05f089d161687683c920fd0f0e1c383571036082420e83c30c5e070c853907d0e5e439a1e1c41d0de60f0a1abc3570b0a0054719488b9d6e2e5485243f18fde0fc22c2c3570de61b5c1ab85b30b9216141e143f1880a1b441d6851b07e20242379c04b1c651b5e4ea90de87871c5c83e88bf21d10d5e104841d06ad0cde1e183368d83007c1e143378b5a1bcc00f8336878716b43798b3d12fe054445e43578b5a0d5c83e83c3079914c602683c886af0d5c83e85310da2100c21983cd07e21bca298c415079b429c02f8f4886af0ff47644337882a14c2104c6c104b2222c20e85cb0b9e0824008833716a20f341ab88aa879b423c5ca8eaa866f22e41e6810311562e541ab802908720cdc36b805901991b5e2a98e22866f06ac0f8833686af2e542a98db4866f0e2c0eb8edf142210e42d487d50842168423086d706ae0cdc45d8293222d22ee5548aa10c1e2ab245cc437105522ae72291130b8f012c1e443cda11e171c70942098b9616b410488ab08060f3445c800d018d22e62e585ad041222ac5a89111172a3b7a455c8570812444485b88a795de137c4e7458585fa25348ca832b0b090f0e3798b3d003e05441e14895809a30ba445c25921b10f2638b88be860f16cc2908869233a278c1e48437060d21a626189d690cf005450488da85b3190c56386350a42042c26482d88d83096436090d890b33b845128e6490af006485b46c197160ff476f45c7802a154e02589d487fb013400881d508790b6634f85530d8e171c3604263804e095a0e4c2a90c6605f6529826307fa0b64177831f02fa0722427c44310ce0b6412f4831854e05f22c2c86d0d8620c42c2484d87b612c432f4849804e1ad20bac1750ed51cae13480110fee1caa355c2030eb90796154884d05920ff417786ab00d20c7c0f281c8904b0aa402845358ea637a2174c62b1049094e174866904a614d2423c02904ad1af63d984cd0c62042c23e84910ae224c22dbc6e90d7a213c10045718ae2195a1fec6330d26098a12ec4cd0c62042c12e847d07fa24c224dc26509350ea625682e2874f1ef42db87c6852f18e41de849f2316168c52e84c90a5d028e1f485bd06ee12741d387ff10ae0ea203fc07f01460a5c42448458efa1fd241ec2690bf920be2de87d28f671ecc25a46038b76180a3dfc01907c6223c0ee8265022505fe0bf82c68eff17143138281095a1da44144057804a171441780568e4b12e41f08acd0f990bce01282f280af00942e282ab00ae237a1dfc42b04360efa31fc4b90f7d0c661498c4312790c4e1ef831285870084161413d83e60b2409e8318808300441348295098220443bf87250f16010431f483b87be21a2352c0230d490e862dd862b07411ece26684c90986170424e854d0d520242161c275058508be11787b313d1057e015802102bd20e61f4884a906700444ef42c38fa205e4161455f8c62157a412c5bb0e9d207625884b490273b4c21590cc8f3f0a4c1488f568e0f0a4438343af8af60eba383cd2703651a461f08bcf13d1195e3488b4f0d3516de8a78d410cad0cb6196879e894717042518b3c89ef08a41ba82b488ff0dbc11444758c621c1c28a847e86970d2c203437387560ec422c8372886710cc45d43c389ee0fea1dec7b1004616dc24f84c907560ec41f283bd078616bc409847501211ec6011849f0f620ec2200c5b708011fe631c82be87fb164c1fe47e98a620eb2302c50b0c0916de24883e707520eac0028832880301642008505086e16da3e7c5c50345150e2e285428f97152c23d847d0a3216cc2d786a9012225c4444465f8046127c3e744498b66) (ReplayFast.packedGroup 6 0x3e940c2872f1f6e09b418c8fb880cf060c03340cb852212ec38940678196019c05a82370946262c6f4862f0386379433e8dbe846f02d40658ddd0946021c6df40cb8306032c03380b5046e0cac0248e7a865700544ea8bb91e0200545388bb913160ea211bc015046e012473880871cb108de4c589d5177229c478083871fa229bc59040cb8196060e29383010ece27d4195859706aa1b12065c01500ce02d41c38183083a39bc024800313aa3e6c2de8b210195060e00a8067016a0e1c20e8f951cde060c0248f9b00060cd47cf826d019722cc7d04067816a019c11b80cb00220efc2758dbf05220de43c3868b1bc913ae1df84eb1cb20de4148818d1cf113ae1df804913aa0de45dc8f0086f30de404743bf9bbe39cc00a8049070e0f2453889d51f723edc1368fb2846f019c11b80cb9746104c293876713ea05740654237816a128c43383be80cf08dc27589eb0a4e019c2848e1f1d6e182479b406789d608dc00c804300ce27ac293850880cf006473080671b8d13ae11b80b509d639c46ee8efb0c1300542e3c2910b6913ae11b80b50032010c7814237846e13ac29389eb0a120bfc83544eb803227ac29384eb0a1310dc180876702da04ba275c4eb00ce0bfc70740678092019a275c2ff1d4d019e5d1840913d6149c38686eb09d61a340988bc700cd13ae2be8ab2846f02d411b841d1f2908de05a8185046e128e20e8dda846f02d411b83bf883a39ba11bc049003202d41c38003066a10744ea8f9f0c4a3e6a0c2c41d1f2d032e1958596816b00040c280b501960efc11b88610eed08de006819f046d032e2348185019602742c885a10b3202d41238001082a0f0c00f897f0d821ad4251837d080a108c056840b0756140c05385af07b613fc27586850d4a1a5c132820105c2093c3c5878f163218341db84731e1e12f480543bf830a032c04e8591016a00041df823715563c521dfc103087200a45a880b300d6067a065c0cb016a00041df88611b810efe00780b501962aac1df40cb830a000406583c3200d032e00081850196003405a80fb046d032e0c280b50002032c1e18df317763c3a065c185016a000411b8209019508de7fa805f1e1d032e000850917162d4406284090b8e3ffc6ff80cb046d171e5a88409018a00042e383c9009637e445f84df15dd171e2e38df08a1337cc2e3900a8413173c5c54185830a02d410480010cde396a104c185041202d21f8c20103fe08cc11483630cb50f3602f8e5a841300043088f14830b02d40c282090002401c13bc3cd04ed082610480010a120a441f8821b001e36a2284c001001a0e2c78780591172023c1be8889001e299a047c8b9011d0fc60d58be10f0e0b8432d820106c611fa104c00104122ee41dfc0011e29061605a8001030a3a14026821b077e3c340a68b730efa1ce444143bf843601341df41858026000405a805f030a013472d4185830a02d21dfc7a71e190cde2e785168497076c4664209809601346d441858002017c38b877d079206143178f18830b000c1c3824b041206142dc424b91363a3a0c2c185046f142480241858e9e2c8480540f18c1a1f1425c86728197012c5d840c58b962e2a05ac001083a3fc2047c61d0c1101560118054800309640478001013a031405a801b054a42dc20a897f094a108c1df409d813a100c8ce851b0495027621d843304961b42000c259000100f603881ba8003032c062808f016a006c01e8019013a00040788edc800300f40008f5d0522053442b841512fe10142118503100a086410082e10e31027601e8019075a42da01ec01b007a027476e818301e33aec19b874d10b102765ca86d6807b3b7c1c3804d0a6229c435b870d0e6a47dc3aa8185052205343d380f10432232c2118921007a02720c2cf5f04da3d82065c0c504b2107484840c5811e02d406580c5030a08dc30c8f3b003610544bf87ef084610ec1be83bf87560f6c1d383b6846f03140c283f1054a3cea062c237083a3cbc25d867f077e021402787a919fe33ec06243bf8716060c3d4423787e2107415290728197023c05a80cb030a08dc00d83b303563cec20a897f080a146c2058395805a269a11bc237030a186211bc0190fba1cbc0c18185070e3dbc1ca8b208197107404780b5019608dc1df841512fe1014211850314ea107479743bf883a3a948388f2703ae0efa11bc3ad20e5032e20e80b50032060c06582371d59032e05a841d00321c6c34e80b5011e107400c871b070e2034590826d01962814758480d940a3aca38dc8b314063aba34ec3871cba3ccc501826d066a3cc20c2caab052212ec4cd8d410e4e06cc0c2824c81970cd450180ca811f1c6c04782591c8d023e38d80b5101a023c011869d1c9619f46e7469d870e16f434e8b211ca1023e05a871b101a023c00c8dc510c30a4425d8a45116e266a047c80d15561f74430808f1b9a060c6e2408f87660e1c0478b2090c30a94715480d883a385a3eec3c9116612e414988bf0e4e09443068c888f530a94838471b8096005447346f387b61cf2236ce450c6a11b233ec4bb0cfa26b21dfc4bb077d1b5e5028f5a8d3b22fc3e2860d06ad0ea600a83870b7a2c847b98023095a0ea41c0850107b621843d4892088ef09a423b914a8c2312ec0a689ba89ab1484484446d9c8a14848c5435798f61f7446f42a58032))))) (q (q (q (ReplayFast.packedGroup 6 0x3712267c00f1c2912ae0078e0c8143127c4c380a1060a452406a80e088d3003c0098e2c88b7003c0098e2a874b00ac0098fda81430e942d980a083270074108819288af069c4e981a8888b0b0c31c8275067a008412f8345056a0db446888cf0342008413a848d0422265a221c27b0a7d0f162468fbc83af2f147b44097853630ba01ac09700fe0f1401a845b03ad10f6562871c8837152c20d845f08ae0f42151ca5d0c720a8c2ed84950b3a1b9432b425d8d7a09721dec63909190e761de918b0afe2022050c49f077a028444486a909560e7221ac2950e590d3631a82be82ff164422240b5869a05fc0e880b4857b189c15e4097892e025a050c5990141010e02480428497005c12541e58b9a07921fcc5ad0aa10e7616287ca814f0e7405343e9804203921e2c5a1099d0f0624e854c876b0b6c1e04161802e058203fc5cb00fd053e207814e863f088418f430b8aae0c2a0bdc36f02f503762b680dc875300142ca435f8c620d7a1d3c62b10d10e761c2873086ef104c302433f802613ea18cc5ad07690b161e289888577139416242a38c660a8a042c18101090a7615d829c8227004c08942bd8b7e2f5a102c5c31051025e15685cb012e01fc2648204812f16f42e58377012d0816102800511021ffa102c3e90b7a0e7442e41d78b9601fc33d882706ea110a0a1ca71207d046674a872d1e35032e3958f748143050c2a240998122143c23d85550d19025e3f587ff093a13243548444810b004404280990002025c06540858002028404281190c6a22743e3833f0f9a230c79c4119810a028407880011e8619841ea81d71b910216050808500023d3a050c0a10197004410280cb083a046400085f30c6a41b44e787c50579081606583a70233004420e80f10002046421a80cb0be600041ea81d78aa63ef208cc41d000241e2065c41d010a000484140858022021430881d7139e22743e287fd07c2196204bc4f11ea10216008800101e202642bc8085012e095c01480a11e85025e42390cc810b032c0428019001a15e404c8001012e42aa065c0f1010a006400680010409025e79c8291097626b43be877b0c1a0462042c579013200040428097214210f42348fbc812f02640008085215603c433083a91c41021618c808503ae0f744e7889d0f8a1ff432c4085863215e404c80011ea203c404280010522017c25d87871f7a080c3b387570432099c06583f9012e2f8218cc0f100020c643088001139e1afc28f46118002026487e45f3883a026400090848a3f28a47de44358cc238421d4c0010d7e17cc7de4205833e428204cc0990ece27d4101821914c9046610281188633433c3308e3c8133004404c882f013210741d480010b7a0e0c5909083063243e204cc001215a10d404c83a78c6a0cfe46d83a709be0cfa21ac00121ea0ea600884350af200047de83a9155616f41c18b2106323d5a1d4c5bd070603c4000851f0752216c7a4460989062782234caab1e7110d62bc80011f7a02645558f39000215e41238469086902662bc80011f7a03c42f990cf0cc202622f9c04b11cd02662eb80991c5d177e00188c68b2f12e425d8f3e8af3000420e90868a3f00a43a043a7874e1e32284c0491c4113ae09f8525120e27dc2bc822c8947006c1168b430946140c1a9847111a6120c2b244a38e02235411641fb829607ea21ec6bf2155026604c8269106637221f8c3010ece08b45a1851f02d903c600080f11f7a06ac180876713ea0fc4119822906a62d0a137c3010ece09bc4fa43d58caa241a1dfcb7110890ea659090d2872b18d41aac3df0022000c40187bb067f12c43d0883a8657350439385f28213140c08442a58a062e4211bc36f0d02265a104c14d143905be0b78f28837b2cdc0344185911a1b0a095c59907a903c600083fd1da902d61ed8044815f0e1431240a5870a441431290fc813b01345ce4099870a38ec3128e3e800309640004067870e189416c4043801e02f41f081db16e90006000804320350006033807704b200040218fc080ef149c5d189eb00ee060a033c2590086000403381ab01323f02033c1830002010c03382591bc639dc00a8049070e29c41e489d51f863f141368fbe80cf00040218259083a3e62021c04300ce2e8c4f58527013a01de180876713ea02bc03b812a813b06ac04ccba3082e149c180876702ba14e411440939746197403b89f480cf019c02180b50132105400f897f084603c4049809d094a1ad41d580a507b601f41db820310861ef2049c0b50086026407881ab0766007c4bf8415080a0e5400f80930bbd03c613b8fb4813302d420e8f9d1f52021c78140438306010c033c0b51f09014e25d82911336260c3918d410f8a0262021c183083a010c02980b500ce18bc0e18fc91f3a19f4781406791b603c47e8405380ce010c1e180b51f69010e0c18067016a010c6ee8053054a377a029c019018a2d446f28409114d010e02180b5054a3ea2021c01500ce02d411b80530cd608247d281851f6622744e780430e5e075c3fe833f0e061a8c2428047037a179a029c0b500ce005411b832b00ce033c2818b51005210e400a805306aa075c0c587710c1a11cc25883d308be10f21aac0b51f91014e0338b51081202d400a8fc903ae3ea457783e317621ed40298ae4865706147d98fb90526063211bc387018a) (ReplayFast.packedGroup 6 0x3c4019810500ce03ac3d2862105c2140c0b38f7102e32e447e9416781e2041403380190a3d03ae09485cb0c72148c4c4837b032223140f984c309921a34075824301b61f6c42786b104be0bc415a412980ce172c266810b14ba142c27c816b12520752082c0f1006618e408281290032059c3d2848d0162188417082ef0a0605c40e2804d1722075a0e2c48d00323f2c10d896710fa1dd4101914f03fa19b4114826506ea19320b8cf9117223c8a0b3c129020a03cc07880330c42140c3d282ef05c218e4246801902ce05c40cccf6b172a3c220b8c48d02ce19ac5c8829b1f9a20d40f382650406097c27b81fc82cf3c945c88f9282b3148c31041458a2a0a8a094c12901e63d02094c0f301e200cc31c851f0f4a123431082e10a062e447d74105806600ac31c85d310420a843d2831f01a503ce0788033020a0b62078c03306d64422039c36b1db500ce03980331d52096475a403381e200cc03982591e6903c601980731e5100ce019807304b2426a065c371019503662e98005001a148406b403380e63fb4019903301e24232019c03300e63fb483680f31f7a423448385251246132406c40f38ba6341468484a921160014006804d029a280c35b87050f761cd48fb914f211a18d415f84b10e5a1244079828505320a2c211842d084e1b840e78a5903a208641ed8adf0316026c4d28397061e02fc29e84e7055d032e29189890646278c21b816680e7032c03986f6819701cc76a40998a323b6a039c03300e6026406582591e35032e78880998132096481640998952003480b829501323f7444a8fbd07aa406204cc4a9202e0a5480c800d0c6a0f5415f81991f7901ce03980f11ee201cc01980f101322dcc3bd91470bfe0a443be871102e21d6c006821b0b6a225425480cb1fae395c895852302b1032e0d58bdb049a1e1c17082670406080449e823303a608a419782e5232e071437a86f90ced026603980f1221101ce03980990196096479240cb806602642e98073000a034c06b87e7086204a412c80050ba6035c2188437053a18ac784804d019502667a98073806612a400680730566026412c9069052a0964006814506e23e4c026872d14e212c42ed9066828b0964254800501ae108c2188437075e05147c985231312059e346855906b20244261847a828b0a54002800d020605340c381670c2e28ea04cd05307aa3ef402683d680e700cc04c8073028904a6291898905d204a20c8c37b032101ce2e984a9000a003414680d301ae08642118431086e061c14e8fd70c56148c4c4912b0d1a29c403980491cad05661d38158851b174c002828d01ae10c421b8fd30a46262434682e98ab201cc210429d857e130c2f885a301210a3614a85d3000a003402686b7113e16920a2c03322120266254863504b20afc25884c901323ef4491852501b3036434640998ba60014006804d029a280c248872d0d6e1eec211842d084e0a1414a828d0e6a47dc52c86e1039e42c46b38d6301e60f6c0e88219072e269456f809b0a7a139c05f829c806702640198eb5013200cc7f980990a1a12ac019814483ab0fac2824145a06e41dc79a821b07fa3e8c4c484090a46031c085909f0fea1df426f8969090611ec1e5919c81331434255803301323a548008fe91e362dcc148877b228e32f47c48523021640c447f801305c216d4096813f1c0103be02687ae81331434255803301323b0475180c71cd60a440ea889103660994134877d0eea3bd48a787bf0226176c25080e51dd60f6c26183cf067603bc30140b18b9e1334318810b08f211f428a840307a224a405840998a1a12ac019853901320514291810b1eee3c942fe826909c23dd20a2cf2507fa3c2204cc1450a46031c8ce89e3079610dc23d84950131051600c80c705d201240268f931bd60a440ea893d040607fc0dd81450b110ba600c87050d6e29c48988b7320ce0ba482e822b83ba0f8c1154539a0823d045b9877b228e17fc86385391f5e151629184e08a730a4428f88948a1b143425545219432034a286c02b018d13ae82985c71c8512ae019910887cb22d447f403380660d0e32184a105b102ee2908635070a174c01581910c8e2b1c32185770c960b62019c033068612ac1ea8fbd013a146405d87170efa106c078904c87af146438b877d08360f5c25883e488373fb45b98fdc87cb1c5c3c780f120a240cc2ed8811209d0d0e01983d50c6a0afc26484c30abe17641f286510686128434f43e58056174c456913c81772abc71080151fed01ee78880851e3900ce12c83e512de146427585cf099a042c019850309563ef45c88195009a053417081310e1a467c100841b043202ec03d44eb84b225bc28c84eb0a19146674c80f11d11143612c8fbd07ca25bc255863507ae12c441f847d0a0614345c882e10b02080429c822910da12842d344ab9e2203c478e43d78e5a0f5c8288295206512463968763030d0f9612c896f07ca02140098ff687cb3f7400c903887af021480b8f1104361de21cec2750cd10d4600984aa82ff27e40bf8a6c8187174c01583d70c6a127c1ce80c2855b3f6c00a8e0284bb173c156825d0b9e133425a82ad0c62042c23e85190922026432b83e502d6101c1a883650b39147e00890008a1f003c6ee44fb802600447f544f18026003c6d740a18b8a0282272c013001e)) (q (ReplayFast.packedGroup 6 0x100c8ce851d0c39074e01680c6838b10ac39f419987ea22620c9cef91ef6021c7bc419193d62e8c21184091269063600780bd13521ada0bfc433105505ae2e08287059a20020b3c00f0161057e25c861b077505162158049023904a6291879a823310ac48b410b83b61c92083c7d906ad04161ef80130cc503ce24f802304ae1a1c1bb84410a2a25fc201865109ea1872078c42b009a2482077c4050fd20ea42b78147082103ae3ac885e819b105400f849f06e625fa061c49d0b82053c23a40b98096003c05c40bb8856086c34840b983b60f8400189210e2a1ff430984b681670dc41bd86dc81630f8440140a1852a12f426e85470681025e0cd8200811303943cb80de80e326c447487ac80db174c3a4406b8912177a033cbed10e23c7a01ac019002e37b2019c03300520d7c01a841d221200cc01488fd0c7210e4201919d0f4a123428a8331016602e40358463123900d601a8097210e00cc014843916a2033c28a883700c7113c0664035806600a41c2915f011201b401a80672212021480b4035811201b40198029014210e45a880cf0b52145441b80b30812118c0318035084201c407e84e30d7102860369106811301b4019808920a20d0c83440978cc200ca03dc01d15e501b603d8293006601b48848787087220dc0318033005210e441b8b51108200c405940898ba6317203dc06d0066202c831406d80da02141a1803300520e148af901280db00cc40583432099019e062803280c700cc014843900b2033c3c48515019900d601a8033005210e406785a908060c1c28a80b308c61414261849307a613f41fc4035971600ce01980eb006a0464031403380ce018c222803280c700d40588063006a01ec044806300da03ac73f408980c600d403d8063011203ac75a408980c6022401980eb1d823a8c77b8855117e2ecc5148dbc8113018c01a80bb1de1018e0318033004a02840864063806a025c03680eb01623f5c04b806d01d63c2404b806d01d63e8c04b80ef01860a54031406d806a00cc291898906f620dc4f181a3086e0224346406381d600d401980630f0e26e410582e1040208a41a9806d1fa5018e075803500663e4c009852313120dec41b8409034610dc705868d009202f40988063105903be0618097006a02c407580331f5e41048648f4106f60a6c0d184690b6a38b2061c09701d6030c7e94097806a02c404b40cb83fa07fc1a3847f0b11025e07880cb056603ac0778f35213e40dc009809681df03ac0779069197a3dda077c0eb006603bc792853105262ecc00b8dd481df03ac019829501e603bc29840f3852a0534026810301d600d401980f30432004c0c383e508460b848ce840303fe1454411823f163e28dc3078a3a81e707f4100821105c2382c00b83e481e3032c0758033208243247a090770536025c077cbb308d103ae12c8034819700d405d90c50026034c10c83230846061c7b840c38056032c01aced5221200d42cf8032806b00d40618f58806b00cc01a85bf058600cc01a85bf02be030c07590b3211a004c148819309d503ae01a803302be414c061c033006a16fc2e5838512e500d688483d51f7a01340618035035603bc1b580ea81df18d401983850b9e1334090810b08fa12542db865681d742c4845879f002630ba061d10906d603ac79490ad006a0a4c06140eba15a00d414d80c3a2ee1df41ea80ef1f79026600b8e3c806b00d404c90530abe443a04cc035209a0d342669106806b00d4033905280eb00ac2e9817f0629019e3c08032806b19ac01a8253006a019c03a8f1c80cf019c7a94075806a40e4819829507aa412c8278fbd009a053425f84b1110a120c4324067869a12c403383d51f79019e026814d00ce004c21a8717210a01d48444067a0da42ac8578295097d00d6019904d070a174c0b94033806600d4033807b892e1bf2033c035013200d403d8eda806b019c01a80c3000240b2061d013006b019c019808501e20b1407580c3006a03cc0948011020e0412094cfa100222e5484a410780220a445dc818d009a3f22079c2c501e60044082c085033103ce0088085012e3f4a078c03300ce03c41de8085052d03c6019883900ce0214019825d010a03c4051c0a31eb103c62e087b3093a12d41e084c30891028e0429103211a289488640678066019c05180c380b2125c12481f28147028c0338033077a0a5a051c36b00cf019c01980a3092e2b1c81640a380ce3f7480c807b818600ca033c03300ce028c24b840100f64184075c49708022b1c209805909f205ac1cd84748147019c051803304ba443a051c03301864132033c03300ce125c2008ac700f6418a01ac0a3006901ee1888315086e041a033c06707aa414c341803280cf00cc41c8fbd00ce414c33585d300560ac410c908d1eb200ac2e9804d052a169400886b680cf013433580330022030c1eb807a806700cc0798ef0806703c40198159006603c403380eb020a05140b3821b1e3203ac03380f1006613340948a5d1e1a3c4c241822e82cf1e94058862105c20a947c3414581e200cc0ac806701e203ac00081051f123c6c04bc04d012d04662e784cd021604a40a2410581e203ac033800100264002075c0f100ce03ac12c8fe881d700cc078806704b203ac31c85d300561fe4410819109620a1408c8f8881d700341d280c680cf) (q (ReplayFast.packedGroup 6 0xcc7458e8503ce0f3473640a5a02600ac063801b0ba6035c21180d30432079c01b8dd701b23702050c049150901d61e3801f0c6a2bec2e0879b096a127402e8bc90db21aec32d81fe80c317341d0404f80c21a0c0278061027e01d476480a103ce042400880a48213054471a40a5844e25fc20a8fb71e96108c08484048143029400880a0814b013405240a18142432a03acec900ea079c7da804d002229c203ace2f07e200445d78fbc809f01843418061027e436400a807514e2013c05081e721ce0546011874d0b8212b41c085e902a21fa41fd84130f3102860118f4321a2028402e90d280eb012402581691d85018609f8061037e0e140158753038e01d46d78dc51c42079c06380d91bb901d61c2802b0ea601b40e7805f00ea079c6f340759f7a38fc4fa8767015e178403a87f11579073e1c2802b0ea6373a0e3c38500561d4c19f85d31c7236d406980d703ce08642118de3030e372a0dfc1bf214e071c02f80a503ce3ed20e3c0191e860e1c0f3872f1c661d4c7308efd1e9601342f4870504563d1a0dfd0a31d8a38c442b801b07e23ec4026870514e2436c86580c70bd208ac86b40a59f7a0fc47174061827e018405281bf215a073c75e41bf837e079c0e78edf00be39ea0dfced5002a01240df86b700061b7c3ec80d3043207cc057807509621fc40e3805f08e63ef42818ab2838f05840e341f38092000c01585d31ac2357487b805f118e00dc213842d090e121421186f10489029605290ad039e397a052c0a51cce073e2e9802b01ae108c0698219006d029676a8015009206fc35b86df02c202920e3d0f7015e43ca0dfc02b0ba61caa030c015038e018475b90a10092079c3868fa5233e1d540a680bd0e8a026c2118219119501860308ec51d86017c0b4c1e71ce5018600a80490e1a1adc375919f0dbe01840f38a71037e017c7db81610bd23eca030c0492196017c05e8fbd0ece27d418082190406026c0b48060838f071c85341cb96de05820e3cec9002a01247a18a710092005487385e90d6e1b7c0b090de837f012400a90db0bd21adc86b86df02c1055e1ea82591f7904fe12c81178066433a017c00d2005009e0138223005e07f45629195022e1e543e48767085e0bdc3f9411f88be0a2208dc13f00361bfc456854081bb0f7c118402f823e00bc0138223022e1d4c0f981cf03962c4411180270fe6141c12080dd037d00be0ab811b003600ba003c0e70a92001a08fc223004e055c08f85b30b9a10bc0fe8ac505de1fcc11e806905421fb40e3411f8446009c385811f138220c20f9c223004e17342178ac506060d941b381f708a9075e289864e83830364063419385f609542d98b8a831b00ac2e980d311da23dc06b821d07461f9c2258abd118105a6098838e82af088c34c40dd8b2605a2067c0290872033c5a888d902ae1f5406e839f01f504961d9815e801b40b40068259202500be111802f0879030e0618124805f10bc17a822303fa0dd411d802f0f55059e1d980f2824b0ecc2e0812482bf148c41b898913c6111c2c785eb06b62612092c49d0c561e6c25a83770dba145426c84f307f100360068077883a40b2006c00d00ee04948078e8b203e079c7c0801307be03c2092c077001a40b4809838b03ce04947418f7b0856013427d811d1e1504960f38f1500be3e12075c405233a278c58a844680ef406c8098ff11e2a003402f808701d606b47bc80771fd103ae0068f1500be03ac0f38193024a3e1a075c0eb024a40c2006c00d02be3fac20e900082bf0034816815f083a3fba0afd02d083a00348168fed03ce3dec78584bb02be3a0c21587c1009a28c20afc00104c63f62088c69914f223da075c8af0976266c6a0872704a20b841008219036a3fa2060c0cb14f2085c1008367060500360068f1501d603047fc8ff71d0a10ac25d83bb0f8e35045b98fdb0ba21f0c8a3915d16f2140c1d9919d13c6111c2ba857b200218bc0f3869b1efa0a1458440c1a0360e0c0758f15001a091c08880c1127e1f1c6a0901916522d2c20d8e88822340b40008fe307062d2c088893f14ea2c642818e8f080a123c20a80ec81d73c5400680eb1ff23fdc25d899b035a350439385f51fb503ae81681ad01d63f7c000900e81d718bc0e181ad0976059c0af8fdd2022182c14883e101d5059e0008fe282bf3f7480881db0e0d04562e48600822310ac74740e986c60dbc1148ac48073086c01bc0490319003678a80372032403c7fb901709760a5401c8429084a030465d8cb7001a3f7419583b90f8e1f6440b878b0fbe057c5a384730cf223fc27483ff022a14da01cca75143a1cec08a82e100723ef2060c42b1d1100e653a81fb1439003612382231092046c3b3800d02ce3ef201bcf15205a00040f380390976266c01b87231ffe3f6c7be88a5024a2cb201cd01d1fbe3e040928e8b0856082201bc1e7000212ec4cd87230e4e00e44578fe71ef203dc07a8251161204444cc803703dd00e625d899b03ce00e47c38257004e3a4c21587c10182280a01cc4bb13361c9c39183b309ae0a5445288ff01ea052c17080f90402075c12b8b09022206e40e0899903de00e407441d783ce3e120b3c1670972405a0b3c1d7116237d4808804b02cd075e0f981d71d1107ce0e28e8883cf024c0c14147880a0ea42b781470a59075e0248df483ab) (ReplayFast.packedGroup 6 0x12ec76c82b71da616f45a58eda80bb0174002803b07e2442202ec05d007629c40248e3c80bb441401dc005009e049401d800500ba030c77a8b9f1d820cd4771405d821203c402e872f2231017601d90b7009e001401d80f1021201741348b9f14e21f64040405d80ba2e7c3e38150823f0f7c1348309023e122404183130c4607743dd87b709661c9c377914b053e1f8202ec05d1c590426078911b009e001401d80f10212431c10981cf090621d47b64109a186395402480dc81e30014061c1831746105c4f585270b020c040ae85a7026500ee002835b0186001401d8ef08187013c002803b018609a41d98169115203660248e528187013c1d98005007605a47278049085607da02ec04914e100ee5d18415030500160088004806f01246ed4005800a3e7401b80051d5d00de002804f006e00ec02e816b07662cd48418a030f8e17041c1891721162d2c846403b806e013c002803b00bb280c3e3815120d900ee01d8157009d00ee002804f0076420c50187d9021212ec794403b800a420c027800514061f1c1c1804d085604643af908b210a16f45a59108806f013c00283b3006e00ec061806100b9030e01d804f000a18f41c38a03018604dc24c89d920e5017626880f080770014027803b00ba030e8488c85213100ee26a80c2806f00dc002804f02ce013406e9072806f013c0028037009a04c4501804d00760cd4839403ba0ea00ec25d80d8826303748374037809e001401181311c2e05d484985bd0fd210243ae820303fa086401b417587c2071a098c04d12fe10541d68369084610141d4875f0a0604c40ca8f2c82d7013440e81c482af0134078884d03890546215895a814f0f840ee88df014d047e244883a814f0f842f381df0e7a0b2a002c011014e39ec0538ed5000a029c37b40db840605d2002c0a71daa029c0028edf1cce017c75e4005814e047c002804f0766036c0a8804b1cce3bb476f84bb13361dcc6db8893075a3b920a8ca711dd900ee1ef8853143600ea06dc381095a17042998b3d08260544068c89702021942053c11f009e029c0688fbd01b6055c7e940db81b63ea47e083df0c7a10ac00483b70f7a44e411589a50932102409b84050a0626643228f0681b73f3c7d4872f1f810346215804d140607143e384b114e203442ed80db221a0e5485740db84b2256c86340d181a208b407840d194061f1c02680f10856002453880d11406013421580db0b7612644ec81fa81b7280c026842b026e088c2f4821a81a307cc08e895b1e79029e215823d1f7a029c1c084ad0b820f6c59e816b1241029e1d980f308560014104816b082a25fc05384050752140c411856f088e116422e83ab00fa120c06880db0406063c1348fc3136a3c120c7c18f0eae1dc440c860d08e23bfa11ec42b009a03c40e283db09620e0432f820994e207de88a811d1ed907ce1ef90b882d701246f3411f8022013c08f8fbd02d639ec02483691bcd05ae0b581f71cfd05ae12b842b14e224843af83df1f5e3e9c2f48faa828b0e243a9411f823e05140268ed4828b047c025804d06d236da08fc14504123b6c1048145009e047c12b863506aa3ae208fc11f1da23ae402f8e62823f008c1d9823d0c520e043a684ad0b82017408f8afb076210641fd86b302d609940f98ade847b3b5c3fb82690ee21e3c387888f0b9a3b4a104c145009e082407883db0e2e1e3c11e838107be42ca11ec4772219047e3148381095a170402e8afb0cce047c1d84209809e07142588a030f7629c4104825710ca176c241883b215d082653880f107b60824116c3df215908260118381134e0a1c7aa90f7090623c20a2c04f028a3bc40fbc1f701ba3af20fbc259070e008c4d38b4b000629c41048e670de63b7a0a2c04f03ee29c450180f1038a12c40a282570bb60f7c863414587b610ac53881450ebe1264111c7c712b60e1c86390bd026e22cc8644145876605a41c08e551eea051488d41f784b229c40fb85d10b9a086e501842b01e20f6c10487c70ebe256c86088b3216908261c0820883ef29c4501842b038a09640fb85d70bd2126428b8209a22a22cc89241f783ee03740fdc75f217d07de3a68f6d097644520f9c1dd1da501b673b804b1b6900de2158036809f01b4027902c839f006c2b2838d0e01072e31584a10bc502060e581fd043a02020e5c2030e3e0b842518200837f08041168b430a3a05b20b4c415028e26240794147870e10544bf8649082a25fc0a3878880db01b402790ea82c313fc1fd409b809200540e5406d809e426c0278ef102d205840df804f006643ec036802b0032175c2e98385221a35ac6b787531c86012405e87f700061c343b8878f102a231c8cf870f0906121c24282650ed2443c0698219013600dc2b48423084e185418a858d0962214415d867482d305a40df804f216505860df8169009e05820e3c1dd025905860158385216632a400c80490e0a0ce40b09102825b012409641bf809e00ac1b480d30432174c01580d7084600dc729416982d2013c88441698ba600ac3c480d301ae0864211803701da21aa00fc01f078d04b605e8b74814b149c5d1853b0259013e027907d009e029209fc04d00d502960529086821311bc844848920d902960528eae81b33cc44558f26814b079c01580c71e5e03647ce404f809e401c34180a51d12)))) (q (q (ReplayFast.packedGroup 6 0x4460258e7281df008c2de804f0fd101560119109018e40b402a80db023e008c063841512fe10142c283a90876047202ad10900aa008c063902d035603a407781111fa63bc4729804d002a275489040ef882a03bc4bf411d8a9e104202ac0232212031c81685bd00aa04742c2811f823e0492094c405080610ec43f4125a1d63f4c7b884bb1ca6266c00a8a42823f1a6408880a91579047606381ab0059046e51291268233420487290ef144a3d32039c02300e5042602782c70e8e0fbc1be40fb84ea03ea083c00f00e103ce2e2802301e6237207dc80f04c1034e069808a81e70ed422b40f18b8a131c01182750352082c0ec88dd00f60ed403482ef11c2096a06dc02301f503662ea86dc8117065c2b1808b04761b4a06bc20104160bd403440d3895a0e042b183d9050217ec185844c819f00cc0674067848e019a066c00f0259030601980cc8167007400540b18026143a01ac0350559029e1c4915e81170a04179408180361592002c181000901060f58442804f009c020403f98e200fa03fc04100ea3f8a03bc5c100460f64256888904f20104074886b082a07540604075a05a0004809407390ba28bc03f855d08c20df2030c4090d55014600980dc809f008c207841306fa1404048404586b603ca020c04100ee0114028804f00e60102028c04f1de20964022404f80820114027805106d63d62028c04504b23dc4027c0450082013c154813d09960aa416483f3104a07941a58793110d013e0228051009e01041b5910e80a301140208159009e010402286210f4a140c17080511fa1013e0278041008a18e40308075078a00640584075808a010412c8159003218843d2850305c205c2030c07500c2442203ac0610082011403a90ac80c30104022863904b202cc03090c480eb01d41294061806603ca027c061009e01140198f4c80c301041b58044809f0104022836b0066435431c86210f4a123428182e1009e01460088b90809f00cc7dd4045810201440208045083a3b8a022c04100a2011420e8f62808b01440278041008a018420e80a72239018620e806111da022c34c851d043a05b455e8069054209cc2254061803223243e38a031f8d01160288041008a43740c690dd01b23f1a028c0451de2011402080a70082013c028804501ae013403080d308560ecc5bc8503233a278c223857d081a3c2206bc0510082013c022806100320714069c4b91eed018600c806081171a6420687e72339018625d842b038a01347e984bb07662de4281919d13c6111c2be840c80a3010402880610116011477b804f008a010473580db097a00ac2e9801901ae10dc77a848911ae2d5420483db025603c2030c04501a6010402780611e99034e02080db0082013c022806101a6063478440d38056174c0278019027e3dd2030c06121e20364015838700320634069862d1faa0cd400180490a69036601581c080c343ac00c806101b103c60c68c4a81b718b4069c5d30056208415080d3063e095206cc18d1fa5018625e804d0e5a056c1428061026a43ba030c5d30056124421180d6809f018402790ac80c3013c0208061083a42f2030c04f00c2010420e8ec0817f012c73840618082014403040a7855218cc2e8817c80c300440278061008210740208597133e3ebc17d81bf014d013e008804e8163280c3e388c8809f013c020841d2231029e02082fb11ee1a6453c887b157a0ca422589e70f21013e020805100c2029c05880410b9a013c88440b18082173402791291de20ecc0b480be814f0184053910900820bfc7de80b101b2013476c40d987663d5c08e873d07c2204a058c4b9016201344a680db1da502c625c81c501623b4a053c0610766010420e8169014e44a205fc8b301b2000a053c8b30006027e06c8ef080c3004403040518552174402881c881170114767406180c20114778404f8e9a013a030c061008a43aa030c06101030114884406180c2010479d802b0ba6063406980d70432108c0c38fa880c3174c02080d300c21b7418c825505420c7a030c5d30056035c2d7886a80bb0134627404f8c6e0bf40288467054e2cec193893a808b1074020c04f000a003201fc7bb0f8e1a2201dc0030f8e136a01bc04d0092377200fc04d006d0026001801e800b004400480052135007e3e38106800b002400281e7210d002600f80091de1007e004800503ce3b52004c03b00120014027842b0c56007c329803f0a8a18f40308041220500fe05983552165007e09484b5093a007c25889231c8601240e2400980124424027803b007e01240229119070e09b41d98e5302d244a4862864502320f7c28187bd080a44e45d54045809e001401d803f0c7a10ac8908041809207741f08081076e080c3de87c305d607fc19c914f0daa451c15c82e1008a011c44785e50bce09440bb80bf09da099c37d82070f06122c4288587051e1a8201fc387007e09b488c8003116644a201fd11900060e1c31e88b30082126409b91228013013c01d800503ce00fc024805d0b9a206c00489f50ece08841d1811b1c790206367876b03ba0f8404586cc80bb27d4101842b0d9e43f2020c6b716321c5c3fd80a6807f27d43b3820304321c5c3b8818b08561adc39a8921007e027a01dc041000a0f5401d91088083013c01d805d1da23b5c73181ab023e3ae41c182690082) (q (ReplayFast.packedGroup 6 0x284034800705ee02dc02b82010432014c02d8293036a04143be405ba22e021c7b740538012014c4c590b680a7002475f90bb00a63cfa02bc0410b7e131c12380a100d2001c05b81ab0276135c159910705263b5487a84b908562d6a02acebf08a238aa003c2f7004218bc59286e90d9221cc361855b000d010e14982ab0972120c48d40398ac607a414080410b7e17243b486a7094e10fc03486e90e96134c0cc402f802e01c2016c527174627ac4f184470afa163c4c24009805a00243e985c509aa00cc042802e801300b4042803900fe008c1c1913b005a021401c80010012400a01cc043005a171401c804580aa023a01cc02d00720244004907c808700e4021802c807300b42e2804500aa023c01c4055804612944444039808a211c0328293008a00b40d5803900ae016c2e2802300aa1d9c4fa8219046606d43bd9147049a099422b83650451015601681ab0072015c022805b00ca0a4c2e281a300463ef404e80550db61df438b800f1c79019602b85c5034617140118ed91c8201243cf810680b717140d1837900e5015676981071c7501160168009008a015402d90ce80ab00b402a852b001206ac02b80c9021a028c204820321d222fc3848e33001e019408883c8808b00b42e28009016e011486740778526041a02bc1ab005a00e42e2838300ae0cdc590805b00ee034a02bc02d070617148d185cf00ab433c004c02d010a003402b802d0122171400483b3016e015402dc0c90826103c086808b04160df418b816107d209ec02d831d0401022e2c8817e80af0e0c01685c50c5e06ac01c83b30046015c06480d9081e2c841be831702c203041f44057805a0244843802d010a00343e7802d010a06ac02b80390019015e0168085001a0e0c004802300ae002c01685c501160c043b384c7043202a40cd812f04f6140c46e81d105b606c4072877d0906183423890f4811717141c180230016149c5d189eb13c6104c211843b015610cc357837d025e0f6c07f82e105f2126c1ae4057805a0214006824700120ecc01681ab0b8a022c26b82b3016e02ec064810d047e015c03389830f8a445c7ae84c10ea2182c5b5405780ae19bc7838dd301723da205dc24700a902de26380410142066c0de408b870600b459285c50c5e008c0d580c101e500260d5802d010a01fc01c80088087024484340398c5200e40214009801200b40d5808b0147149c137408b8356008c016808500fe171400484c713ea082c05b87670c5e09bc114867110f101de5d1840f01b2111c4f54043895a081201cc5c500710026016808500fe17140d18008807312b41c085630502243a004c039005a021403f8023008601dc04885c50356022c06980091d563ac40688eac8013007c05d80088087035401c80431dde262c76f4043805a021403f80770072035406d80a3005a021403f80570085036e0868203019210243ae846d00ae393206cc62f0b1e146c37388a081ab00b4042807f035601dc01c80d38efe18bc2e2802301920434087840f060a030446e845705ba0b3c16a86950dce0df2060c27b018103460858eb28013423c84a84cf001102de04880548087010c728403980ee02dc03b83b30072010c71e40399c76204c01c40c18182069411a81f48183082c3b2831d10e502de7698fbd017236ca051c0bb2221024631b80fa80ef00b4042807f01e20114042807f07062c9402ad0f5210e015c88340458b8a131c02080c908260434077820b0eca146c18e8b0c805b00b43e78055005a127c18b89870b8a120401980770ec2011203bc49f00460ddc1ad8651009e0402022c65f0f62117c022404f86da19440a482d701cd01163d889c30bed00b602a849f004600b446287e30c7229742fc856d0bc6153c29787a501820b9c0a4402da05a00b402280550066201c08d811921263cbc4d09128808b015424f863108fa132c262918b005a201c01180450bc6153c04880a30c3a1fba022c0550066011440380a3005b015424f884b005a013c019802f00aa16f4240880700ed013e17185bd0b0a013a016c0550066011424f82e30b7a120442583ef00460d840d5802c80ef443c846883d221900b6019802d028a157420f84d90a9501560d5805501a60154078805500ee06ac05b91090b8a008c0648585081e034413d88dd05b603941be812501e50346086820b0192104c01185c50b0a036c08784c70336115c3b280690402035418d80d905ea129432840b780aa01dc2e284c70082028403491090b8a131c020819b0192043408480310876058c05b407780ee4422050c20b03d2247a03bc055021a080c06484150812394c3ae8ef080db02840364055a2324424816802300aa1704256838107b209e459e814f07b62b5c03b80db009e0fec27f84fd089a099443d827d00b608040fe82e10406085c1b3830301c2048c8ce842321d60edc3de87c3229e451c0c4824f2125013e0118413009e04940684077835601dc08f4055a212047402a841512fe101435a83a90f3a10ec5ac4055a212047402a902d0356045484d811b9ee2046c89041158b7a0454092804f0816100a092c5910876075208ac5bd0046036c44b8129081e013c2298591087644f48ce8573016e0c9411b823902ca07b408a881e81b3167434a863b01b10476884902d028e047208fc02d04ad047677888671ca5) (ReplayFast.packedGroup 6 0xb4100806586ca16bc2d6806505a60b4407280890b2213bc4de40658b5e16b43c286930d5a0222031c0210282015a01dc021005a01ec0d381a9098e00ec4cb83b503361d9410081790e6e44f201dc4c70042069c01d805680bb00e413d827f033601740ce81fc80bb09ec01c827f033609940d58007005a0174884820103460b847298063212e3cbc041907c80c7021c127878f14523c0a02ec27b04fe015e0cd805581ae07f2029c36d06062cfc4cb830d05a21c8201fc20f141d00e60038039221100ee1b282dd05b60b3c07280890b2213bc2038694807306ac01081d2805b0a042b181970b86008431382bd005900de010836f06da09fc10a8a0e805b115c10282dd036d007e1f68540800f001c12c801e805321dc148886e803f001c1ce8007022e421c00f821101fa3d4a00fc02d000e0f547de80290c6a00dc00f80ec806f00b40c08ad0805b001c019803920f2001c0d5802d006e00ea01cc007007200ec1ea81a30c6a3ef4708803f003e421201fc389016e2c94754816f211500ee01d8039805200dc00381ab005900de00383d51f7a068c1c48021016e2c9404e80371b663b6400b829300c900de8838293005e38f2016c5d907aa068c26381490c6a008405381cb02aa03041058057034d00a600490ac803f005c01f4007925e007c0039090803f24bc0038181005a00e4014801f0b86187c52b8eaf0026011c0268f9c803f068c0108039005a001c00481ab006e031c1a881550416014c02d80570ac6007a029c041015e0c74052801f808e007c6d6804b1cdd011e0018335212d00ee004906c805b001c0048037007200b401d85c30b7e41f4021d09314923cba01dc1a3016e0d4483e90930fca3cba016c039006e001c016907d0c3e16fc2e18021035600ec10881bb00fa425c7579093081212241c8874309b500ee01d8017212e3abc6048f9c8077385470c83dd0f72370a016c007006e00e40d1804320fa00240168eaf1c2e424c00f80170075010e01080370072031c0aa820b03460e1c003800900820c743b2802d0402086402186290ac60a040b986c903a217b428181b10cca18243be4043a12e3abc70b80531f3900e60039086806f001c0049072800f001c0218037035608440338786800f001c01b80390042067c02181ab0026019c72385b51dbd010e01b80470072004c0038021033e173c1c2862f0b7200dc87a861f00da2ee47ae4039801242dc01bc007004200240d5804300aa00a401b80870072084459f85ab17ba07f41708219045205ec132824f0f161c9c89881b10026076c19a8f668073021c272805d1ede0a4c02d803880bb0e140c085cf066e048430f805d00061adc19a86df1ba22bac1258e688073260c02e8716805322e41c28b51005211ac21c80b300c500de0048f3b05222ecc004800700aa3cec0d5829113061c4407e80e90072002414889830c1a1c440d580711772016c01b80bf1b5d01c622d84f1097a2294239814d0a0609bc0584039841600841c285cf066e048401c861f033a01a44cb82df01f20b445a0808c80ab001c021802103020024856819f00e20fc40d182111f7a07f402f82191ea2015458140718042002402190ad033e0264039879f00e202744c18fbd0ece08640da877b228e093413280771c762824769407783b60f8c0894071833e01c2039c3850356173c0908071013a3ef43b389f50466083c01c822880e3026487e86b70dbe2ee46e4824b1cc5010e2df81a30b9601042df800900862e2c19b80af098e028403482f7040208641a9868f00e2021c009807300bb01747334073810e0f2400183351ee501c60388073006e397c73883bf1d7d01c603884f080e72ee41e48f3e80e3139422d80b1052212f445140438b7e0e140108009164a1e7c05b80430132260c76a8a091c7901963d6871704ca1df429f81d11216441a021c0430a123ae2021ceb91c4201dc8584007800e010c8658007008600248518f4505222ecc4c18e311452016c7d84043800e010c86780871e91010e00490a6800f010c0038047842203f47ae4007808e001c1ee804321ea391c7ae8291002e198c4c14007800e010c00490f31eb60a445d989831c8a28a402d8fbe808f010c00490b68087008400480470c52170c5ee85630502131c0e880430e663d4c19d899700b70c040524057876a07d2023c00700ae016c03280871eda004c02340659ea612ec135405b80b63d4487f8291012a292a02dc0871ec9015e0048a4721590156244822e80a7005c60440398c5e0bdc3748038808f12241ee858280870a440d9877d0ef61c443069147097603dc07a8b4708e609440a580f90906140c17080e30d8e04bc1964039830a1b22003c5bf0082001c31481970ac60a04105831d03a21b8c01c90cf1626080436e86c9043217b440085030362120c3be860d08e2436201cc0410b7e131c0d18007032e082c18e809705021b8c2b181d1001200e4314863d0bae008402183871622080436e8153043217b402981b10efa1c0c02a829307be004c5bd804702722d4a021c6290b7e441c485877b0eb6010c87a40559dde1144728405380aa242c3bd875b00863aec2288e22800f16fc26381a30082002405b80a100d20bdc0038053219e080410c802d214e43a41498e33036a1df46a090d9002e0cd45048a291cf9014e02085bf098e))) (q (ReplayFast.packedGroup 6 0xcc87540318012009c008909b000e431402f8f70805b1584875401187261e8c138876c8013000483140078206000400c9063004e159c2e280c9021a068c2048203041e00c4729875d1de210bc1a48a7e8003006401c88db005a00240198007003200048754009808e006401c88db0022001c00080091fa61c5c0268ef1019e43aa004c0070032000488c80470072236c00490c5008a3bc401b81ab003203a401c88db09be00441c387530f3a102401e839900f2120c10680810e02099416b896100d208644d94045800e006400090c521d6011484d80871ee100de01b8e52808f006401c88db005b001c0008105005900e60038074803300e40239109209a006476a804992da10bc17b83328033014c00c80570092013c02a90ce80af00e4009800f215a150c71e405588562482024c039221201340248fbd136e38f2029c019009e433c01c83db07be42b42a182c700de018471e4019809e433c01c8047209a0e4c88481d103c2078c00c8b3f1c7a03341f090fc809f011c826803922120e14019880b0056174c87a8ed5016605cc71e9105001e012405e806b091e42b436f80b4807300e4023d109000e021480940458326033a021c01f03c20844593401f8726007a020c41d000900fe0028fe2803f073400cc2ed0bb900564f583010ece1f9c3474005803e00540d68004802b40d4826801f002a173c00c803f17160604831905f1d3a079c0088a71009a3e3201fc6270b821b7200cd04d002a00cc0c0906303ce4154017903c802b413400f90630c5e0e1c00a826d0386096482f903d0e5e415200ad04520b2006481e84d520aa00fc00a8f2111f2381a01fd04520b2006481e84d520aa060401f905f04d23c8425d82b6807f135482a9045044e060c7038f8d0077012c5168f208033006432090550fca3c8200fc01f030200e6013904c806f01243fb401f8302009c81a8181004e007c831802384b2415200fc01f0302009c0119045006a40f44bf8415084610142818b7d20c100d68318093005f3e3402f8f208047007c0c080270302418c0c18f8d208a381c00a804b000622cc830401f8302009c81a80330302009c82a8181004e007c83182770037006c8318f21207a067c02f83f11f19007e0c08027003e00bc45c81af006a0f0c02c808f01d216641f381490702008c1be80e7009e0a0a01ac181004e40f40c080271c0e06040138035018a10e45a885a9030207c482c8421142207741f184611576182c56140358302009c00f80350b9600da01ac72f070e060401385b9006a00de82c809b1d3900d62eb8498805f06040139062803f060401390630302009c00f85af0b660e1c8e980c3005e3e2c3978f8e805f060401385b31716002c00f85af070e474c0c0803502861cbc82f401f8b5e0114831400b80960c82003c00b000e0cf413a87d100420764020801e805b00248624007800e426c0058033000e002487590c522123dc40828a44805300cc0af401784ca06742f7400b800e0024862800b000e4462005c00b004209d402081d9002e16bc130825f003f0b9c4cb82d1003d005e0108275008200e2005c0290042067c00381ab0016084403680170b7e00da00bc1a3001700a4010819f000e002c76d8f590132005c522908c802f2824721400b8052008400585c3033e001c01d400b805200840cf800b005e002c26380290042067c00380090356032c0218017010e0d4404f8046802f3cd4009809f007d002e003910900520e14010800b033e00240d581550416005c1b2827b0452069c10082db01ca037c2aa8123080a278c394401780520084263819f000e015410c802d0ac607440d8877d013e394c00b8716805b00a41c280210016055410584c700d201541a981f9025e140c016819f000e027c7298017007e44a40f78f2e805b001c88480210356001c014802d033e00ee04f8e53002e014a014c021005209d401d804180f608442d785bf034207f45b3825e807700a413a81d9004200ec2d7826105de0b9c4cb88cf02f601a201dc021005209d401cc1d9098e010400f40298076001c0048039035600a201cc1a30071007e00f89968073131c003803922110106010827b076a069a01cc0390076001c004858b0086010403340438042158c1da8021050201942a082c10809010603190970c7e44a201cc03b000e00240d580390053170c2df83f709ae0acc02090d507be3d643dc84bb00522d32020c06700c6010a01cc00700824354003803900420104263805704f6069c16d80e509060f7c3eb8f588083131c01080390076001c0d5838700ae09ec02081a70baa074416d85b901ca037c31d8483094e1554219919d0a06048c100821900b900de01b858a80db084403c834f06fe07f2033cf4d010e41f2031c08713163dda017c007211a001c76d806300423d64148805f005e3782032ca4d22ca1b2c37685930ade218a031c09d1f7901760d889e10ef9014e023803f810e000c19a8f6c8077001c0108009035600e4016805d007616fc0318065044a014c10f803f0335019601085bf15aa07f4100821106060d143c2899680c700e401081ab0012001c02e803b0b62002c2df85af0b5a00b4031836500ce02b40548065168604bc093854f00da101c29481d70b42134c32b406d8b2215b42b84067807201740d58009000e00ec01080630b7e) (q (ReplayFast.packedGroup 4 0x1600180190002009c00f8365000a100c8ce85110842171419940058002009c00c838722be000401380090b8a001400180190056001a004c001004e000c303801e800f271407540058002009c02480028003000c00c8015003200140008003000e40f41e190451f1a0024020800c8013006400280010006001c81e83c3208a135482a852b1c0e003c01d40058012091c0038001003240f4002807f0a5604340648e07040610243ae8e9c8013000c20e800a800f00640018007083a00041c3800b001200448af8465005d00460008003083a00fa004c00100320e2c0018007083a002c00490450036016c017400b800240d2004c0010032000c003841d002606441ef8f8d0462013400580351d2d001e001800100460062001c00120c6009c00c8003218a171401280c9021a068c20482031ca61d746598ef0800700240009063004e001c7e980190026014400b80292232000c19a87810ad6170c87740098002418c0138011218a002400b809f003a25bc8754017805a0062008c00120c6009c00c85c5004a068c659809e801300640009063004e004484d81050f1e002404f8211034600743b781fd002e06e40d04009800e3f4c0009063004e25b42b540078032001c0048027218a004c01880dd009a012c7788e5312da068a018c0312232) (ReplayFast.packedGroup 1 0xc8003002a001400080270086000a002c001004e000c00c801f03c20db412c80050b3616840a48007004209ec2b184ae800f16842c9861d0191)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38366 : (runProg 6 (evenMask 217) (s38366,get4 s38366 0) p38366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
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
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h53 h55 h57 h68 h69 h73 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u54 := (R u55 (R u53 (R u49 Z2682 49) 53) 55)
  have u61 := (R u55 (R u53 (R u49 Z2692 49) 53) 55)
  have u37 := (R u55 (R u53 (R u49 Z2693 49) 53) 55)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s38366 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R Z7530 u61 61),(R u1 Z4 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5197,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1919 u69 69),Z6064,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2677,(R Z6958 u61 61),Z2677,Z2677⟩⟩,⟨⟨(R Z298 u69 69),Z4768,(R Z7704 u61 61),(R Z298 u69 69)⟩,⟨(R u74 Z1353 74),Z5330,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2135 u73 73),Z6296,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3032,Z7082,Z3032,Z3032⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4940,(R Z7806 u37 37),(R (R Z616 u68 68) u75 75)⟩,⟨(R u85 Z1512 85),Z5531,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2287 112),Z6496,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7301 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z883,Z5042,Z883,Z883⟩,⟨(R u96 Z1658 96),Z5707,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),Z6648,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3528,Z7404,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3863,(R (R Z7552 u54 54) u118 118),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1185 85),Z5235,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1976 u118 118),Z6110,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6993 u37 37),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R Z326 u3 3),Z4822,(R Z7733 u37 37),(R Z326 u3 3)⟩,⟨Z1388,Z5355,Z1388,Z1388⟩,⟨(R u74 Z2172 74),Z6340,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3075,Z7105,Z3075,Z3075⟩⟩,⟨⟨Z648,Z4966,(R (R (R Z7836 u54 54) u61 61) u118 118),Z648⟩,⟨(R u96 Z1549 96),Z5581,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,Z6534,Z2338,Z2338⟩,⟨Z3335,(R (R (R Z7327 u54 54) u75 75) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R Z930 u81 81),Z5071,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1752,Z5765,Z1752,Z1752⟩,⟨(R u112 Z2481 112),(R Z6706 u61 61),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3595,Z7442,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4068,(R Z7596 u61 61),(R u4 Z161 4)⟩,⟨(R u96 Z1244 96),Z5261,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2025,(R (R Z6150 u54 54) u118 118),Z2025,Z2025⟩,⟨Z2959,(R Z7014 u37 37),Z2959,Z2959⟩⟩,⟨⟨(R u4 Z360 4),Z4877,Z7757,(R u4 Z360 4)⟩,⟨(R u32 Z1424 32),Z5377,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2209,Z6376,Z2209,Z2209⟩,⟨(R Z3152 u117 117),(R Z7136 u61 61),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u74 Z703 74),Z4991,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1581 32),Z5651,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),Z6576,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R (R Z7361 u61 61) u75 75),Z3397,Z3397⟩⟩,⟨⟨Z979,Z5104,Z979,Z979⟩,⟨Z1798,Z5832,Z1798,Z1798⟩,⟨(R u113 Z2556 113),(R Z6918 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3645,(R (R Z7469 u54 54) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z268,Z4512,(R (R Z7625 u54 54) u118 118),Z268⟩,⟨(R (R Z1305 u73 73) u81 81),Z5286,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),(R Z6258 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2994,(R Z7059 u75 75),Z2994,Z2994⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4924,Z7784,(R u74 (R Z507 u73 73) 74)⟩,⟨Z1466,Z5416,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R Z6420 u37 37),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3210 u118 118),Z7155,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z766,Z5014,Z766,Z766⟩,⟨(R u32 Z1642 32),Z5686,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),(R Z6619 u37 37),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3455,(R Z7381 u75 75),Z3455,Z3455⟩⟩,⟨⟨Z1017,Z5147,Z1017,Z1017⟩,⟨(R u4 Z1828 4),Z5872,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6938 u37 37),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3733,Z7495,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,Z7536,(R u65 Z27 65)⟩,⟨(R Z1121 u54 54),Z5201,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1924,Z6076,Z1924,Z1924⟩,⟨(R u55 (R u53 Z2789 53) 55),Z6969,(R u55 (R u53 Z2789 53) 55),(R u55 (R u53 Z2789 53) 55)⟩⟩,⟨⟨Z303,Z4774,(R Z7709 u37 37),Z303⟩,⟨Z1368,Z5337,Z1368,Z1368⟩,⟨Z2144,Z6308,Z2144,Z2144⟩,⟨Z3042,(R Z7087 u37 37),Z3042,Z3042⟩⟩,⟨⟨Z622,Z4944,(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118),Z622⟩,⟨(R u32 Z1521 32),Z5544,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z6503 u37 37),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3319,(R (R Z7306 u61 61) u75 75),Z3319,Z3319⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5053,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5714,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2466 48),(R (R Z6656 u54 54) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3553,(R Z7410 u61 61),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R (R Z7558 u54 54) u118 118),(R u65 Z127 65)⟩,⟨(R Z1199 u119 119),Z5241,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 Z1994 55),Z6126,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u113 Z2924 113),Z6998,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z343,Z4840,Z7738,Z343⟩,⟨Z1401,Z5359,Z1401,Z1401⟩,⟨Z2179,(R Z6348 u61 61),Z2179,Z2179⟩,⟨Z3086,(R Z7120 u37 37),Z3086,Z3086⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4970,(R (R (R Z7848 u54 54) u61 61) u118 118),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z5588,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,Z6546,Z2342,Z2342⟩,⟨Z3351,(R (R Z7345 u37 37) u75 75),Z3351,Z3351⟩⟩,⟨⟨(R Z934 u81 81),Z5075,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1759,Z5775,Z1759,Z1759⟩,⟨(R u112 Z2485 112),Z6887,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3616,(R (R Z7448 u54 54) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4092,(R Z7604 u61 61),(R u1 Z195 1)⟩,⟨Z1255,Z5265,Z1255,Z1255⟩,⟨(R Z2029 u119 119),Z6162,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2976,Z7019,Z2976,Z2976⟩⟩,⟨⟨Z403,Z4904,(R Z7768 u61 61),Z403⟩,⟨(R u32 Z1431 32),Z5381,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,(R (R Z6384 u54 54) u118 118),Z2226,Z2226⟩,⟨(R Z3157 u117 117),(R (R Z7140 u54 54) u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z721,Z4995,Z721,Z721⟩,⟨(R u96 Z1601 96),Z5658,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),(R (R Z6584 u54 54) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3428,(R (R (R Z7365 u54 54) u75 75) u118 118),Z3428,Z3428⟩⟩,⟨⟨(R Z984 u81 81),Z5128,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1808,Z5837,Z1808,Z1808⟩,⟨(R u113 Z2603 113),(R (R Z6924 u37 37) u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3672,(R (R Z7474 u54 54) u118 118),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z285,Z4734,(R Z7632 u61 61),Z285⟩,⟨Z1316,Z5298,Z1316,Z1316⟩,⟨Z2083,(R Z6268 u75 75),Z2083,Z2083⟩,⟨Z2998,(R Z7065 u75 75),Z2998,Z2998⟩⟩,⟨⟨Z518,Z4928,(R (R Z7789 u54 54) u118 118),Z518⟩,⟨Z1499,Z5466,Z1499,Z1499⟩,⟨(R u48 Z2259 48),Z6428,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3250,Z7161,Z3250,Z3250⟩⟩,⟨⟨(R Z773 u75 75),Z5018,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1646 96),Z5693,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),(R Z6624 u37 37),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3465,(R Z7386 u75 75),Z3465,Z3465⟩⟩,⟨⟨Z1028,Z5156,Z1028,Z1028⟩,⟨Z1847,Z6030,Z1847,Z1847⟩,⟨Z2660,Z6944,Z2660,Z2660⟩,⟨Z3758,(R Z7500 u61 61),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,(R Z7540 u37 37),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u85 Z1127 85),Z5206,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1954,(R (R Z6084 u54 54) u118 118),Z1954,Z1954⟩,⟨(R u55 Z2796 55),(R Z6984 u37 37),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z310,Z4779,(R (R Z7713 u54 54) u118 118),Z310⟩,⟨Z1374,Z5344,Z1374,Z1374⟩,⟨Z2164,(R Z6318 u37 37),Z2164,Z2164⟩,⟨Z3046,Z7092,Z3046,Z3046⟩⟩,⟨⟨Z632,Z4948,(R (R Z7818 u54 54) u118 118),Z632⟩,⟨(R u32 Z1531 32),Z5548,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,Z6510,Z2329,Z2329⟩,⟨Z3323,(R (R Z7312 u37 37) u75 75),Z3323,Z3323⟩⟩,⟨⟨Z920,Z5061,Z920,Z920⟩,⟨(R (R Z1733 u33 33) u50 50),Z5743,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z6672 u61 61),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3561,Z7421,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R Z7566 u61 61),(R u4 Z153 4)⟩,⟨(R u32 Z1221 32),Z5250,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2004,Z6134,Z2004,Z2004⟩,⟨(R u113 Z2933 113),Z7002,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z347 u69 69),Z4844,(R Z7746 u37 37),(R Z347 u69 69)⟩,⟨(R Z1409 u75 75),Z5365,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2189,Z6363,Z2189,Z2189⟩,⟨Z3093,Z7125,Z3093,Z3093⟩⟩,⟨⟨Z671,Z4974,Z671,Z671⟩,⟨(R u32 Z1573 32),Z5603,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2346,Z6558,Z2346,Z2346⟩,⟨Z3375,(R Z7350 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5080,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1763,Z5787,Z1763,Z1763⟩,⟨(R u113 Z2509 113),Z6892,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,Z7454,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z249,Z4152,(R Z7610 u37 37),Z249⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5269,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),(R Z6234 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2985,(R (R Z7029 u54 54) u118 118),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z498 74),Z4910,(R Z7773 u37 37),(R u74 Z498 74)⟩,⟨(R u96 Z1445 96),Z5393,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,(R Z6398 u61 61),Z2236,Z2236⟩,⟨(R Z3181 u61 61),(R Z7145 u37 37),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z737,Z4999,Z737,Z737⟩,⟨(R u96 Z1605 96),Z5668,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),Z6596,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3437,(R (R Z7371 u37 37) u75 75),Z3437,Z3437⟩⟩,⟨⟨Z989,Z5137,Z989,Z989⟩,⟨Z1812,Z5857,Z1812,Z1812⟩,⟨(R u113 Z2616 113),(R Z6929 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3697,(R (R Z7481 u54 54) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z289,Z4745,Z7691,Z289⟩,⟨Z1335,Z5304,Z1335,Z1335⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6276 u54 54) u75 75) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z7072,Z3009,Z3009⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4932,(R Z7796 u61 61),(R (R Z533 u3 3) u9 9)⟩,⟨Z1504,Z5505,Z1504,Z1504⟩,⟨(R u112 Z2273 112),Z6440,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3262 u119 119),(R (R (R Z7166 u54 54) u61 61) u118 118),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5028,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),Z5697,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),(R (R Z6628 u37 37) u61 61),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3495,(R (R (R (R Z7391 u54 54) u61 61) u75 75) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R Z1038 u68 68),Z5184,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1858,Z6042,Z1858,Z1858⟩,⟨Z2669,Z6949,Z2669,Z2669⟩,⟨Z3762,(R (R Z7517 u54 54) u118 118),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3858,(R (R Z7545 u37 37) u61 61),(R u1 Z45 1)⟩,⟨Z1148,Z5225,Z1148,Z1148⟩,⟨Z1963,Z6096,Z1963,Z1963⟩,⟨(R u55 (R u53 Z2803 53) 55),Z6989,(R u55 (R u53 Z2803 53) 55),(R u55 (R u53 Z2803 53) 55)⟩⟩,⟨⟨Z320,Z4793,(R (R Z7725 u54 54) u118 118),Z320⟩,⟨Z1379,Z5348,Z1379,Z1379⟩,⟨Z2168,Z6328,Z2168,Z2168⟩,⟨Z3050,(R Z7099 u37 37),Z3050,Z3050⟩⟩,⟨⟨(R Z639 u9 9),Z4952,(R (R (R Z7826 u54 54) u61 61) u118 118),(R Z639 u9 9)⟩,⟨(R u32 Z1535 32),Z5564,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2334,Z6524,Z2334,Z2334⟩,⟨Z3327,(R Z7318 u75 75),Z3327,Z3327⟩⟩,⟨⟨Z924,Z5067,Z924,Z924⟩,⟨(R (R Z1737 u33 33) u50 50),Z5749,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R (R (R Z6686 u54 54) u61 61) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3578,Z7437,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3885,(R Z7589 u37 37),(R u4 Z157 4)⟩,⟨(R u96 Z1236 96),Z5255,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z6142,Z2016,Z2016⟩,⟨(R u113 Z2939 113),(R Z7009 u37 37),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z352 u69 69),Z4854,Z7751,(R Z352 u69 69)⟩,⟨Z1413,Z5373,Z1413,Z1413⟩,⟨Z2203,(R Z6370 u37 37),Z2203,Z2203⟩,⟨Z3104,(R Z7129 u37 37),Z3104,Z3104⟩⟩,⟨⟨(R Z694 u10 10),Z4979,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1577 32),Z5624,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),(R Z6568 u61 61),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3388,(R (R Z7354 u37 37) u75 75),Z3388,Z3388⟩⟩,⟨⟨Z968,Z5086,Z968,Z968⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5816,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6898,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3639,Z7459,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z258,Z4216,(R (R Z7618 u54 54) u118 118),Z258⟩,⟨Z1293,Z5274,Z1293,Z1293⟩,⟨(R u112 Z2061 112),(R Z6244 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2990,(R Z7053 u75 75),Z2990,Z2990⟩⟩,⟨⟨(R u74 Z503 74),Z4916,(R (R Z7777 u54 54) u118 118),(R u74 Z503 74)⟩,⟨(R u96 Z1452 96),Z5404,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2240 u75 75),Z6410,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3191,(R Z7150 u37 37),Z3191,Z3191⟩⟩,⟨⟨Z742,Z5004,Z742,Z742⟩,⟨Z1624,Z5679,Z1624,Z1624⟩,⟨(R u112 Z2389 112),(R (R (R Z6610 u37 37) u54 54) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3447,(R (R (R Z7376 u37 37) u61 61) u75 75),Z3447,Z3447⟩⟩,⟨⟨(R u4 Z997 4),Z5143,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨Z1817,Z5865,Z1817,Z1817⟩,⟨Z2645,Z6933,Z2645,Z2645⟩,⟨Z3706,Z7490,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4756,(R Z7697 u37 37),(R Z294 u69 69)⟩,⟨(R u74 Z1343 74),Z5317,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2130,(R Z6288 u75 75),Z2130,Z2130⟩,⟨(R (R Z3023 u51 51) u57 57),Z7076,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4936,(R Z7801 u37 37),Z565⟩,⟨Z1508,Z5513,Z1508,Z1508⟩,⟨(R u112 Z2280 112),(R Z6448 u61 61),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7293 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5033,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z5703,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),(R (R Z6636 u54 54) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3501,Z7398,Z3501,Z3501⟩⟩,⟨⟨(R u85 Z1070 85),Z5193,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1868 u68 68),Z6048,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2673,Z6953,Z2673,Z2673⟩,⟨Z3794,Z7524,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3828,(R Z7531 u37 37),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1095,Z5198,Z1095,Z1095⟩,⟨(R (R Z1920 u69 69) u117 117),Z6066,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2678,Z6961,Z2678,Z2678⟩⟩,⟨⟨Z299,Z4771,(R Z7705 u37 37),Z299⟩,⟨Z1355,Z5332,Z1355,Z1355⟩,⟨Z2136,Z6298,Z2136,Z2136⟩,⟨Z3035,Z7084,Z3035,Z3035⟩⟩,⟨⟨Z618,Z4941,(R (R Z7807 u37 37) u61 61),Z618⟩,⟨Z1515,Z5537,Z1515,Z1515⟩,⟨Z2295,Z6498,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7302 u54 54) u75 75) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z894,Z5043,Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5710,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2461 48),(R Z6650 u61 61),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3530,Z7405,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3864,Z7554,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1186 85),Z5236,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1977,Z6114,Z1977,Z1977⟩,⟨(R Z2891 u119 119),Z6994,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z332,Z4826,Z7734,Z332⟩,⟨Z1390,Z5356,Z1390,Z1390⟩,⟨Z2176,Z6342,Z2176,Z2176⟩,⟨Z3077,(R Z7106 u61 61),Z3077,Z3077⟩⟩,⟨⟨Z654,Z4967,(R Z7842 u61 61),Z654⟩,⟨(R u96 Z1556 96),Z5582,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,(R Z6538 u37 37),Z2339,Z2339⟩,⟨Z3337,(R Z7330 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R Z931 u81 81),Z5072,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1753,Z5767,Z1753,Z1753⟩,⟨(R u112 Z2482 112),(R Z6708 u61 61),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3613,(R Z7443 u61 61),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4072,(R Z7597 u37 37),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u96 Z1245 96),Z5262,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2026 u119 119),(R (R Z6152 u54 54) u118 118),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2962,(R (R Z7015 u37 37) u61 61),Z2962,Z2962⟩⟩,⟨⟨(R u4 Z372 4),Z4900,(R (R Z7760 u54 54) u118 118),(R u4 Z372 4)⟩,⟨(R u32 Z1425 32),Z5378,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,Z6378,Z2217,Z2217⟩,⟨(R Z3153 u117 117),(R Z7137 u37 37),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u74 Z704 74),Z4992,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1582 32),Z5652,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),Z6578,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,(R (R Z7362 u37 37) u75 75),Z3424,Z3424⟩⟩,⟨⟨Z980,Z5105,Z980,Z980⟩,⟨Z1799,Z5833,Z1799,Z1799⟩,⟨(R u113 Z2557 113),(R Z6921 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3647,Z7471,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z269,Z4536,(R (R (R Z7626 u54 54) u61 61) u118 118),Z269⟩,⟨(R (R Z1306 u73 73) u81 81),Z5288,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),(R Z6260 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2995,(R (R Z7060 u37 37) u75 75),Z2995,Z2995⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4925,Z7785,(R u74 (R Z508 u73 73) 74)⟩,⟨(R Z1489 u61 61),Z5453,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2249 48),Z6422,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u55 Z3228 55),(R Z7157 u61 61),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z770,Z5015,Z770,Z770⟩,⟨(R u96 Z1643 96),Z5687,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),(R Z6621 u37 37),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3456,(R (R Z7382 u61 61) u75 75),Z3456,Z3456⟩⟩,⟨⟨Z1019,Z5148,Z1019,Z1019⟩,⟨(R u4 Z1834 4),Z5879,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6939,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3735,(R (R Z7496 u54 54) u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3847,Z7537,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u85 Z1122 85),Z5202,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1948 u37 37) u54 54),Z6078,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u55 (R u53 Z2790 53) 55),(R Z6970 u61 61),(R u55 (R u53 Z2790 53) 55),(R u55 (R u53 Z2790 53) 55)⟩⟩,⟨⟨Z304,Z4775,(R Z7710 u37 37),Z304⟩,⟨Z1370,Z5339,Z1370,Z1370⟩,⟨(R Z2158 u10 10),Z6310,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3043,Z7088,Z3043,Z3043⟩⟩,⟨⟨Z626,Z4945,(R Z7815 u37 37),Z626⟩,⟨(R u32 Z1522 32),Z5545,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R Z6504 u37 37),Z2326,Z2326⟩,⟨Z3320,(R Z7309 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5055,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨(R u48 Z2467 48),Z6662,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3555,Z7413,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R (R Z7559 u54 54) u118 118),(R u65 Z130 65)⟩,⟨(R u32 Z1215 32),Z5242,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u55 Z1996 55),Z6128,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2927 113),Z6999,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z344,Z4841,(R Z7742 u37 37),Z344⟩,⟨Z1404,Z5360,Z1404,Z1404⟩,⟨(R u74 Z2180 74),Z6350,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3087,Z7121,Z3087,Z3087⟩⟩,⟨⟨(R Z668 u69 69),Z4971,(R Z7852 u61 61),(R Z668 u69 69)⟩,⟨(R u96 Z1560 96),Z5590,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,Z6548,Z2343,Z2343⟩,⟨Z3352,(R Z7346 u75 75),Z3352,Z3352⟩⟩,⟨⟨Z936,Z5076,Z936,Z936⟩,⟨Z1760,Z5776,Z1760,Z1760⟩,⟨(R u112 Z2487 112),Z6888,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3617,Z7450,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4100,(R Z7606 u37 37),(R u1 Z199 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5266,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2039 48),Z6164,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2978,(R (R Z7022 u54 54) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R Z404 u68 68),Z4905,(R Z7769 u37 37),(R Z404 u68 68)⟩,⟨(R u32 Z1432 32),Z5389,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,Z6390,Z2227,Z2227⟩,⟨Z3158,Z7142,Z3158,Z3158⟩⟩,⟨⟨Z724,Z4996,Z724,Z724⟩,⟨(R u96 Z1602 96),Z5665,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),Z6590,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3430,(R Z7367 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R Z985 u81 81),Z5132,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1809,Z5848,Z1809,Z1809⟩,⟨(R u113 Z2604 113),(R Z6925 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3675,Z7477,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z286,Z4735,Z7688,Z286⟩,⟨(R Z1328 u10 10),Z5299,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2084,(R Z6270 u75 75),Z2084,Z2084⟩,⟨Z2999,(R (R Z7067 u61 61) u75 75),Z2999,Z2999⟩⟩,⟨⟨Z519,Z4929,(R (R (R Z7790 u54 54) u61 61) u118 118),Z519⟩,⟨(R u85 Z1500 85),Z5467,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2260 48),(R (R Z6430 u54 54) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3258 u119 119),(R Z7162 u61 61),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z774,Z5019,Z774,Z774⟩,⟨(R u96 Z1647 96),Z5694,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),(R (R Z6625 u37 37) u61 61),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3488,(R (R Z7387 u61 61) u75 75),Z3488,Z3488⟩⟩,⟨⟨Z1030,Z5160,Z1030,Z1030⟩,⟨Z1850,Z6031,Z1850,Z1850⟩,⟨Z2662,(R Z6945 u61 61),Z2662,Z2662⟩,⟨Z3759,Z7512,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3855,(R (R (R Z7541 u37 37) u54 54) u118 118),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u85 Z1129 85),Z5212,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1955,Z6090,Z1955,Z1955⟩,⟨(R u55 Z2797 55),Z6985,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z314,Z4786,(R (R Z7718 u54 54) u118 118),Z314⟩,⟨Z1375,Z5345,Z1375,Z1375⟩,⟨Z2165,Z6322,Z2165,Z2165⟩,⟨Z3047,Z7093,Z3047,Z3047⟩⟩,⟨⟨Z633,Z4949,Z7821,Z633⟩,⟨(R u32 Z1532 32),Z5560,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,(R (R Z6514 u54 54) u118 118),Z2330,Z2330⟩,⟨Z3324,(R Z7314 u75 75),Z3324,Z3324⟩⟩,⟨⟨Z921,Z5062,Z921,Z921⟩,⟨(R Z1734 u33 33),Z5744,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2474 112),(R (R Z6680 u54 54) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3563,(R Z7422 u61 61),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R Z7580 u37 37),(R u4 Z154 4)⟩,⟨(R u96 Z1229 96),Z5252,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,Z6136,Z2007,Z2007⟩,⟨(R u113 Z2934 113),(R (R Z7004 u54 54) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z348 u69 69),Z4846,(R (R Z7747 u37 37) u61 61),(R Z348 u69 69)⟩,⟨(R Z1410 u75 75),Z5366,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2191,Z6364,Z2191,Z2191⟩,⟨Z3094,Z7126,Z3094,Z3094⟩⟩,⟨⟨Z680,Z4976,Z680,Z680⟩,⟨(R u32 Z1574 32),Z5610,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2347,Z6562,Z2347,Z2347⟩,⟨Z3378,(R Z7351 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5082,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5801,Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R Z6893 u37 37),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,Z7455,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z250,Z4172,(R (R Z7611 u37 37) u61 61),Z250⟩,⟨Z1281,Z5270,Z1281,Z1281⟩,⟨(R u48 Z2048 48),(R Z6236 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2987,(R (R (R Z7030 u54 54) u61 61) u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u74 Z500 74),Z4911,(R Z7774 u37 37),(R u74 Z500 74)⟩,⟨(R u96 Z1446 96),Z5394,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2237 u75 75),(R Z6400 u61 61),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7146 u37 37),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z738,Z5000,Z738,Z738⟩,⟨(R u96 Z1606 96),Z5669,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R Z6598 u61 61),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3443,(R (R (R (R Z7372 u37 37) u54 54) u75 75) u118 118),Z3443,Z3443⟩⟩,⟨⟨Z990,Z5138,Z990,Z990⟩,⟨Z1813,Z5859,Z1813,Z1813⟩,⟨(R u113 Z2617 113),(R Z6930 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3699,(R (R (R Z7482 u54 54) u61 61) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z291,Z4750,(R (R Z7692 u54 54) u118 118),Z291⟩,⟨(R u74 Z1336 74),Z5305,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6282 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z7073,Z3018,Z3018⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4933,(R Z7797 u37 37),(R (R Z534 u3 3) u9 9)⟩,⟨Z1505,Z5507,Z1505,Z1505⟩,⟨(R u112 Z2274 112),Z6442,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,Z7170,Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5029,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z5699,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),Z6630,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3496,(R Z7395 u75 75),Z3496,Z3496⟩⟩,⟨⟨(R Z1039 u68 68),Z5185,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1865,Z6043,Z1865,Z1865⟩,⟨Z2670,Z6950,Z2670,Z2670⟩,⟨Z3763,(R Z7521 u61 61),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3859,(R (R Z7547 u54 54) u118 118),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u55 Z1167 55),Z5227,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z1971 u118 118),(R Z6098 u61 61),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u55 Z2807 55),Z6990,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R Z321 u3 3),Z4803,(R (R (R Z7726 u54 54) u61 61) u118 118),(R Z321 u3 3)⟩,⟨Z1380,Z5349,Z1380,Z1380⟩,⟨(R u74 Z2169 74),(R (R Z6330 u54 54) u118 118),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3051,Z7101,Z3051,Z3051⟩⟩,⟨⟨(R Z640 u9 9),Z4956,(R Z7831 u61 61),(R Z640 u9 9)⟩,⟨(R u96 Z1546 96),Z5573,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,Z6526,Z2335,Z2335⟩,⟨Z3328,(R (R Z7319 u61 61) u75 75),Z3328,Z3328⟩⟩,⟨⟨Z926,Z5068,Z926,Z926⟩,⟨Z1749,Z5760,Z1749,Z1749⟩,⟨(R u112 Z2478 112),(R (R (R Z6688 u54 54) u61 61) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3579,Z7438,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3886,Z7591,(R u4 Z158 4)⟩,⟨(R u96 Z1238 96),Z5257,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2018,Z6144,Z2018,Z2018⟩,⟨Z2942,(R Z7010 u37 37),Z2942,Z2942⟩⟩,⟨⟨Z353,Z4859,Z7752,Z353⟩,⟨(R u32 Z1414 32),Z5374,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,(R Z6371 u37 37),Z2204,Z2204⟩,⟨Z3141,Z7130,Z3141,Z3141⟩⟩,⟨⟨Z695,Z4981,Z695,Z695⟩,⟨(R u32 Z1578 32),Z5647,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R Z6570 u37 37),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,(R (R (R Z7357 u54 54) u75 75) u118 118),Z3393,Z3393⟩⟩,⟨⟨Z969,Z5087,Z969,Z969⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5824,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2550 113),Z6899,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3641,(R Z7460 u61 61),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z261,Z4236,Z7621,Z261⟩,⟨(R (R Z1301 u73 73) u81 81),Z5275,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),(R Z6250 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,(R Z7054 u75 75),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z504 74),Z4921,Z7779,(R u74 Z504 74)⟩,⟨(R u96 Z1456 96),Z5405,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2241 u75 75),Z6414,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3206 u118 118),(R (R Z7151 u37 37) u61 61),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z743,Z5006,Z743,Z743⟩,⟨(R u32 Z1628 32),Z5681,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z6612 u37 37) u54 54) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3451,(R Z7377 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z999 4),Z5144,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1818,Z5869,Z1818,Z1818⟩,⟨Z2646,Z6935,Z2646,Z2646⟩,⟨Z3708,Z7491,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4757,Z7699,(R Z295 u69 69)⟩,⟨(R u74 Z1347 74),Z5319,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2131 u73 73),(R (R Z6290 u61 61) u75 75),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7077 u54 54) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u4 Z573 4),Z4937,(R (R Z7802 u37 37) u61 61),(R u4 Z573 4)⟩,⟨(R u85 Z1509 85),Z5524,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2281 112),Z6493,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7297 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5034,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),Z5704,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),Z6642,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3503,Z7400,Z3503,Z3503⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5194,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1869 u68 68),Z6050,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2674,(R (R Z6954 u54 54) u118 118),Z2674,Z2674⟩,⟨Z3799,Z7525,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,Z7533,(R u65 Z19 65)⟩,⟨(R Z1116 u21 21),Z5199,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6070 u37 37),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2679,(R Z6963 u37 37),Z2679,Z2679⟩⟩,⟨⟨Z300,Z4772,(R Z7706 u37 37),Z300⟩,⟨Z1360,Z5334,Z1360,Z1360⟩,⟨Z2138,Z6300,Z2138,Z2138⟩,⟨Z3037,Z7085,Z3037,Z3037⟩⟩,⟨⟨Z620,Z4942,(R (R (R Z7809 u37 37) u54 54) u118 118),Z620⟩,⟨Z1519,Z5542,Z1519,Z1519⟩,⟨Z2308,(R Z6501 u37 37),Z2308,Z2308⟩,⟨Z3317,(R Z7304 u75 75),Z3317,Z3317⟩⟩,⟨⟨Z897,Z5044,Z897,Z897⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5711,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2462 48),(R Z6652 u61 61),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3531,(R (R Z7406 u54 54) u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,Z7555,(R u65 Z71 65)⟩,⟨(R u85 Z1188 85),Z5237,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u55 Z1983 55),Z6116,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R Z2892 u118 118),Z6995,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z333,Z4828,Z7735,Z333⟩,⟨Z1395,Z5357,Z1395,Z1395⟩,⟨(R u74 Z2177 74),Z6344,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3078,Z7118,Z3078,Z3078⟩⟩,⟨⟨Z660,Z4968,(R (R Z7846 u54 54) u118 118),Z660⟩,⟨(R u96 Z1557 96),Z5585,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z6542,Z2340,Z2340⟩,⟨Z3339,(R (R Z7331 u61 61) u75 75),Z3339,Z3339⟩⟩,⟨⟨(R Z932 u81 81),Z5073,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1755,Z5768,Z1755,Z1755⟩,⟨(R u112 Z2483 112),(R Z6710 u61 61),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3614,Z7444,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4076,(R (R Z7600 u54 54) u118 118),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u96 Z1247 96),Z5263,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2027 u119 119),Z6158,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2965,Z7016,Z2965,Z2965⟩⟩,⟨⟨Z377,Z4902,(R (R (R Z7762 u54 54) u61 61) u118 118),Z377⟩,⟨(R u32 Z1426 32),Z5379,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,Z6380,Z2218,Z2218⟩,⟨(R Z3155 u117 117),Z7138,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u74 Z714 74),Z4993,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1599 96),Z5653,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),Z6580,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3425,(R Z7363 u75 75),Z3425,Z3425⟩⟩,⟨⟨Z981,Z5122,Z981,Z981⟩,⟨Z1800,Z5834,Z1800,Z1800⟩,⟨(R u113 Z2558 113),(R Z6922 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3649,Z7472,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z270,Z4620,Z7630,Z270⟩,⟨Z1307,Z5291,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R (R Z6262 u37 37) u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2996,(R Z7061 u75 75),Z2996,Z2996⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4926,(R Z7786 u61 61),(R u74 (R Z509 u73 73) 74)⟩,⟨(R (R Z1490 u21 21) u61 61),Z5454,(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R u48 Z2254 48),Z6424,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3234 u61 61),(R (R Z7158 u54 54) u118 118),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z771 u75 75),Z5016,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1644 96),Z5690,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R Z6622 u37 37),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3460,(R (R (R Z7383 u54 54) u75 75) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z1022,Z5151,Z1022,Z1022⟩,⟨Z1845,Z5918,Z1845,Z1845⟩,⟨(R (R Z2651 u50 50) u51 51),Z6940,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3739,Z7498,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3849,(R Z7538 u61 61),Z35⟩,⟨(R u85 Z1124 85),Z5203,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1950 u54 54),(R (R Z6082 u54 54) u118 118),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u55 (R u53 Z2791 53) 55),Z6982,(R u55 (R u53 Z2791 53) 55),(R u55 (R u53 Z2791 53) 55)⟩⟩,⟨⟨Z308,Z4776,(R (R Z7711 u37 37) u61 61),Z308⟩,⟨Z1372,Z5340,Z1372,Z1372⟩,⟨(R Z2159 u10 10),Z6312,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3044,Z7089,Z3044,Z3044⟩⟩,⟨⟨Z627,Z4946,(R (R Z7816 u37 37) u61 61),Z627⟩,⟨(R u32 Z1523 32),Z5546,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,Z6506,Z2327,Z2327⟩,⟨Z3321,(R Z7310 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5057,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1725,Z5720,Z1725,Z1725⟩,⟨(R u48 Z2471 48),Z6666,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3559,(R (R Z7418 u54 54) u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3875,(R (R (R Z7560 u54 54) u61 61) u118 118),(R (R Z139 u68 68) u75 75)⟩,⟨(R u32 Z1216 32),Z5247,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u55 Z1997 55),Z6130,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u113 Z2928 113),(R Z7000 u61 61),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z345,Z4842,(R (R (R Z7743 u37 37) u54 54) u118 118),Z345⟩,⟨(R Z1407 u75 75),Z5362,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u74 Z2182 74),Z6358,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3088,Z7122,Z3088,Z3088⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4972,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1561 96),Z5592,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2344,(R (R Z6550 u54 54) u118 118),Z2344,Z2344⟩,⟨Z3357,(R Z7347 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5077,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1761,Z5778,Z1761,Z1761⟩,⟨(R u113 Z2506 113),Z6890,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,Z7451,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4124,(R (R (R Z7607 u37 37) u54 54) u118 118),(R u1 Z205 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5267,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),(R Z6166 u61 61),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2982,Z7025,Z2982,Z2982⟩⟩,⟨⟨(R Z405 u68 68),Z4907,(R Z7770 u37 37),(R Z405 u68 68)⟩,⟨(R u96 Z1440 96),Z5390,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,Z6394,Z2229,Z2229⟩,⟨Z3177,Z7143,Z3177,Z3177⟩⟩,⟨⟨Z735,Z4997,Z735,Z735⟩,⟨(R u96 Z1603 96),Z5666,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),Z6592,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3433,(R (R Z7369 u61 61) u75 75),Z3433,Z3433⟩⟩,⟨⟨(R Z986 u81 81),Z5133,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1810,Z5849,Z1810,Z1810⟩,⟨(R u113 Z2605 113),(R Z6926 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3677,(R Z7478 u61 61),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z287,Z4739,(R Z7689 u37 37),Z287⟩,⟨(R Z1330 u10 10),Z5302,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6272 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3005,Z7068,Z3005,Z3005⟩⟩,⟨⟨Z522,Z4930,Z7794,Z522⟩,⟨(R u85 Z1501 85),Z5470,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2261 48),(R (R Z6432 u54 54) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3260,(R (R Z7164 u54 54) u118 118),Z3260,Z3260⟩⟩,⟨⟨(R Z775 u75 75),Z5020,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1648 96),Z5695,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),(R (R Z6626 u37 37) u61 61),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3489,(R (R (R Z7389 u54 54) u75 75) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R Z1036 u68 68),Z5164,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1852,Z6032,Z1852,Z1852⟩,⟨Z2663,Z6946,Z2663,Z2663⟩,⟨Z3760,(R Z7514 u37 37),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3856,(R Z7543 u37 37),(R u1 Z41 1)⟩,⟨Z1138,Z5222,Z1138,Z1138⟩,⟨Z1957,Z6092,Z1957,Z1957⟩,⟨(R u55 (R u53 Z2801 53) 55),Z6986,(R u55 (R u53 Z2801 53) 55),(R u55 (R u53 Z2801 53) 55)⟩⟩,⟨⟨Z315,Z4787,Z7721,Z315⟩,⟨Z1376,Z5346,Z1376,Z1376⟩,⟨(R u74 Z2166 74),Z6324,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3048,(R Z7094 u61 61),Z3048,Z3048⟩⟩,⟨⟨Z634,Z4950,(R (R Z7824 u54 54) u118 118),Z634⟩,⟨(R u32 Z1533 32),Z5562,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,(R (R Z6516 u54 54) u118 118),Z2332,Z2332⟩,⟨Z3325,(R (R (R Z7315 u54 54) u75 75) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z922,Z5063,Z922,Z922⟩,⟨(R (R Z1735 u33 33) u50 50),Z5745,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R (R Z6682 u54 54) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3564,Z7434,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,(R (R Z7583 u54 54) u118 118),(R u4 Z155 4)⟩,⟨(R u96 Z1232 96),Z5253,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2010,(R Z6138 u37 37),Z2010,Z2010⟩,⟨(R u113 Z2936 113),Z7006,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z349 u69 69),Z4848,Z7748,(R Z349 u69 69)⟩,⟨(R Z1411 u75 75),Z5367,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2193,Z6366,Z2193,Z2193⟩,⟨Z3101,(R Z7127 u61 61),Z3101,Z3101⟩⟩,⟨⟨(R Z692 u10 10),Z4977,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1575 32),Z5611,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2348,Z6564,Z2348,Z2348⟩,⟨Z3384,(R (R Z7352 u61 61) u75 75),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5083,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5813,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2513 113),Z6894,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3633,(R (R Z7456 u54 54) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z251,Z4192,(R (R Z7613 u54 54) u118 118),Z251⟩,⟨Z1284,Z5271,Z1284,Z1284⟩,⟨(R u48 Z2050 48),(R Z6238 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,(R Z7035 u61 61),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z501 74),Z4913,(R (R Z7775 u37 37) u61 61),(R u74 Z501 74)⟩,⟨(R u96 Z1450 96),Z5397,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2238 u75 75),Z6406,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3184 u54 54),(R (R (R Z7147 u37 37) u54 54) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z740,Z5001,Z740,Z740⟩,⟨(R u96 Z1607 96),Z5671,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R Z6600 u61 61),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3445,(R (R Z7374 u37 37) u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u4 Z992 4),Z5141,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1814,Z5860,Z1814,Z1814⟩,⟨(R Z2626 u119 119),(R (R Z6931 u61 61) u75 75),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3703,Z7486,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z292,Z4751,Z7694,Z292⟩,⟨(R u74 Z1341 74),Z5306,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2110,(R Z6284 u75 75),Z2110,Z2110⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7074 u37 37),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4934,(R (R (R Z7798 u37 37) u54 54) u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨(R u85 Z1506 85),Z5508,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2275 112),Z6444,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7171 u61 61),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5030,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),Z5701,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),Z6632,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3498,(R (R Z7396 u61 61) u75 75),Z3498,Z3498⟩⟩,⟨⟨(R Z1040 u68 68),Z5186,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1866 u68 68),Z6044,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2671,(R Z6951 u37 37),Z2671,Z2671⟩,⟨Z3764,Z7522,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3860,Z7550,(R u65 Z67 65)⟩,⟨(R u85 Z1175 85),Z5230,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1972,(R Z6106 u75 75),Z1972,Z1972⟩,⟨(R Z2866 u54 54),(R Z6991 u61 61),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z322 u3 3),Z4814,Z7730,(R Z322 u3 3)⟩,⟨Z1382,Z5351,Z1382,Z1382⟩,⟨Z2170,(R (R Z6332 u54 54) u118 118),Z2170,Z2170⟩,⟨Z3052,(R (R Z7102 u54 54) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R Z644 u9 9),Z4958,(R Z7832 u61 61),(R Z644 u9 9)⟩,⟨(R u96 Z1547 96),Z5574,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,Z6528,Z2336,Z2336⟩,⟨Z3331,(R (R Z7324 u37 37) u75 75),Z3331,Z3331⟩⟩,⟨⟨Z927,Z5069,Z927,Z927⟩,⟨Z1750,Z5762,Z1750,Z1750⟩,⟨(R u112 Z2479 112),Z6702,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3589,(R (R Z7439 u54 54) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4056,(R (R Z7592 u54 54) u118 118),(R u4 Z159 4)⟩,⟨(R u96 Z1241 96),Z5258,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2021,Z6146,Z2021,Z2021⟩,⟨Z2946,(R (R (R Z7011 u37 37) u54 54) u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z354 4),Z4862,(R Z7753 u61 61),(R u4 Z354 4)⟩,⟨(R u32 Z1419 32),Z5375,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,(R Z6372 u37 37),Z2205,Z2205⟩,⟨Z3147,(R (R Z7132 u54 54) u118 118),Z3147,Z3147⟩⟩,⟨⟨(R Z697 u10 10),Z4983,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1579 32),Z5648,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),(R Z6572 u37 37),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,(R Z7359 u75 75),Z3394,Z3394⟩⟩,⟨⟨Z970,Z5092,Z970,Z970⟩,⟨Z1796,Z5825,Z1796,Z1796⟩,⟨(R u113 Z2551 113),(R Z6900 u61 61),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3642,(R (R (R Z7463 u37 37) u54 54) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z262,Z4260,(R Z7622 u61 61),Z262⟩,⟨(R Z1302 u81 81),Z5280,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2065 112),(R Z6252 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2992,(R Z7057 u75 75),Z2992,Z2992⟩⟩,⟨⟨(R u74 Z505 74),Z4922,(R Z7781 u61 61),(R u74 Z505 74)⟩,⟨(R u96 Z1457 96),Z5407,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨Z3207,Z7152,Z3207,Z3207⟩⟩,⟨⟨Z748,Z5007,Z748,Z748⟩,⟨(R u32 Z1632 32),Z5683,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2401,(R Z6617 u37 37),Z2401,Z2401⟩,⟨Z3452,(R (R (R Z7378 u54 54) u75 75) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u4 Z1005 4),Z5145,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1821,Z5870,Z1821,Z1821⟩,⟨Z2647,Z6936,Z2647,Z2647⟩,⟨Z3710,(R Z7493 u37 37),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4758,(R (R Z7700 u54 54) u118 118),(R Z296 u69 69)⟩,⟨(R u74 Z1349 74),Z5327,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2133 u73 73),(R (R Z6292 u61 61) u75 75),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3026,Z7079,Z3026,Z3026⟩⟩,⟨⟨(R Z588 u10 10),Z4938,(R (R (R Z7803 u37 37) u54 54) u118 118),(R Z588 u10 10)⟩,⟨(R u85 Z1510 85),Z5526,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2285 112),Z6494,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7298 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5035,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),Z5705,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),Z6644,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3505,Z7401,Z3505,Z3505⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5195,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1870 u68 68),Z6058,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2675,Z6956,Z2675,Z2675⟩,⟨Z3800,(R (R Z7526 u54 54) u118 118),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R (R Z7534 u54 54) u118 118),(R u65 Z23 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5200,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6074,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2680,(R (R Z6966 u54 54) u118 118),Z2680,Z2680⟩⟩,⟨⟨Z302,Z4773,(R (R (R Z7707 u37 37) u54 54) u118 118),Z302⟩,⟨Z1363,Z5336,Z1363,Z1363⟩,⟨Z2141,Z6306,Z2141,Z2141⟩,⟨Z3041,Z7086,Z3041,Z3041⟩⟩,⟨⟨Z621,Z4943,(R (R (R Z7810 u37 37) u54 54) u118 118),Z621⟩,⟨(R u32 Z1520 32),Z5543,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2318 u61 61),(R Z6502 u37 37),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3318,(R Z7305 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R Z904 u17 17),Z5046,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5712,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2463 48),(R (R Z6654 u54 54) u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3533,Z7409,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z7556 u61 61),(R u65 Z126 65)⟩,⟨Z1191,Z5239,Z1191,Z1191⟩,⟨(R u55 Z1987 55),Z6118,(R u55 Z1987 55),(R u55 Z1987 55)⟩,⟨(R u113 Z2921 113),(R (R Z6996 u54 54) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z336,Z4839,(R (R Z7736 u54 54) u118 118),Z336⟩,⟨Z1397,Z5358,Z1397,Z1397⟩,⟨(R u74 Z2178 74),(R Z6346 u61 61),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3080,Z7119,Z3080,Z3080⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4969,(R (R (R Z7847 u54 54) u61 61) u118 118),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1558 96),Z5586,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z6544,Z2341,Z2341⟩,⟨Z3341,(R Z7343 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R Z933 u81 81),Z5074,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1756,Z5771,Z1756,Z1756⟩,⟨(R u112 Z2484 112),(R Z6712 u61 61),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3615,Z7447,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z4084,Z7602,(R u4 (R Z165 u3 3) 4)⟩,⟨Z1254,Z5264,Z1254,Z1254⟩,⟨(R Z2028 u119 119),Z6160,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7017 u54 54) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z400 u68 68),Z4903,(R Z7767 u61 61),(R Z400 u68 68)⟩,⟨(R u32 Z1430 32),Z5380,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,(R (R Z6382 u54 54) u118 118),Z2223,Z2223⟩,⟨(R Z3156 u117 117),Z7139,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u74 Z715 74),Z4994,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1600 96),Z5657,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R (R Z6582 u54 54) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3427,(R Z7364 u75 75),Z3427,Z3427⟩⟩,⟨⟨(R Z983 u81 81),Z5127,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1801,Z5836,Z1801,Z1801⟩,⟨(R Z2574 u118 118),(R Z6923 u75 75),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3651,(R Z7473 u61 61),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z272,Z4720,(R Z7631 u61 61),Z272⟩,⟨Z1312,Z5293,Z1312,Z1312⟩,⟨(R u112 Z2076 112),(R Z6266 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2997,(R (R (R Z7063 u54 54) u75 75) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4927,(R (R Z7788 u54 54) u118 118),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u85 Z1497 85),Z5459,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2255 48),Z6426,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3249,Z7160,Z3249,Z3249⟩⟩,⟨⟨(R Z772 u75 75),Z5017,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1645 96),Z5692,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),(R Z6623 u37 37),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3462,(R Z7385 u75 75),Z3462,Z3462⟩⟩,⟨⟨Z1024,Z5154,Z1024,Z1024⟩,⟨Z1846,(R (R Z5934 u54 54) u118 118),Z1846,Z1846⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6941 u54 54) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3756,Z7499,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3852,(R Z7539 u37 37),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u85 Z1126 85),Z5205,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1951,(R (R Z6083 u54 54) u118 118),Z1951,Z1951⟩,⟨(R u55 Z2795 55),Z6983,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z309,Z4778,Z7712,Z309⟩,⟨Z1373,Z5342,Z1373,Z1373⟩,⟨(R Z2162 u10 10),Z6314,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3045,(R (R Z7090 u54 54) u118 118),Z3045,Z3045⟩⟩,⟨⟨Z628,Z4947,(R (R Z7817 u37 37) u61 61),Z628⟩,⟨(R u32 Z1530 32),Z5547,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2328,Z6508,Z2328,Z2328⟩,⟨Z3322,(R Z7311 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5060,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1727,Z5733,Z1727,Z1727⟩,⟨(R u112 Z2472 112),Z6668,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3560,Z7420,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,Z7564,(R u4 Z152 4)⟩,⟨(R u32 Z1218 32),Z5248,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1999 u37 37),Z6132,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u113 Z2930 113),(R Z7001 u37 37),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z346,Z4843,(R Z7745 u37 37),Z346⟩,⟨Z1408,Z5363,Z1408,Z1408⟩,⟨Z2183,Z6362,Z2183,Z2183⟩,⟨Z3092,(R (R Z7123 u54 54) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4973,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1572,Z5597,Z1572,Z1572⟩,⟨Z2345,(R (R Z6552 u54 54) u118 118),Z2345,Z2345⟩,⟨Z3359,(R (R (R Z7348 u54 54) u75 75) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5078,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1762,Z5785,Z1762,Z1762⟩,⟨(R u113 Z2508 113),Z6891,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3619,(R Z7452 u61 61),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z247,Z4148,(R Z7609 u37 37),Z247⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5268,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),(R Z6168 u61 61),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2984,(R (R Z7028 u54 54) u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z497 74),Z4909,(R (R (R Z7771 u37 37) u54 54) u118 118),(R u74 Z497 74)⟩,⟨(R u96 Z1444 96),Z5391,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2232,Z6396,Z2232,Z2232⟩,⟨(R (R Z3180 u54 54) u61 61),(R Z7144 u61 61),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z736,Z4998,Z736,Z736⟩,⟨(R u96 Z1604 96),Z5667,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),Z6594,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3434,(R (R Z7370 u37 37) u75 75),Z3434,Z3434⟩⟩,⟨⟨(R Z988 u81 81),Z5135,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1811,Z5852,Z1811,Z1811⟩,⟨(R u113 Z2615 113),(R (R (R Z6927 u54 54) u75 75) u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3680,(R (R Z7480 u54 54) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z288,Z4741,Z7690,Z288⟩,⟨(R Z1333 u10 10),Z5303,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6274 u54 54) u75 75) u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3006,Z7071,Z3006,Z3006⟩⟩,⟨⟨Z531,Z4931,(R Z7795 u61 61),Z531⟩,⟨(R u85 Z1503 85),Z5480,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2269 112),Z6438,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3261 u119 119),(R (R Z7165 u54 54) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z777,Z5021,Z777,Z777⟩,⟨(R u96 Z1649 96),Z5696,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),(R (R Z6627 u37 37) u61 61),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3493,(R (R (R Z7390 u54 54) u75 75) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z1037,Z5183,Z1037,Z1037⟩,⟨Z1856,(R Z6038 u75 75),Z1856,Z1856⟩,⟨Z2664,Z6948,Z2664,Z2664⟩,⟨Z3761,Z7515,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3857,(R Z7544 u37 37),(R u1 Z42 1)⟩,⟨(R Z1147 u118 118),Z5223,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1959,Z6094,Z1959,Z1959⟩,⟨(R u55 (R u53 Z2802 53) 55),(R (R Z6987 u54 54) u118 118),(R u55 (R u53 Z2802 53) 55),(R u55 (R u53 Z2802 53) 55)⟩⟩,⟨⟨Z316,Z4789,(R (R Z7724 u54 54) u118 118),Z316⟩,⟨Z1377,Z5347,Z1377,Z1377⟩,⟨Z2167,Z6326,Z2167,Z2167⟩,⟨Z3049,Z7096,Z3049,Z3049⟩⟩,⟨⟨Z638,Z4951,(R (R Z7825 u54 54) u118 118),Z638⟩,⟨(R u32 Z1534 32),Z5563,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,Z6522,Z2333,Z2333⟩,⟨Z3326,(R Z7317 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z923,Z5066,Z923,Z923⟩,⟨(R (R Z1736 u33 33) u50 50),Z5746,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z6684 u54 54) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3566,Z7435,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3881,(R Z7587 u61 61),(R u4 Z156 4)⟩,⟨(R u96 Z1235 96),Z5254,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2014,(R Z6140 u37 37),Z2014,Z2014⟩,⟨(R u113 Z2937 113),Z7007,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z350 u69 69),Z4849,(R (R Z7749 u54 54) u118 118),(R Z350 u69 69)⟩,⟨(R Z1412 u75 75),Z5368,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2202,(R Z6369 u37 37),Z2202,Z2202⟩,⟨Z3103,Z7128,Z3103,Z3103⟩⟩,⟨⟨(R Z693 u10 10),Z4978,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1576 32),Z5612,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),(R Z6566 u61 61),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,(R Z7353 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z967,Z5085,Z967,Z967⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5815,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2518 113),(R (R Z6896 u54 54) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3637,Z7458,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z256,Z4212,Z7616,Z256⟩,⟨Z1287,Z5272,Z1287,Z1287⟩,⟨(R u112 Z2058 112),(R Z6242 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2989,(R Z7036 u61 61),Z2989,Z2989⟩⟩,⟨⟨(R u74 Z502 74),Z4915,Z7776,(R u74 Z502 74)⟩,⟨(R u96 Z1451 96),Z5403,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2239 u75 75),Z6408,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3190,(R Z7149 u37 37),Z3190,Z3190⟩⟩,⟨⟨Z741,Z5002,Z741,Z741⟩,⟨(R u96 Z1608 96),Z5674,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R Z6606 u37 37),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3446,(R (R Z7375 u37 37) u75 75),Z3446,Z3446⟩⟩,⟨⟨Z993,Z5142,Z993,Z993⟩,⟨Z1815,Z5861,Z1815,Z1815⟩,⟨Z2628,Z6932,Z2628,Z2628⟩,⟨Z3704,(R Z7488 u61 61),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z293,Z4752,(R Z7696 u61 61),Z293⟩,⟨Z1342,Z5309,Z1342,Z1342⟩,⟨Z2115,(R Z6286 u75 75),Z2115,Z2115⟩,⟨(R (R Z3021 u51 51) u57 57),Z7075,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4935,(R Z7800 u37 37),(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1507 85),Z5511,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2279 112),(R Z6446 u61 61),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7172 u61 61),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5031,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),Z5702,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),(R (R Z6634 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3500,(R (R Z7397 u61 61) u75 75),Z3500,Z3500⟩⟩,⟨⟨(R Z1041 u68 68),Z5189,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1867 u68 68),Z6046,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2672,Z6952,Z2672,Z2672⟩,⟨Z3793,(R Z7523 u37 37),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3861,(R Z7551 u61 61),(R u65 Z68 65)⟩,⟨(R u85 Z1177 85),Z5231,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1974 u118 118),(R Z6108 u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6992,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R Z323 u3 3),Z4820,(R Z7732 u61 61),(R Z323 u3 3)⟩,⟨Z1385,Z5353,Z1385,Z1385⟩,⟨(R u74 Z2171 74),Z6338,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3054,Z7104,Z3054,Z3054⟩⟩,⟨⟨Z647,Z4960,(R (R Z7834 u54 54) u118 118),Z647⟩,⟨(R u96 Z1548 96),Z5576,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2337,(R Z6532 u61 61),Z2337,Z2337⟩,⟨Z3333,(R Z7325 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z928,Z5070,Z928,Z928⟩,⟨Z1751,Z5764,Z1751,Z1751⟩,⟨(R u112 Z2480 112),Z6704,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3591,Z7441,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4060,Z7594,(R u4 Z160 4)⟩,⟨(R u96 Z1242 96),Z5259,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2024 u119 119),Z6148,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2958,(R Z7013 u37 37),Z2958,Z2958⟩⟩,⟨⟨(R u4 Z359 4),Z4875,(R (R Z7754 u54 54) u118 118),(R u4 Z359 4)⟩,⟨(R u32 Z1420 32),Z5376,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2208,Z6374,Z2208,Z2208⟩,⟨Z3150,Z7135,Z3150,Z3150⟩⟩,⟨⟨(R u74 Z702 74),Z4985,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1580 32),Z5649,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),Z6574,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R Z7360 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z972,Z5097,Z972,Z972⟩,⟨Z1797,Z5827,Z1797,Z1797⟩,⟨(R u113 Z2552 113),(R Z6917 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3644,Z7468,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z263,Z4384,(R (R Z7624 u54 54) u118 118),Z263⟩,⟨(R (R Z1304 u73 73) u81 81),Z5284,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),(R Z6254 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2993,(R Z7058 u75 75),Z2993,Z2993⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4923,(R (R Z7782 u54 54) u118 118),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5414,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),(R Z6418 u37 37),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3208 u118 118),(R (R Z7153 u54 54) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z749,Z5013,Z749,Z749⟩,⟨(R u32 Z1635 32),Z5684,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2402 48),(R Z6618 u37 37),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3454,(R Z7380 u75 75),Z3454,Z3454⟩⟩,⟨⟨Z1016,Z5146,Z1016,Z1016⟩,⟨(R u4 Z1822 4),Z5871,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2648,Z6937,Z2648,Z2648⟩,⟨Z3715,Z7494,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4763,Z7702,(R Z297 u69 69)⟩,⟨(R u74 Z1350 74),Z5328,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2134 u73 73),Z6294,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3031,(R Z7081 u61 61),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z607 74),Z4939,(R Z7805 u37 37),(R u74 Z607 74)⟩,⟨Z1511,Z5529,Z1511,Z1511⟩,⟨(R u112 Z2286 112),Z6495,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7300 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5036,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),Z5706,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),Z6646,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3506,Z7402,Z3506,Z3506⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5196,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1899,Z6062,Z1899,Z1899⟩,⟨Z2676,Z6957,Z2676,Z2676⟩,⟨Z3823,Z7529,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38366 ok38366)
